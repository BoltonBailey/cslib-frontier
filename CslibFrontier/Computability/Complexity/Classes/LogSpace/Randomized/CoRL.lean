/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Complement
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Hoza
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
public import CslibFrontier.Computability.Complexity.Classes.ZPP
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.Amplification
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.BPP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.FlipVerdict

/-!
# Complementary and zero-error randomized logarithmic space (`coRL`, `ZPL`) and inclusion lattice

This module defines `Cslib.Complexity.coRL`, `Cslib.Complexity.ZPL`, and `Cslib.Complexity.coBPL`
on top of the library's canonical fair-coin logspace model (`Turing.MultiTapePTM`,
`Cslib.Complexity.RL`, `Cslib.Complexity.BPL`), and establishes the inclusion, complementation,
amplification, and collapse lattice connecting `L`, `ZPL`, `RL`, `coRL`, `BPL`, `NL`, `coNL`,
`UL`, `ModL`, `coRP`, and `ZPP`. Machine-level acceptance negation reuses
`Turing.MultiTapePTM.flipVerdict` (`Probabilistic.FlipVerdict`), preserving exact work space and
halting time while complementing accepting coin counts.

## Main definitions

* `Cslib.Complexity.coRL`: complements of `RL` languages (`{A | Aᶜ ∈ RL enc}`).
* `Cslib.Complexity.ZPL`: zero-error randomized logarithmic space (`RL enc ∩ coRL enc`).
* `Cslib.Complexity.coBPL`: complements of `BPL` languages (`{A | Aᶜ ∈ BPL enc}`).

## Main results

* `Cslib.Complexity.mem_coRL_iff_exists_ptm`, `Cslib.Complexity.exists_polyClock_of_mem_coRL`,
  `Cslib.Complexity.mem_coRL_iff_error_le`: direct `MultiTapePTM` characterization, derived
  polynomial clock, and one-sided error amplification (`1/2` to `2 ^ (-r)`) for `coRL`.
* `Cslib.Complexity.compl_mem_BPL`, `Cslib.Complexity.coBPL_eq_BPL`: `BPL` is closed under
  complement.
* `Cslib.Complexity.L_subset_ZPL`, `Cslib.Complexity.ZPL_eq_RL_inter_coRL`,
  `Cslib.Complexity.coRL_subset_BPL`, `Cslib.Complexity.ZPL_subset_BPL`: the `L ⊆ ZPL ⊆ RL, coRL ⊆
  BPL` lattice.
* `Cslib.Complexity.coRL_subset_coNL`, `Cslib.Complexity.coRL_subset_NL`,
  `Cslib.Complexity.RL_union_coRL_subset_UL`: bridges to Immerman–Szelepcsényi (`NL = coNL`) and
  Hoza (`NL = UL`).
* `Cslib.Complexity.RL_eq_L_iff_coRL_eq_L`, `Cslib.Complexity.collapse_of_BPL_eq_L`,
  `Cslib.Complexity.four_way_eq_iff_BPL_eq_L`: conditional collapse equivalences showing that
  `BPL = L` collapses the entire four-class lattice `RL = BPL = coRL = L` (and `ZPL = L`).

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 7.7][AroraBarak09]
* [N. Immerman, *Nondeterministic Space Is Closed under Complementation*][Immerman1988]
* [R. Szelepcsényi, *The Method of Forcing for Nondeterministic Automata*][Szelepcsenyi1987]
* [W. M. Hoza, *NL = UL*][Hoza2026NLUL]
-/

public section

namespace Cslib.Complexity

open _root_.Turing

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

private theorem acceptCoins_flipVerdict_add {k : ℕ} {State : Type} {input : List Bool}
    (machine : MultiTapePTM k Bool State) {t : ℕ} (ht : machine.toNTM.RunsInTime input t) :
    machine.flipVerdict.acceptCoins input t + machine.acceptCoins input t = 2 ^ t := by
  classical
  unfold MultiTapePTM.acceptCoins
  have hcongr :
      (Finset.univ.filter fun w : Fin t → Bool =>
        (machine.flipVerdict.stepCoins (List.ofFn w)
          (machine.flipVerdict.toNTM.initCfg input)).Halted ∧
        (machine.flipVerdict.stepCoins (List.ofFn w)
          (machine.flipVerdict.toNTM.initCfg input)).output = [true]) =
      (Finset.univ.filter fun w : Fin t → Bool =>
        ¬((machine.stepCoins (List.ofFn w) (machine.toNTM.initCfg input)).Halted ∧
          (machine.stepCoins (List.ofFn w) (machine.toNTM.initCfg input)).output = [true])) := by
    ext w
    have hhalt : (machine.stepCoins (List.ofFn w) (machine.toNTM.initCfg input)).Halted :=
      machine.halted_stepCoins ht (by simp)
    have hhalt' : (machine.flipVerdict.stepCoins (List.ofFn w)
        (machine.flipVerdict.toNTM.initCfg input)).Halted :=
      machine.flipVerdict.halted_stepCoins (machine.runsInTime_toNTM_flipVerdict_iff.mpr ht)
        (by simp)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      machine.output_stepCoins_flipVerdict_of_halted hhalt, List.cons.injEq, and_true,
      decide_eq_true_eq]
    exact ⟨fun ⟨_, h⟩ ⟨_, h'⟩ => h h', fun h => ⟨hhalt', fun h' => h ⟨hhalt, h'⟩⟩⟩
  rw [hcongr, add_comm, Finset.card_filter_add_card_filter_not]
  simp

/-! ### Canonical definitions of `coRL`, `ZPL`, and `coBPL` -/

/-- **Complementary randomized logarithmic space with one-sided error**: the problems whose
complements belong to `Cslib.Complexity.RL` [Arora and Barak, Section 7.7][AroraBarak09].
Equivalently (`mem_coRL_iff_exists_ptm`), a fair-coin logspace machine accepts members on all coin
strings and non-members on at most half. -/
@[expose] def coRL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | Aᶜ ∈ RL enc}

/-- **Zero-error randomized logarithmic space**: problems in both `RL` and `coRL`
(`ZPL = RL ∩ coRL`). -/
@[expose] def ZPL (enc : α ↪ List Bool) : Set (Set α) :=
  RL enc ∩ coRL enc

/-- **Complements of `BPL` languages**: equals `BPL` itself (`coBPL_eq_BPL`). -/
@[expose] def coBPL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | Aᶜ ∈ BPL enc}

/-- Membership in `coRL` is membership of the complement in `RL`. -/
theorem mem_coRL_iff_compl_mem_RL : A ∈ coRL enc ↔ Aᶜ ∈ RL enc := Iff.rfl

/-- Complementing a problem in `RL` gives a problem in `coRL`, and conversely. -/
theorem compl_mem_coRL_iff : Aᶜ ∈ coRL enc ↔ A ∈ RL enc := by
  rw [mem_coRL_iff_compl_mem_RL, compl_compl]

/-- Membership in `ZPL` is simultaneous membership in `RL` and `coRL`. -/
theorem mem_ZPL_iff : A ∈ ZPL enc ↔ A ∈ RL enc ∧ A ∈ coRL enc := Iff.rfl

/-- `ZPL = RL ∩ coRL`. -/
theorem ZPL_eq_RL_inter_coRL (enc : α ↪ List Bool) : ZPL enc = RL enc ∩ coRL enc := rfl

/-- Membership in `coBPL` is membership of the complement in `BPL`. -/
theorem mem_coBPL_iff_compl_mem_BPL : A ∈ coBPL enc ↔ Aᶜ ∈ BPL enc := Iff.rfl

/-- Complementing a problem in `BPL` gives a problem in `coBPL`, and conversely. -/
theorem compl_mem_coBPL_iff : Aᶜ ∈ coBPL enc ↔ A ∈ BPL enc := by
  rw [mem_coBPL_iff_compl_mem_BPL, compl_compl]

/-! ### Direct `MultiTapePTM` characterization, polynomial clock, and amplification for `coRL` -/

/-- **One-sided error amplification for `coRL`**: for every `r ≥ 1`, a language is in `coRL` if and
only if some fair-coin logspace machine halting on every branch accepts members on all coin strings
and accepts non-members on at most a `2 ^ (-r)` fraction of the coin strings (equivalently, rejects
non-members with probability at least `1 - 2 ^ (-r)`). -/
theorem mem_coRL_iff_error_le {r : ℕ} (hr : 1 ≤ r) :
    A ∈ coRL enc ↔
      ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c : ℕ),
        ∀ a, M.toNTM.RunsInSpace (enc a) (c * (Nat.log2 (enc a).length + 1)) ∧
          ∃ t, M.toNTM.RunsInTime (enc a) t ∧
            (a ∈ A → M.acceptCoins (enc a) t = 2 ^ t) ∧
            (a ∉ A → 2 ^ r * M.acceptCoins (enc a) t ≤ 2 ^ t) := by
  rw [mem_coRL_iff_compl_mem_RL, mem_RL_iff_error_le hr]
  constructor
  · rintro ⟨k, State, hfin, M, c, hM⟩
    refine ⟨k, State × Option Bool, inferInstance, M.flipVerdict, c, fun a => ?_⟩
    obtain ⟨hs, t, ht, hmem, hnot⟩ := hM a
    have hadd := acceptCoins_flipVerdict_add M ht
    refine ⟨M.runsInSpace_toNTM_flipVerdict hs, t,
      (M.runsInTime_toNTM_flipVerdict_iff).mpr ht, fun ha => ?_, fun ha => ?_⟩
    · have h0 := hnot (not_not.mpr ha)
      omega
    · have h1 := hmem ha
      rw [Nat.sub_mul, Nat.one_mul] at h1
      have hmul : 2 ^ r * M.flipVerdict.acceptCoins (enc a) t +
          2 ^ r * M.acceptCoins (enc a) t = 2 ^ r * 2 ^ t := by
        rw [← Nat.mul_add, hadd]
      omega
  · rintro ⟨k, State, hfin, M, c, hM⟩
    refine ⟨k, State × Option Bool, inferInstance, M.flipVerdict, c, fun a => ?_⟩
    obtain ⟨hs, t, ht, hmem, hnot⟩ := hM a
    have hadd := acceptCoins_flipVerdict_add M ht
    refine ⟨M.runsInSpace_toNTM_flipVerdict hs, t,
      (M.runsInTime_toNTM_flipVerdict_iff).mpr ht, fun ha => ?_, fun ha => ?_⟩
    · have h1 := hnot ha
      rw [Nat.sub_mul, Nat.one_mul]
      have hmul : 2 ^ r * M.flipVerdict.acceptCoins (enc a) t +
          2 ^ r * M.acceptCoins (enc a) t = 2 ^ r * 2 ^ t := by
        rw [← Nat.mul_add, hadd]
      omega
    · have hall := hmem (not_not.mp ha)
      omega

/-- **Direct machine characterization of `coRL`**: a problem is in `coRL` if and only if some
finite-state fair-coin logspace machine halting on every branch accepts members on all coin
strings and non-members on at most half. -/
theorem mem_coRL_iff_exists_ptm :
    A ∈ coRL enc ↔
      ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c : ℕ),
        ∀ a, M.toNTM.RunsInSpace (enc a) (c * (Nat.log2 (enc a).length + 1)) ∧
          ∃ t, M.toNTM.RunsInTime (enc a) t ∧
            (a ∈ A → M.acceptCoins (enc a) t = 2 ^ t) ∧
            (a ∉ A → 2 * M.acceptCoins (enc a) t ≤ 2 ^ t) := by
  simpa only [pow_one] using mem_coRL_iff_error_le (A := A) (enc := enc) (r := 1) le_rfl

/-- **`coRL` has a polynomial clock**: a `coRL` machine satisfies `RunsInLogSpace`, accepting
members on all coin strings and non-members on at most half at `polyClock d n`. -/
theorem exists_polyClock_of_mem_coRL (h : A ∈ coRL enc) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c d : ℕ),
      M.RunsInLogSpace enc c d ∧ ∀ a,
        (a ∈ A → M.acceptCoins (enc a) (polyClock d (enc a).length) =
          2 ^ polyClock d (enc a).length) ∧
        (a ∉ A → 2 * M.acceptCoins (enc a) (polyClock d (enc a).length) ≤
          2 ^ polyClock d (enc a).length) := by
  obtain ⟨k, State, hfin, M, c, d, hM, herr⟩ := exists_polyClock_of_mem_RL h
  refine ⟨k, State × Option Bool, inferInstance, M.flipVerdict, c, d,
    ⟨fun a => M.runsInSpace_toNTM_flipVerdict (hM.runsInSpace a),
      fun a => (M.runsInTime_toNTM_flipVerdict_iff).mpr (hM.runsInTime a)⟩, fun a => ?_⟩
  have hadd := acceptCoins_flipVerdict_add M (hM.runsInTime a)
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · have h0 := (herr a).2 (not_not.mpr ha)
    omega
  · have hhalf := (herr a).1 ha
    omega

/-! ### Complement closure and the `L / ZPL / RL / coRL / BPL` inclusion lattice -/

/-- **`BPL` is closed under complement**: apply `Turing.MultiTapePTM.flipVerdict` to a `BPL`
machine, preserving space and halting time while complementing acceptance probability. -/
theorem compl_mem_BPL (h : A ∈ BPL enc) : Aᶜ ∈ BPL enc := by
  obtain ⟨k, State, hfin, M, c, hM⟩ := h
  refine ⟨k, State × Option Bool, inferInstance, M.flipVerdict, c, fun a => ?_⟩
  obtain ⟨hs, t, ht, hmem, hnot⟩ := hM a
  have hadd := acceptCoins_flipVerdict_add M ht
  refine ⟨M.runsInSpace_toNTM_flipVerdict hs, t,
    (M.runsInTime_toNTM_flipVerdict_iff).mpr ht, fun ha => ?_, fun ha => ?_⟩
  · have hle := hnot ha
    omega
  · have hge := hmem (not_not.mp ha)
    omega

/-- Complementation preserves membership in `BPL`. -/
theorem compl_mem_BPL_iff : Aᶜ ∈ BPL enc ↔ A ∈ BPL enc :=
  ⟨fun h => compl_compl A ▸ compl_mem_BPL h, compl_mem_BPL⟩

/-- **`coBPL = BPL`**: bounded-error randomized logarithmic space equals its complement class. -/
theorem coBPL_eq_BPL (enc : α ↪ List Bool) : coBPL enc = BPL enc :=
  Set.ext fun _ => compl_mem_BPL_iff

/-- **`L ⊆ coRL`**: `L` is closed under complement and contained in `RL`. -/
theorem L_subset_coRL : L enc ⊆ coRL enc :=
  fun _ h => L_subset_RL (compl_mem_L h)

/-- **`L ⊆ ZPL`**: every deterministic logspace problem lies in both `RL` and `coRL`. -/
theorem L_subset_ZPL : L enc ⊆ ZPL enc :=
  fun _ h => ⟨L_subset_RL h, L_subset_coRL h⟩

/-- **`ZPL ⊆ RL`**. -/
theorem ZPL_subset_RL : ZPL enc ⊆ RL enc :=
  Set.inter_subset_left

/-- **`ZPL ⊆ coRL`**. -/
theorem ZPL_subset_coRL : ZPL enc ⊆ coRL enc :=
  Set.inter_subset_right

/-- **`ZPL` is closed under complement.** -/
theorem compl_mem_ZPL (h : A ∈ ZPL enc) : Aᶜ ∈ ZPL enc :=
  ⟨h.2, compl_mem_coRL_iff.mpr h.1⟩

/-- Complementation preserves membership in `ZPL`. -/
theorem compl_mem_ZPL_iff : Aᶜ ∈ ZPL enc ↔ A ∈ ZPL enc :=
  ⟨fun h => compl_compl A ▸ compl_mem_ZPL h, compl_mem_ZPL⟩

/-- **`coRL ⊆ BPL`**: since `RL ⊆ BPL` and `BPL` is closed under complement. -/
theorem coRL_subset_BPL : coRL enc ⊆ BPL enc :=
  fun _ h => compl_mem_BPL_iff.mp (RL_subset_BPL h)

/-- **`ZPL ⊆ BPL`**. -/
theorem ZPL_subset_BPL : ZPL enc ⊆ BPL enc :=
  ZPL_subset_RL.trans RL_subset_BPL

/-- **`RL ∪ coRL ⊆ BPL`**. -/
theorem RL_union_coRL_subset_BPL : RL enc ∪ coRL enc ⊆ BPL enc :=
  Set.union_subset RL_subset_BPL coRL_subset_BPL

/-! ### Bridges to `NL`, `coNL` (Immerman–Szelepcsényi), `UL` (Hoza), `ModL`, `coRP`, and `ZPP` -/

/-- **`coRL ⊆ coNL`**: direct complement of `RL ⊆ NL`. -/
theorem coRL_subset_coNL : coRL enc ⊆ coNL enc :=
  fun _ h => RL_subset_NL h

/-- **`coRL ⊆ NL`**: combining `coRL ⊆ coNL` with Immerman–Szelepcsényi (`NL = coNL`). -/
theorem coRL_subset_NL : coRL enc ⊆ NL enc :=
  coRL_subset_coNL.trans (NL_eq_coNL (enc := enc)).symm.subset

/-- **`ZPL ⊆ NL`**. -/
theorem ZPL_subset_NL : ZPL enc ⊆ NL enc :=
  ZPL_subset_RL.trans RL_subset_NL

/-- **`RL ∪ coRL ⊆ NL`**: both one-sided randomized logspace classes sit inside `NL`. -/
theorem RL_union_coRL_subset_NL : RL enc ∪ coRL enc ⊆ NL enc :=
  Set.union_subset RL_subset_NL coRL_subset_NL

/-- **`RL ⊆ UL`**: combining `RL ⊆ NL` with Hoza's theorem (`NL = UL`). -/
theorem RL_subset_UL : RL enc ⊆ UL enc :=
  RL_subset_NL.trans (NL_eq_UL enc).subset

/-- **`coRL ⊆ UL`**: combining `coRL ⊆ NL` with Hoza's theorem (`NL = UL`). -/
theorem coRL_subset_UL : coRL enc ⊆ UL enc :=
  coRL_subset_NL.trans (NL_eq_UL enc).subset

/-- **`ZPL ⊆ UL`**. -/
theorem ZPL_subset_UL : ZPL enc ⊆ UL enc :=
  ZPL_subset_RL.trans RL_subset_UL

/-- **`RL ∪ coRL ⊆ UL`**: by Immerman–Szelepcsényi (`NL = coNL`) and Hoza (`NL = UL`). -/
theorem RL_union_coRL_subset_UL : RL enc ∪ coRL enc ⊆ UL enc :=
  Set.union_subset RL_subset_UL coRL_subset_UL

/-- **`RL ⊆ ModL k`** for every modulus `k ≥ 2`, via `RL ⊆ NL ⊆ ModL k`. -/
theorem RL_subset_ModL {k : ℕ} (hk : 2 ≤ k) : RL enc ⊆ ModL k enc :=
  RL_subset_NL.trans (NL_subset_ModL hk)

/-- **`coRL ⊆ ModL k`** for every modulus `k ≥ 2`, via `coRL ⊆ NL ⊆ ModL k`. -/
theorem coRL_subset_ModL {k : ℕ} (hk : 2 ≤ k) : coRL enc ⊆ ModL k enc :=
  coRL_subset_NL.trans (NL_subset_ModL hk)

/-- **`coRL ⊆ coRP`**: direct complement of `RL ⊆ RP`. -/
theorem coRL_subset_coRP : coRL enc ⊆ coRP enc :=
  fun _ h => RL_subset_RP h

/-- **`ZPL ⊆ ZPP`**: from `RL ⊆ RP`, `coRL ⊆ coRP`, and `ZPP = RP ∩ coRP`. -/
theorem ZPL_subset_ZPP : ZPL enc ⊆ ZPP enc := by
  intro A h
  rw [ZPP_eq_RP_inter_coRP]
  exact ⟨RL_subset_RP h.1, coRL_subset_coRP h.2⟩

/-! ### Conditional collapse equivalences (`RL = L ↔ coRL = L`, `BPL = L → RL = BPL = coRL = L`) -/

/-- **`RL = L ↔ coRL = L`**: follows from complement closure of `L`. -/
theorem RL_eq_L_iff_coRL_eq_L (enc : α ↪ List Bool) : RL enc = L enc ↔ coRL enc = L enc := by
  constructor
  · intro h
    ext A
    rw [mem_coRL_iff_compl_mem_RL, h]
    exact ⟨fun hc => compl_compl A ▸ compl_mem_L hc, compl_mem_L⟩
  · intro h
    ext A
    rw [← compl_mem_coRL_iff, h]
    exact ⟨fun hc => compl_compl A ▸ compl_mem_L hc, compl_mem_L⟩

/-- `RL = coRL` if and only if `RL = ZPL`. -/
theorem RL_eq_coRL_iff_RL_eq_ZPL (enc : α ↪ List Bool) : RL enc = coRL enc ↔ RL enc = ZPL enc := by
  constructor
  · intro h
    rw [ZPL_eq_RL_inter_coRL, ← h, Set.inter_self]
  · intro h
    ext A
    constructor
    · intro hA
      exact (h ▸ hA).2
    · intro hA
      have hAcRL : Aᶜ ∈ RL enc := mem_coRL_iff_compl_mem_RL.mp hA
      have hAc : Aᶜ ∈ coRL enc := (h ▸ hAcRL).2
      exact compl_mem_coRL_iff.mp hAc

/-- `RL = coRL` if and only if `RL` is closed under complement. -/
theorem RL_eq_coRL_iff_compl_closed (enc : α ↪ List Bool) :
    RL enc = coRL enc ↔ ∀ A, A ∈ RL enc → Aᶜ ∈ RL enc := by
  constructor
  · intro h A hA
    exact mem_coRL_iff_compl_mem_RL.mp (h ▸ hA)
  · intro h
    ext A
    exact ⟨fun hA => h A hA, fun hA => compl_compl A ▸ h Aᶜ hA⟩

/-- If `BPL = L`, then `RL = L`. -/
theorem RL_eq_L_of_BPL_eq_L (h : BPL enc = L enc) : RL enc = L enc :=
  Set.Subset.antisymm (h ▸ RL_subset_BPL) L_subset_RL

/-- If `BPL = L`, then `coRL = L`. -/
theorem coRL_eq_L_of_BPL_eq_L (h : BPL enc = L enc) : coRL enc = L enc :=
  Set.Subset.antisymm (h ▸ coRL_subset_BPL) L_subset_coRL

/-- If `BPL = L`, then `ZPL = L`. -/
theorem ZPL_eq_L_of_BPL_eq_L (h : BPL enc = L enc) : ZPL enc = L enc :=
  Set.Subset.antisymm (h ▸ ZPL_subset_BPL) L_subset_ZPL

/-- **Full randomized logspace collapse under `BPL = L`**: `BPL = L` collapses all of `RL`, `coRL`,
and `ZPL` to `L` and equates both `RL` and `coRL` with `BPL`. -/
theorem collapse_of_BPL_eq_L (h : BPL enc = L enc) :
    RL enc = L enc ∧ coRL enc = L enc ∧ ZPL enc = L enc ∧
      RL enc = BPL enc ∧ coRL enc = BPL enc := by
  have hRL := RL_eq_L_of_BPL_eq_L h
  have hcoRL := coRL_eq_L_of_BPL_eq_L h
  have hZPL := ZPL_eq_L_of_BPL_eq_L h
  exact ⟨hRL, hcoRL, hZPL, hRL.trans h.symm, hcoRL.trans h.symm⟩

/-- **Exact four-way collapse equivalence**: `RL = BPL = coRL = L` holds if and only if
`BPL = L`. -/
theorem four_way_eq_iff_BPL_eq_L (enc : α ↪ List Bool) :
    (RL enc = BPL enc ∧ BPL enc = coRL enc ∧ coRL enc = L enc) ↔ BPL enc = L enc := by
  constructor
  · rintro ⟨-, h1, h2⟩
    exact h1.trans h2
  · intro h
    obtain ⟨hRL, hcoRL, -, hRLBPL, hcoRLBPL⟩ := collapse_of_BPL_eq_L h
    exact ⟨hRLBPL, hcoRLBPL.symm, hcoRL⟩

/-- If `NL = L`, then `RL = L`, `coRL = L`, and `ZPL = L`. -/
theorem RL_coRL_ZPL_eq_L_of_NL_eq_L (h : NL enc = L enc) :
    RL enc = L enc ∧ coRL enc = L enc ∧ ZPL enc = L enc :=
  ⟨Set.Subset.antisymm (h ▸ RL_subset_NL) L_subset_RL,
    Set.Subset.antisymm (h ▸ coRL_subset_NL) L_subset_coRL,
    Set.Subset.antisymm (h ▸ ZPL_subset_NL) L_subset_ZPL⟩

/-- If `UL = L`, then `RL = L`, `coRL = L`, and `ZPL = L` (via Hoza's `NL = UL`). -/
theorem RL_coRL_ZPL_eq_L_of_UL_eq_L (h : UL enc = L enc) :
    RL enc = L enc ∧ coRL enc = L enc ∧ ZPL enc = L enc :=
  RL_coRL_ZPL_eq_L_of_NL_eq_L ((NL_eq_UL enc).trans h)

end Cslib.Complexity
