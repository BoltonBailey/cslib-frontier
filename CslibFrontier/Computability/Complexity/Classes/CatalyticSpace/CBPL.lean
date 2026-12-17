/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CNL
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.PL

/-!
# Randomized catalytic space (`CBPSPACE`, `CBPL`)

Formalizes bounded-error randomized catalytic space (`Cslib.Complexity.CBPSPACE`,
`Cslib.Complexity.CBPL`) directly on native `(k + 1)`-tape fair-coin Turing machines
`Turing.MultiTapePTM (k + 1) Bool State` in the canonical `CleanInWindow` / `IsBinaryCatalytic`
catalytic-step model of `CatalyticSpace.lean`, following [KouckyMertzPyneSami2025]
(arXiv:2504.08444v1, §2, Definitions 1–4):

- On every input `a` and every binary initial catalytic tape `τ` of length `c |enc a|`, every coin
  replay stays inside `CleanInWindow (s |enc a|)` and `IsBinaryCatalytic (c |enc a|)`, every coin
  sequence of length `≥ T` halts (absolute halting on all branches, matching
  `Cslib.Complexity.BPL`), every halted branch restores tape `Fin.last k` identically to
  `catalyticTape τ`, and the fraction of accepting coin strings satisfies `≥ 2/3` vs `≤ 1/3`.
- `CBPSPACE` enforces the addressability side condition `∀ n, c n ≤ 2 ^ s n` of
  [KouckyMertzPyneSami2025] (arXiv:2504.08444v1, §2, Definition 1), matching `CSPACE`.
- Establishes the foundational inclusions `CSPACE ⊆ CBPSPACE`, `CL ⊆ CBPL`, and `BPL ⊆ CBPL` (by
  composing `BPL_subset_CL` with `CL_subset_CBPL`). The reverse collapse `CL = CBPL` is proved in
  `CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CompressOrCompute`.

## Main definitions

* `Cslib.Complexity.CatalyticStep.catalyticAcceptCoins`,
  `Cslib.Complexity.CatalyticStep.CatalyticPTMValid`: accepting coin count (via
  `Turing.MultiTapePTM.stepCoins`) and halting/restoration invariants for catalytic `MultiTapePTM`
  runs.
* `Cslib.Complexity.CatalyticStep.DecidesCatalyticallyBP`: native bounded two-sided-error
  randomized catalytic decidability.
* `Cslib.Complexity.CBPSPACE`, `Cslib.Complexity.CBPL`: bounded-error randomized catalytic space
  classes.

## Main results

* `Cslib.Complexity.CSPACE_subset_CBPSPACE`: **`CSPACE(s, c) ⊆ CBPSPACE(s, c)`**.
* `Cslib.Complexity.CL_subset_CBPL`,
  `Cslib.Complexity.BPL_subset_CBPL`: **`CL ⊆ CBPL`** and **`BPL ⊆ CBPL`**.

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  §2, Definitions 1–4, 2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Bounded-error randomized catalytic space (`CBPSPACE`, `CBPL`) -/

open scoped Classical in
/-- Number of coin strings of length `t` whose replay from `catalyticInitNTM M.toNTM input τ`
ends halted with output `[true]`. -/
@[expose] noncomputable def catalyticAcceptCoins {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (input τ : List Bool) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin t → Bool =>
    (M.stepCoins (List.ofFn w) (catalyticInitNTM M.toNTM input τ)).Halted ∧
      (M.stepCoins (List.ofFn w) (catalyticInitNTM M.toNTM input τ)).output = [true]).card

/-- Catalytic validity of a `(k + 1)`-tape fair-coin machine on `(input, τ)` with clean window
`s`, catalytic length `c`, and halting time `T` ([KouckyMertzPyneSami2025], arXiv:2504.08444v1,
§2, Definition 1): every coin replay stays inside `CleanInWindow s` and `IsBinaryCatalytic c`,
every replay of length `≥ T` halts, and every halted replay restores tape `Fin.last k` identically
to `catalyticTape τ`. -/
@[expose] def CatalyticPTMValid {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (input τ : List Bool) (s c T : ℕ) : Prop :=
  let c0 := catalyticInitNTM M.toNTM input τ
  (∀ coins : List Bool,
    CleanInWindow s (M.stepCoins coins c0) ∧
    IsBinaryCatalytic c ((M.stepCoins coins c0).workTapes (Fin.last k))
      ((M.stepCoins coins c0).workTapePos (Fin.last k))) ∧
  (∀ coins : List Bool, T ≤ coins.length → (M.stepCoins coins c0).Halted) ∧
  (∀ coins : List Bool, (M.stepCoins coins c0).Halted →
    (M.stepCoins coins c0).workTapes (Fin.last k) = catalyticTape τ)

/-- Bounded two-sided-error (`≥ 2/3` vs `≤ 1/3`) randomized catalytic decidability on native
`MultiTapePTM` ([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definitions 1–2). -/
@[expose] def DecidesCatalyticallyBP {α : Type} {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) (enc : α ↪ List Bool) (A : Set α)
    (s c : α → ℕ) : Prop :=
  ∀ (a : α) (τ : List Bool), τ.length = c a →
    ∃ T : ℕ, CatalyticPTMValid M (enc a) τ (s a) (c a) T ∧
      (a ∈ A → 2 * 2 ^ T ≤ 3 * catalyticAcceptCoins M (enc a) τ T) ∧
      (a ∉ A → 3 * catalyticAcceptCoins M (enc a) τ T ≤ 2 ^ T)

end Cslib.Complexity.CatalyticStep

namespace Cslib.Complexity

open CatalyticStep _root_.Turing _root_.Turing.MultiTapeTM

/-- Bounded two-sided-error randomized catalytic space `CBPSPACE(s, c)` with the `c ≤ 2^s`
addressability bound ([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definitions 1–3). -/
@[expose] def CBPSPACE {α : Type} (enc : α ↪ List Bool) (s c : ℕ → ℕ) : Set (Set α) :=
  {A | (∀ n, c n ≤ 2 ^ s n) ∧
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM (k + 1) Bool State),
      DecidesCatalyticallyBP M enc A (fun a => s (enc a).length) (fun a => c (enc a).length)}

/-- **`CBPL`**: bounded-error randomized catalytic logarithmic space,
`CBPSPACE(O(log n), poly(n))` ([KouckyMertzPyneSami2025], arXiv:2504.08444v1, §2, Definition 4).
Every branch halts within a finite bound `T` (absolute halting, matching
`Cslib.Complexity.BPL`). -/
@[expose] def CBPL {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (d : ℕ) (p : Polynomial ℕ),
    A ∈ CBPSPACE enc (fun n => d * (Nat.log2 n + 1)) (fun n => p.eval n)}

-- Addressability boundary check: violating `c ≤ 2 ^ s` leaves `CBPSPACE` empty.
private example {α : Type} {enc : α ↪ List Bool} :
    CBPSPACE enc (fun _ => 0) (fun _ => 2) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ h => by
    have : 2 ≤ 2 ^ 0 := h.1 0
    omega

/-! ### Foundational inclusions (`CSPACE ⊆ CBPSPACE`, `CL ⊆ CBPL`, `BPL ⊆ CBPL`) -/

/-- **`CSPACE ⊆ CBPSPACE`**: every deterministic catalytic decider is a randomized catalytic
decider that ignores its coins. -/
theorem CSPACE_subset_CBPSPACE {α : Type} {enc : α ↪ List Bool} {s c : ℕ → ℕ} :
    CSPACE enc s c ⊆ CBPSPACE enc s c := by
  classical
  rintro A ⟨haddr, k, State, hFin, tm, hdec⟩
  refine ⟨haddr, k, State, hFin, MultiTapePTM.ofDeterministic tm, fun a τ hlen => ?_⟩
  obtain ⟨hclean, hcat, T, hhalt, hrest, hout⟩ := hdec a τ hlen
  have hinit :
      catalyticInitNTM (MultiTapePTM.ofDeterministic tm : MultiTapePTM (k + 1) Bool State).toNTM
        (enc a) τ = catalyticInit tm (enc a) τ := rfl
  have hstep (coins : List Bool) :
      (MultiTapePTM.ofDeterministic tm : MultiTapePTM (k + 1) Bool State).stepCoins coins
        (catalyticInit tm (enc a) τ) = tm.runFrom (catalyticInit tm (enc a) τ) coins.length := by
    have ht : (MultiTapeMachine.Config.emptyOracleEquiv.symm (catalyticInit tm (enc a) τ)).tapes =
        catalyticInit tm (enc a) τ :=
      MultiTapeMachine.Config.emptyOracleEquiv.apply_symm_apply _
    simpa only [MultiTapePTM.tapes_runClosedConfigFromCoins, ht] using
      congrArg MultiTapeMachine.Config.tapes (MultiTapePTM.replay_ofDeterministic tm coins
        (MultiTapeMachine.Config.emptyOracleEquiv.symm (catalyticInit tm (enc a) τ)))
  have hacc : catalyticAcceptCoins (MultiTapePTM.ofDeterministic tm) (enc a) τ T =
      if a ∈ A then 2 ^ T else 0 := by
    unfold catalyticAcceptCoins
    simp only [hinit, hstep, List.length_ofFn, MultiTapeTM.runFrom, hout,
      List.cons.injEq, and_true, decide_eq_true_eq]
    by_cases ha : a ∈ A
    · simp only [ha, ↓reduceIte]
      rw [Finset.filter_true_of_mem fun _ _ => ⟨hhalt, trivial⟩]
      simp
    · simp only [ha, ↓reduceIte]
      rw [Finset.filter_false_of_mem fun _ _ h => h.2]
      simp
  refine ⟨T, ⟨fun coins => ?_, fun coins hle => ?_, fun coins hh => ?_⟩,
    fun ha => ?_, fun ha => ?_⟩
  · rw [hinit, hstep]
    exact ⟨hclean coins.length, hcat coins.length⟩
  · rw [hinit, hstep, tm.runFrom_eq_of_halt _ hle hhalt]
    exact hhalt
  · rw [hinit, hstep] at hh ⊢
    rcases le_total coins.length T with hle | hge
    · rw [← tm.runFrom_eq_of_halt _ hle hh, MultiTapeTM.runFrom, hrest]
    · rw [tm.runFrom_eq_of_halt _ hge hhalt, MultiTapeTM.runFrom, hrest]
  · simp only [ha, ↓reduceIte] at hacc
    rw [hacc]
    omega
  · simp only [ha, ↓reduceIte] at hacc
    rw [hacc]
    exact Nat.zero_le _

/-- **`CL ⊆ CBPL`**: every deterministic catalytic logspace language is decided by a randomized
catalytic logspace machine that ignores its coins. -/
theorem CL_subset_CBPL {α : Type} {enc : α ↪ List Bool} : CL enc ⊆ CBPL enc :=
  fun _ ⟨d, p, h⟩ => ⟨d, p, CSPACE_subset_CBPSPACE h⟩

/-- **`BPL ⊆ CBPL`**: every bounded-error randomized logspace language belongs to `CBPL` (via
`BPL ⊆ CL ⊆ CBPL`). -/
theorem BPL_subset_CBPL {α : Type} {enc : α ↪ List Bool} : BPL enc ⊆ CBPL enc :=
  BPL_subset_CL.trans CL_subset_CBPL

end Cslib.Complexity
