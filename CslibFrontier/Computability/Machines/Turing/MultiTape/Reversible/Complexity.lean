/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible.Bennett73
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run

/-!
# Reversible time-space complexity classes (`CleanRevTISP`, `CleanRevDTIME`, `RevTISP`, `RevDTIME`)

Defines two pairs of reversible deterministic time-space complexity classes directly on
`Turing.MultiTapeTM.IsReversible`:

* **Clean (garbage-free) reversible classes** `Cslib.Complexity.CleanRevTISP` and
  `Cslib.Complexity.CleanRevDTIME`, defined via `Turing.MultiTapeTM.ComputesFunTidilyInTimeAndSpace`
  so every halting configuration leaves all work tapes blank, every work head at `0`, and the input
  head restored to its initial position. `TISP_subset_CleanRevTISP_timeSpace` and
  `CleanRevDTIME_eq_DTIME` establish Bennett's (1973) garbage-free linear-time reversible simulation
  [Bennett1973] by lifting the full clean-halting guarantee of `bennett73TM_spec`.
* **Uncleaned (dirty-halting) reversible classes** `Cslib.Complexity.RevTISP` and
  `Cslib.Complexity.RevDTIME`, defined via `Turing.MultiTapeTM.ComputesFunInTimeAndSpace`. These
  require `IsReversible` along runs but permit halting with arbitrary work-tape garbage and unreset
  head positions (so individual witness machines need not uncompute garbage, distinct from Bennett's
  garbage-free guarantee). `TISP_subset_RevTISP_timeSpace` and `RevDTIME_eq_DTIME` follow as
  corollaries of the clean theorems.

## Main definitions

* `Cslib.Complexity.CleanRevComputableInTimeAndSpace`,
  `Cslib.Complexity.CleanRevDecidableInTimeAndSpace`.
* `Cslib.Complexity.CleanRevTISP`, `Cslib.Complexity.CleanRevDTIME`.
* `Cslib.Complexity.RevComputableInTimeAndSpace`, `Cslib.Complexity.RevDecidableInTimeAndSpace`.
* `Cslib.Complexity.RevTISP`, `Cslib.Complexity.RevDTIME`.

## Main results

* `Cslib.Complexity.CleanRevTISP_subset_RevTISP`,
  `Cslib.Complexity.CleanRevTISP_mono_of_le_mul_add`.
* `Cslib.Complexity.TISP_subset_CleanRevTISP_timeSpace`, `Cslib.Complexity.CleanRevDTIME_eq_DTIME`.
* `Cslib.Complexity.RevTISP_subset_TISP`, `Cslib.Complexity.RevDTIME_subset_DTIME`.
* `Cslib.Complexity.RevTISP_mono_of_le_mul_add`.
* `Cslib.Complexity.TISP_subset_RevTISP_timeSpace`, `Cslib.Complexity.RevDTIME_eq_DTIME`.

## References

* [C. H. Bennett, *Logical Reversibility of Computation*][Bennett1973]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM

variable {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
  {enc : α ↪ List Bool} {A : Set α}

/-- Computability by a reversible deterministic multi-tape Turing machine with binary alphabet and
finitely many states within the supplied time and space bounds.

This uncleaned predicate requires only `tm.IsReversible` and `tm.ComputesFunInTimeAndSpace`, so it
permits dirty halting (leaving arbitrary work-tape garbage and unreset head positions), distinct
from Bennett's (1973) garbage-free guarantee captured by `CleanRevComputableInTimeAndSpace`. -/
@[expose] def RevComputableInTimeAndSpace (f : α → β) (encIn : α ↪ List Bool)
    (encOut : β ↪ List Bool) (t s : α → ℕ) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
    tm.IsReversible ∧ tm.ComputesFunInTimeAndSpace encIn encOut f t s

/-- Decidability of a set by an `IsReversible` `MultiTapeTM` within the supplied bounds.

This uncleaned predicate permits dirty halting (leaving arbitrary work-tape garbage and unreset
head positions), distinct from Bennett's (1973) garbage-free guarantee captured by
`CleanRevDecidableInTimeAndSpace`. -/
@[expose] def RevDecidableInTimeAndSpace (L : Set α) (enc : α ↪ List Bool)
    (t s : α → ℕ) : Prop :=
  RevComputableInTimeAndSpace (indicator L) enc encBool t s

/-- Clean (garbage-free) computability by a reversible deterministic multi-tape Turing machine with
binary alphabet and finitely many states within the supplied time and space bounds [Bennett1973]:
in addition to `tm.IsReversible`, the machine computes tidily
(`Turing.MultiTapeTM.ComputesFunTidilyInTimeAndSpace`), halting with every work tape blank, every
work head at `0`, and the input head restored to its initial position. -/
@[expose] def CleanRevComputableInTimeAndSpace (f : α → β) (encIn : α ↪ List Bool)
    (encOut : β ↪ List Bool) (t s : α → ℕ) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
    tm.IsReversible ∧ tm.ComputesFunTidilyInTimeAndSpace encIn encOut f t s

/-- Clean (garbage-free) decidability of a set by an `IsReversible` `MultiTapeTM` within the
supplied bounds [Bennett1973]: on halting, every work tape is blank, every work head is at `0`, and
the input head is restored to its initial position. -/
@[expose] def CleanRevDecidableInTimeAndSpace (L : Set α) (enc : α ↪ List Bool)
    (t s : α → ℕ) : Prop :=
  CleanRevComputableInTimeAndSpace (indicator L) enc encBool t s

/-- Any cleanly reversibly computable function is (possibly dirtily) reversibly computable in the
same bounds. -/
theorem CleanRevComputableInTimeAndSpace.revComputableInTimeAndSpace {f : α → β} {t s : α → ℕ}
    (h : CleanRevComputableInTimeAndSpace f encIn encOut t s) :
    RevComputableInTimeAndSpace f encIn encOut t s :=
  let ⟨k, State, hfin, tm, hrev, htm⟩ := h
  ⟨k, State, hfin, tm, hrev, htm.computesFunInTimeAndSpace⟩

/-- `CleanRevComputableInTimeAndSpace` is monotone in both resource bounds. -/
theorem CleanRevComputableInTimeAndSpace.mono {f : α → β} {t s t' s' : α → ℕ}
    (h : CleanRevComputableInTimeAndSpace f encIn encOut t s)
    (ht : ∀ a, t a ≤ t' a) (hs : ∀ a, s a ≤ s' a) :
    CleanRevComputableInTimeAndSpace f encIn encOut t' s' :=
  let ⟨k, State, hfin, tm, hrev, htm⟩ := h
  ⟨k, State, hfin, tm, hrev, htm.mono ht hs⟩

/-- Any cleanly reversibly decidable language is (possibly dirtily) reversibly decidable in the
same bounds. -/
theorem CleanRevDecidableInTimeAndSpace.revDecidableInTimeAndSpace {L : Set α} {t s : α → ℕ}
    (h : CleanRevDecidableInTimeAndSpace L enc t s) : RevDecidableInTimeAndSpace L enc t s :=
  h.revComputableInTimeAndSpace

/-- Any reversibly computable function is deterministically computable in the same bounds. -/
theorem RevComputableInTimeAndSpace.computableInTimeAndSpace {f : α → β} {t s : α → ℕ}
    (h : RevComputableInTimeAndSpace f encIn encOut t s) :
    ComputableInTimeAndSpace f encIn encOut t s :=
  let ⟨k, State, hfin, tm, _, htm⟩ := h
  ⟨k, State, hfin, tm, htm⟩

/-- `RevComputableInTimeAndSpace` is monotone in both resource bounds. -/
theorem RevComputableInTimeAndSpace.mono {f : α → β} {t s t' s' : α → ℕ}
    (h : RevComputableInTimeAndSpace f encIn encOut t s)
    (ht : ∀ a, t a ≤ t' a) (hs : ∀ a, s a ≤ s' a) :
    RevComputableInTimeAndSpace f encIn encOut t' s' :=
  let ⟨k, State, hfin, tm, hrev, htm⟩ := h
  ⟨k, State, hfin, tm, hrev, htm.mono ht hs⟩

/-- Any reversibly decidable language is deterministically decidable in the same bounds. -/
theorem RevDecidableInTimeAndSpace.decidableInTimeAndSpace {L : Set α} {t s : α → ℕ}
    (h : RevDecidableInTimeAndSpace L enc t s) : DecidableInTimeAndSpace L enc t s :=
  h.computableInTimeAndSpace

/-- **Simultaneous reversible deterministic time and space (`RevTISP`)**: languages decided by a
single halting `IsReversible` machine within time `O(t n)` and visited work-tape space `O(s n)`
simultaneously.

Because `RevDecidableInTimeAndSpace` does not enforce clean halting, witness machines in `RevTISP`
are permitted to leave arbitrary work-tape garbage and unreset heads on halting, distinct from
Bennett's (1973) garbage-free guarantee captured by `CleanRevTISP`. -/
@[expose] def RevTISP (enc : α ↪ List Bool) (t s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ c₁ c₂ : ℕ, RevDecidableInTimeAndSpace A enc (fun a => c₁ * t (enc a).length + c₂)
    fun a => c₁ * s (enc a).length + c₂}

/-- **Reversible deterministic time (`RevDTIME`)**: `RevTISP enc t t`.

Witness machines in `RevDTIME` are permitted to halt with work-tape garbage and unreset heads;
use `CleanRevDTIME` for Bennett's (1973) garbage-free reversible time class. -/
abbrev RevDTIME (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) := RevTISP enc t t

/-- **Clean simultaneous reversible deterministic time and space (`CleanRevTISP`)** [Bennett1973]:
languages decided cleanly (garbage-free, halting with blank work tapes, work heads at `0`, and
restored input head) by a single `IsReversible` machine within time `O(t n)` and visited work-tape
space `O(s n)` simultaneously. -/
@[expose] def CleanRevTISP (enc : α ↪ List Bool) (t s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ c₁ c₂ : ℕ, CleanRevDecidableInTimeAndSpace A enc (fun a => c₁ * t (enc a).length + c₂)
    fun a => c₁ * s (enc a).length + c₂}

/-- **Clean reversible deterministic time (`CleanRevDTIME`)**: `CleanRevTISP enc t t`
[Bennett1973], requiring garbage-free halting (blank work tapes and reset heads). -/
abbrev CleanRevDTIME (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) := CleanRevTISP enc t t

/-- `CleanRevTISP ⊆ RevTISP`. -/
theorem CleanRevTISP_subset_RevTISP {α : Type} {enc : α ↪ List Bool} {t s : ℕ → ℕ} :
    CleanRevTISP enc t s ⊆ RevTISP enc t s :=
  fun _ ⟨c₁, c₂, h⟩ => ⟨c₁, c₂, h.revDecidableInTimeAndSpace⟩

/-- `CleanRevTISP` is monotone in both bounds up to affine rescaling. -/
theorem CleanRevTISP_mono_of_le_mul_add {t₁ t₂ s₁ s₂ : ℕ → ℕ} {C : ℕ}
    (ht : ∀ n, t₁ n ≤ C * t₂ n + C) (hs : ∀ n, s₁ n ≤ C * s₂ n + C) :
    CleanRevTISP enc t₁ s₁ ⊆ CleanRevTISP enc t₂ s₂ := by
  rintro A ⟨c₁, c₂, hA⟩
  refine ⟨c₁ * C, c₁ * C + c₂, hA.mono (fun a => ?_) fun a => ?_⟩
  · have := ht (enc a).length
    nlinarith
  · have := hs (enc a).length
    nlinarith

/-- `RevTISP ⊆ TISP`. -/
theorem RevTISP_subset_TISP {α : Type} {enc : α ↪ List Bool} {t s : ℕ → ℕ} :
    RevTISP enc t s ⊆ TISP enc t s := by
  rintro A ⟨c₁, c₂, h⟩
  rw [mem_TISP_iff_computableInO]
  refine ⟨c₁ + c₂ + 1, h.decidableInTimeAndSpace.mono (fun a => ?_) (fun a => ?_), fun a => ?_⟩
  · nlinarith
  · nlinarith
  · simp only [encBool_apply, List.length_singleton]
    nlinarith

/-- `RevDTIME ⊆ DTIME`. -/
theorem RevDTIME_subset_DTIME {α : Type} {enc : α ↪ List Bool} {t : ℕ → ℕ} :
    RevDTIME enc t ⊆ DTIME enc t :=
  RevTISP_subset_TISP.trans TISP_subset_DTIME

/-- `RevTISP` is monotone in both bounds up to affine rescaling. -/
theorem RevTISP_mono_of_le_mul_add {t₁ t₂ s₁ s₂ : ℕ → ℕ} {C : ℕ}
    (ht : ∀ n, t₁ n ≤ C * t₂ n + C) (hs : ∀ n, s₁ n ≤ C * s₂ n + C) :
    RevTISP enc t₁ s₁ ⊆ RevTISP enc t₂ s₂ := by
  rintro A ⟨c₁, c₂, hA⟩
  refine ⟨c₁ * C, c₁ * C + c₂, hA.mono (fun a => ?_) fun a => ?_⟩
  · have := ht (enc a).length
    nlinarith
  · have := hs (enc a).length
    nlinarith

private theorem computesTidily_of_clean_halting {k : ℕ} {State : Type}
    {tm : MultiTapeTM k Bool State} {input output : List Bool} {t₀ s₀ : ℕ}
    (hcomp : tm.ComputesInTimeAndSpace input output t₀ s₀)
    (hclean : ∃ T ≤ t₀,
      (tm.runFrom (tm.initCfg input) T).Halted ∧
      (tm.runFrom (tm.initCfg input) T).output = output ∧
      (tm.runFrom (tm.initCfg input) T).workTapes = (fun _ _ => none) ∧
      (tm.runFrom (tm.initCfg input) T).workTapePos = (fun _ => 0) ∧
      (tm.runFrom (tm.initCfg input) T).inputPos = (tm.initCfg input).inputPos) :
    tm.ComputesTidilyInTimeAndSpace input output t₀ s₀ := by
  obtain ⟨T, hTle, hhalt, hout, hwt, hwp, hin⟩ := hclean
  rw [computesTidily_iff_runFrom, ← initCfg_eq_wordsCfg]
  refine ⟨?_, space_le_of_runsInSpace hcomp.2.2 t₀⟩
  rw [runFrom_eq_of_halt tm (tm.initCfg input) hTle hhalt]
  refine Cfg.ext hhalt hin ?_ hwp hout
  funext i z
  simpa only [wordsCfg, tapeOfList_nil] using congrFun (congrFun hwt i) z

/-- **Bennett (1973) clean linear-time reversible simulation**: every language in `TISP enc t s` is
decidable cleanly (garbage-free, halting with blank work tapes, work heads at `0`, and restored
input head) by an `IsReversible` `MultiTapeTM` in time `O(t n)` and space `O(t n + s n)`
[Bennett1973]. -/
theorem TISP_subset_CleanRevTISP_timeSpace {α : Type} {enc : α ↪ List Bool} {t s : ℕ → ℕ} :
    TISP enc t s ⊆ CleanRevTISP enc t (fun n => t n + s n) := by
  classical
  rintro A hA
  rw [mem_TISP_iff_computableInO] at hA
  obtain ⟨c, ⟨k, State, hfin, tm, htm⟩, -⟩ := hA
  have : Fintype State := Fintype.ofFinite State
  let emptyAns : Bool :=
    if h : ∃ a : α, enc a = [] then indicator A (Classical.choose h) else false
  let W := histWidth k State
  refine ⟨(8 * W + 10) * c + 2 * W * c + c + 1,
    (8 * W + 10) * (c + 1) + 2 * W * (c + 1) + c + 8,
    k + 1, Bennett73State k State, inferInstance, bennett73TM tm emptyAns,
    bennett73TM_isReversible tm emptyAns, fun a => ?_⟩
  have ha := htm a
  simp only [encBool_apply] at ha ⊢
  have hempty : enc a = [] → emptyAns = indicator A a := by
    intro hnil
    have hex : ∃ a' : α, enc a' = [] := ⟨a, hnil⟩
    simp only [emptyAns, hex, ↓reduceDIte]
    rw [enc.injective ((Classical.choose_spec hex).trans hnil.symm)]
  obtain ⟨hcomp, hclean⟩ := bennett73TM_spec tm emptyAns ha hempty
  let tn := t (enc a).length
  let sn := s (enc a).length
  have ht_bd : (4 * W + 5) * (2 * (c * (tn + 1)) + 2) + 6 ≤
      ((8 * W + 10) * c + 2 * W * c + c + 1) * tn +
        ((8 * W + 10) * (c + 1) + 2 * W * (c + 1) + c + 8) :=
    Nat.le.intro (k := (2 * W * c + c + 1) * tn + 2 * W * (c + 1) + c + 2) (by ring)
  have hs_bd : c * (sn + 1) + W * (2 * (c * (tn + 1)) + 2) + 2 ≤
      ((8 * W + 10) * c + 2 * W * c + c + 1) * (tn + sn) +
        ((8 * W + 10) * (c + 1) + 2 * W * (c + 1) + c + 8) :=
    Nat.le.intro (k := ((8 * W + 10) * c + c + 1) * tn +
      ((8 * W + 10) * c + 2 * W * c + 1) * sn + (8 * W + 10) * (c + 1) + 6) (by ring)
  exact (computesTidily_of_clean_halting hcomp hclean).mono ht_bd hs_bd

/-- Dirty-halting corollary of `TISP_subset_CleanRevTISP_timeSpace`: every language in
`TISP enc t s` lies in `RevTISP enc t (fun n => t n + s n)`. Note that `RevTISP` permits halting
with work-tape garbage; see `TISP_subset_CleanRevTISP_timeSpace` for Bennett's (1973) garbage-free
simulation [Bennett1973]. -/
theorem TISP_subset_RevTISP_timeSpace {α : Type} {enc : α ↪ List Bool} {t s : ℕ → ℕ} :
    TISP enc t s ⊆ RevTISP enc t (fun n => t n + s n) :=
  TISP_subset_CleanRevTISP_timeSpace.trans CleanRevTISP_subset_RevTISP

/-- **Bennett (1973) clean reversible deterministic time**: `CleanRevDTIME enc t = DTIME enc t`,
requiring garbage-free halting (blank work tapes, work heads at `0`, and restored input head)
[Bennett1973]. -/
theorem CleanRevDTIME_eq_DTIME {α : Type} {enc : α ↪ List Bool} {t : ℕ → ℕ} :
    CleanRevDTIME enc t = DTIME enc t := by
  refine Set.Subset.antisymm (CleanRevTISP_subset_RevTISP.trans RevDTIME_subset_DTIME)
    fun A hA => ?_
  have h1 : A ∈ CleanRevTISP enc t (fun n => t n + t n) :=
    TISP_subset_CleanRevTISP_timeSpace (DTIME_subset_TISP hA)
  exact CleanRevTISP_mono_of_le_mul_add (C := 2) (fun n => by omega) (fun n => by omega) h1

/-- Dirty-halting corollary of `CleanRevDTIME_eq_DTIME`: `RevDTIME enc t = DTIME enc t`. Note that
`RevDTIME` permits work-tape garbage on individual witnesses; see `CleanRevDTIME_eq_DTIME` for
Bennett's (1973) garbage-free reversible time equality [Bennett1973]. -/
theorem RevDTIME_eq_DTIME {α : Type} {enc : α ↪ List Bool} {t : ℕ → ℕ} :
    RevDTIME enc t = DTIME enc t :=
  Set.Subset.antisymm RevDTIME_subset_DTIME
    (CleanRevDTIME_eq_DTIME.symm.subset.trans CleanRevTISP_subset_RevTISP)

end Cslib.Complexity
