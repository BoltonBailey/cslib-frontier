/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Pebbling.Basic
public import CslibFrontier.Computability.Pebbling.Path
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Parallel black pebbling and cumulative memory complexity

In the parallel black pebble game on a directed graph `G` ([AlwenSerbinenko2015], background
provenance; internal theorem/page locators not verified), configurations are finite sets
`C : Finset V` of pebbled vertices, where `G.Adj u v` means `u` is an immediate predecessor of
`v`. In a single parallel round `ParallelPebbleStep G C D`, any subset of pebbles may be removed
from `C`, and pebbles may be placed simultaneously on any vertices whose immediate predecessors
all carry pebbles in `C`.

A parallel pebbling sequence `P : ParallelPebbleSeq V` is a list of post-round configurations
`[P₁, …, Pₜ]` starting from the empty configuration `P₀ = ∅`. Its **cumulative memory
complexity** (CMC) is `pebblingCMC P = ∑ i, |Pᵢ|`, and the cumulative memory complexity of a
target set `T` on `G` is `graphCMC G T : ℕ∞`, the infimum of `pebblingCMC P` over all valid
parallel pebblings ending with `T ⊆ Pₜ` (returning `⊤` on infeasible or cyclic digraphs, and
proved finite and attained on every finite acyclic DAG).

## Main definitions

* `Cslib.Crypto.MemoryHard.ParallelPebbleStep`: one legal parallel black pebbling round.
* `Cslib.Crypto.MemoryHard.ParallelPebbleSeq`: a sequence of post-round pebble configurations.
* `Cslib.Crypto.MemoryHard.pebbleConfig`, `Cslib.Crypto.MemoryHard.finalConfig`: the
  configuration at round `t` (with `pebbleConfig P 0 = ∅`) and the final configuration.
* `Cslib.Crypto.MemoryHard.IsValidParallelPebbling`: every step from `∅` through `P` is legal.
* `Cslib.Crypto.MemoryHard.ValidParallelPebbling`: a valid parallel pebbling ending with `T`.
* `Cslib.Crypto.MemoryHard.VisitsTargets`: a valid parallel pebbling that pebbles every target in
  `T` at some round.
* `Cslib.Crypto.MemoryHard.pebblingCMC`, `Cslib.Crypto.MemoryHard.graphCMC`: cumulative memory
  complexity of a pebbling and of a digraph (in `ℕ∞`).
* `Cslib.Crypto.MemoryHard.IsDirectedPath`: a directed walk of `d` vertices in `G` (simple on
  acyclic digraphs).
* `Cslib.Crypto.MemoryHard.starDigraph`: the directed star graph on `Fin (n + 1)`.

## Main results

* `Cslib.Crypto.MemoryHard.ParallelPebbleStep.of_blackStep`,
  `Cslib.Crypto.MemoryHard.exists_validParallelPebbling_of_blackPebbleGame_mTr`: every sequential
  black pebbling (`Cslib.Pebbling.blackPebbleGame`) is a valid parallel pebbling.
* `Cslib.Crypto.MemoryHard.ParallelPebbleStep.exists_blackPebbleGame_mTr`,
  `Cslib.Crypto.MemoryHard.exists_blackPebbleGame_mTr_of_isValidParallelPebbling`: every parallel
  pebbling serializes into sequential black pebbling moves.
* `Cslib.Crypto.MemoryHard.exists_validParallelPebbling_of_wellFounded`: every finite acyclic DAG
  admits a valid parallel pebbling of any target set `T` in at most `|V|` rounds and CMC at most
  `|V|²`, so `graphCMC` is finite and attained.
* `Cslib.Crypto.MemoryHard.path_delay_le`: pebbling the end of an unpebbled directed path of `d`
  vertices takes at least `d` rounds.
* `Cslib.Crypto.MemoryHard.graphCMC_pathDigraph`: exact CMC `n + 1` for pebbling `{n}` on
  `Cslib.Pebbling.pathDigraph`.
* `Cslib.Crypto.MemoryHard.graphCMC_bot`, `Cslib.Crypto.MemoryHard.graphCMC_starDigraph`: exact
  linear CMC on empty-edge and star digraphs.

## References

* [J. Alwen and V. Serbinenko, *High Parallel Complexity Graphs and Memory-Hard
  Functions*][AlwenSerbinenko2015] (background provenance for parallel black pebbling and
  cumulative memory complexity; internal locators not verified).
-/

public section

namespace Cslib.Crypto.MemoryHard

open Cslib.Pebbling

/-! ## Parallel pebbling steps and sequences -/

section ParallelSteps

variable {V : Type*}

/-- One legal round of the parallel black pebble game on `G`: every vertex `v ∈ D` was either
already pebbled in `C` or has all of its immediate predecessors in `C`. Pebbles in `C \ D` may be
removed unconditionally. -/
@[expose] def ParallelPebbleStep (G : Digraph V) (C D : Finset V) : Prop :=
  ∀ v ∈ D, v ∈ C ∨ ∀ u, G.Adj u v → u ∈ C

/-- Removing any subset of pebbles is always a legal parallel step. -/
theorem ParallelPebbleStep.of_subset {G : Digraph V} {C D : Finset V} (h : D ⊆ C) :
    ParallelPebbleStep G C D :=
  fun _ hv => Or.inl (h hv)

/-- From the empty configuration, a parallel step may only pebble sources of `G`. -/
private theorem parallelPebbleStep_empty_iff {G : Digraph V} {D : Finset V} :
    ParallelPebbleStep G ∅ D ↔ ∀ v ∈ D, ∀ u, ¬ G.Adj u v := by
  simp [ParallelPebbleStep]

/-- Any newly placed pebble `v ∈ D \ C` has all of its immediate predecessors in `C`. -/
theorem ParallelPebbleStep.pred_mem_of_notMem {G : Digraph V} {C D : Finset V}
    (h : ParallelPebbleStep G C D) {v : V} (hvD : v ∈ D) (hvC : v ∉ C) {u : V}
    (huv : G.Adj u v) : u ∈ C :=
  (h v hvD).resolve_left hvC u huv

/-- Every sequential black pebbling move is a legal parallel pebbling step. -/
theorem ParallelPebbleStep.of_blackStep [DecidableEq V] {G : Digraph V} {C D : Finset V}
    {m : Move V} (h : BlackStep G C m D) : ParallelPebbleStep G C D := by
  cases h with
  | place hpred =>
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwC
    · exact Or.inr hpred
    · exact Or.inl hwC
  | remove =>
    exact ParallelPebbleStep.of_subset (Finset.erase_subset _ _)

/-- Helper: sequentially placing a finset `A` of vertices whose predecessors all lie in `C`. -/
private theorem exists_blackPebbleGame_mTr_union_ready [DecidableEq V] {G : Digraph V} {s : ℕ}
    {C A : Finset V} (hA : ∀ v ∈ A, ∀ u, G.Adj u v → u ∈ C) (hs : (C ∪ A).card ≤ s) :
    ∃ ms, (blackPebbleGame G s).MTr C ms (C ∪ A) := by
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨[], by rw [Finset.union_empty]; exact .refl⟩
  | @insert a A haA ih =>
    have hsub : C ∪ A ⊆ C ∪ insert a A :=
      Finset.union_subset_union_right (Finset.subset_insert a A)
    obtain ⟨ms, hms⟩ := ih (fun v hv => hA v (Finset.mem_insert_of_mem hv))
      ((Finset.card_le_card hsub).trans hs)
    have hstep : (blackPebbleGame G s).Tr (C ∪ A) (.place a) (insert a (C ∪ A)) := by
      refine ⟨.place fun u hua => Finset.mem_union_left A (hA a (Finset.mem_insert_self a A) u hua),
        ?_⟩
      rw [← Finset.union_insert]
      exact hs
    rw [Finset.union_insert]
    exact ⟨ms ++ [.place a], LTS.MTr.stepR _ hms hstep⟩

/-- One parallel pebbling step `C → D` serializes into sequential black pebbling moves with budget
at most `(C ∪ D).card`: first place `D \ C` one by one, then remove `C \ D` one by one. -/
theorem ParallelPebbleStep.exists_blackPebbleGame_mTr [DecidableEq V] {G : Digraph V}
    {C D : Finset V} {s : ℕ} (h : ParallelPebbleStep G C D) (hs : (C ∪ D).card ≤ s) :
    ∃ ms, (blackPebbleGame G s).MTr C ms D := by
  have hready : ∀ v ∈ D \ C, ∀ u, G.Adj u v → u ∈ C := fun v hv =>
    (h v (Finset.mem_sdiff.mp hv).1).resolve_left (Finset.mem_sdiff.mp hv).2
  have hunion : C ∪ D \ C = C ∪ D := Finset.union_sdiff_self_eq_union
  obtain ⟨ms₁, hms₁⟩ := exists_blackPebbleGame_mTr_union_ready hready (hunion ▸ hs)
  rw [hunion] at hms₁
  obtain ⟨ms₂, hms₂⟩ := exists_blackPebbleGame_mTr_sdiff (G := G) hs (C \ D)
  have hsdiff : (C ∪ D) \ (C \ D) = D := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hsdiff] at hms₂
  exact ⟨ms₁ ++ ms₂, LTS.MTr.comp _ hms₁ hms₂⟩

end ParallelSteps

/-- A parallel pebbling sequence is the list `[P₁, …, Pₜ]` of post-round pebble configurations,
starting implicitly from `P₀ = ∅`. -/
abbrev ParallelPebbleSeq (V : Type*) := List (Finset V)

section Sequences

variable {V : Type*}

/-- The configuration at round `t` of a parallel pebbling sequence, with `pebbleConfig P 0 = ∅`
and `pebbleConfig P (k + 1) = P.getD k ∅`. -/
@[expose] def pebbleConfig (P : ParallelPebbleSeq V) : ℕ → Finset V
  | 0 => ∅
  | k + 1 => P.getD k ∅

@[simp] theorem pebbleConfig_zero (P : ParallelPebbleSeq V) : pebbleConfig P 0 = ∅ := rfl

@[simp] theorem pebbleConfig_succ (P : ParallelPebbleSeq V) (k : ℕ) :
    pebbleConfig P (k + 1) = P.getD k ∅ := rfl

/-- For `k < P.length`, `pebbleConfig P (k + 1)` is `P[k]`. -/
theorem pebbleConfig_succ_eq_getElem (P : ParallelPebbleSeq V) {k : ℕ} (hk : k < P.length) :
    pebbleConfig P (k + 1) = P[k] := by
  simp [pebbleConfig, List.getElem?_eq_getElem hk]

/-- The final configuration reached by a parallel pebbling sequence (`∅` for the empty sequence). -/
@[expose] def finalConfig (P : ParallelPebbleSeq V) : Finset V :=
  pebbleConfig P P.length

/-- The cumulative memory complexity (CMC) of a parallel pebbling sequence `P = [P₁, …, Pₜ]`:
`pebblingCMC P = ∑ i, |Pᵢ|`. -/
@[expose] def pebblingCMC (P : ParallelPebbleSeq V) : ℕ :=
  (P.map Finset.card).sum

@[simp] theorem pebblingCMC_nil : pebblingCMC ([] : ParallelPebbleSeq V) = 0 := rfl

@[simp] theorem pebblingCMC_cons (C : Finset V) (P : ParallelPebbleSeq V) :
    pebblingCMC (C :: P) = C.card + pebblingCMC P := rfl

@[simp] theorem pebblingCMC_append (P Q : ParallelPebbleSeq V) :
    pebblingCMC (P ++ Q) = pebblingCMC P + pebblingCMC Q := by
  simp [pebblingCMC]

/-- `pebblingCMC P` equals the indexed sum `∑ i : Fin P.length, (P[i]).card`. -/
theorem pebblingCMC_eq_sum_fin (P : ParallelPebbleSeq V) :
    pebblingCMC P = ∑ i : Fin P.length, (P[i]).card := by
  induction P with
  | nil => simp
  | cons C P ih =>
    simp only [pebblingCMC_cons, List.length_cons, Fin.sum_univ_succ, ih]
    rfl

/-- `pebblingCMC P` equals `∑ t ∈ Finset.Icc 1 P.length, (pebbleConfig P t).card`. -/
theorem pebblingCMC_eq_sum_Icc (P : ParallelPebbleSeq V) :
    pebblingCMC P = ∑ t ∈ Finset.Icc 1 P.length, (pebbleConfig P t).card := by
  rw [pebblingCMC_eq_sum_fin]
  refine Finset.sum_nbij (fun i : Fin P.length => i.val + 1) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ hij
    dsimp only at hij
    exact Fin.ext (by omega)
  · intro t ht
    rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
    refine ⟨⟨t - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    omega
  · intro i _
    rw [pebbleConfig_succ_eq_getElem P i.isLt]
    rfl

/-- A configuration at any step `1 ≤ t ≤ P.length` contributes at most `pebblingCMC P` pebbles. -/
private theorem card_pebbleConfig_le_pebblingCMC (P : ParallelPebbleSeq V) {t : ℕ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ P.length) :
    (pebbleConfig P t).card ≤ pebblingCMC P := by
  rw [pebblingCMC_eq_sum_Icc]
  exact Finset.single_le_sum (f := fun t => (pebbleConfig P t).card)
    (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨ht1, ht2⟩)

/-- `IsValidParallelPebbling G P` holds when every consecutive transition from `P₀ = ∅` through
`P` is a legal `ParallelPebbleStep G`. -/
@[expose] def IsValidParallelPebbling (G : Digraph V) (P : ParallelPebbleSeq V) : Prop :=
  ∀ t < P.length, ParallelPebbleStep G (pebbleConfig P t) (pebbleConfig P (t + 1))

/-- The empty sequence is trivially a valid parallel pebbling. -/
@[simp] theorem isValidParallelPebbling_nil (G : Digraph V) :
    IsValidParallelPebbling G ([] : ParallelPebbleSeq V) :=
  fun _ ht => absurd ht (Nat.not_lt_zero _)

/-- A one-round sequence `[C]` is valid iff `C` contains only sources of `G`. -/
private theorem isValidParallelPebbling_singleton_iff {G : Digraph V} {C : Finset V} :
    IsValidParallelPebbling G [C] ↔ ∀ v ∈ C, ∀ u, ¬ G.Adj u v := by
  constructor
  · intro h
    simpa [parallelPebbleStep_empty_iff] using h 0 (by simp)
  · intro h t ht
    have ht0 : t = 0 := by simpa using ht
    subst ht0
    simpa [parallelPebbleStep_empty_iff] using h

/-- Appending a legal next configuration preserves validity of a parallel pebbling. -/
theorem IsValidParallelPebbling.concat {G : Digraph V} {P : ParallelPebbleSeq V} {C : Finset V}
    (hP : IsValidParallelPebbling G P) (hstep : ParallelPebbleStep G (finalConfig P) C) :
    IsValidParallelPebbling G (P ++ [C]) := by
  intro t ht
  rw [List.length_append, List.length_singleton] at ht
  by_cases hlt : t < P.length
  · have h1 : pebbleConfig (P ++ [C]) t = pebbleConfig P t := by
      cases t with
      | zero => rfl
      | succ k =>
        rw [pebbleConfig_succ_eq_getElem _ (by simp; omega),
          pebbleConfig_succ_eq_getElem _ (by omega), List.getElem_append_left (by omega)]
    have h2 : pebbleConfig (P ++ [C]) (t + 1) = pebbleConfig P (t + 1) := by
      rw [pebbleConfig_succ_eq_getElem _ (by simp; omega),
        pebbleConfig_succ_eq_getElem _ hlt, List.getElem_append_left hlt]
    rw [h1, h2]
    exact hP t hlt
  · have heq : t = P.length := by omega
    subst heq
    have h1 : pebbleConfig (P ++ [C]) P.length = finalConfig P := by
      cases hlen : P.length with
      | zero =>
        rw [finalConfig, hlen, pebbleConfig_zero, pebbleConfig_zero]
      | succ k =>
        rw [finalConfig, hlen, pebbleConfig_succ_eq_getElem _ (by simp; omega),
          pebbleConfig_succ_eq_getElem _ (by omega), List.getElem_append_left (by omega)]
    have h2 : pebbleConfig (P ++ [C]) (P.length + 1) = C := by
      simp
    rw [h1, h2]
    exact hstep

/-- `ValidParallelPebbling G T P` holds when `P` is a valid parallel pebbling of `G` ending with
all target vertices `T` pebbled (`T ⊆ finalConfig P`). -/
@[expose] def ValidParallelPebbling (G : Digraph V) (T : Finset V) (P : ParallelPebbleSeq V) :
    Prop :=
  IsValidParallelPebbling G P ∧ T ⊆ finalConfig P

/-- `VisitsTargets G T P` holds when `P` is a valid parallel pebbling of `G` that pebbles each
target vertex in `T` at some round `1 ≤ t ≤ P.length`. -/
@[expose] def VisitsTargets (G : Digraph V) (T : Finset V) (P : ParallelPebbleSeq V) : Prop :=
  IsValidParallelPebbling G P ∧ ∀ v ∈ T, ∃ t, 1 ≤ t ∧ t ≤ P.length ∧ v ∈ pebbleConfig P t

/-- Every end-state `ValidParallelPebbling` visits every target in `T`. -/
theorem ValidParallelPebbling.visitsTargets {G : Digraph V} {T : Finset V}
    {P : ParallelPebbleSeq V} (h : ValidParallelPebbling G T P) : VisitsTargets G T P := by
  refine ⟨h.1, fun v hv => ?_⟩
  have hvf : v ∈ pebbleConfig P P.length := h.2 hv
  have hpos : 1 ≤ P.length := by
    by_contra h0
    have hlen : P.length = 0 := by omega
    rw [hlen, pebbleConfig_zero] at hvf
    exact Finset.notMem_empty v hvf
  exact ⟨P.length, hpos, le_rfl, hvf⟩

/-! ## Relation to sequential black pebbling -/

/-- Helper: starting from an arbitrary `C₀`, a sequential run produces a list of post-step
configurations linked by `ParallelPebbleStep`. -/
private theorem exists_parallel_of_blackPebbleGame_mTr [DecidableEq V] {G : Digraph V} {s : ℕ}
    {C₀ D : Finset V} {ms : List (Move V)} (h : (blackPebbleGame G s).MTr C₀ ms D) :
    ∃ P : ParallelPebbleSeq V,
      P.length = ms.length ∧
      (∀ t (ht : t < P.length),
        ParallelPebbleStep G (if t = 0 then C₀ else P.getD (t - 1) C₀) P[t]) ∧
      (if P.length = 0 then C₀ else P.getD (P.length - 1) C₀) = D ∧
      pebblingCMC P ≤ ms.length * s := by
  induction h with
  | @refl C =>
    exact ⟨[], rfl, fun _ ht => absurd ht (Nat.not_lt_zero _), rfl, by simp⟩
  | @stepL C₁ m C₂ ms' C₃ htr _ ih =>
    obtain ⟨P, hlen, hsteps, hfin, hcmc⟩ := ih
    refine ⟨C₂ :: P, by simp [hlen], ?_, ?_, ?_⟩
    · intro t ht
      cases t with
      | zero =>
        simpa using ParallelPebbleStep.of_blackStep htr.1
      | succ k =>
        have hk : k < P.length := by simpa using ht
        have hstep := hsteps k hk
        cases k with
        | zero => simpa using hstep
        | succ k' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, List.getElem_cons_succ, List.getD_eq_getElem?_getD,
            List.getElem?_cons_succ, List.getElem?_eq_getElem (show k' < P.length by omega),
            Option.getD_some] at hstep ⊢
          exact hstep
    · cases P with
      | nil => simpa using hfin
      | cons C P' =>
        simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
          List.getElem?_eq_getElem (show P'.length < (C :: P').length by simp),
          Option.getD_some] at hfin ⊢
        exact hfin
    · have hcard := htr.2
      simp only [pebblingCMC_cons, List.length_cons, Nat.add_mul, one_mul]
      omega

/-- Every sequential black pebbling run from `∅` to `C` yields a valid parallel pebbling of `C`
with one parallel round per sequential move and CMC at most `ms.length * s`. -/
theorem exists_validParallelPebbling_of_blackPebbleGame_mTr [DecidableEq V] {G : Digraph V}
    {s : ℕ} {C : Finset V} {ms : List (Move V)} (h : (blackPebbleGame G s).MTr ∅ ms C) :
    ∃ P : ParallelPebbleSeq V,
      IsValidParallelPebbling G P ∧ finalConfig P = C ∧
        P.length = ms.length ∧ pebblingCMC P ≤ ms.length * s := by
  obtain ⟨P, hlen, hsteps, hfin, hcmc⟩ := exists_parallel_of_blackPebbleGame_mTr h
  refine ⟨P, ?_, ?_, hlen, hcmc⟩
  · intro t ht
    have hstep := hsteps t ht
    rw [pebbleConfig_succ_eq_getElem P ht]
    cases t with
    | zero => simpa using hstep
    | succ k => simpa using hstep
  · cases hlenP : P.length with
    | zero => simpa [finalConfig, hlenP] using hfin
    | succ k => simpa [finalConfig, hlenP] using hfin

/-- Every sequentially black-pebblable vertex admits a valid parallel pebbling. -/
private theorem exists_validParallelPebbling_singleton_of_blackPebblable [DecidableEq V]
    {G : Digraph V} {s : ℕ} {v : V} (h : BlackPebblable G s v) :
    ∃ P, ValidParallelPebbling G {v} P := by
  obtain ⟨ms, C, hC, hv⟩ := h
  obtain ⟨P, hPvalid, hPfin, -, -⟩ := exists_validParallelPebbling_of_blackPebbleGame_mTr hC
  exact ⟨P, hPvalid, Finset.singleton_subset_iff.mpr (hPfin ▸ hv)⟩

/-- Every valid parallel pebbling serializes into a sequential black pebbling run reaching the same
final configuration, with pebble budget `s` whenever every consecutive union has card `≤ s`. -/
theorem exists_blackPebbleGame_mTr_of_isValidParallelPebbling [DecidableEq V] {G : Digraph V}
    {P : ParallelPebbleSeq V} {s : ℕ} (hP : IsValidParallelPebbling G P)
    (hs : ∀ t < P.length, (pebbleConfig P t ∪ pebbleConfig P (t + 1)).card ≤ s) :
    ∃ ms, (blackPebbleGame G s).MTr ∅ ms (finalConfig P) := by
  suffices ∀ k ≤ P.length, ∃ ms, (blackPebbleGame G s).MTr ∅ ms (pebbleConfig P k) by
    exact this P.length le_rfl
  intro k hk
  induction k with
  | zero => exact ⟨[], .refl⟩
  | succ m ih =>
    obtain ⟨ms₁, hms₁⟩ := ih (by omega)
    obtain ⟨ms₂, hms₂⟩ := (hP m (by omega)).exists_blackPebbleGame_mTr (hs m (by omega))
    exact ⟨ms₁ ++ ms₂, LTS.MTr.comp _ hms₁ hms₂⟩

/-- On any digraph, a vertex is sequentially black-pebblable (for some pebble budget) if and only
if it admits a valid parallel pebbling. -/
theorem exists_blackPebblable_iff_exists_validParallelPebbling [DecidableEq V]
    {G : Digraph V} {v : V} :
    (∃ s, BlackPebblable G s v) ↔ ∃ P, ValidParallelPebbling G {v} P := by
  constructor
  · rintro ⟨s, hs⟩
    exact exists_validParallelPebbling_singleton_of_blackPebblable hs
  · rintro ⟨P, hPvalid, hPfin⟩
    have hcard : ∀ k ≤ P.length, (pebbleConfig P k).card ≤ pebblingCMC P := fun k hk => by
      cases k with
      | zero => simp
      | succ m => exact card_pebbleConfig_le_pebblingCMC P (Nat.succ_pos m) hk
    obtain ⟨ms, hms⟩ := exists_blackPebbleGame_mTr_of_isValidParallelPebbling
      (s := 2 * pebblingCMC P) hPvalid fun t ht => by
        have h1 := Finset.card_union_le (pebbleConfig P t) (pebbleConfig P (t + 1))
        have h2 := hcard t (le_of_lt ht)
        have h3 := hcard (t + 1) ht
        omega
    exact ⟨2 * pebblingCMC P, ms, finalConfig P, hms, Finset.singleton_subset_iff.mp hPfin⟩

/-! ## Existence of parallel pebblings on finite DAGs -/

/-- One greedy parallel step on a finite graph: keep `C` and pebble every vertex whose immediate
predecessors all lie in `C`. -/
private noncomputable def greedyStep [Fintype V] (G : Digraph V) (C : Finset V) : Finset V :=
  open Classical in
  C ∪ Finset.univ.filter fun v => ∀ u, G.Adj u v → u ∈ C

private theorem parallelPebbleStep_greedyStep [Fintype V] (G : Digraph V) (C : Finset V) :
    ParallelPebbleStep G C (greedyStep G C) := by
  classical
  intro v hv
  simp only [greedyStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  exact hv

private theorem subset_greedyStep [Fintype V] (G : Digraph V) (C : Finset V) :
    C ⊆ greedyStep G C := by
  classical
  exact Finset.subset_union_left

private theorem card_lt_card_greedyStep_of_ne_univ [Fintype V] {G : Digraph V}
    (hG : WellFounded G.Adj) {C : Finset V} (hne : C ≠ Finset.univ) :
    C.card < (greedyStep G C).card := by
  classical
  have hnonempty : {v : V | v ∉ C}.Nonempty := by
    by_contra h
    apply hne
    ext v
    simp only [Finset.mem_univ, iff_true]
    by_contra hv
    exact h ⟨v, hv⟩
  let v := hG.min {v : V | v ∉ C} hnonempty
  have hvC : v ∉ C := hG.min_mem {v : V | v ∉ C} hnonempty
  have hpred : ∀ u, G.Adj u v → u ∈ C := fun u huv => by
    by_contra huC
    exact hG.not_lt_min {v : V | v ∉ C} huC huv
  have hvG : v ∈ greedyStep G C := by
    simp only [greedyStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr hpred
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨subset_greedyStep G C, fun heq => hvC (heq ▸ hvG)⟩)

/-- Every finite acyclic DAG admits a valid parallel pebbling of any target set `T` in at most
`Fintype.card V` rounds and CMC at most `(Fintype.card V) ^ 2`. -/
theorem exists_validParallelPebbling_of_wellFounded [Fintype V] {G : Digraph V}
    (hG : WellFounded G.Adj) (T : Finset V) :
    ∃ P : ParallelPebbleSeq V,
      ValidParallelPebbling G T P ∧
        P.length ≤ Fintype.card V ∧ pebblingCMC P ≤ (Fintype.card V) ^ 2 := by
  let iter : ℕ → Finset V := fun k => (greedyStep G)^[k] ∅
  let seq : ℕ → ParallelPebbleSeq V := fun k => (List.range k).map fun i => iter (i + 1)
  have hfin : ∀ k, finalConfig (seq k) = iter k := fun k => by
    cases k with
    | zero => rfl
    | succ m =>
      rw [finalConfig]
      simp only [seq, List.length_map, List.length_range]
      rw [pebbleConfig_succ_eq_getElem _ (by simp)]
      simp
  have hvalid : ∀ k, IsValidParallelPebbling G (seq k) := fun k => by
    induction k with
    | zero => simp [seq]
    | succ m ih =>
      simp only [seq, List.range_succ, List.map_append, List.map_singleton]
      refine ih.concat ?_
      rw [hfin m]
      simpa only [iter, Function.iterate_succ_apply'] using parallelPebbleStep_greedyStep G (iter m)
  have hcard : ∀ k, iter k = Finset.univ ∨ k ≤ (iter k).card := fun k => by
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ m ih =>
      by_cases hm' : iter m = Finset.univ
      · left
        have hsub : Finset.univ ⊆ iter (m + 1) := by
          rw [← hm']
          simpa only [iter, Function.iterate_succ_apply'] using subset_greedyStep G (iter m)
        exact Finset.eq_univ_iff_forall.mpr fun v => hsub (Finset.mem_univ v)
      · right
        have hm : m ≤ (iter m).card := ih.resolve_left hm'
        have hlt := card_lt_card_greedyStep_of_ne_univ hG hm'
        have hstep : iter (m + 1) = greedyStep G (iter m) := Function.iterate_succ_apply' _ _ _
        rw [hstep]
        omega
  have hunivN : iter (Fintype.card V) = Finset.univ :=
    (hcard (Fintype.card V)).elim id fun h =>
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) h)
  refine ⟨seq (Fintype.card V), ⟨hvalid (Fintype.card V), ?_⟩, by simp [seq], ?_⟩
  · rw [hfin, hunivN]
    exact Finset.subset_univ T
  · rw [pebblingCMC_eq_sum_fin]
    calc ∑ i : Fin (seq (Fintype.card V)).length, ((seq (Fintype.card V))[i]).card
        ≤ ∑ _ : Fin (seq (Fintype.card V)).length, Fintype.card V :=
          Finset.sum_le_sum fun _ _ => Finset.card_le_univ _
      _ = (seq (Fintype.card V)).length * Fintype.card V := by simp
      _ = (Fintype.card V) ^ 2 := by simp [seq, sq]

/-! ## Cumulative memory complexity of a digraph -/

/-- The cumulative memory complexity of target set `T` on `G` in `ℕ∞`: the infimum of
`pebblingCMC P` over all valid parallel pebblings ending with `T` pebbled, and `⊤` when no valid
pebbling exists (for example on a cyclic digraph). On every finite acyclic digraph,
`exists_validParallelPebbling_of_wellFounded` guarantees finiteness and attainment. -/
noncomputable def graphCMC (G : Digraph V) (T : Finset V) : ℕ∞ :=
  ⨅ P : {P : ParallelPebbleSeq V // ValidParallelPebbling G T P}, (pebblingCMC P.val : ℕ∞)

/-- Any valid parallel pebbling upper-bounds `graphCMC`. -/
theorem graphCMC_le {G : Digraph V} {T : Finset V} {P : ParallelPebbleSeq V}
    (h : ValidParallelPebbling G T P) : graphCMC G T ≤ pebblingCMC P :=
  ENat.iInf_subtype_natCast_le (d := pebblingCMC) h

/-- Lower bounds on `graphCMC` are equivalent to lower bounds on all valid parallel pebblings. -/
theorem le_graphCMC_iff {G : Digraph V} {T : Finset V} {k : ℕ∞} :
    k ≤ graphCMC G T ↔ ∀ P, ValidParallelPebbling G T P → k ≤ pebblingCMC P :=
  ENat.le_iInf_subtype_natCast_iff (d := pebblingCMC)

/-- `graphCMC G T = ⊤` exactly when no valid parallel pebbling of `T` exists. -/
theorem graphCMC_eq_top_iff {G : Digraph V} {T : Finset V} :
    graphCMC G T = ⊤ ↔ ∀ P, ¬ ValidParallelPebbling G T P := by
  rw [← not_iff_not]
  simpa only [graphCMC, not_forall, not_not] using
    (ENat.iInf_subtype_natCast_ne_top_iff (P := ValidParallelPebbling G T) (d := pebblingCMC))

/-- Whenever a valid parallel pebbling of `T` exists, some valid parallel pebbling attains
`graphCMC G T`. -/
theorem exists_validParallelPebbling_eq_graphCMC {G : Digraph V} {T : Finset V}
    (hex : ∃ P, ValidParallelPebbling G T P) :
    ∃ P, ValidParallelPebbling G T P ∧ (pebblingCMC P : ℕ∞) = graphCMC G T :=
  ENat.exists_eq_iInf_subtype_natCast (d := pebblingCMC) hex

/-- Exact `graphCMC` characterization from matching upper and lower bounds. -/
theorem graphCMC_eq {G : Digraph V} {T : Finset V} {c : ℕ} {P : ParallelPebbleSeq V}
    (hP : ValidParallelPebbling G T P) (hPc : pebblingCMC P ≤ c)
    (hle : ∀ Q, ValidParallelPebbling G T Q → c ≤ pebblingCMC Q) :
    graphCMC G T = c :=
  le_antisymm ((graphCMC_le hP).trans (ENat.natCast_le_natCast.mpr hPc))
    (le_graphCMC_iff.mpr fun Q hQ => ENat.natCast_le_natCast.mpr (hle Q hQ))

/-- Pebbling the empty target set has cumulative memory complexity `0`. -/
@[simp] theorem graphCMC_empty (G : Digraph V) : graphCMC G ∅ = 0 :=
  le_antisymm
    (by simpa using graphCMC_le (P := []) ⟨isValidParallelPebbling_nil G, Finset.empty_subset _⟩)
    bot_le

end Sequences

/-! ## Directed paths and path-delay lower bounds -/

section DirectedPaths

variable {V : Type*}

/-- A directed walk of `d` vertices (`d - 1` edges) in `G`: `p 0 → p 1 → ⋯ → p (d - 1)`. On
arbitrary digraphs vertices may repeat; on acyclic (well-founded) digraphs every such walk is a
simple directed path (`IsDirectedPath.injective_of_wellFounded`). -/
@[expose] def IsDirectedPath (G : Digraph V) {d : ℕ} (p : Fin d → V) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < d), G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)

/-- Every prefix of a directed path is a directed path. -/
private theorem IsDirectedPath.take {G : Digraph V} {d d' : ℕ} {p : Fin d → V}
    (hp : IsDirectedPath G p) (hd : d' ≤ d) :
    IsDirectedPath G (fun i : Fin d' => p ⟨i.val, by omega⟩) :=
  fun i hi => hp i (by omega)

/-- Any directed path yields reachability from `p i` to `p j` whenever `i ≤ j`. -/
private theorem IsDirectedPath.reflTransGen_of_le {G : Digraph V} {d : ℕ} {p : Fin d → V}
    (hp : IsDirectedPath G p) {i j : Fin d} (hij : i ≤ j) :
    Relation.ReflTransGen G.Adj (p i) (p j) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hij)
  induction k generalizing j with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    subst heq
    exact .refl
  | succ k ih =>
    have hjlt : j.val < d := j.isLt
    have hj' : i.val + k < d := by omega
    have hprev := ih (j := ⟨i.val + k, hj'⟩) (Fin.le_iff_val_le_val.mpr (by simp)) rfl
    have hadj : G.Adj (p ⟨i.val + k, hj'⟩) (p j) := by
      have hjeq : (⟨i.val + k + 1, by omega⟩ : Fin d) = j := Fin.ext (by simp [hk]; omega)
      rw [← hjeq]
      exact hp (i.val + k) (by omega)
    exact hprev.tail hadj

/-- On a well-founded (acyclic) digraph, every directed path visits distinct vertices. -/
theorem IsDirectedPath.injective_of_wellFounded {G : Digraph V} (hG : WellFounded G.Adj)
    {d : ℕ} {p : Fin d → V} (hp : IsDirectedPath G p) : Function.Injective p := by
  have no_cycle : ∀ v, ¬ Relation.TransGen G.Adj v v := fun v => by
    induction v using hG.transGen.induction with
    | _ v ih => exact fun hv => ih v hv hv
  intro i j hij
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have h1 : G.Adj (p i) (p ⟨i.val + 1, by omega⟩) := hp i.val (by omega)
  have h2 : Relation.ReflTransGen G.Adj (p ⟨i.val + 1, by omega⟩) (p i) :=
    hij ▸ hp.reflTransGen_of_le (Fin.le_iff_val_le_val.mpr (show i.val + 1 ≤ j.val from hlt))
  exact no_cycle (p i) (Relation.TransGen.head' h1 h2)

/-- **Path-delay lemma**: if none of the `d` vertices of a directed path `p` is pebbled at round
`a`, and its endpoint `p (d - 1)` is pebbled at round `b` (`a ≤ b ≤ P.length`), then at least `d`
rounds must elapse (`a + d ≤ b`) and at least `d` cumulative pebbles are held during rounds
`a + 1, …, b`. -/
theorem path_delay_le {G : Digraph V} {P : ParallelPebbleSeq V}
    (hP : IsValidParallelPebbling G P) :
    ∀ {d : ℕ} (hd : 1 ≤ d) (p : Fin d → V), IsDirectedPath G p →
      ∀ {a b : ℕ}, a ≤ b → b ≤ P.length →
        (∀ i : Fin d, p i ∉ pebbleConfig P a) →
        p ⟨d - 1, by omega⟩ ∈ pebbleConfig P b →
        a + d ≤ b ∧ d ≤ ∑ t ∈ Finset.Icc (a + 1) b, (pebbleConfig P t).card
  | 0, hd, _, _, _, _, _, _, _, _ => by omega
  | 1, _, p, _, a, b, hab, _, hnot, hmem => by
    have hlt : a < b := lt_of_le_of_ne hab fun h => hnot ⟨0, by omega⟩ (h ▸ hmem)
    refine ⟨by omega, ?_⟩
    have hcard : 1 ≤ (pebbleConfig P b).card := Finset.card_pos.mpr ⟨p ⟨0, by omega⟩, hmem⟩
    exact hcard.trans (Finset.single_le_sum (f := fun t => (pebbleConfig P t).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
  | k + 2, _, p, hp, a, b, hab, hbP, hnot, hmem => by
    obtain ⟨s, hsa, hsb, hnot_s, hmem_s⟩ := Nat.exists_not_and_succ
      (P := fun t => p ⟨k + 1, by omega⟩ ∈ pebbleConfig P t) hab
      (hnot ⟨k + 1, by omega⟩) hmem
    have hpred_mem : p ⟨k, by omega⟩ ∈ pebbleConfig P s :=
      (hP s (by omega)).pred_mem_of_notMem hmem_s hnot_s (hp k (by omega))
    let p' : Fin (k + 1) → V := fun i => p ⟨i.val, by omega⟩
    have ⟨hdelay, hsum⟩ := path_delay_le hP (d := k + 1) (by omega) p'
      (hp.take (by omega)) hsa (by omega) (fun i => hnot ⟨i.val, by omega⟩) hpred_mem
    refine ⟨by omega, ?_⟩
    have hcard_s : 1 ≤ (pebbleConfig P (s + 1)).card :=
      Finset.card_pos.mpr ⟨p ⟨k + 1, by omega⟩, hmem_s⟩
    have hsub : insert (s + 1) (Finset.Icc (a + 1) s) ⊆ Finset.Icc (a + 1) b := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rcases Finset.mem_Icc.mp ht' with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    have hnotmem : s + 1 ∉ Finset.Icc (a + 1) s := by
      simp only [Finset.mem_Icc, not_and, not_le]
      omega
    calc k + 2
        = 1 + (k + 1) := by omega
      _ ≤ (pebbleConfig P (s + 1)).card +
            ∑ t ∈ Finset.Icc (a + 1) s, (pebbleConfig P t).card := Nat.add_le_add hcard_s hsum
      _ = ∑ t ∈ insert (s + 1) (Finset.Icc (a + 1) s), (pebbleConfig P t).card := by
            rw [Finset.sum_insert hnotmem]
      _ ≤ ∑ t ∈ Finset.Icc (a + 1) b, (pebbleConfig P t).card :=
            Finset.sum_le_sum_of_subset hsub

/-- Any valid parallel pebbling that visits the end of a directed path of `d` vertices has CMC at
least `d`. -/
theorem pebblingCMC_ge_of_path {G : Digraph V} {P : ParallelPebbleSeq V}
    (hP : IsValidParallelPebbling G P) {d : ℕ} (hd : 1 ≤ d) (p : Fin d → V)
    (hp : IsDirectedPath G p) {b : ℕ} (hb : b ≤ P.length)
    (hmem : p ⟨d - 1, by omega⟩ ∈ pebbleConfig P b) : d ≤ pebblingCMC P := by
  have ⟨_, hsum⟩ := path_delay_le hP hd p hp (Nat.zero_le b) hb
    (fun _ => Finset.notMem_empty _) hmem
  rw [pebblingCMC_eq_sum_Icc]
  exact hsum.trans (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hb))

end DirectedPaths

/-! ## Concrete exact CMC bounds on path, empty, and star digraphs -/

section ConcreteGraphs

/-- The sliding single-pebble parallel pebbling `[{0}, {1}, …, {n}]` of `pathDigraph`. -/
private def pathPebbling (n : ℕ) : ParallelPebbleSeq ℕ :=
  (List.range (n + 1)).map fun i => ({i} : Finset ℕ)

private theorem validParallelPebbling_pathPebbling (n : ℕ) :
    ValidParallelPebbling pathDigraph {n} (pathPebbling n) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [pathPebbling, List.length_map, List.length_range] at ht
    have hnext : pebbleConfig (pathPebbling n) (t + 1) = {t} := by
      rw [pebbleConfig_succ_eq_getElem _ (by simp [pathPebbling]; omega)]
      simp [pathPebbling]
    rw [hnext]
    intro v hv
    rcases Finset.mem_singleton.mp hv with rfl
    cases v with
    | zero =>
      exact Or.inr fun u hu => absurd hu pathDigraph_source
    | succ k =>
      right
      intro u hu
      have huk : u = k := by simpa [pathDigraph_adj] using hu
      subst huk
      rw [pebbleConfig_succ_eq_getElem _ (by simp [pathPebbling]; omega)]
      simp [pathPebbling]
  · rw [finalConfig, pathPebbling, List.length_map, List.length_range,
      pebbleConfig_succ_eq_getElem _ (by simp)]
    simp

/-- On `Cslib.Pebbling.pathDigraph`, the exact cumulative memory complexity of pebbling `{n}` is
`n + 1`. -/
theorem graphCMC_pathDigraph (n : ℕ) : graphCMC pathDigraph {n} = ((n + 1 : ℕ) : ℕ∞) := by
  have hcmc : pebblingCMC (pathPebbling n) ≤ n + 1 := by
    simp [pebblingCMC, pathPebbling, Function.comp_def]
  refine graphCMC_eq (validParallelPebbling_pathPebbling n) hcmc fun Q hQ => ?_
  let p : Fin (n + 1) → ℕ := fun i => i.val
  have hp : IsDirectedPath pathDigraph p := fun i _ => by simp [p, pathDigraph_adj]
  exact pebblingCMC_ge_of_path hQ.1 (by omega) p hp le_rfl (hQ.2 (Finset.mem_singleton_self n))

/-- On the empty-edge digraph `⊥`, pebbling any target set `T` has exact CMC `T.card` (pebbling
all of `T` in a single parallel round). -/
theorem graphCMC_bot {V : Type*} (T : Finset V) :
    graphCMC (⊥ : Digraph V) T = T.card := by
  by_cases hT : T = ∅
  · subst hT; simp
  · have hvalid : ValidParallelPebbling (⊥ : Digraph V) T [T] := by
      refine ⟨isValidParallelPebbling_singleton_iff.mpr fun _ _ _ h => h, ?_⟩
      simp [finalConfig]
    refine graphCMC_eq hvalid (by simp) fun Q hQ => ?_
    have hpos : 1 ≤ Q.length := by
      by_contra h0
      have hlen : Q.length = 0 := by omega
      have hsub := hQ.2
      rw [finalConfig, hlen, pebbleConfig_zero, Finset.subset_empty] at hsub
      exact hT hsub
    exact (Finset.card_le_card hQ.2).trans (card_pebbleConfig_le_pebblingCMC Q hpos le_rfl)

/-- The directed star graph on `Fin (n + 1)` with a single center source `0` and `n` sink leaves
`1, …, n`. -/
@[expose] def starDigraph (n : ℕ) : Digraph (Fin (n + 1)) where
  Adj u v := u = 0 ∧ v ≠ 0

@[simp] theorem starDigraph_adj {n : ℕ} {u v : Fin (n + 1)} :
    (starDigraph n).Adj u v ↔ u = 0 ∧ v ≠ 0 := Iff.rfl

/-- The star graph on `Fin (n + 1)` is acyclic (`WellFounded`). -/
theorem wellFounded_starDigraph (n : ℕ) : WellFounded (starDigraph n).Adj :=
  Subrelation.wf (r := InvImage (· < ·) Fin.val)
    (fun {u v} ⟨hu, hv⟩ => by
      subst hu
      exact Nat.pos_of_ne_zero (Fin.val_ne_of_ne hv))
    (InvImage.wf _ wellFounded_lt)

/-- On `starDigraph n` (`n ≥ 1`), pebbling all `n` leaf sinks has exact linear CMC `n + 1`:
pebble `{0}` in round 1 and all `n` leaves simultaneously in round 2. -/
theorem graphCMC_starDigraph {n : ℕ} (hn : 1 ≤ n) :
    graphCMC (starDigraph n) (Finset.univ.erase (0 : Fin (n + 1))) = ((n + 1 : ℕ) : ℕ∞) := by
  let leaves : Finset (Fin (n + 1)) := Finset.univ.erase 0
  have hleaves_card : leaves.card = n := by
    simp [leaves]
  have hP : ValidParallelPebbling (starDigraph n) leaves [{0}, leaves] := by
    refine ⟨?_, by simp [finalConfig]⟩
    intro t ht
    have ht' : t = 0 ∨ t = 1 := by simp at ht; omega
    rcases ht' with rfl | rfl
    · intro v hv
      rcases Finset.mem_singleton.mp (by simpa using hv) with rfl
      exact Or.inr fun _ hu => absurd rfl hu.2
    · intro v hv
      right
      intro u hu
      simpa using hu.1
  have hPcmc : pebblingCMC ([{0}, leaves] : ParallelPebbleSeq (Fin (n + 1))) ≤ n + 1 := by
    simp [hleaves_card, Nat.add_comm]
  refine graphCMC_eq hP hPcmc fun Q hQ => ?_
  let v₁ : Fin (n + 1) := ⟨1, by omega⟩
  have hv₁ : v₁ ∈ leaves := by
    simp only [leaves, Finset.mem_erase, Finset.mem_univ, and_true]
    intro h
    have := congrArg Fin.val h
    simp [v₁] at this
  have hfin_v₁ : v₁ ∈ pebbleConfig Q Q.length := hQ.2 hv₁
  obtain ⟨s, -, hsQ, hnot_s, hmem_s⟩ := Nat.exists_not_and_succ
    (P := fun t => v₁ ∈ pebbleConfig Q t) (Nat.zero_le Q.length)
    (Finset.notMem_empty v₁) hfin_v₁
  have h0s : (0 : Fin (n + 1)) ∈ pebbleConfig Q s :=
    (hQ.1 s hsQ).pred_mem_of_notMem hmem_s hnot_s ⟨rfl, (Finset.mem_erase.mp hv₁).1⟩
  have hs_pos : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0, pebbleConfig_zero] at h0s
    exact Finset.notMem_empty _ h0s
  have hcard_s : 1 ≤ (pebbleConfig Q s).card := Finset.card_pos.mpr ⟨0, h0s⟩
  have hcard_fin : n ≤ (pebbleConfig Q Q.length).card := by
    calc n = leaves.card := hleaves_card.symm
      _ ≤ (finalConfig Q).card := Finset.card_le_card hQ.2
      _ = (pebbleConfig Q Q.length).card := rfl
  rw [pebblingCMC_eq_sum_Icc]
  have hsub : ({s, Q.length} : Finset ℕ) ⊆ Finset.Icc 1 Q.length := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_Icc.mpr ⟨hs_pos, by omega⟩
    · rcases Finset.mem_singleton.mp hx' with rfl
      exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  calc n + 1
      = 1 + n := Nat.add_comm n 1
    _ ≤ (pebbleConfig Q s).card + (pebbleConfig Q Q.length).card := Nat.add_le_add hcard_s hcard_fin
    _ = ∑ t ∈ ({s, Q.length} : Finset ℕ), (pebbleConfig Q t).card := by
          rw [Finset.sum_pair (by omega)]
    _ ≤ ∑ t ∈ Finset.Icc 1 Q.length, (pebbleConfig Q t).card :=
          Finset.sum_le_sum_of_subset hsub

end ConcreteGraphs

end Cslib.Crypto.MemoryHard
