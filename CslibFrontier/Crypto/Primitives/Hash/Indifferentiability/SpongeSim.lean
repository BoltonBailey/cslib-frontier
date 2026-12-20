/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.SpongeBasic

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.UntilBad.Quadratic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Sponge Indifferentiability: Two-Phase Coupling and Bad-Event Bound

This module defines the two-phase coupled execution (`spongeCoupledRun`) for the sponge
construction over a bidirectional primitive (`PermQuery (R × C)`), proves that its marginal
recovers the ideal game `(indiffLazyUniformRO, simSpongeRP)` (`spongeCoupledRun_map_fst`), and
proves the exact `Q² / |C|` bad-event bound (`spongeCoupledRun_bad_le`).

It is imported privately by
`CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.Sponge` and
`CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.SpongeInv` so internal coupling state
is not re-exported.

## Scope

* **Citation status (unregistered helper module):** `[BertoniDaemenPeetersVanAssche2008]` is
  cited as background from bibliographic metadata in `references.bib` only; the primary PDF was not
  inspected locally, so no internal section, theorem, or page locators or `CslibFrontierResults/`
  registrations are claimed here.

## Main definitions

* `Cslib.Crypto.spongeWalk`, `Cslib.Crypto.spongeTouchedCap`:
  partial sponge walks and touched capacities.
* `Cslib.Crypto.SpongeCoupledState`, `Cslib.Crypto.spongePhase1Handler`,
  `Cslib.Crypto.spongePhase2All`, `Cslib.Crypto.spongeCoupledRun`: unified two-phase coupled
  execution.

## Main results

* `Cslib.Crypto.spongeCoupledRun_map_fst`: coupled marginal equals
  `indiffIdealGame ... (simSpongeRP ...)`.
* `Cslib.Crypto.spongeCoupledRun_bad_le`: exact `Q² / |C|` bad-event probability bound.

## References

* [G. Bertoni, J. Daemen, M. Peeters, and G. Van Assche, *On the Indifferentiability of the Sponge
  Construction*][BertoniDaemenPeetersVanAssche2008].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Crypto.Sponge Cslib.RandomPermutation
open scoped ENNReal

/-! ### Per-block lazy random-oracle cache completion -/

/-- Insert any missing coordinates `(m, j)` of `d` into per-block cache `c`. -/
@[expose] def spongeInsertMissing {M R : Type} [DecidableEq M] {k : ℕ}
    (m : M) (d : Fin (k + 1) → R) (c : List ((M × Fin (k + 1)) × R)) :
    List ((M × Fin (k + 1)) × R) :=
  (List.finRange (k + 1)).foldl
    (fun acc j => match acc.lookup (m, j) with | some _ => acc | none => ((m, j), d j) :: acc) c

/-- Sample a full `(k + 1)`-block digest for `m` consistent with all coordinates already cached in
`c`, drawing every uncached coordinate independently and uniformly from `R`. -/
@[expose] noncomputable def spongeFillMsg {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R]
    {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M) : PMF (Fin (k + 1) → R) :=
  Probability.PMF.pi fun j : Fin (k + 1) =>
    match c.lookup (m, j) with
    | some r => PMF.pure r
    | none => PMF.uniformOfFintype R

private noncomputable def spongeCompleteOn {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R]
    {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) :
    List M → PMF (RandomOracle.Cache (fun _ : M => Fin (k + 1) → R))
  | [] => PMF.pure fun _ => none
  | m :: ms =>
    if m ∈ ms then spongeCompleteOn c ms
    else (spongeCompleteOn c ms).bind fun cache =>
      (spongeFillMsg c m).map fun d => Function.update cache m (some d)

private noncomputable def spongeCompleteCache {M R : Type} [DecidableEq M]
    [Fintype R] [Nonempty R] {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) :
    PMF (RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)) :=
  spongeCompleteOn c (c.map (Prod.fst ∘ Prod.fst))

private theorem spongeFillMsg_congr {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R] {k : ℕ}
    {c₁ c₂ : List ((M × Fin (k + 1)) × R)} {m : M}
    (h : ∀ j, c₁.lookup (m, j) = c₂.lookup (m, j)) :
    spongeFillMsg c₁ m = spongeFillMsg c₂ m := by
  unfold spongeFillMsg
  congr 1 with j
  rw [h j]

private theorem spongeFillMsg_eq_uniform {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R]
    {k : ℕ} {c : List ((M × Fin (k + 1)) × R)} {m : M} (h : ∀ j, c.lookup (m, j) = none) :
    spongeFillMsg c m = PMF.uniformOfFintype (Fin (k + 1) → R) := by
  have heq : (fun j : Fin (k + 1) => match c.lookup (m, j) with
      | some r => PMF.pure r | none => PMF.uniformOfFintype R) =
      fun _ => PMF.uniformOfFintype R := funext fun j => by simp [h j]
  rw [spongeFillMsg, heq]
  exact Probability.PMF.pi_uniformOfFintype

private theorem spongeFillMsg_eq_pure {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R]
    {k : ℕ} {c : List ((M × Fin (k + 1)) × R)} {m : M} {d : Fin (k + 1) → R}
    (h : ∀ j, c.lookup (m, j) = some (d j)) :
    spongeFillMsg c m = PMF.pure d := by
  classical
  ext d'
  simp only [spongeFillMsg, Probability.PMF.pi_apply, h, PMF.pure_apply]
  by_cases heq : d' = d
  · subst heq
    simp
  · simp only [heq, ↓reduceIte]
    obtain ⟨j, hj⟩ : ∃ j, d' j ≠ d j := by simpa only [funext_iff, not_forall] using heq
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private theorem spongeCompleteOn_congr {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R]
    {k : ℕ} {c₁ c₂ : List ((M × Fin (k + 1)) × R)} {ms : List M}
    (h : ∀ m ∈ ms, ∀ j, c₁.lookup (m, j) = c₂.lookup (m, j)) :
    spongeCompleteOn c₁ ms = spongeCompleteOn c₂ ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    unfold spongeCompleteOn
    split_ifs
    · exact ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    · rw [ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm'),
        spongeFillMsg_congr (h m List.mem_cons_self)]

private theorem spongeCompleteOn_support_none {M R : Type} [DecidableEq M] [Fintype R]
    [Nonempty R] {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (ms : List M)
    {cache : RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)}
    (hcache : cache ∈ (spongeCompleteOn c ms).support) {m : M} (hm : m ∉ ms) :
    cache m = none := by
  induction ms generalizing cache with
  | nil =>
    supp_cases hcache [spongeCompleteOn]
    rfl
  | cons a ms ih =>
    have hma : m ≠ a := fun heq => hm (heq ▸ List.mem_cons_self)
    have hmms : m ∉ ms := fun h => hm (List.mem_cons_of_mem _ h)
    unfold spongeCompleteOn at hcache
    split_ifs at hcache
    · exact ih hcache hmms
    · supp_cases hcache
      rw [Function.update_of_ne hma]
      exact ih ‹_› hmms

private theorem spongeCompleteOn_cons_mem_pull {M R : Type} [DecidableEq M] [Fintype R]
    [Nonempty R] {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M) (ms : List M) (hm : m ∈ ms) :
    spongeCompleteOn c ms =
      (spongeCompleteOn c (ms.filter (· ≠ m))).bind fun cache =>
        (spongeFillMsg c m).map fun d => Function.update cache m (some d) := by
  induction ms with
  | nil => simp at hm
  | cons a ms ih =>
    by_cases ham : a = m
    · subst ham
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      conv_lhs => unfold spongeCompleteOn
      by_cases hmem : a ∈ ms
      · simp only [hmem, ↓reduceIte]
        exact ih hmem
      · have hfilt : ms.filter (fun x => decide (¬x = a)) = ms :=
          List.filter_eq_self.mpr fun x hx => decide_eq_true fun heq => hmem (heq ▸ hx)
        simp only [hmem, ↓reduceIte, hfilt]
    · have hmms : m ∈ ms := (List.mem_cons.mp hm).resolve_left (Ne.symm ham)
      have ha_mem : a ∈ ms.filter (· ≠ m) ↔ a ∈ ms := by simp [ham]
      simp only [List.filter_cons, ne_eq, ham, not_false_eq_true, decide_true, ↓reduceIte]
      conv_lhs => unfold spongeCompleteOn
      conv_rhs => arg 1; unfold spongeCompleteOn
      by_cases hams : a ∈ ms
      · simp only [hams, ha_mem.mpr hams, ↓reduceIte]
        exact ih hmms
      · simp only [hams, mt ha_mem.mp hams, ↓reduceIte, ih hmms, pmf_norm]
        pmf_swap with cache da dm
        exact congrArg PMF.pure (Function.update_comm ham _ _ cache).symm

/-- Unified completion identity: answering `m` against a completed partial cache always factors as
completing all other keys and sampling `m`'s digest from `spongeFillMsg c m`. -/
private theorem spongeCompleteCache_answer {M R : Type} [DecidableEq M] [Fintype R]
    [Nonempty R] {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M) :
    (spongeCompleteCache c).bind (fun cache =>
        RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R)) m cache) =
      (spongeCompleteOn c ((c.map (·.1.1)).filter (· ≠ m))).bind fun cache =>
        (spongeFillMsg c m).map fun d => (d, Function.update cache m (some d)) := by
  by_cases hm : m ∈ c.map (·.1.1)
  · conv_lhs =>
      arg 1
      unfold spongeCompleteCache
      dsimp only [Function.comp_def]
      rw [spongeCompleteOn_cons_mem_pull c m _ hm]
    simp only [pmf_norm]
    congr 1
    funext cache
    simp_rw [RandomOracle.answer_of_some _ _ m _ (Function.update_self m _ cache)]
    rfl
  · have hfilt : (c.map (·.1.1)).filter (· ≠ m) = c.map (·.1.1) :=
      List.filter_eq_self.mpr fun x hx => decide_eq_true fun heq => hm (heq ▸ hx)
    have hnone : ∀ i, c.lookup (m, i) = none := fun i => by
      cases hl : c.lookup (m, i) with
      | none => rfl
      | some v => exact absurd (List.mem_map.mpr ⟨_, List.mem_of_lookup_eq_some hl, rfl⟩) hm
    rw [hfilt]
    unfold spongeCompleteCache
    dsimp only [Function.comp_def]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun cache hcache => ?_
    rw [RandomOracle.answer_of_none _ _ m (spongeCompleteOn_support_none c _ hcache hm),
      spongeFillMsg_eq_uniform hnone]

private theorem spongeFillMsg_bind_cons {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R]
    {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M) (j : Fin (k + 1))
    (hc : c.lookup (m, j) = none) :
    (PMF.uniformOfFintype R).bind (fun r =>
        (spongeFillMsg (((m, j), r) :: c) m).map fun d => (r, d)) =
      (spongeFillMsg c m).map fun d => (d j, d) := by
  have hfill (r : R) : spongeFillMsg (((m, j), r) :: c) m =
      Probability.PMF.pi (Function.update
        (fun i : Fin (k + 1) => match c.lookup (m, i) with
          | some v => PMF.pure v | none => PMF.uniformOfFintype R) j (PMF.pure r)) := by
    unfold spongeFillMsg
    congr 1 with i
    by_cases hij : i = j
    · subst hij; simp
    · simp [Function.update_of_ne hij, List.lookup_cons_of_ne (fun h => hij (Prod.mk.inj h).2)]
  simp_rw [hfill]
  simpa [spongeFillMsg, hc] using Probability.PMF.pi_bind_update_pair
    (fun i : Fin (k + 1) => match c.lookup (m, i) with
      | some v => PMF.pure v | none => PMF.uniformOfFintype R) j

private theorem spongeCompleteCache_step_P_miss {M R : Type} [DecidableEq M] [Fintype R]
    [Nonempty R] {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M) (j : Fin (k + 1))
    (hc : c.lookup (m, j) = none) :
    (PMF.uniformOfFintype R).bind (fun r =>
        (spongeCompleteCache (((m, j), r) :: c)).map fun cache => (r, cache)) =
      (spongeCompleteCache c).bind fun cache =>
        (RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R)) m cache).map
          fun (d, cache') => (d j, cache') := by
  have hpull (r : R) : spongeCompleteCache (((m, j), r) :: c) =
      (spongeCompleteOn c ((c.map (·.1.1)).filter (· ≠ m))).bind fun cache =>
        (spongeFillMsg (((m, j), r) :: c) m).map fun d => Function.update cache m (some d) := by
    unfold spongeCompleteCache
    dsimp only [Function.comp_def]
    rw [List.map_cons, spongeCompleteOn_cons_mem_pull _ m _ List.mem_cons_self]
    simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    congr 1
    exact spongeCompleteOn_congr fun m' hm' i => List.lookup_cons_of_ne fun h =>
      (by simpa using (List.mem_filter.mp hm').2 : m' ≠ m) (Prod.mk.inj h).1
  rw [← PMF.map_bind, spongeCompleteCache_answer]
  simp_rw [hpull, pmf_norm]
  rw [PMF.bind_comm]
  congr 1
  funext cache
  simpa only [pmf_norm] using congrArg
    (PMF.map fun p : R × (Fin (k + 1) → R) => (p.1, Function.update cache m (some p.2)))
    (spongeFillMsg_bind_cons c m j hc)

private theorem spongeCompleteCache_step_P_hit {M R : Type} [DecidableEq M] [Fintype R]
    [Nonempty R] {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M) (j : Fin (k + 1)) (r : R)
    (hc : c.lookup (m, j) = some r) :
    (spongeCompleteCache c).map (fun cache => (r, cache)) =
      (spongeCompleteCache c).bind fun cache =>
        (RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R)) m cache).map
          fun (d, cache') => (d j, cache') := by
  have hm : m ∈ c.map (·.1.1) := List.mem_map.mpr ⟨_, List.mem_of_lookup_eq_some hc, rfl⟩
  rw [← PMF.map_bind, spongeCompleteCache_answer]
  conv_lhs =>
    arg 2
    unfold spongeCompleteCache
    dsimp only [Function.comp_def]
    rw [spongeCompleteOn_cons_mem_pull c m _ hm]
  simp only [pmf_norm]
  congr 1
  funext cache
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_
  have hdj : d j = r := by
    have h := (Probability.PMF.mem_support_pi_iff _ _).mp hd j
    simpa [hc] using h
  simp [hdj]

theorem spongeInsertMissing_lookup {M R : Type} [DecidableEq M] {k : ℕ}
    (m : M) (d : Fin (k + 1) → R) (c : List ((M × Fin (k + 1)) × R))
    (hagree : ∀ j r, c.lookup (m, j) = some r → d j = r) :
    (∀ j, (spongeInsertMissing m d c).lookup (m, j) = some (d j)) ∧
      (∀ m' j, m' ≠ m → (spongeInsertMissing m d c).lookup (m', j) = c.lookup (m', j)) ∧
      (∀ e ∈ c, e ∈ spongeInsertMissing m d c) ∧
      m ∈ (spongeInsertMissing m d c).map (Prod.fst ∘ Prod.fst) := by
  let step (acc : List ((M × Fin (k + 1)) × R)) (j : Fin (k + 1)) :=
    match acc.lookup (m, j) with | some _ => acc | none => ((m, j), d j) :: acc
  have hfold : ∀ (js : List (Fin (k + 1))) (acc : List ((M × Fin (k + 1)) × R)),
      (∀ j r, acc.lookup (m, j) = some r → d j = r) →
      (∀ j ∈ js, (js.foldl step acc).lookup (m, j) = some (d j)) ∧
      (∀ j r, acc.lookup (m, j) = some r → (js.foldl step acc).lookup (m, j) = some r) ∧
      (∀ m' j, m' ≠ m → (js.foldl step acc).lookup (m', j) = acc.lookup (m', j)) ∧
      (∀ e ∈ acc, e ∈ js.foldl step acc) := by
    intro js
    induction js with
    | nil =>
      intro _ _
      exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ h => h, fun _ _ _ => rfl, fun _ h => h⟩
    | cons j₀ js ih =>
      intro acc hacc
      have hst : (∀ j r, (step acc j₀).lookup (m, j) = some r → d j = r) ∧
          (step acc j₀).lookup (m, j₀) = some (d j₀) ∧
          (∀ j r, acc.lookup (m, j) = some r → (step acc j₀).lookup (m, j) = some r) ∧
          (∀ m' j, m' ≠ m → (step acc j₀).lookup (m', j) = acc.lookup (m', j)) ∧
          (∀ e ∈ acc, e ∈ step acc j₀) := by
        dsimp only [step]
        cases hlu : acc.lookup (m, j₀) with
        | some v =>
          exact ⟨hacc, hacc j₀ v hlu ▸ hlu, fun _ _ h => h, fun _ _ _ => rfl, fun _ h => h⟩
        | none =>
          refine ⟨fun j r hl => ?_, by simp, fun j r hl => ?_,
            fun m' j hne => List.lookup_cons_of_ne fun h => hne (Prod.mk.inj h).1,
            fun _ he => List.mem_cons_of_mem _ he⟩
          · by_cases hjj : j = j₀
            · subst hjj
              simpa using hl
            · rw [List.lookup_cons_of_ne fun h => hjj (Prod.mk.inj h).2] at hl
              exact hacc j r hl
          · have hne : (m, j) ≠ (m, j₀) := fun h => by cases hlu.symm.trans (h ▸ hl)
            rw [List.lookup_cons_of_ne hne, hl]
      obtain ⟨h1, h2, h3, h4⟩ := ih (step acc j₀) hst.1
      refine ⟨fun j hj => (List.mem_cons.mp hj).elim (fun h => h ▸ h2 j₀ (d j₀) hst.2.1) (h1 j),
        fun j r hl => h2 j r (hst.2.2.1 j r hl),
        fun m' j hne => (h3 m' j hne).trans (hst.2.2.2.1 m' j hne),
        fun e he => h4 e (hst.2.2.2.2 e he)⟩
  obtain ⟨h1, _, h3, h4⟩ := hfold (List.finRange (k + 1)) c hagree
  have hall := fun j => h1 j (List.mem_finRange j)
  exact ⟨hall, h3, h4,
    List.mem_map.mpr ⟨_, List.mem_of_lookup_eq_some (hall ⟨0, Nat.zero_lt_succ k⟩), rfl⟩⟩

private theorem spongeCompleteCache_step_H {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R]
    {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M) :
    (spongeFillMsg c m).bind (fun d =>
        (spongeCompleteCache (spongeInsertMissing m d c)).map fun cache => (d, cache)) =
      (spongeCompleteCache c).bind fun cache =>
        RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R)) m cache := by
  have hfilt_ne (d : Fin (k + 1) → R) :
      ((spongeInsertMissing m d c).map (·.1.1)).filter (· ≠ m) =
        (c.map (·.1.1)).filter (· ≠ m) := by
    have hfold : ∀ (js : List (Fin (k + 1))) (acc : List ((M × Fin (k + 1)) × R)),
        ((js.foldl (fun a j => match a.lookup (m, j) with
            | some _ => a | none => ((m, j), d j) :: a) acc).map (·.1.1)).filter (· ≠ m) =
          (acc.map (·.1.1)).filter (· ≠ m) := by
      intro js
      induction js with
      | nil => exact fun _ => rfl
      | cons j₀ js ih =>
        intro acc
        rw [List.foldl_cons, ih]
        cases acc.lookup (m, j₀) <;> simp
    exact hfold (List.finRange (k + 1)) c
  rw [Probability.PMF.bind_congr_on_support _ _ _ fun d hd => by
    have hagree : ∀ j r, c.lookup (m, j) = some r → d j = r := fun j r hl => by
      simpa [hl] using (Probability.PMF.mem_support_pi_iff _ _).mp hd j
    obtain ⟨hall, hother, _, hmem⟩ := spongeInsertMissing_lookup m d c hagree
    have hcc : spongeCompleteCache (spongeInsertMissing m d c) =
        (spongeCompleteOn c ((c.map (·.1.1)).filter (· ≠ m))).map
          fun cache => Function.update cache m (some d) := by
      unfold spongeCompleteCache
      dsimp only [Function.comp_def] at hmem ⊢
      rw [spongeCompleteOn_cons_mem_pull _ m _ hmem, spongeFillMsg_eq_pure hall, hfilt_ne,
        spongeCompleteOn_congr (c₂ := c) fun m' hm' j =>
          hother m' j (by simpa using (List.mem_filter.mp hm').2)]
      simp only [PMF.map, pmf_norm]
    rw [hcc, PMF.map_comp]]
  rw [spongeCompleteCache_answer]
  simp only [PMF.map, pmf_norm]
  exact PMF.bind_comm _ _ _

/-! ### Association-list helpers, partial sponge walks, and touched capacities -/

/-- Follow a sequence of absorbed blocks along recorded primitive table `T` from state `st`. -/
@[expose] def spongeWalk {R C : Type} [AddGroup R] [DecidableEq R] [DecidableEq C]
    (T : List ((R × C) × (R × C))) : R × C → List R → Option (R × C)
  | st, [] => some st
  | st, b :: bs => (T.lookup (st.1 + b, st.2)).bind fun st' => spongeWalk T st' bs

theorem spongeWalk_append {R C : Type} [AddGroup R] [DecidableEq R] [DecidableEq C]
    (T : List ((R × C) × (R × C))) (st : R × C) (a b : List R) :
    spongeWalk T st (a ++ b) = (spongeWalk T st a).bind fun st' => spongeWalk T st' b := by
  induction a generalizing st with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, spongeWalk]
    cases T.lookup (st.1 + x, st.2) <;> simp [ih]

theorem spongeWalk_concat {R C : Type} [AddGroup R] [DecidableEq R] [DecidableEq C]
    (T : List ((R × C) × (R × C))) (st : R × C) (a : List R) (b : R) :
    spongeWalk T st (a ++ [b]) =
      (spongeWalk T st a).bind fun st' => T.lookup (st'.1 + b, st'.2) := by
  rw [spongeWalk_append]
  cases spongeWalk T st a <;> simp [spongeWalk]

theorem spongeWalk_mono_of_sub {R C : Type} [AddGroup R] [DecidableEq R] [DecidableEq C]
    {T₁ T₂ : List ((R × C) × (R × C))} (hsub : ∀ e ∈ T₁, e ∈ T₂)
    (hnd : T₂.Pairwise (fun a b => a.1 ≠ b.1))
    {st v : R × C} {bs : List R} (hw : spongeWalk T₁ st bs = some v) :
    spongeWalk T₂ st bs = some v := by
  induction bs generalizing st with
  | nil => exact hw
  | cons b bs ih =>
    simp only [spongeWalk, Option.bind_eq_some_iff] at hw ⊢
    obtain ⟨st', hl, hrest⟩ := hw
    exact ⟨st', (List.lookup_eq_some_iff_mem
      (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hnd))).mpr
      (hsub _ (List.mem_of_lookup_eq_some hl)), ih hrest⟩

theorem spongeWalk_cons_preserve {R C : Type} [AddGroup R] [DecidableEq R] [DecidableEq C]
    {T : List ((R × C) × (R × C))} {x y : R × C} (hx : T.lookup x = none)
    {st v : R × C} {bs : List R} (hw : spongeWalk T st bs = some v) :
    spongeWalk ((x, y) :: T) st bs = some v := by
  induction bs generalizing st with
  | nil => exact hw
  | cons b bs ih =>
    simp only [spongeWalk, Option.bind_eq_some_iff] at hw ⊢
    obtain ⟨st', hl, hrest⟩ := hw
    have hne : (st.1 + b, st.2) ≠ x := fun heq => by rw [heq, hx] at hl; cases hl
    exact ⟨st', by rw [List.lookup_cons_of_ne hne, hl], ih hrest⟩

/-- Capacities already touched by `0` or by any domain/range entry of `T`. -/
@[expose] def spongeTouchedCap {R C : Type} [Zero C]
    (T : List ((R × C) × (R × C))) (c : C) : Prop :=
  c = 0 ∨ ∃ p ∈ T, let ((_, c₁), (_, c₂)) := p; c₁ = c ∨ c₂ = c

/-- Decidable boolean test for `spongeTouchedCap`. -/
@[expose] def spongeTouchedCapBool {R C : Type} [Zero C] [DecidableEq C]
    (T : List ((R × C) × (R × C))) (c : C) : Bool :=
  decide (c = 0) || T.any fun ((_, c₁), (_, c₂)) => decide (c₁ = c ∨ c₂ = c)

theorem spongeTouchedCapBool_eq_true_iff {R C : Type} [Zero C] [DecidableEq C]
    (T : List ((R × C) × (R × C))) (c : C) :
    spongeTouchedCapBool T c = true ↔ spongeTouchedCap T c := by
  simp [spongeTouchedCapBool, spongeTouchedCap]

/-! ### Coupled state and unified two-phase execution -/

/-- Two-phase coupled state for Sponge indifferentiability. -/
structure SpongeCoupledState (M R C : Type) (k : ℕ) where
  /-- Per-block lazy cache for the ideal random oracle `F`. -/
  cacheF : List ((M × Fin (k + 1)) × R)
  /-- Messages queried by `D` to `H`, completed in Phase 2. -/
  hQueries : List M
  /-- Recorded primitive input-output pairs `(x, y)`. -/
  table : List ((R × C) × (R × C))
  /-- Capacity tree mapping reachable capacity `c` to `(rate, absorbedBlocks)`. -/
  capTree : C → Option (R × List R)
  /-- Capacity-collision bad-event flag. -/
  bad : Bool

/-- Initial sponge coupled state with capacity `0` mapped to `(0, [])`. -/
@[expose] def spongeCoupledInit {M R C : Type} [Zero R] [Zero C] [DecidableEq C] {k : ℕ} :
    SpongeCoupledState M R C k :=
  ⟨[], [], [], fun c => if c = 0 then some (0, []) else none, false⟩

/-- Coupled state update after an `H(m)` query returning `d`. -/
@[expose] def spongeStepH {M R C : Type} [DecidableEq M] {k : ℕ}
    (st : SpongeCoupledState M R C k) (m : M) (d : Fin (k + 1) → R) : SpongeCoupledState M R C k :=
  { st with cacheF := spongeInsertMissing m d st.cacheF, hQueries := m :: st.hQueries }

/-- Coupled state update on a fresh `.forward x` decoding to uncached `(m, j)`. -/
@[expose] def spongeStepFwdDecodeMiss {M R C : Type} [Zero C] [DecidableEq C] {k : ℕ}
    (st : SpongeCoupledState M R C k) (x : R × C) (blks : List R) (m : M) (j : Fin (k + 1))
    (y : R × C) : SpongeCoupledState M R C k :=
  { st with
    cacheF := ((m, j), y.1) :: st.cacheF
    table := (x, y) :: st.table
    capTree := spongeUpdateCapTree st.capTree y blks
    bad := st.bad || spongeTouchedCapBool st.table y.2 }

/-- Coupled state update on a fresh `.forward x` from a node in `capTree` without adding to
`cacheF`. -/
@[expose] def spongeStepFwdOnTree {M R C : Type} [Zero C] [DecidableEq C] {k : ℕ}
    (st : SpongeCoupledState M R C k) (x : R × C) (blks : List R) (y : R × C) :
    SpongeCoupledState M R C k :=
  { st with
    table := (x, y) :: st.table
    capTree := spongeUpdateCapTree st.capTree y blks
    bad := st.bad || spongeTouchedCapBool st.table y.2 }

/-- Coupled state update on a fresh `.forward x` outside `capTree`. -/
@[expose] def spongeStepFwdOffTree {M R C : Type} [Zero C] [DecidableEq C] {k : ℕ}
    (st : SpongeCoupledState M R C k) (x y : R × C) : SpongeCoupledState M R C k :=
  { st with table := (x, y) :: st.table, bad := st.bad || spongeTouchedCapBool st.table y.2 }

/-- Coupled state update on a fresh `.inverse y` returning `x`. -/
@[expose] def spongeStepInv {M R C : Type} [Zero C] [DecidableEq C] {k : ℕ}
    (st : SpongeCoupledState M R C k) (x y : R × C) : SpongeCoupledState M R C k :=
  { st with table := (x, y) :: st.table, bad := st.bad || spongeTouchedCapBool st.table x.2 }

/-- Single forward primitive transition in the coupled execution (shared by Phase 1 and Phase 2). -/
@[expose] noncomputable def spongeCoupledFwdStep {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (x : R × C) :
    StateT (SpongeCoupledState M R C k) PMF (R × C) := fun st =>
  match st.table.lookup x with
  | some y => PMF.pure (y, st)
  | none =>
    match st.capTree x.2 with
    | some (prevR, pref) =>
      let blks := pref ++ [-prevR + x.1]
      match spongeDecodePos k padInv blks with
      | some (m, j) =>
        match st.cacheF.lookup (m, j) with
        | some yr =>
          (PMF.uniformOfFintype C).map fun yc => ((yr, yc), spongeStepFwdOnTree st x blks (yr, yc))
        | none =>
          (PMF.uniformOfFintype R).bind fun yr =>
            (PMF.uniformOfFintype C).map fun yc =>
              ((yr, yc), spongeStepFwdDecodeMiss st x blks m j (yr, yc))
      | none =>
        (PMF.uniformOfFintype R).bind fun yr =>
          (PMF.uniformOfFintype C).map fun yc =>
            ((yr, yc), spongeStepFwdOnTree st x blks (yr, yc))
    | none =>
      (PMF.uniformOfFintype R).bind fun yr =>
        (PMF.uniformOfFintype C).map fun yc =>
          ((yr, yc), spongeStepFwdOffTree st x (yr, yc))

/-- Phase 1 coupled handler for bidirectional Sponge queries. -/
@[expose] noncomputable def spongePhase1Handler {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) :
    (q : ℕ ⊕ (M ⊕ PermQuery (R × C))) →
      StateT (SpongeCoupledState M R C k) PMF
        (probOracleSpec (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) q)
  | .inl n => StateT.lift (ProbComp.unifOracle n)
  | .inr (.inl m) => fun st => (spongeFillMsg st.cacheF m).map fun d => (d, spongeStepH st m d)
  | .inr (.inr (.forward x)) => spongeCoupledFwdStep k padInv x
  | .inr (.inr (.inverse y)) => fun st =>
      match invLookup st.table y with
      | some x => PMF.pure (x, st)
      | none =>
        (PMF.uniformOfFintype R).bind fun xr =>
          (PMF.uniformOfFintype C).map fun xc => ((xr, xc), spongeStepInv st (xr, xc) y)

/-- Phase 2 completion of a block sequence starting from sponge state `cur`. -/
@[expose] noncomputable def spongePhase2Blocks {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) :
    R × C → List R → StateT (SpongeCoupledState M R C k) PMF (R × C)
  | cur, [] => pure cur
  | cur, b :: bs => do
    let cur' ← spongeCoupledFwdStep k padInv (cur.1 + b, cur.2)
    spongePhase2Blocks k padInv cur' bs

/-- Phase 2 completion of all recorded `H`-queries `ms`, completing `pad m ++ List.replicate k 0`
(total `(pad m).length + k` steps per message `m`). -/
@[expose] noncomputable def spongePhase2All {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M) :
    List M → StateT (SpongeCoupledState M R C k) PMF Unit
  | [] => pure ()
  | m :: ms => do
    let _ ← spongePhase2Blocks k padInv (0, 0) (pad m ++ List.replicate k 0)
    spongePhase2All pad k padInv ms

/-- Two-phase sponge coupled execution starting from state `st`. -/
@[expose] noncomputable def spongeCoupledFrom {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))
    (st : SpongeCoupledState M R C k) : PMF (Bool × SpongeCoupledState M R C k) :=
  ((interpret (spongePhase1Handler k padInv) D).run st).bind fun (out, st₁) =>
    ((spongePhase2All pad k padInv st₁.hQueries).run st₁).map fun (_, st₂) => (out, st₂)

/-- Full two-phase sponge coupled execution from `spongeCoupledInit`. -/
@[expose] noncomputable def spongeCoupledRun {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) :
    PMF (Bool × SpongeCoupledState M R C k) :=
  spongeCoupledFrom pad k padInv D spongeCoupledInit

/-! ### Forward-step support classification -/

/-- Unified 4-case support classification for `spongeCoupledFwdStep` (merging off-tree and
on-tree non-decoding branches via the common `capTree` update). -/
theorem spongeFwdStep_support_cases {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {padInv : List R → Option M} {x : R × C} {st : SpongeCoupledState M R C k}
    {y : R × C} {st' : SpongeCoupledState M R C k}
    (hmem : (y, st') ∈ (spongeCoupledFwdStep k padInv x st).support) :
    let capTree' := match st.capTree x.2 with
      | some (prevR, pref) => spongeUpdateCapTree st.capTree y (pref ++ [-prevR + x.1])
      | none => st.capTree
    (st.table.lookup x = some y ∧ st' = st) ∨
    (st.table.lookup x = none ∧
      (∀ prevR pref, st.capTree x.2 = some (prevR, pref) →
        spongeDecodePos k padInv (pref ++ [-prevR + x.1]) = none) ∧
      st' = { st with
        table := (x, y) :: st.table
        capTree := capTree'
        bad := st.bad || spongeTouchedCapBool st.table y.2 }) ∨
    (st.table.lookup x = none ∧ ∃ prevR pref m j, st.capTree x.2 = some (prevR, pref) ∧
      spongeDecodePos k padInv (pref ++ [-prevR + x.1]) = some (m, j) ∧
      st.cacheF.lookup (m, j) = some y.1 ∧
      st' = { st with
        table := (x, y) :: st.table
        capTree := capTree'
        bad := st.bad || spongeTouchedCapBool st.table y.2 }) ∨
    (st.table.lookup x = none ∧ ∃ prevR pref m j, st.capTree x.2 = some (prevR, pref) ∧
      spongeDecodePos k padInv (pref ++ [-prevR + x.1]) = some (m, j) ∧
      st.cacheF.lookup (m, j) = none ∧
      st' = { st with
        cacheF := ((m, j), y.1) :: st.cacheF
        table := (x, y) :: st.table
        capTree := capTree'
        bad := st.bad || spongeTouchedCapBool st.table y.2 }) := by
  unfold spongeCoupledFwdStep at hmem
  cases h1 : st.table.lookup x <;> simp only [h1] at hmem
  · cases h2 : st.capTree x.2 <;> simp only [h2] at hmem
    · supp_cases hmem
      exact Or.inr (Or.inl ⟨rfl, fun _ _ h => by simp at h, by simp [spongeStepFwdOffTree]⟩)
    · rename_i pair
      rcases pair with ⟨prevR, pref⟩
      cases h3 : spongeDecodePos k padInv (pref ++ [-prevR + x.1]) <;> simp only [h3] at hmem
      · supp_cases hmem
        exact Or.inr (Or.inl ⟨rfl, fun pR pr h => by cases h; exact h3,
          by simp [spongeStepFwdOnTree]⟩)
      · rename_i mj
        rcases mj with ⟨m, j⟩
        cases h4 : st.cacheF.lookup (m, j) <;> simp only [h4] at hmem
        · supp_cases hmem
          exact Or.inr (Or.inr (Or.inr ⟨rfl, prevR, pref, m, j, rfl, h3, h4,
            by simp [spongeStepFwdDecodeMiss]⟩))
        · supp_cases hmem
          exact Or.inr (Or.inr (Or.inl ⟨rfl, prevR, pref, m, j, rfl, h3, h4,
            by simp [spongeStepFwdOnTree]⟩))
  · supp_cases hmem
    exact Or.inl ⟨rfl, rfl⟩

/-! ### Ideal marginal equivalence via `spongeCompleteCache` -/

private def spongeToROState {M R : Type} [DecidableEq M] [Fintype R] [Nonempty R] {k : ℕ}
    (f : RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)) :
    (indiffLazyUniformRO M (Fin (k + 1) → R)).State := f

private def spongeToSimState {M R C : Type} [AddGroup R]
    [Fintype R] [Nonempty R] [DecidableEq R] [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} (padInv : List R → Option M) (s : SpongeIndiffSimState R C) :
    (simSpongeRP (M := M) (R := R) (C := C) k padInv).State := s

private noncomputable def spongeRelate {M R C : Type} [DecidableEq M] [AddGroup R]
    [Fintype R] [Nonempty R] [DecidableEq R] [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} (padInv : List R → Option M) (st : SpongeCoupledState M R C k) :
    PMF ((indiffLazyUniformRO M (Fin (k + 1) → R)).State ×
      (simSpongeRP (M := M) (R := R) (C := C) k padInv).State) :=
  (spongeCompleteCache st.cacheF).map fun f =>
    (spongeToROState f, spongeToSimState padInv ⟨st.table, st.capTree⟩)

private theorem spongePhase1_sim_sampleRC {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} (padInv : List R → Option M) (p : PermQuery (R × C))
    (st : SpongeCoupledState M R C k) (lhs : PMF ((R × C) × SpongeCoupledState M R C k))
    (tbl : R → C → List ((R × C) × (R × C))) (ct : R → C → C → Option (R × List R))
    (bad : R → C → Bool)
    (hlhs : lhs = (PMF.uniformOfFintype R).bind fun a => (PMF.uniformOfFintype C).map fun b =>
      ((a, b), (⟨st.cacheF, st.hQueries, tbl a b, ct a b, bad a b⟩ : SpongeCoupledState M R C k)))
    (hrhs : ∀ f : RandomOracle.Cache (fun _ : M => Fin (k + 1) → R),
      indiffIdealHandler (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv)
          (.inr (.inr p)) (spongeToROState f, spongeToSimState padInv ⟨st.table, st.capTree⟩) =
        ((interpret (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
            (RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R))))
          (do let a ← ProbOracleComp.sample (ProbComp.uniform R)
              let b ← ProbOracleComp.sample (ProbComp.uniform C)
              pure ((a, b), SpongeIndiffSimState.mk (tbl a b) (ct a b)))).run f).map
          fun (q', f') => (q'.1, (spongeToROState f', spongeToSimState padInv q'.2))) :
    lhs.bind (fun (a, s') => (spongeRelate padInv s').map (a, ·)) =
      (spongeRelate padInv st).bind
        (indiffIdealHandler (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv)
          (.inr (.inr p))) := by
  rw [hlhs, show (spongeRelate padInv st).bind _ = _ from PMF.bind_map _ _ _]
  dsimp only [Function.comp_def]
  simp_rw [hrhs, run_interpret_bind, ProbOracleComp.run_interpret_sample, run_interpret_pure,
    ProbComp.eval_uniform]
  simp only [spongeRelate, pmf_norm, Function.comp_def]
  pmf_swap

private theorem spongePhase1_sim_fwd {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (x : R × C) (st : SpongeCoupledState M R C k) :
    (spongeCoupledFwdStep k padInv x st).bind (fun (a, s') => (spongeRelate padInv s').map (a, ·)) =
      (spongeRelate padInv st).bind
        (indiffIdealHandler (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv)
          (.inr (.inr (.forward x)))) := by
  cases hl : st.table.lookup x with
  | some y =>
    rw [show (spongeRelate padInv st).bind _ = _ from PMF.bind_map _ _ _]
    simp only [spongeCoupledFwdStep, spongeRelate, indiffIdealHandler, sumHandler, simSpongeRP,
      simSpongeForward, spongeToSimState, hl, run_interpret_pure, pmf_norm]
    rfl
  | none =>
    cases hct : st.capTree x.2 with
    | none =>
      exact spongePhase1_sim_sampleRC padInv (.forward x) st _
        (fun a b => (x, (a, b)) :: st.table) (fun _ _ => st.capTree)
        (fun _ b => st.bad || spongeTouchedCapBool st.table b)
        (by simp only [spongeCoupledFwdStep, hl, hct, spongeStepFwdOffTree])
        fun _ => by
          simp only [indiffIdealHandler, sumHandler, indiffLazyUniformRO, simSpongeRP,
            simSpongeForward, spongeToROState, spongeToSimState, hl, hct]
          rfl
    | some pair =>
      let blks := pair.2 ++ [-pair.1 + x.1]
      cases hdec : spongeDecodePos k padInv blks with
      | none =>
        exact spongePhase1_sim_sampleRC padInv (.forward x) st _
          (fun a b => (x, (a, b)) :: st.table)
          (fun a b => spongeUpdateCapTree st.capTree (a, b) blks)
          (fun _ b => st.bad || spongeTouchedCapBool st.table b)
          (by simp only [spongeCoupledFwdStep, hl, hct, hdec, blks, spongeStepFwdOnTree])
          fun _ => by
            simp only [indiffIdealHandler, sumHandler, indiffLazyUniformRO, simSpongeRP,
              simSpongeForward, spongeToROState, spongeToSimState, hl, hct, hdec, blks]
            rfl
      | some mj =>
        rw [show (spongeRelate padInv st).bind _ = _ from PMF.bind_map _ _ _]
        dsimp only [Function.comp_def]
        have hstep (f : RandomOracle.Cache (fun _ : M => Fin (k + 1) → R)) :
            indiffIdealHandler (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv)
                (.inr (.inr (.forward x)))
                (spongeToROState f, spongeToSimState padInv ⟨st.table, st.capTree⟩) =
              ((RandomOracle.answer (fun _ => PMF.uniformOfFintype (Fin (k + 1) → R)) mj.1 f).map
                fun p => (p.1 mj.2, p.2)).bind fun p => (PMF.uniformOfFintype C).map fun yc =>
                  ((p.1, yc), (spongeToROState p.2, spongeToSimState padInv
                    ⟨(x, (p.1, yc)) :: st.table,
                      spongeUpdateCapTree st.capTree (p.1, yc) blks⟩)) := by
          unfold indiffIdealHandler
          dsimp only [sumHandler, simSpongeRP, spongeToSimState]
          unfold simSpongeForward
          simp only [hl, hct, hdec, blks]
          rw [run_interpret_bind, ProbOracleComp.query, run_interpret_query,
            PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_map]
          congr 1
          funext ⟨d, f'⟩
          rw [run_interpret_bind, ProbOracleComp.run_interpret_sample, ProbComp.eval_uniform]
          simp only [run_interpret_pure, pmf_norm, Function.comp_def]
          rfl
        simp_rw [hstep, ← PMF.bind_bind]
        unfold spongeCoupledFwdStep spongeRelate
        simp only [hl, hct, hdec, blks]
        cases hc : st.cacheF.lookup (mj.1, mj.2) with
        | some yr =>
          rw [← spongeCompleteCache_step_P_hit st.cacheF mj.1 mj.2 yr hc]
          simp only [spongeStepFwdOnTree, pmf_norm]
          pmf_swap
        | none =>
          rw [← spongeCompleteCache_step_P_miss st.cacheF mj.1 mj.2 hc]
          simp only [spongeStepFwdDecodeMiss, pmf_norm]
          pmf_swap

private theorem spongePhase1_sim_inv {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (y : R × C) (st : SpongeCoupledState M R C k) :
    (spongePhase1Handler k padInv (.inr (.inr (.inverse y))) st).bind
        (fun (a, s') => (spongeRelate padInv s').map (a, ·)) =
      (spongeRelate padInv st).bind
        (indiffIdealHandler (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv)
          (.inr (.inr (.inverse y)))) := by
  cases hi : invLookup st.table y with
  | some x =>
    rw [show (spongeRelate padInv st).bind _ = _ from PMF.bind_map _ _ _]
    simp only [spongePhase1Handler, spongeRelate, indiffIdealHandler, sumHandler, simSpongeRP,
      spongeToSimState, hi, run_interpret_pure, pmf_norm]
    rfl
  | none =>
    exact spongePhase1_sim_sampleRC padInv (.inverse y) st _
      (fun a b => ((a, b), y) :: st.table) (fun _ _ => st.capTree)
      (fun _ b => st.bad || spongeTouchedCapBool st.table b)
      (by simp only [spongePhase1Handler, hi, spongeStepInv])
      fun _ => by
        unfold indiffIdealHandler
        simp only [sumHandler, indiffLazyUniformRO, simSpongeRP, spongeToROState,
          spongeToSimState, hi]
        rfl

/-- Marginalizing `spongeCoupledRun` recovers the ideal game with `simSpongeRP`. -/
theorem spongeCoupledRun_map_fst {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) :
    (spongeCoupledRun pad k padInv D).map Prod.fst =
      indiffIdealGame (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv) D := by
  unfold spongeCoupledRun spongeCoupledFrom indiffIdealGame
  rw [indiffCoupledFrom_map_fst _ fun st₁ => (spongePhase2All pad k padInv st₁.hQueries).run st₁]
  have hsim := run_interpret_simulation_fst (spongePhase1Handler k padInv)
    (indiffIdealHandler (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv))
    (spongeRelate padInv) (fun q st => ?_) D spongeCoupledInit
  · have hinit : spongeRelate (M := M) (R := R) (C := C) (k := k) padInv spongeCoupledInit =
        PMF.pure (spongeToROState fun _ => none, (simSpongeRP k padInv).init) := by
      rw [spongeRelate, spongeCoupledInit, spongeCompleteCache, List.map_nil, spongeCompleteOn,
        PMF.pure_map]
      rfl
    simpa only [indiffLazyUniformRO, spongeToROState, hinit, pmf_norm] using hsim
  · rcases q with n | (m | (x | y))
    · simp only [spongePhase1Handler, spongeRelate, indiffIdealHandler, StateT.lift, sumHandler,
        PMF.map, pmf_norm]
      exact PMF.bind_comm _ _ _
    · have h := congrArg (PMF.map fun (d, f) =>
          (d, (spongeToROState f, spongeToSimState (k := k) padInv ⟨st.table, st.capTree⟩)))
        (spongeCompleteCache_step_H st.cacheF m)
      simpa only [spongePhase1Handler, spongeStepH, spongeRelate, indiffIdealHandler,
        indiffLazyUniformRO, sumHandler, spongeToROState, pmf_norm] using h
    · exact spongePhase1_sim_fwd k padInv x st
    · exact spongePhase1_sim_inv k padInv y st

/-! ### Exact `Q² / |C|` bad-event bound for Phase 1 + Phase 2 -/

private theorem spongeUniformRC_bad_bind_le {M R C : Type} [Fintype R] [Nonempty R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C] {k : ℕ} (T : List ((R × C) × (R × C)))
    (F : R × C → SpongeCoupledState M R C k)
    (hF : ∀ y, (F y).bad = spongeTouchedCapBool T y.2) :
    ((PMF.uniformOfFintype R).bind fun yr =>
        (PMF.uniformOfFintype C).map fun yc => ((yr, yc), F (yr, yc))).toOuterMeasure
          {x | x.2.bad = true} ≤
      (2 * T.length + 1 : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  simpa using Probability.PMF.toOuterMeasure_bind_le_add (PMF.uniformOfFintype R)
    (fun yr => (PMF.uniformOfFintype C).map fun yc => ((yr, yc), F (yr, yc)))
    ∅ {x | x.2.bad = true} ((2 * T.length + 1 : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹)
    fun yr _ _ => toOuterMeasure_uniformOfFintype_touched_le (0 : C)
      (fun p : (R × C) × (R × C) => p.1.2) (fun p : (R × C) × (R × C) => p.2.2) T (yr, ·)
      (fun yc => F (yr, yc)) (fun s : SpongeCoupledState M R C k => s.bad = true)
      fun yc hy => (spongeTouchedCapBool_eq_true_iff T yc).mp (by simpa [hF (yr, yc)] using hy)

private theorem spongeFwdStep_bad_le {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (x : R × C)
    (st : SpongeCoupledState M R C k) (hs : st.bad = false) :
    (spongeCoupledFwdStep k padInv x st).toOuterMeasure {z | z.2.bad = true} ≤
      (2 * st.table.length + 1 : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  unfold spongeCoupledFwdStep
  split
  · simp [hs, PMF.toOuterMeasure_pure_apply]
  · split
    · dsimp only
      split
      · split
        · exact toOuterMeasure_uniformOfFintype_touched_le (0 : C)
            (fun p : (R × C) × (R × C) => p.1.2) (fun p : (R × C) × (R × C) => p.2.2)
            st.table (_, ·) _ (fun s : SpongeCoupledState M R C k => s.bad = true)
            fun yc hy => (spongeTouchedCapBool_eq_true_iff st.table yc).mp
              (by simpa [spongeStepFwdOnTree, hs] using hy)
        · exact spongeUniformRC_bad_bind_le st.table _ fun _ => by
            simp [spongeStepFwdDecodeMiss, hs]
      · exact spongeUniformRC_bad_bind_le st.table _ fun _ => by simp [spongeStepFwdOnTree, hs]
    · exact spongeUniformRC_bad_bind_le st.table _ fun _ => by simp [spongeStepFwdOffTree, hs]

theorem spongeFwdStep_grow {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (x : R × C)
    (st : SpongeCoupledState M R C k) (z : (R × C) × SpongeCoupledState M R C k)
    (hz : z ∈ (spongeCoupledFwdStep k padInv x st).support) :
    z.2.table.length ≤ st.table.length + 1 ∧
      (st.bad = true → z.2.bad = true) ∧
      (∀ e ∈ st.table, e ∈ z.2.table) ∧
      (x, z.1) ∈ z.2.table ∧
      (∀ e ∈ st.cacheF, e ∈ z.2.cacheF) ∧ z.2.hQueries = st.hQueries := by
  rcases spongeFwdStep_support_cases hz with
    ⟨hlu, heq⟩ | ⟨_, _, heq⟩ | ⟨_, _, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, _, _, heq⟩
  · rw [heq]
    exact ⟨Nat.le_succ _, id, fun _ h => h, List.mem_of_lookup_eq_some hlu, fun _ h => h, rfl⟩
  · rw [heq]
    exact ⟨le_rfl, fun h => by simp [h], fun _ h => List.mem_cons_of_mem _ h,
      List.mem_cons_self, fun _ h => h, rfl⟩
  · rw [heq]
    exact ⟨le_rfl, fun h => by simp [h], fun _ h => List.mem_cons_of_mem _ h,
      List.mem_cons_self, fun _ h => h, rfl⟩
  · rw [heq]
    exact ⟨le_rfl, fun h => by simp [h], fun _ h => List.mem_cons_of_mem _ h,
      List.mem_cons_self, fun _ h => List.mem_cons_of_mem _ h, rfl⟩

private theorem spongePhase2Blocks_eq_foldlM {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (cur : R × C) (bs : List R) :
    spongePhase2Blocks k padInv cur bs =
      bs.foldlM (fun acc b => spongeCoupledFwdStep k padInv (acc.1 + b, acc.2)) cur := by
  induction bs generalizing cur with
  | nil => rfl
  | cons b bs ih =>
    simp only [spongePhase2Blocks, List.foldlM_cons]
    exact congrArg (Bind.bind _) (funext ih)

theorem spongePhase2Blocks_grow {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M) (cur : R × C) (bs : List R)
    (st : SpongeCoupledState M R C k) (x : (R × C) × SpongeCoupledState M R C k)
    (hx : x ∈ ((spongePhase2Blocks k padInv cur bs).run st).support) :
    x.2.table.length ≤ st.table.length + bs.length ∧
      (st.bad = true → x.2.bad = true) ∧
      (∀ e ∈ st.table, e ∈ x.2.table) ∧
      (∀ e ∈ st.cacheF, e ∈ x.2.cacheF) ∧ x.2.hQueries = st.hQueries := by
  induction bs generalizing cur st with
  | nil =>
    supp_cases hx [spongePhase2Blocks, StateT.run_pure]
    exact ⟨by simp, id, fun _ h => h, fun _ h => h, rfl⟩
  | cons b bs ih =>
    supp_cases hx [spongePhase2Blocks, StateT.run_bind] with ⟨y, hy, hrest⟩
    obtain ⟨hl1, hb1, ht1, _, hc1, hq1⟩ := spongeFwdStep_grow k padInv (cur.1 + b, cur.2) st y hy
    obtain ⟨hl2, hb2, ht2, hc2, hq2⟩ := ih y.1 y.2 hrest
    exact ⟨by simp only [List.length_cons]; omega, fun h => hb2 (hb1 h),
      fun e he => ht2 e (ht1 e he), fun e he => hc2 e (hc1 e he), hq2.trans hq1⟩

private theorem spongePhase2All_eq_foldlM {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M) (ms : List M)
    (st : SpongeCoupledState M R C k) :
    (spongePhase2All pad k padInv ms).run st =
      (ms.foldlM (fun _ m =>
        (fun _ : R × C => ()) <$>
          spongePhase2Blocks k padInv ((0 : R), (0 : C)) (pad m ++ List.replicate k 0))
        ()).run st := by
  induction ms generalizing st with
  | nil => rfl
  | cons m ms ih =>
    simp only [spongePhase2All, List.foldlM_cons, StateT.run_bind, StateT.run_map, pmf_norm]
    exact congrArg (PMF.bind _) (funext fun p => ih p.2)

private theorem spongePhase2All_bad_le {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    (ms : List M) (st : SpongeCoupledState M R C k) (hs : st.bad = false) :
    ((spongePhase2All pad k padInv ms).run st).toOuterMeasure {z | z.2.bad = true} ≤
      ((ms.map fun m => (pad m).length + k).sum *
        (2 * st.table.length + (ms.map fun m => (pad m).length + k).sum) : ℕ) *
        (Fintype.card C : ℝ≥0∞)⁻¹ := by
  rw [spongePhase2All_eq_foldlM]
  refine Cslib.OracleComp.foldlM_toOuterMeasure_bad_quad_le
    (step := fun (_ : Unit) m => (fun _ : R × C => ()) <$>
      spongePhase2Blocks k padInv ((0 : R), (0 : C)) (pad m ++ List.replicate k 0))
    (bad := fun s => s.bad = true) (fun m => (pad m).length + k) (fun s => s.table.length)
    (Fintype.card C : ℝ≥0∞)⁻¹ (fun _ m s hs' => ?_) (fun _ m s _ x hx _ => ?_)
    ms () st (by simp [hs])
  · rw [show (((fun _ : R × C => ()) <$>
        spongePhase2Blocks k padInv (0, 0) (pad m ++ List.replicate k 0)) s) =
        ((spongePhase2Blocks k padInv (0, 0) (pad m ++ List.replicate k 0)).run s).map
          (fun x => ((), x.2)) from rfl,
      PMF.toOuterMeasure_map_apply, spongePhase2Blocks_eq_foldlM]
    have hblks := Cslib.OracleComp.foldlM_toOuterMeasure_bad_quad_le
      (fun acc b => spongeCoupledFwdStep k padInv (acc.1 + b, acc.2))
      (fun s => s.bad = true) (fun _ => 1) (fun s => s.table.length) (Fintype.card C : ℝ≥0∞)⁻¹
      (fun acc b s hs'' => by
        simpa only [Nat.one_mul] using spongeFwdStep_bad_le k padInv (acc.1 + b, acc.2) s
          (Bool.eq_false_iff.mpr hs''))
      (fun acc b s _ x hx _ => (spongeFwdStep_grow k padInv (acc.1 + b, acc.2) s x hx).1)
      (pad m ++ List.replicate k 0) (0, 0) s hs'
    simpa only [Set.preimage_ofPred_eq, List.map_const', List.sum_replicate, smul_eq_mul, mul_one,
      List.length_append, List.length_replicate] using hblks
  · change x ∈ (((spongePhase2Blocks k padInv (0, 0) (pad m ++ List.replicate k 0)).run s).map
      fun y => ((), y.2)).support at hx
    supp_cases hx with ⟨y, hy, rfl⟩
    simpa only [List.length_append, List.length_replicate] using
      (spongePhase2Blocks_grow k padInv (0, 0) _ s y hy).1

theorem spongePhase2All_mono {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    (ms : List M) (st : SpongeCoupledState M R C k) (x : Unit × SpongeCoupledState M R C k)
    (hx : x ∈ ((spongePhase2All pad k padInv ms).run st).support) :
    (st.bad = true → x.2.bad = true) ∧
      (∀ e ∈ st.table, e ∈ x.2.table) ∧
      (∀ e ∈ st.cacheF, e ∈ x.2.cacheF) ∧ x.2.hQueries = st.hQueries := by
  induction ms generalizing st with
  | nil =>
    supp_cases hx [spongePhase2All, StateT.run_pure]
    exact ⟨id, fun _ h => h, fun _ h => h, rfl⟩
  | cons m ms ih =>
    supp_cases hx [spongePhase2All, StateT.run_bind] with ⟨y, hy1, hy2⟩
    obtain ⟨_, hb1, ht1, hc1, hq1⟩ := spongePhase2Blocks_grow k padInv (0, 0) _ st y hy1
    obtain ⟨hb2, ht2, hc2, hq2⟩ := ih y.2 hy2
    exact ⟨fun h => hb2 (hb1 h), fun e he => ht2 e (ht1 e he),
      fun e he => hc2 e (hc1 e he), hq2.trans hq1⟩

/-- Exact quadratic bad-event bound `Q² / |C|` for the two-phase sponge coupling. -/
theorem spongeCoupledRun_bad_le {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (k : ℕ) (padInv : List R → Option M)
    {D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)} {Q : ℕ}
    (hQ : D.CostBounded (spongeRPCost pad k) Q) :
    (spongeCoupledRun pad k padInv D).toOuterMeasure {z | z.2.bad = true} ≤
      ((Q ^ 2 : ℕ) : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
  have h : (spongeCoupledRun pad k padInv D).toOuterMeasure {z | z.2.bad = true} ≤
      ((Q + ((spongeCoupledInit (M := M) (R := R) (C := C) (k := k)).hQueries.map
        fun m => (pad m).length + k).sum) *
        (2 * (spongeCoupledInit (M := M) (R := R) (C := C) (k := k)).table.length + Q +
          ((spongeCoupledInit (M := M) (R := R) (C := C) (k := k)).hQueries.map
            fun m => (pad m).length + k).sum) : ℕ) * (Fintype.card C : ℝ≥0∞)⁻¹ := by
    unfold spongeCoupledRun spongeCoupledFrom
    refine indiffCoupled_bad_le (fun m => (pad m).length + k) (spongePhase1Handler k padInv)
      (spongePhase2All pad k padInv) (fun s => s.bad) (fun s => s.table.length)
      (fun s => s.hQueries) (Fintype.card C : ℝ≥0∞)⁻¹ (fun _ => rfl) ?_ ?_ ?_ ?_
      (fun ms st hs => spongePhase2All_bad_le pad k padInv ms st hs) (D := D) (Q := Q) ?_
      spongeCoupledInit rfl
    · intro m st hs
      rw [spongePhase1Handler, PMF.toOuterMeasure_map_apply]
      have hpre : (fun d : Fin (k + 1) → R => (d, spongeStepH st m d)) ⁻¹'
          {z | z.2.bad = true} = ∅ := by
        ext d
        simp [spongeStepH, hs]
      rw [hpre]
      simp
    · intro m st _ y hy
      supp_cases hy [spongePhase1Handler]
      exact ⟨le_rfl, rfl⟩
    · rintro (x | y) st hs
      · exact spongeFwdStep_bad_le k padInv x st hs
      · dsimp only [spongePhase1Handler]
        cases invLookup st.table y with
        | some _ => simp [hs, PMF.toOuterMeasure_pure_apply]
        | none =>
          exact spongeUniformRC_bad_bind_le st.table (fun x => spongeStepInv st x y) fun _ => by
            simp [spongeStepInv, hs]
    · rintro (x | y) st _ z hz
      · have hg := spongeFwdStep_grow k padInv x st z hz
        exact ⟨hg.1, hg.2.2.2.2.2⟩
      · unfold spongePhase1Handler at hz
        cases hi : invLookup st.table y with
        | some _ =>
          simp only [hi] at hz
          supp_cases hz
          simp
        | none =>
          simp only [hi] at hz
          supp_cases hz
          simp [spongeStepInv]
    · convert hQ using 1
      funext q
      cases q <;> rfl
  simpa [spongeCoupledInit, sq] using h

end Cslib.Crypto
