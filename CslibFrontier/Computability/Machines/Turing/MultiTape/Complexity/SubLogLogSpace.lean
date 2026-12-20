/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Machines.Turing.MultiTape.Space
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Computability.DFA
import Cslib.Computability.Machines.Turing.MultiTape.TapeLemmas
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.ConstantSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.ConfigBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputAt
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The `o(log log n)` space gap for multi-tape Turing machines

Any finite-state nondeterministic (and hence also any deterministic) off-line multi-tape Turing
machine (`Turing.MultiTapeNTM`, with a read-only two-way input tape clamped at left and right
endmarkers, `k` two-way work tapes, and a write-only output tape) whose computation paths on every
input of length `n` visit at most `s n` work-tape cells with `s n = o(log log n)` actually uses
only a constant number of work-tape cells across all inputs
(`exists_const_runsInSpace_of_isLittleO_log_log`).
Combined with `ConstantSpace`, every language recognized by such a machine is regular
(`isRegular_of_isLittleO_log_log`).

## Proof overview

Suppose for contradiction that the space visited by `ntm` is unbounded. Given any threshold `N`,
let `S_N = sup_{m < N} s m`, pick a shortest input word `w` (necessarily of length `n ≥ N`)
admitting a computation path `p` with `S_N < p.space`, and among such paths on `w` pick one of
minimum length `T`.

1. **Extreme-cell witnesses:** on each work tape `r : Fin k`, the visited cells lie between the
   minimum and maximum visited coordinates `a_r, b_r`, realized at witness steps `W` (`|W| ≤ 2 k`).
   By discrete intermediate value (`RunPath.uIcc_workTapePos_subset_visitedByTapeHead`), any path
   visiting every `a_r` and `b_r` uses at least `p.space` cells.
2. **Bounded core multiplicity:** between consecutive witness steps, no configuration core
   `(inputPos, storage)` can repeat, otherwise excising the intervening loop produces a strictly
   shorter computation path on `w` still visiting all `a_r, b_r`. Thus each core occurs at most
   `2 k + 1` times along `p`.
3. **Crossing sequences and cut-and-paste:** since every storage along `p` fits inside
   `p.spaceUsedByTape` with total size `≤ s n`, at most `M = storageBound Symbol State k (s n)`
   storages occur, so the crossing sequence across any interior boundary `b ∈ {1, ..., n}` has
   length at most `2 (2 k + 1) M`. If `n > (2 k + 1) (M + 1) ^ (2 (2 k + 1) M)`, pigeonhole yields
   boundaries `1 ≤ i < j ≤ n` with the same crossing sequence and no witness input-head position
   between `i` and `j`. Splicing out `w[i..j)` yields a computation path on the shorter word
   `w.take i ++ w.drop j` visiting every witness storage, hence using `> S_N` space, contradicting
   minimality of `n`.
4. **Asymptotic contradiction:** therefore
   `n ≤ (2 k + 1) (M + 1) ^ (2 (2 k + 1) M) ≤ 2 ^ 2 ^ (C s n + A)`
   for arbitrarily large `n`, forcing `log (log n) ≤ C s n + A` infinitely often and contradicting
   `s n = o(log log n)`.

## Main results

* `Turing.MultiTapeNTM.exists_const_runsInSpace_of_isLittleO_log_log`: an `o(log log n)` space
  bound on a finite-state `MultiTapeNTM` collapses to a global constant space bound.
* `Turing.MultiTapeNTM.isRegular_of_isLittleO_log_log`: every language recognized by a
  finite-state `MultiTapeNTM` within space `o(log log n)` is regular.

## References

* [R. E. Stearns, J. Hartmanis, P. M. Lewis II, *Hierarchies of Memory Limited
  Computations*][StearnsHartmanisLewis1965]; text not inspected firsthand, so no theorem number or
  page is cited.
* [J. E. Hopcroft, J. D. Ullman, *Some Results on Tape-Bounded Turing
  Machines*][HopcroftUllman1969]; text not inspected firsthand, so no theorem number or page is
  cited.
* [C. S. Calude, J. Hromkovič, *Complexity: A Language-Theoretic Point of
  View*][CaludeHromkovic1997]; text not inspected firsthand, so no section or theorem number is
  cited.
-/

public section

namespace Turing

namespace MultiTapeNTM

section CoreAndLoop

variable {k : ℕ} {Symbol State : Type*} {ntm : MultiTapeNTM k Symbol State} {w : List Symbol}

/-- A single step depends only on `core` (not on the write-only output tape). -/
private lemma step_of_core_eq {c₁ c₂ d₁ : Cfg k Symbol State w}
    (hstep : ntm.Step c₁ c₂) (hcore : d₁.core = c₁.core) :
    ∃ d₂ : Cfg k Symbol State w, ntm.Step d₁ d₂ ∧ d₂.core = c₂.core := by
  rcases c₁ with ⟨q₁, i₁, wt₁, wp₁, out₁⟩
  rcases d₁ with ⟨q₁', i₁', wt₁', wp₁', out₁'⟩
  simp only [Cfg.core, Cfg.storage, Prod.mk.injEq, Storage.mk.injEq] at hcore
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hcore
  rcases q₁' with _ | q
  · rw [(step_of_halt rfl).mp hstep]
    exact ⟨_, (step_of_halt rfl).mpr rfl, rfl⟩
  · obtain ⟨action, hTr, rfl⟩ := hstep
    exact ⟨action.apply _, ⟨action, hTr, rfl⟩, rfl⟩

/-- Transport a `RunPath` to a new starting configuration with the same `core`. -/
private lemma exists_runPath_of_core_eq (q : ntm.RunPath w) (d₀ : Cfg k Symbol State w)
    (hcore : d₀.core = q.head.core) :
    ∃ q' : ntm.RunPath w, q'.head = d₀ ∧ ∃ hlen : q'.length = q.length,
      ∀ i (hi : i ≤ q.length), (q' ⟨i, by omega⟩).core = (q ⟨i, by omega⟩).core := by
  induction q using RelSeries.inductionOn' with
  | singleton c =>
    exact ⟨RelSeries.singleton _ d₀, rfl, rfl, fun i hi => by
      simp only [RelSeries.singleton_length] at hi
      obtain rfl : i = 0 := by omega
      exact hcore⟩
  | snoc q c hstep ih =>
    obtain ⟨q', hhead, hlen, hcores⟩ := ih (by simpa using hcore)
    have hlast_core : q'.last.core = q.last.core := by
      rw [RelSeries.last, RelSeries.last,
        show Fin.last q'.length = ⟨q.length, by omega⟩ from Fin.ext hlen]
      exact hcores q.length le_rfl
    obtain ⟨d', hd'_step, hd'_core⟩ := step_of_core_eq hstep hlast_core
    refine ⟨q'.snoc d' hd'_step, by rw [RelSeries.head_snoc]; exact hhead,
      by simp [hlen], fun i hi => ?_⟩
    simp only [RelSeries.snoc_length] at hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rw [show (⟨q.length + 1, by simp [hlen]⟩ : Fin ((q'.snoc d' hd'_step).length + 1)) =
          Fin.last _ from Fin.ext (by simp [hlen]),
        show (⟨q.length + 1, by simp⟩ : Fin ((q.snoc c hstep).length + 1)) = Fin.last _ from rfl]
      change (q'.snoc d' hd'_step).last.core = (q.snoc c hstep).last.core
      rw [RelSeries.last_snoc, RelSeries.last_snoc]
      exact hd'_core
    · simpa only [show (⟨i, by simp [hlen]; omega⟩ : Fin ((q'.snoc d' hd'_step).length + 1)) =
          Fin.cast (by simp) (⟨i, by omega⟩ : Fin (q'.length + 1)).castSucc from rfl,
        show (⟨i, by simp; omega⟩ : Fin ((q.snoc c hstep).length + 1)) =
          Fin.cast (by simp) (⟨i, by omega⟩ : Fin (q.length + 1)).castSucc from rfl,
        RelSeries.snoc_cast_castSucc] using hcores i (Nat.lt_succ_iff.mp hlt)

/-- Replacing the tail of a computation path after a repeated `core` yields a strictly shorter
computation path that still visits the storage of every configuration outside `(t₁, t₂)`. -/
private lemma excise_loop (p : ntm.ComputationPath w) {t₁ t₂ : Fin (p.length + 1)}
    (hlt : t₁ < t₂) (hcore : (p.toRunPath t₁).core = (p.toRunPath t₂).core) :
    ∃ q : ntm.ComputationPath w, q.length < p.length ∧
      ∀ t : Fin (p.length + 1), t ≤ t₁ ∨ t₂ ≤ t →
        ∃ u : Fin (q.length + 1), (q.toRunPath u).storage = (p.toRunPath t).storage := by
  let pref : ntm.RunPath w := p.toRunPath.take t₁
  let suf : ntm.RunPath w := p.toRunPath.drop t₂
  obtain ⟨suf', hsuf'_head, hsuf'_len, hsuf'_cores⟩ :=
    exists_runPath_of_core_eq suf pref.last (by simpa [pref, suf] using hcore)
  let r : ntm.RunPath w := pref.smash suf' hsuf'_head.symm
  refine ⟨⟨r, by simpa [r, pref] using p.head_eq⟩,
    by simp only [r, pref, suf, RelSeries.smash_length, hsuf'_len, RelSeries.take_length,
      RelSeries.drop_length]; omega, fun t ht => ?_⟩
  rcases ht with hle | hge
  · exact ⟨(⟨t.val, by simp [pref]; omega⟩ : Fin (pref.length + 1)).castLE (by simp [r]), by
      dsimp only [r]
      rw [RelSeries.smash_castLE]
      rfl⟩
  · have hoff : t.val - t₂.val ≤ suf.length := by simp [suf]; omega
    let v : Fin (suf'.length + 1) := ⟨t.val - t₂.val, by omega⟩
    refine ⟨Fin.natAdd pref.length v, ?_⟩
    change (r (Fin.natAdd pref.length v)).storage = _
    dsimp only [r, RelSeries.smash]
    rw [Fin.addCases_right]
    exact (congrArg Prod.snd (hsuf'_cores (t.val - t₂.val) hoff)).trans
      (congrArg Cfg.storage (congrArg p.toRunPath (Fin.ext (by dsimp only; omega))))

/-- If a run path visits both `a` and `b` on tape `r`, it visits every coordinate in `[a, b]`. -/
private lemma Icc_subset_visitedByTapeHead (p : ntm.RunPath w) (r : Fin k) {a b : ℤ}
    (ha : a ∈ p.visitedByTapeHead r) (hb : b ∈ p.visitedByTapeHead r) :
    Finset.Icc a b ⊆ p.visitedByTapeHead r := by
  obtain ⟨t₁, -, ht₁⟩ := Finset.mem_image.mp ha
  obtain ⟨t₂, -, ht₂⟩ := Finset.mem_image.mp hb
  intro z hz
  have hz' : z ∈ Finset.uIcc ((p t₁).workTapePos r) ((p t₂).workTapePos r) := by
    rw [ht₁, ht₂, Finset.mem_uIcc]
    rw [Finset.mem_Icc] at hz
    exact ⟨(min_le_left a b).trans hz.1, hz.2.trans (le_max_right a b)⟩
  clear ht₁ ht₂ ha hb hz
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · exact this t₂ t₁ (by rwa [Finset.uIcc_comm]) (le_of_not_ge hle)
  let sub : ntm.RunPath w := (p.drop t₁).take ⟨t₂.val - t₁.val, by simp; omega⟩
  have hlast : sub.last = p t₂ := by
    simp only [sub, RelSeries.last_take]
    exact congrArg p (Fin.ext (by dsimp only; omega))
  obtain ⟨s, -, hs⟩ := Finset.mem_image.mp
    (sub.uIcc_workTapePos_subset_visitedByTapeHead r (by simpa [sub, hlast] using hz'))
  have hsub_len : sub.length = t₂.val - t₁.val := by simp [sub]
  exact Finset.mem_image.mpr
    ⟨⟨s.val + t₁.val, by have := s.isLt; have := t₂.isLt; omega⟩, Finset.mem_univ _, hs⟩

/-- Any run path visiting both endpoints of the visited interval on every tape of `p` uses at least
as much space as `p`. -/
private lemma space_le_of_visits_extremes {w' : List Symbol}
    (p : ntm.RunPath w) (q : ntm.RunPath w')
    (hvis : ∀ r : Fin k,
      (p.visitedByTapeHead r).min' ⟨(p 0).workTapePos r,
          Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩ ∈ q.visitedByTapeHead r ∧
      (p.visitedByTapeHead r).max' ⟨(p 0).workTapePos r,
          Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩ ∈ q.visitedByTapeHead r) :
    p.space ≤ q.space :=
  Finset.sum_le_sum fun r _ => Finset.card_le_card <|
    Finset.Subset.trans
      (fun _ hz => Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hz, Finset.le_max' _ _ hz⟩)
      (Icc_subset_visitedByTapeHead q r (hvis r).1 (hvis r).2)

end CoreAndLoop

/-! ### Left and right path transport across a cut -/

section Transport

variable {k : ℕ} {Symbol State : Type*} {ntm : MultiTapeNTM k Symbol State}

private lemma signType_cast_cases (d : SignType) :
    (d.cast : ℤ) = -1 ∨ (d.cast : ℤ) = 0 ∨ (d.cast : ℤ) = 1 := by
  cases d <;> simp

private lemma inputPos_step_abs_sub_le {w : List Symbol} {c₁ c₂ : Cfg k Symbol State w}
    (hstep : ntm.Step c₁ c₂) :
    c₂.inputPos.val ≤ c₁.inputPos.val + 1 ∧ c₁.inputPos.val ≤ c₂.inputPos.val + 1 := by
  rcases hq : c₁.state with _ | q
  · rw [(step_of_halt hq).mp hstep]; omega
  · simp only [Step, hq] at hstep
    obtain ⟨action, -, rfl⟩ := hstep
    have := val_moveInputPos_eq c₁.inputPos action.inputTape
    have := signType_cast_cases action.inputTape
    have := c₁.inputPos.isLt
    simp only [Action.apply_inputPos]; omega

/-- Extend `q` on `w.take i ++ w.drop j` by a left-side (`isLeft = true`, `inputPos ≤ i`, shift `0`)
or right-side (`isLeft = false`, `j + 1 ≤ inputPos`, shift `j - i`) segment of `p`. -/
private lemma extend_cut_segment {w : List Symbol} {i j : ℕ} (isLeft : Bool)
    (hij : i ≤ j) (hj : j ≤ w.length)
    (p : ntm.RunPath w) (q : ntm.ComputationPath (w.take i ++ w.drop j))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length)
    (hside : ∀ t, a ≤ t → ∀ ht : t < b,
      if isLeft then (p ⟨t, by omega⟩).inputPos.val ≤ i else j + 1 ≤ (p ⟨t, by omega⟩).inputPos.val)
    (ha_pos : q.last.inputPos.val = (p ⟨a, by omega⟩).inputPos.val - (if isLeft then 0 else j - i))
    (ha_st : (p ⟨a, by omega⟩).storage = q.last.storage) :
    ∃ q' : ntm.ComputationPath (w.take i ++ w.drop j),
      q'.last.inputPos.val = (p ⟨b, by omega⟩).inputPos.val - (if isLeft then 0 else j - i) ∧
      q'.last.storage = (p ⟨b, by omega⟩).storage ∧
      (∀ st, (∃ v : Fin (q.length + 1), (q.toRunPath v).storage = st) →
        ∃ v' : Fin (q'.length + 1), (q'.toRunPath v').storage = st) ∧
      (∀ t, a ≤ t → ∀ ht : t ≤ b,
        ∃ v' : Fin (q'.length + 1), (q'.toRunPath v').storage = (p ⟨t, by omega⟩).storage) := by
  let δ := if isLeft then 0 else j - i
  have hlen_take : (w.take i).length = i := List.length_take_of_le (hij.trans hj)
  have hw' : (w.take i ++ w.drop j).length = i + (w.length - j) := by simp [hlen_take]
  induction b, hab using Nat.le_induction with
  | base =>
    refine ⟨q, ha_pos, ha_st.symm, fun _ h => h, fun t ht₁ ht₂ => ?_⟩
    obtain rfl : t = a := by omega
    exact ⟨Fin.last _, ha_st.symm⟩
  | succ b hab ih =>
    obtain ⟨q₁, hlast_pos, hlast_st, hold, hvis⟩ :=
      ih (by omega) (fun t ht₁ ht₂ => hside t ht₁ (by omega)) ha_pos ha_st
    set c₁ := p ⟨b, by omega⟩
    have hc₁ : if isLeft then c₁.inputPos.val ≤ i else j + 1 ≤ c₁.inputPos.val :=
      hside b hab (Nat.lt_succ_self b)
    obtain ⟨c', hstep_q, hc'_pos, hc'_st⟩ : ∃ c' : Cfg k Symbol State (w.take i ++ w.drop j),
        ntm.Step q₁.last c' ∧
        c'.inputPos.val = (p ⟨b + 1, by omega⟩).inputPos.val - δ ∧
        c'.storage = (p ⟨b + 1, by omega⟩).storage := by
      have hpstep : ntm.Step c₁ (p ⟨b + 1, by omega⟩) := p.step ⟨b, by omega⟩
      obtain ⟨hq₁_s, hwt, hwp⟩ := Storage.mk.inj hlast_st
      rcases hq : c₁.state with _ | st
      · rw [(step_of_halt hq).mp hpstep]
        exact ⟨q₁.last, (step_of_halt (hq₁_s.trans hq)).mpr rfl, hlast_pos, hlast_st⟩
      · simp only [Step, hq] at hpstep
        obtain ⟨action, hTr, heq⟩ := hpstep
        have hsym : q₁.last.inputSymbol = c₁.inputSymbol := by
          rw [Cfg.inputSymbol_eq_inputAt, Cfg.inputSymbol_eq_inputAt, hlast_pos, inputAt, inputAt]
          cases isLeft
          · simp only [Bool.false_eq_true, ↓reduceIte] at hc₁ ⊢
            split_ifs <;> try omega
            rw [List.getElem?_append_right (by omega), hlen_take, List.getElem?_drop,
              show j + (c₁.inputPos.val - (j - i) - 1 - i) = c₁.inputPos.val - 1 by omega]
          · simp only [↓reduceIte, Nat.sub_zero] at hc₁ ⊢
            split_ifs
            · rfl
            · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt (by omega)]
        have hwsym : q₁.last.workTapeSymbols = c₁.workTapeSymbols :=
          funext fun r => by simp only [Cfg.workTapeSymbols, hwt, hwp]
        have hmv : (moveInputPos q₁.last.inputPos action.inputTape).val =
            (moveInputPos c₁.inputPos action.inputTape).val - δ := by
          have hv₁ := val_moveInputPos_eq q₁.last.inputPos action.inputTape
          have hv₂ := val_moveInputPos_eq c₁.inputPos action.inputTape
          have hlt := c₁.inputPos.isLt
          cases isLeft <;> simp only [δ, Bool.false_eq_true, ↓reduceIte] at hc₁ hlast_pos ⊢ <;>
            rcases signType_cast_cases action.inputTape with hm | hm | hm <;>
            simp only [hm] at hv₁ hv₂ <;> omega
        refine ⟨action.apply q₁.last, ?_, ?_, ?_⟩
        · simp only [Step, hq₁_s.trans hq]
          exact ⟨action, hsym ▸ hwsym ▸ hTr, rfl⟩
        · rw [heq, Action.apply_inputPos, Action.apply_inputPos, hmv]
        · rw [heq]
          simp only [Cfg.storage, Action.apply, hwt, hwp]
    let q' : ntm.ComputationPath (w.take i ++ w.drop j) :=
      ⟨q₁.toRunPath.snoc c' hstep_q, by rw [RelSeries.head_snoc]; exact q₁.head_eq⟩
    have hq'_last : q'.last = c' := RelSeries.last_snoc _ _ hstep_q
    have hsnoc : ∀ {st}, (∃ v : Fin (q₁.length + 1), (q₁.toRunPath v).storage = st) →
        ∃ v' : Fin (q'.length + 1), (q'.toRunPath v').storage = st := fun ⟨v, hv⟩ =>
      ⟨Fin.cast (by simp [q']) v.castSucc, by
        simpa only [q', RelSeries.snoc_cast_castSucc] using hv⟩
    refine ⟨q', hq'_last.symm ▸ hc'_pos, hq'_last.symm ▸ hc'_st,
      fun _ h => hsnoc (hold _ h), fun t ht₁ ht₂ => ?_⟩
    rcases eq_or_lt_of_le ht₂ with rfl | ht_lt
    · exact ⟨Fin.last _, (congrArg Cfg.storage hq'_last).trans hc'_st⟩
    · exact hsnoc (hvis t ht₁ (by omega))

end Transport

/-! ### Crossing sequences and cut-and-paste -/

section Crossings

variable {k : ℕ} {Symbol State : Type*} {ntm : MultiTapeNTM k Symbol State} {w : List Symbol}

/-- Step `t` crosses boundary `b` (between `inputPos = b` and `inputPos = b + 1`). -/
private def isCrossing (p : ntm.RunPath w) (b : ℕ) (t : Fin p.length) : Bool :=
  decide ((p t.castSucc).inputPos.val ≤ b) != decide ((p t.succ).inputPos.val ≤ b)

/-- Sorted list of step indices at which `p` crosses boundary `b`. -/
private def crossingTimes (p : ntm.RunPath w) (b : ℕ) : List (Fin p.length) :=
  (List.finRange p.length).filter (isCrossing p b)

/-- Post-crossing storages at boundary `b` along `p`. -/
private def crossingSeq (p : ntm.RunPath w) (b : ℕ) : List (Storage Symbol State k) :=
  (crossingTimes p b).map fun t => (p t.succ).storage

/-- Start index of the `r`-th inter-crossing interval of `τ`. -/
private def crossingStartIdx {n : ℕ} (τ : List (Fin n)) (r : ℕ) : ℕ :=
  if h : 0 < r ∧ r - 1 < τ.length then (τ[r - 1]'h.2).val + 1 else 0

/-- End index (inclusive of the crossing target) of the `r`-th inter-crossing interval of `τ`. -/
private def crossingEndIdx {n : ℕ} (τ : List (Fin n)) (r : ℕ) : ℕ :=
  if h : r < τ.length then (τ[r]'h).val + 1 else n

private lemma crossingStartIdx_pos {n : ℕ} (τ : List (Fin n)) {r : ℕ} (hr : r ≤ τ.length)
    (h0 : 0 < r) : crossingStartIdx τ r = (τ[r - 1]'(by omega)).val + 1 :=
  dite_eq_left ⟨h0, by omega⟩

private lemma crossingEndIdx_lt {n : ℕ} (τ : List (Fin n)) {r : ℕ} (hlt : r < τ.length) :
    crossingEndIdx τ r = (τ[r]'hlt).val + 1 :=
  dite_eq_left hlt

private lemma crossingEndIdx_le {n : ℕ} (τ : List (Fin n)) (r : ℕ) :
    crossingEndIdx τ r ≤ n := by
  dsimp only [crossingEndIdx]
  split_ifs with h
  · exact (τ[r]'h).isLt
  · exact le_rfl

private lemma crossingStartIdx_le_endIdx {n : ℕ} {τ : List (Fin n)} (hpw : τ.Pairwise (· < ·))
    (r : ℕ) : crossingStartIdx τ r ≤ crossingEndIdx τ r := by
  dsimp only [crossingStartIdx, crossingEndIdx]
  split_ifs with h0 hlt
  · exact Nat.le_succ_of_le (List.pairwise_iff_getElem.mp hpw (r - 1) r h0.2 hlt (by omega))
  · exact (τ[r - 1]'h0.2).isLt
  · exact Nat.zero_le _
  · exact Nat.zero_le _

private lemma le_crossingEndIdx {n : ℕ} (τ : List (Fin n)) (s : ℕ) (u : Fin (n + 1))
    (hhi : ∀ hlt : s < τ.length, u.val ≤ (τ[s]'hlt).val) : u.val ≤ crossingEndIdx τ s := by
  dsimp only [crossingEndIdx]
  split_ifs with hlt
  · exact Nat.le_succ_of_le (hhi hlt)
  · exact Nat.le_of_lt_succ u.isLt

/-- A crossing of boundary `b` moves between `b` and `b + 1`. -/
private lemma crossing_endpoints (p : ntm.RunPath w) (b : ℕ) {t : Fin p.length}
    (hcr : isCrossing p b t = true) :
    ((p t.castSucc).inputPos.val = b ∧ (p t.succ).inputPos.val = b + 1) ∨
    ((p t.castSucc).inputPos.val = b + 1 ∧ (p t.succ).inputPos.val = b) := by
  have := inputPos_step_abs_sub_le (p.step t)
  simp only [isCrossing] at hcr
  grind

private lemma crossingTimes_pairwise (p : ntm.RunPath w) (b : ℕ) :
    (crossingTimes p b).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange p.length).filter _

private lemma mem_crossingTimes_iff (p : ntm.RunPath w) (b : ℕ) (t : Fin p.length) :
    t ∈ crossingTimes p b ↔ isCrossing p b t = true := by
  simp [crossingTimes]

/-- Between two step indices with no crossing of `b`, the head stays on the same side of `b`. -/
private lemma side_const_of_no_crossing (p : ntm.RunPath w) (b : ℕ)
    {u v : ℕ} (huv : u ≤ v) (hv : v ≤ p.length)
    (hno : ∀ t : Fin p.length, u ≤ t.val → t.val < v → isCrossing p b t = false) :
    (p ⟨u, by omega⟩).inputPos.val ≤ b ↔ (p ⟨v, by omega⟩).inputPos.val ≤ b := by
  induction v, huv using Nat.le_induction with
  | base => rfl
  | succ v huv ih =>
    have hstep := hno ⟨v, by omega⟩ (by simp; omega) (by simp)
    simp only [isCrossing, bne_eq_false_iff_eq, decide_eq_decide] at hstep
    exact (ih (by omega) fun t h1 h2 => hno t h1 (by omega)).trans hstep

/-- There is no crossing of `b` strictly between consecutive entries of `crossingTimes p b`. -/
private lemma no_crossing_between (p : ntm.RunPath w) (b : ℕ) (r : ℕ)
    (hr : r ≤ (crossingTimes p b).length) (t : Fin p.length)
    (hlo : ∀ h0 : 0 < r, ((crossingTimes p b)[r - 1]'(by omega)).val < t.val)
    (hhi : ∀ hlt : r < (crossingTimes p b).length, t.val < ((crossingTimes p b)[r]'hlt).val) :
    isCrossing p b t = false := by
  by_contra hne
  obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem
    ((mem_crossingTimes_iff p b t).mpr (Bool.eq_true_of_not_eq_false hne))
  have hpw := List.pairwise_iff_getElem.mp (crossingTimes_pairwise p b)
  have hmono : ∀ a c (ha : a < (crossingTimes p b).length) (hc : c < (crossingTimes p b).length),
      a ≤ c → ((crossingTimes p b)[a]'ha).val ≤ ((crossingTimes p b)[c]'hc).val :=
    fun a c ha hc h => h.eq_or_lt.elim (fun h => by subst h; rfl) (fun h => (hpw a c ha hc h).le)
  rcases lt_or_ge idx r with hlt | hge
  · have := hlo (by omega); have := hmono idx (r - 1) hidx_lt (by omega) (by omega); omega
  · have := hhi (by omega); have := hmono r idx (by omega) hidx_lt hge; omega

/-- Parity characterization of the sides of `b` between crossings along a computation path
starting on the left (`1 ≤ b`). -/
private lemma crossing_side_parity (p : ntm.ComputationPath w) {b : ℕ} (hb : 1 ≤ b) :
    ∀ r ≤ (crossingTimes p.toRunPath b).length,
      (∀ u : ℕ, crossingStartIdx (crossingTimes p.toRunPath b) r ≤ u →
        (∀ hlt : r < (crossingTimes p.toRunPath b).length,
          u ≤ ((crossingTimes p.toRunPath b)[r]'hlt).val) →
        ∀ hu : u ≤ p.length,
        ((p.toRunPath ⟨u, by omega⟩).inputPos.val ≤ b ↔ r % 2 = 0)) ∧
      (∀ hlt : r < (crossingTimes p.toRunPath b).length,
        (p.toRunPath ((crossingTimes p.toRunPath b)[r]'hlt).succ).inputPos.val =
          if r % 2 = 0 then b + 1 else b) := by
  set τ := crossingTimes p.toRunPath b
  have hpw := List.pairwise_iff_getElem.mp (crossingTimes_pairwise p.toRunPath b)
  have hstart_lt (r : ℕ) : crossingStartIdx τ r < p.length + 1 := Nat.lt_succ_of_le
    ((crossingStartIdx_le_endIdx (crossingTimes_pairwise _ _) r).trans (crossingEndIdx_le τ r))
  have hstep (r : ℕ) (hr : r ≤ τ.length)
      (hstart : (p.toRunPath ⟨crossingStartIdx τ r, hstart_lt r⟩).inputPos.val ≤ b ↔ r % 2 = 0) :
      (∀ u, crossingStartIdx τ r ≤ u → (∀ hlt : r < τ.length, u ≤ (τ[r]'hlt).val) →
        ∀ hu : u ≤ p.length, ((p.toRunPath ⟨u, by omega⟩).inputPos.val ≤ b ↔ r % 2 = 0)) ∧
      (∀ hlt : r < τ.length,
        (p.toRunPath (τ[r]'hlt).succ).inputPos.val = if r % 2 = 0 then b + 1 else b) := by
    have hside (u : ℕ) (hlo : crossingStartIdx τ r ≤ u)
        (hhi : ∀ hlt : r < τ.length, u ≤ (τ[r]'hlt).val)
        (hu : u ≤ p.length) : (p.toRunPath ⟨u, by omega⟩).inputPos.val ≤ b ↔ r % 2 = 0 :=
      (side_const_of_no_crossing p.toRunPath b hlo hu fun t ht₁ ht₂ =>
        no_crossing_between p.toRunPath b r hr t
          (fun h0 => Nat.lt_of_succ_le (by rwa [crossingStartIdx_pos τ hr h0] at ht₁))
          (fun hlt => lt_of_lt_of_le ht₂ (hhi hlt))).symm.trans hstart
    refine ⟨hside, fun hlt => ?_⟩
    have hlo_t : crossingStartIdx τ r ≤ (τ[r]'hlt).val := by
      dsimp only [crossingStartIdx]
      split_ifs with h0
      · exact hpw (r - 1) r h0.2 hlt (by omega)
      · exact Nat.zero_le _
    have hle : (p.toRunPath (τ[r]'hlt).castSucc).inputPos.val ≤ b ↔ r % 2 = 0 :=
      hside (τ[r]'hlt).val hlo_t (fun _ => le_rfl) (by omega)
    rcases crossing_endpoints p.toRunPath b
        ((mem_crossingTimes_iff _ _ _).mp (List.getElem_mem hlt)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      split_ifs with hpar
    · exact h2
    · exact absurd (hle.mp (by omega)) hpar
    · exact absurd (hle.mpr hpar) (by omega)
    · exact h2
  intro r
  induction r with
  | zero =>
    exact fun hr => hstep 0 hr (by
      simpa [show p.toRunPath ⟨crossingStartIdx τ 0, hstart_lt 0⟩ = ntm.initCfg w from p.head_eq,
        initCfg, Cfg.init] using hb)
  | succ r ih =>
    intro hr
    refine hstep (r + 1) hr ?_
    rw [show (⟨crossingStartIdx τ (r + 1), hstart_lt (r + 1)⟩ : Fin (p.length + 1)) =
        (τ[r]'(by omega)).succ from Fin.ext (crossingStartIdx_pos τ hr (Nat.succ_pos r)),
      (ih (by omega)).2 (by omega)]
    split_ifs <;> omega

/-- Every index `u` falls into one of the `m + 1` inter-crossing intervals. -/
private lemma exists_interval_of_le (p : ntm.RunPath w) (b : ℕ) (u : ℕ) :
    ∃ r ≤ (crossingTimes p b).length,
      crossingStartIdx (crossingTimes p b) r ≤ u ∧
      (∀ hlt : r < (crossingTimes p b).length, u ≤ ((crossingTimes p b)[r]'hlt).val) := by
  classical
  set τ := crossingTimes p b
  have hex : ∃ r, r ≤ τ.length ∧ ∀ hlt : r < τ.length, u ≤ (τ[r]'hlt).val :=
    ⟨τ.length, le_rfl, fun hlt => absurd hlt (lt_irrefl _)⟩
  obtain ⟨hr_le, hr_hi⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hr_le, ?_, hr_hi⟩
  dsimp only [crossingStartIdx]
  split_ifs with h0
  · by_contra hlt
    exact Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      ⟨by omega, fun _ => by omega⟩
  · exact Nat.zero_le u

/-- **Cut-and-paste for `MultiTapeNTM` computation paths.**
If boundaries `1 ≤ i < j ≤ w.length` have the exact same crossing sequence along `p`, then
deleting `w[i..j)` produces a valid computation path `q` on `w.take i ++ w.drop j` that visits the
storage of every configuration of `p` strictly to the left of `i` (`inputPos ≤ i`) or strictly to
the right of `j` (`j + 1 ≤ inputPos`). -/
private lemma cut_and_paste (p : ntm.ComputationPath w) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ w.length)
    (hcs : crossingSeq p.toRunPath i = crossingSeq p.toRunPath j) :
    ∃ q : ntm.ComputationPath (w.take i ++ w.drop j),
      ∀ u : Fin (p.length + 1),
        (p.toRunPath u).inputPos.val ≤ i ∨ j + 1 ≤ (p.toRunPath u).inputPos.val →
        ∃ v : Fin (q.length + 1), (q.toRunPath v).storage = (p.toRunPath u).storage := by
  let B : Bool → ℕ := fun b => cond b i j
  let ev (s : ℕ) : Bool := decide (s % 2 = 0)
  let τ (s : ℕ) : List (Fin p.length) := crossingTimes p.toRunPath (B (ev s))
  have hB (b : Bool) : 1 ≤ B b := by
    cases b <;> simp only [B, Bool.cond_false, Bool.cond_true] <;> omega
  set m := (crossingTimes p.toRunPath i).length
  have hlen_eq : m = (crossingTimes p.toRunPath j).length := by
    simpa [m, crossingSeq] using congrArg List.length hcs
  have hτ_len (s : ℕ) : (τ s).length = m := by
    dsimp only [τ, B]
    cases ev s <;> simp [m, hlen_eq]
  have hstart_lt (s : ℕ) : crossingStartIdx (τ s) s < p.length + 1 := Nat.lt_succ_of_le
    ((crossingStartIdx_le_endIdx (crossingTimes_pairwise _ _) s).trans (crossingEndIdx_le _ _))
  have hst_bd (s r : ℕ) (hr : r < m) :
      (p.toRunPath ((τ s)[r]'(hτ_len s ▸ hr)).succ).storage =
      (p.toRunPath ((crossingTimes p.toRunPath i)[r]'hr).succ).storage := by
    rcases h : ev s with _ | _
    · simpa [τ, B, h, crossingSeq, List.getElem?_eq_getElem hr,
        List.getElem?_eq_getElem (hlen_eq ▸ hr)] using (congrArg (·[r]?) hcs).symm
    · simp [τ, B, h]
  have hprefix : ∀ r ≤ m + 1,
      ∃ q : ntm.ComputationPath (w.take i ++ w.drop j),
        (r ≤ m →
          q.last.inputPos.val = (p.toRunPath ⟨crossingStartIdx (τ r) r, hstart_lt r⟩).inputPos.val -
            (if ev r then 0 else j - i) ∧
          (p.toRunPath ⟨crossingStartIdx (τ r) r, hstart_lt r⟩).storage = q.last.storage) ∧
        (∀ s < r, ∀ u : Fin (p.length + 1),
          crossingStartIdx (τ s) s ≤ u.val → u.val ≤ crossingEndIdx (τ s) s →
          ∃ v : Fin (q.length + 1), (q.toRunPath v).storage = (p.toRunPath u).storage) := by
    intro r
    induction r with
    | zero =>
      refine fun _ => ⟨⟨RelSeries.singleton _ (ntm.initCfg _), rfl⟩, fun _ => ?_,
        fun _ hs => absurd hs (Nat.not_lt_zero _)⟩
      have h0 : p.toRunPath ⟨crossingStartIdx (τ 0) 0, hstart_lt 0⟩ = ntm.initCfg w := p.head_eq
      exact ⟨by simp [h0, ev, initCfg, Cfg.init], by simp [h0]; rfl⟩
    | succ r ih =>
      intro hr
      obtain ⟨q, hq_match, hvis⟩ := ih (Nat.le_of_succ_le hr)
      have hr_le : r ≤ m := Nat.le_of_succ_le_succ hr
      set a := crossingStartIdx (τ r) r
      set b := crossingEndIdx (τ r) r
      have hb : b ≤ p.length := crossingEndIdx_le (τ r) r
      have hside : ∀ t, a ≤ t → ∀ ht : t < b,
          if ev r then (p.toRunPath ⟨t, by omega⟩).inputPos.val ≤ i
          else j + 1 ≤ (p.toRunPath ⟨t, by omega⟩).inputPos.val := fun t ht₁ ht₂ => by
        have hs := (crossing_side_parity p (hB (ev r)) r (hτ_len r ▸ hr_le)).1 t ht₁
          (fun hlt => Nat.le_of_lt_succ (by rwa [show b = _ from crossingEndIdx_lt _ hlt] at ht₂))
          (by omega)
        grind
      obtain ⟨q', hq'_pos, hq'_st, hq'_old, hq'_new⟩ :=
        extend_cut_segment (ev r) hij.le hj p.toRunPath q
          (crossingStartIdx_le_endIdx (crossingTimes_pairwise _ _) r) hb
          hside (hq_match hr_le).1 (hq_match hr_le).2
      refine ⟨q', fun hr1 => ?_, fun s hs u hu₁ hu₂ => ?_⟩
      · have hfin_b : (⟨b, by omega⟩ : Fin (p.length + 1)) = ((τ r)[r]'(hτ_len r ▸ hr1)).succ :=
          Fin.ext (crossingEndIdx_lt _ (hτ_len r ▸ hr1))
        have hfin_s :
            (⟨crossingStartIdx (τ (r + 1)) (r + 1), hstart_lt (r + 1)⟩ : Fin (p.length + 1)) =
            ((τ (r + 1))[r]'(hτ_len (r + 1) ▸ hr1)).succ :=
          Fin.ext (crossingStartIdx_pos _ (hτ_len (r + 1) ▸ hr1) (Nat.succ_pos r))
        refine ⟨?_, by rw [hq'_st, hfin_b, hfin_s, hst_bd r r hr1, hst_bd (r + 1) r hr1]⟩
        rw [hq'_pos, hfin_b, hfin_s,
          (crossing_side_parity p (hB (ev r)) r (hτ_len r ▸ hr_le)).2 (hτ_len r ▸ hr1),
          (crossing_side_parity p (hB (ev (r + 1))) r (hτ_len (r + 1) ▸ hr_le)).2
            (hτ_len (r + 1) ▸ hr1)]
        grind
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl | hlt
        · exact hq'_new u.val hu₁ hu₂
        · exact hq'_old _ (hvis s hlt u hu₁ hu₂)
  obtain ⟨q, -, hvis⟩ := hprefix (m + 1) le_rfl
  refine ⟨q, fun u hu => ?_⟩
  have hvisit (b : Bool)
      (hb : cond b ((p.toRunPath u).inputPos.val ≤ i) (¬ (p.toRunPath u).inputPos.val ≤ j)) :
      ∃ v : Fin (q.length + 1), (q.toRunPath v).storage = (p.toRunPath u).storage := by
    obtain ⟨s, hs_le, hs_lo, hs_hi⟩ := exists_interval_of_le p.toRunPath (B b) u.val
    have hspar : ev s = b := by
      have hs := (crossing_side_parity p (hB b) s hs_le).1 u.val hs_lo hs_hi
        (Nat.le_of_lt_succ u.isLt)
      cases b
      · exact decide_eq_false (mt hs.mpr hb)
      · exact decide_eq_true (hs.mp hb)
    exact hvis s (Nat.lt_succ_of_le (by cases b <;> simpa [B, m, hlen_eq] using hs_le)) u
      (by simpa [τ, hspar] using hs_lo) (by simpa [τ, hspar] using le_crossingEndIdx _ s u hs_hi)
  rcases hu with hu | hu
  · exact hvisit true hu
  · exact hvisit false (Nat.not_le_of_gt hu)

end Crossings

/-! ### Quantitative length bound on minimal space-exceeding words -/

section LengthBound

/-- Two monotone filters on a finset with equal cardinality coincide. -/
private lemma filter_eq_of_card_eq {α : Type*} {S : Finset α}
    {P Q : α → Prop} [DecidablePred P] [DecidablePred Q]
    (himp : ∀ x ∈ S, P x → Q x) (hcard : (S.filter P).card = (S.filter Q).card) :
    S.filter P = S.filter Q :=
  Finset.eq_of_subset_of_card_le (fun x hx => by simp_all) hcard.symm.le

/-- Any run path has at most `2 * k` extreme-cell witness steps whose visited storages force any
other run path visiting them to use at least as much space. -/
private lemma exists_extreme_witness_set {k : ℕ} {Symbol State : Type*}
    {ntm : MultiTapeNTM k Symbol State} {w : List Symbol} (p : ntm.RunPath w) :
    ∃ W : Finset (Fin (p.length + 1)), W.card ≤ 2 * k ∧
      ∀ {w' : List Symbol} (q : ntm.RunPath w'),
        (∀ τ ∈ W, ∃ u : Fin (q.length + 1), (q u).storage = (p τ).storage) →
        p.space ≤ q.space := by
  classical
  have hne : ∀ r : Fin k, (p.visitedByTapeHead r).Nonempty := fun r =>
    ⟨(p 0).workTapePos r, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  let tMin (r : Fin k) := (Finset.mem_image.mp (Finset.min'_mem _ (hne r))).choose
  let tMax (r : Fin k) := (Finset.mem_image.mp (Finset.max'_mem _ (hne r))).choose
  refine ⟨Finset.univ.image tMin ∪ Finset.univ.image tMax,
    ((Finset.card_union_le _ _).trans
      (add_le_add Finset.card_image_le Finset.card_image_le)).trans_eq (by simp [two_mul]),
    fun q hvis => ?_⟩
  · refine space_le_of_visits_extremes p q fun r => ⟨?_, ?_⟩
    · obtain ⟨u, hu⟩ := hvis (tMin r)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _,
        (congrFun (congrArg Storage.workTapePos hu) r).trans
          (Finset.mem_image.mp (Finset.min'_mem _ (hne r))).choose_spec.2⟩
    · obtain ⟨u, hu⟩ := hvis (tMax r)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _,
        (congrFun (congrArg Storage.workTapePos hu) r).trans
          (Finset.mem_image.mp (Finset.max'_mem _ (hne r))).choose_spec.2⟩

/-- Along a shortest computation path exceeding space `S`, every boundary is crossed at most
`2 * (2 * k + 1) * |BoundedStorage|` times (otherwise a repeated core between witness steps could
be excised). -/
private lemma crossingTimes_length_le_of_minimal {k : ℕ} {Symbol State : Type*}
    [Fintype Symbol] [Fintype State]
    {ntm : MultiTapeNTM k Symbol State} {S : ℕ} {w : List Symbol}
    (p : ntm.ComputationPath w) (hp_gt : S < p.space)
    (hp_min : ∀ q : ntm.ComputationPath w, S < q.space → p.length ≤ q.length)
    {W : Finset (Fin (p.length + 1))} (hW_card : W.card ≤ 2 * k)
    (hW_space : ∀ (q : ntm.RunPath w),
      (∀ τ ∈ W, ∃ u : Fin (q.length + 1), (q u).storage = (p.toRunPath τ).storage) →
      p.space ≤ q.space) (b : ℕ) :
    (crossingTimes p.toRunPath b).length ≤
      2 * (2 * k + 1) * Fintype.card (BoundedStorage Symbol State p.spaceUsedByTape) := by
  classical
  set B_p := BoundedStorage Symbol State p.spaceUsedByTape
  let tag (t : Fin p.length) : Bool × Fin (2 * k + 1) × B_p :=
    (decide ((p.toRunPath t.succ).inputPos.val = b),
      ⟨(W.filter (· < t.succ)).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans hW_card)⟩,
      (p.toRunPath t.succ).storage.toBounded p.spaceUsedByTape)
  have hinj : ∀ t₁ ∈ crossingTimes p.toRunPath b, ∀ t₂ ∈ crossingTimes p.toRunPath b,
      tag t₁ = tag t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ htag
    by_contra hne
    wlog hlt : t₁ < t₂ generalizing t₁ t₂
    · exact this t₂ ht₂ t₁ ht₁ htag.symm (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    simp only [tag, Prod.mk.injEq, Fin.ext_iff] at htag
    obtain ⟨hside_eq, hcard_eq, hst_eq⟩ := htag
    have hst := Storage.toBounded_injOn p.spaceUsedByTape (p.storage_fitsIn_at t₁.succ)
      (p.storage_fitsIn_at t₂.succ) hst_eq
    have hpos : (p.toRunPath t₁.succ).inputPos = (p.toRunPath t₂.succ).inputPos :=
      Fin.ext (by
        rcases crossing_endpoints p.toRunPath b ((mem_crossingTimes_iff _ _ _).mp ht₁)
          with ⟨_, ha⟩ | ⟨_, ha⟩ <;>
          rcases crossing_endpoints p.toRunPath b ((mem_crossingTimes_iff _ _ _).mp ht₂)
            with ⟨_, hb⟩ | ⟨_, hb⟩ <;> simp_all)
    have heq_f := filter_eq_of_card_eq
      (fun _ _ h => lt_trans h (Fin.succ_lt_succ_iff.mpr hlt)) hcard_eq
    obtain ⟨q, hq_len, hq_vis⟩ :=
      excise_loop p (Fin.succ_lt_succ_iff.mpr hlt) (Prod.ext hpos hst)
    have hq_sp : p.space ≤ q.space := hW_space q.toRunPath fun τ hτ => hq_vis τ <| by
      by_cases hτ_lt : τ < t₂.succ
      · have hmem : τ ∈ W.filter (· < t₁.succ) := heq_f ▸ Finset.mem_filter.mpr ⟨hτ, hτ_lt⟩
        exact Or.inl (le_of_lt (Finset.mem_filter.mp hmem).2)
      · exact Or.inr (le_of_not_gt hτ_lt)
    exact absurd (hp_min q (lt_of_lt_of_le hp_gt hq_sp)) (not_le_of_gt hq_len)
  have hcard : (crossingTimes p.toRunPath b).toFinset.card ≤
      Fintype.card (Bool × Fin (2 * k + 1) × B_p) :=
    (Finset.card_image_of_injOn fun a ha b' hb' h =>
      hinj a (List.mem_toFinset.mp ha) b' (List.mem_toFinset.mp hb') h).symm.trans_le
        (Finset.card_le_univ _)
  have hnodup : (crossingTimes p.toRunPath b).Nodup := (List.nodup_finRange p.length).filter _
  rw [List.toFinset_card_of_nodup hnodup, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin, ← mul_assoc] at hcard
  exact hcard

/-- Double-exponential upper bound on the length of a shortest word exceeding space `S`:
`w.length ≤ (2 k + 1) * (M + 1) ^ (2 * (2 k + 1) * M)` where
`M = storageBound Symbol State k (s w.length)`. -/
private lemma minimal_word_length_le {k : ℕ} {Symbol State : Type*}
    [Fintype Symbol] [Fintype State]
    {ntm : MultiTapeNTM k Symbol State} {s : ℕ → ℕ}
    (hSpace : ∀ w : List Symbol, ntm.RunsInSpace w (s w.length))
    {S : ℕ} {w : List Symbol} (p : ntm.ComputationPath w) (hp_gt : S < p.space)
    (hw_min : ∀ w' : List Symbol, w'.length < w.length →
      ∀ q : ntm.ComputationPath w', q.space ≤ S)
    (hp_min : ∀ q : ntm.ComputationPath w, S < q.space → p.length ≤ q.length) :
    w.length ≤ (2 * k + 1) *
      (storageBound Symbol State k (s w.length) + 1) ^
        (2 * (2 * k + 1) * storageBound Symbol State k (s w.length)) := by
  classical
  set M := storageBound Symbol State k (s w.length)
  set B_p := BoundedStorage Symbol State p.spaceUsedByTape
  have hcard_B : Fintype.card B_p ≤ M := card_boundedStorage_le (hSpace w p)
  obtain ⟨W, hW_card, hW_space⟩ := exists_extreme_witness_set p.toRunPath
  set Lmax := 2 * (2 * k + 1) * M
  have hcross_len (b : ℕ) : (crossingTimes p.toRunPath b).length ≤ Lmax :=
    (crossingTimes_length_le_of_minimal p hp_gt hp_min hW_card (fun q => hW_space q) b).trans
      (Nat.mul_le_mul_left _ hcard_B)
  by_contra hgt
  push Not at hgt
  let F : Finset ℕ := W.image fun τ => (p.toRunPath τ).inputPos.val
  let key (idx : Fin w.length) : Fin (2 * k + 1) × (Fin Lmax → Option B_p) :=
    (⟨(F.filter (· ≤ idx.val + 1)).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hW_card))⟩,
      fun pos => ((crossingSeq p.toRunPath (idx.val + 1))[pos.val]?).map
        (fun st => st.toBounded p.spaceUsedByTape))
  have hcard_lt : Fintype.card (Fin (2 * k + 1) × (Fin Lmax → Option B_p)) <
      Fintype.card (Fin w.length) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_option]
    exact lt_of_le_of_lt (by gcongr) hgt
  obtain ⟨idx₁, idx₂, hne, hkey⟩ := Fintype.exists_ne_map_eq_of_card_lt key hcard_lt
  wlog hlt : idx₁ < idx₂ generalizing idx₁ idx₂
  · exact this idx₂ idx₁ hne.symm hkey.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  set i := idx₁.val + 1
  set j := idx₂.val + 1
  have hcs_eq : crossingSeq p.toRunPath i = crossingSeq p.toRunPath j := by
    have hfits (b : ℕ) : ∀ st ∈ crossingSeq p.toRunPath b, st.FitsIn p.spaceUsedByTape := by
      rintro _ hmem
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hmem
      exact p.storage_fitsIn_at t.succ
    refine List.ext_getElem? fun pos => ?_
    by_cases hpos : pos < Lmax
    · have hb_r : Option.map (fun st => st.toBounded p.spaceUsedByTape)
          (crossingSeq p.toRunPath i)[pos]? =
          Option.map (fun st => st.toBounded p.spaceUsedByTape)
            (crossingSeq p.toRunPath j)[pos]? := congrFun (congrArg Prod.snd hkey) ⟨pos, hpos⟩
      rcases h1 : (crossingSeq p.toRunPath i)[pos]? with _ | a <;>
        rcases h2 : (crossingSeq p.toRunPath j)[pos]? with _ | b
      · rfl
      · simp [h1, h2] at hb_r
      · simp [h1, h2] at hb_r
      · simp only [h1, h2, Option.map_some, Option.some.injEq] at hb_r
        exact congrArg some (Storage.toBounded_injOn p.spaceUsedByTape
          (hfits i a (List.mem_of_getElem? h1)) (hfits j b (List.mem_of_getElem? h2)) hb_r)
    · have hlen_cs (b : ℕ) : (crossingSeq p.toRunPath b).length ≤ Lmax :=
        (List.length_map _).trans_le (hcross_len b)
      rw [List.getElem?_eq_none ((hlen_cs i).trans (not_lt.mp hpos)),
        List.getElem?_eq_none ((hlen_cs j).trans (not_lt.mp hpos))]
  have hF_eq : F.filter (· ≤ i) = F.filter (· ≤ j) :=
    filter_eq_of_card_eq (fun _ _ h => h.trans (by omega)) (congrArg (fun x => x.1.val) hkey)
  obtain ⟨q, hq_vis⟩ := cut_and_paste p (by omega) (by omega) (by omega) hcs_eq
  have hq_sp : p.space ≤ q.space := hW_space q.toRunPath fun τ hτ => hq_vis τ <| by
    by_cases hle_j : (p.toRunPath τ).inputPos.val ≤ j
    · have hmem : (p.toRunPath τ).inputPos.val ∈ F.filter (· ≤ i) :=
        hF_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hτ, hle_j⟩
      exact Or.inl (Finset.mem_filter.mp hmem).2
    · exact Or.inr (by omega)
  have hlen_lt : (w.take i ++ w.drop j).length < w.length := by grind
  exact absurd (hw_min (w.take i ++ w.drop j) hlen_lt q) (not_le_of_gt (lt_of_lt_of_le hp_gt hq_sp))

/-- Elementary double-exponential upper bound on `(2 k + 1) * (M + 1) ^ (2 * (2 k + 1) * M)`. -/
private lemma exists_double_exp_bound (Symbol State : Type*) [Fintype Symbol] [Fintype State]
    (k : ℕ) :
    ∃ C A : ℕ, 1 ≤ C ∧ ∀ s : ℕ,
      (2 * k + 1) *
        (storageBound Symbol State k s + 1) ^
          (2 * (2 * k + 1) * storageBound Symbol State k s) ≤
        2 ^ (2 ^ (C * s + A)) := by
  set K := 2 * k + 1
  set B := storageBoundBase Symbol State k + 1
  set E := max 1 (storageBoundExp Symbol k)
  refine ⟨2 * E, 2 * B + 2 * K + 1, by omega, fun s => ?_⟩
  set M := storageBound Symbol State k s
  have hM1 : M + 1 ≤ 2 ^ (E * s + B) :=
    calc M + 1
        ≤ B * 2 ^ (storageBoundExp Symbol k * s) := by
          have := storageBound_le_base_mul_pow (Symbol := Symbol) (State := State) (k := k) s
          have : 1 ≤ 2 ^ (storageBoundExp Symbol k * s) := Nat.one_le_two_pow
          dsimp only [B]; nlinarith
      _ ≤ 2 ^ B * 2 ^ (E * s) := Nat.mul_le_mul Nat.lt_two_pow_self.le
          (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right s (le_max_right _ _)))
      _ = 2 ^ (E * s + B) := by rw [← pow_add, Nat.add_comm]
  calc K * (M + 1) ^ (2 * K * M)
      ≤ 2 ^ K * (2 ^ (E * s + B)) ^ (2 * K * M) := by gcongr; exact Nat.lt_two_pow_self.le
    _ = 2 ^ (K + (E * s + B) * (2 * K * M)) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ ((E * s + B + 1) * (2 * K * (M + 1))) :=
        Nat.pow_le_pow_right (by norm_num) (by
          have : (E * s + B + 1) * (2 * K * (M + 1)) =
              (E * s + B) * (2 * K * M) + (E * s + B) * (2 * K) + 2 * K * M + 2 * K := by ring
          omega)
    _ ≤ 2 ^ (2 ^ (E * s + B + 1) * (2 ^ (2 * K) * 2 ^ (E * s + B))) :=
        Nat.pow_le_pow_right (by norm_num)
          (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul Nat.lt_two_pow_self.le hM1))
    _ = 2 ^ (2 ^ (2 * E * s + (2 * B + 2 * K + 1))) := by
        rw [← pow_add, ← pow_add]
        congr 2; ring

/-- Taking `Real.log` twice on `n ≤ 2 ^ (2 ^ m)` yields `Real.log (Real.log n) ≤ m` for `n ≥ 16`. -/
private lemma log_log_le_of_le_two_pow_two_pow {n m : ℕ} (hn : 16 ≤ n)
    (h : n ≤ 2 ^ (2 ^ m)) : Real.log (Real.log (n : ℝ)) ≤ (m : ℝ) := by
  have hlog2 : Real.log 2 ≤ 1 := (lt_trans Real.log_two_lt_d9 (by norm_num)).le
  have hstep : ∀ {x : ℝ} {k : ℕ}, 0 < x → x ≤ (2 : ℝ) ^ k → Real.log x ≤ k := fun {x k} hx hxk =>
    calc Real.log x ≤ Real.log ((2 : ℝ) ^ k) := Real.log_le_log hx hxk
      _ = (k : ℝ) * Real.log 2 := Real.log_pow 2 k
      _ ≤ (k : ℝ) * 1 := by gcongr
      _ = k := mul_one _
  have h2 := hstep (by positivity : (0 : ℝ) < n) (by exact_mod_cast h : (n : ℝ) ≤ (2 : ℝ) ^ (2 ^ m))
  push_cast at h2
  exact hstep (Real.log_pos (by exact_mod_cast (show 1 < n by omega))) h2

/-- `Real.log (Real.log n)` tends to `+∞` along `Filter.atTop`. -/
private lemma tendsto_log_log_atTop :
    Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- **Sub-`log log n` space collapses to constant space.**
If every computation path of a finite-state `MultiTapeNTM` on every input of length `n` visits at
most `s n` work-tape cells, where `s n = o(log log n)`, then there is a global constant `B` such
that every computation path on every input visits at most `B` work-tape cells. -/
theorem exists_const_runsInSpace_of_isLittleO_log_log {k : ℕ} {Symbol State : Type*}
    [Finite Symbol] [Finite State]
    {ntm : MultiTapeNTM k Symbol State} {s : ℕ → ℕ}
    (hSpace : ∀ w : List Symbol, ntm.RunsInSpace w (s w.length))
    (hs : (fun n : ℕ => (s n : ℝ)) =o[Filter.atTop] (fun n : ℕ => Real.log (Real.log (n : ℝ)))) :
    ∃ B : ℕ, ∀ w : List Symbol, ntm.RunsInSpace w B := by
  classical
  have : Fintype Symbol := Fintype.ofFinite Symbol
  have : Fintype State := Fintype.ofFinite State
  by_contra hUnbdd
  push Not at hUnbdd
  obtain ⟨C, A, hC_pos, hExp⟩ := exists_double_exp_bound Symbol State k
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((hs.bound (show (0 : ℝ) < 1 / (4 * C : ℝ) by positivity)).and
      (tendsto_log_log_atTop.eventually_ge_atTop (max 1 (2 * (A : ℝ)))))
  let N := max 16 N₀
  let S := (Finset.range N).sup s
  have hexLen :
      ∃ m : ℕ, ∃ w : List Symbol, w.length = m ∧ ∃ p : ntm.ComputationPath w, S < p.space := by
    obtain ⟨w, hw⟩ := hUnbdd S
    simp only [RunsInSpace, not_forall, not_le] at hw
    obtain ⟨p, hp⟩ := hw
    exact ⟨w.length, w, rfl, p, hp⟩
  let n := Nat.find hexLen
  obtain ⟨w, hw_len, p₀, hp₀_gt⟩ := Nat.find_spec hexLen
  have hn_ge : N ≤ n := by
    by_contra hlt
    exact absurd (hSpace w p₀)
      (not_le_of_gt (lt_of_le_of_lt (Finset.le_sup (Finset.mem_range.mpr (by omega))) hp₀_gt))
  have hw_min : ∀ w' : List Symbol, w'.length < w.length →
      ∀ q : ntm.ComputationPath w', q.space ≤ S := fun w' hw' q => by
    by_contra hgt
    exact Nat.find_min hexLen (show w'.length < n by omega) ⟨w', rfl, q, lt_of_not_ge hgt⟩
  have hexPath : ∃ L : ℕ, ∃ p : ntm.ComputationPath w, p.length = L ∧ S < p.space :=
    ⟨p₀.length, p₀, rfl, hp₀_gt⟩
  obtain ⟨p, hp_len, hp_gt⟩ := Nat.find_spec hexPath
  have hlen_le : n ≤ 2 ^ (2 ^ (C * s n + A)) := by
    simpa only [n, ← hw_len] using
      (minimal_word_length_le hSpace p hp_gt hw_min
        (fun q hq => hp_len ▸ Nat.find_min' hexPath ⟨q, rfl, hq⟩)).trans (hExp (s w.length))
  have hll_le : Real.log (Real.log (n : ℝ)) ≤ ((C * s n + A : ℕ) : ℝ) :=
    log_log_le_of_le_two_pow_two_pow (le_trans (le_max_left 16 N₀) hn_ge) hlen_le
  have ⟨hbd, hll_ge⟩ := hN₀ n (le_trans (le_max_right 16 N₀) hn_ge)
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) :=
    lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hll_ge)
  have hA_le : 2 * (A : ℝ) ≤ Real.log (Real.log (n : ℝ)) := le_trans (le_max_right _ _) hll_ge
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hll_pos.le] at hbd
  have hCs_le : (C : ℝ) * (s n : ℝ) ≤ Real.log (Real.log (n : ℝ)) / 4 := by
    have := mul_le_mul_of_nonneg_left hbd (show (0 : ℝ) ≤ C by positivity)
    have hC_ne : (C : ℝ) ≠ 0 := by positivity
    field_simp [hC_ne] at this
    linarith
  cast_linarith

/-- **Stearns–Hartmanis–Lewis / Hopcroft–Ullman `o(log log n)` space gap.**
Any language recognized by a finite-state `MultiTapeNTM` within work-tape space `o(log log n)`
(accepting by halting with output `[yes]`) is regular. -/
theorem isRegular_of_isLittleO_log_log {k : ℕ} {Symbol State : Type*}
    [Finite Symbol] [Finite State]
    {ntm : MultiTapeNTM k Symbol State} {s : ℕ → ℕ} {yes : Symbol} {L : Language Symbol}
    (hSpace : ∀ w : List Symbol, ntm.RunsInSpace w (s w.length))
    (hs : (fun n : ℕ => (s n : ℝ)) =o[Filter.atTop] (fun n : ℕ => Real.log (Real.log (n : ℝ))))
    (hAcc : ∀ w : List Symbol,
      w ∈ L ↔ ∃ p : ntm.ComputationPath w, p.last.Halted ∧ p.last.output = [yes]) :
    L.IsRegular := by
  obtain ⟨B, hB⟩ := exists_const_runsInSpace_of_isLittleO_log_log hSpace hs
  exact isRegular_of_constSpace hB hAcc

end LengthBound

end MultiTapeNTM

end Turing
