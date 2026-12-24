/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Matching.Blossom.State

/-!
# Alternating-Forest Root Paths and LCA Decomposition

This module implements deterministic root-path tracing (`rootPath`) and longest common prefix /
LCA splitting (`splitCommonPrefix`) for Edmonds' weighted blossom algorithm ([Edmonds1965];
[KorteVygen2018], Chapter 11).

This is part of Milestone 3 (`#20970`) toward Edmonds' polynomial-time weighted blossom algorithm
and polynomial-time Christofides `3/2`-approximation for metric TSP.

## Main definitions

* `Cslib.Algorithms.Lean.Matching.splitCommonPrefix`: split two lists into their longest common
  prefix and remainders with distinct leading elements.
* `Cslib.Algorithms.Lean.Matching.PhaseState.rootPath`: trace ancestor indices from an exposed root
  down to a forest entry.
* `Cslib.Algorithms.Lean.Matching.PhaseState.RootPathSpec`: alternating-path invariant along a
  root path.

## Main results

* `Cslib.Algorithms.Lean.Matching.splitCommonPrefix_spec`: specification of `splitCommonPrefix`.
* `Cslib.Algorithms.Lean.Matching.PhaseState.rootPath_outer_spec`: every `outer` entry has a
  valid odd-length alternating `RootPathSpec` ending at itself.
* `Cslib.Algorithms.Lean.Matching.PhaseState.rootPath_disjoint_of_ne_head`: root paths from
  distinct roots are disjoint.
* `Cslib.Algorithms.Lean.Matching.PhaseState.lca_spec`: two distinct `outer` entries sharing a
  root split into a non-empty odd-length common prefix ending at an `outer` LCA and disjoint
  even-length suffixes that, together with a closing edge between the two `outer` entries, form an
  odd cycle.

## References

* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][Edmonds1965]
* [B. Korte, J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2018],
  Chapter 11.
-/

public section

namespace Cslib.Algorithms.Lean.Matching

open Cslib.Algorithms.Lean.VertexCover

variable {n : ℕ}

/-! ### Longest common prefix splitting -/

/-- Split two lists into `(commonPrefix, rem₁, rem₂)` where `rem₁` and `rem₂` do not start with
the same element. -/
@[expose] def splitCommonPrefix {α : Type*} [DecidableEq α] :
    List α → List α → List α × List α × List α
  | a :: l₁, b :: l₂ =>
      if a = b then
        let (c, r₁, r₂) := splitCommonPrefix l₁ l₂
        (a :: c, r₁, r₂)
      else ([], a :: l₁, b :: l₂)
  | l₁, l₂ => ([], l₁, l₂)

theorem splitCommonPrefix_spec {α : Type*} [DecidableEq α] (l₁ l₂ : List α) :
    let (common, rem₁, rem₂) := splitCommonPrefix l₁ l₂
    common ++ rem₁ = l₁ ∧ common ++ rem₂ = l₂ ∧
    (∀ a t₁ b t₂, rem₁ = a :: t₁ → rem₂ = b :: t₂ → a ≠ b) := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ <;> simp [splitCommonPrefix]
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp [splitCommonPrefix]
    | cons b l₂ =>
      simp only [splitCommonPrefix]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        obtain ⟨h1, h2, hne⟩ := ih l₂
        exact ⟨by simp [h1], by simp [h2], hne⟩
      · simp only [hab, ↓reduceIte]
        refine ⟨rfl, rfl, fun a' _ b' _ ha hb => ?_⟩
        cases ha
        cases hb
        exact hab

namespace PhaseState

/-! ### Ancestor tracing and root paths -/

/-- Trace strict ancestor indices of `entries[i]` back to its exposed root, returning a strictly
decreasing list `[i, p₁, …, root]`. -/
private def ancestorsOf (entries : List (ForestEntry n)) (i : ℕ) : List ℕ :=
  if hi : i < entries.length then
    match entries[i].parentEdge with
    | none => [i]
    | some (u, _) =>
        let j := entries.findIdx fun fe => decide (u ∈ fe.blossom.verts)
        if _hj : j < i then i :: ancestorsOf entries j
        else [i]
  else []
termination_by i

/-- Root-to-node ancestor path `[root, …, i]` of `entries[i]`. -/
def rootPath (entries : List (ForestEntry n)) (i : ℕ) : List ℕ :=
  (ancestorsOf entries i).reverse

/-- Specification of a valid alternating root path `p` in `st`. -/
structure RootPathSpec (st : PhaseState n) (δ : Fin n → Fin n → ℕ)
    (hv : st.Valid δ) (p : List ℕ) : Prop where
  /-- Path is non-empty. -/
  nonempty : p ≠ []
  /-- All indices lie in bounds. -/
  lt_len : ∀ k ∈ p, k < st.entries.length
  /-- Indices are strictly increasing along `p`. -/
  increasing : p.Pairwise (· < ·)
  /-- First entry is an exposed `outer` root. -/
  root_outer : ∀ h : 0 < p.length,
    (st.entries[p[0]]'(lt_len _ (List.getElem_mem h))).label = .outer
  /-- First entry has no parent edge. -/
  root_none : ∀ h : 0 < p.length,
    (st.entries[p[0]]'(lt_len _ (List.getElem_mem h))).parentEdge = none
  /-- Even positions are `outer`. -/
  label_even : ∀ (t : ℕ) (ht : t < p.length), t % 2 = 0 →
    (st.entries[p[t]]'(lt_len _ (List.getElem_mem ht))).label = .outer
  /-- Odd positions are `inner`. -/
  label_odd : ∀ (t : ℕ) (ht : t < p.length), t % 2 = 1 →
    (st.entries[p[t]]'(lt_len _ (List.getElem_mem ht))).label = .inner
  /-- Even-to-odd steps are tight tree edges into the `inner` child. -/
  inner_step : ∀ (t : ℕ) (ht : t + 1 < p.length), t % 2 = 0 →
    ∃ e, (st.entries[p[t + 1]]'(lt_len _ (List.getElem_mem ht))).parentEdge = some e ∧
      e.1 ∈ (st.entries[p[t]]'(lt_len _ (List.getElem_mem (by omega)))).blossom.verts ∧
      e.2 ∈ (st.entries[p[t + 1]]'(lt_len _ (List.getElem_mem ht))).blossom.verts ∧
      (st.toDualState.toOddSetDual hv.isPart).edgeDual e = 2 * (δ e.1 e.2 : ℤ)
  /-- Odd-to-even steps are external matching edges between bases. -/
  outer_step : ∀ (t : ℕ) (ht : t + 1 < p.length), t % 2 = 1 →
    (st.entries[p[t + 1]]'(lt_len _ (List.getElem_mem ht))).parentEdge =
      some ((st.entries[p[t]]'(lt_len _ (List.getElem_mem (by omega)))).blossom.base,
            (st.entries[p[t + 1]]'(lt_len _ (List.getElem_mem ht))).blossom.base) ∧
    PairMatched st.extMatch
      (st.entries[p[t]]'(lt_len _ (List.getElem_mem (by omega)))).blossom.base
      (st.entries[p[t + 1]]'(lt_len _ (List.getElem_mem ht))).blossom.base
  /-- Every prefix ending at `p[t]` equals `rootPath st.entries p[t]`. -/
  prefix_det : ∀ (t : ℕ) (ht : t < p.length), p.take (t + 1) = rootPath st.entries p[t]

private theorem findIdx_verts_eq {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {j : ℕ} (hj : j < st.entries.length) {u : Fin n}
    (hu : u ∈ st.entries[j].blossom.verts) :
    (st.entries.findIdx fun fe => decide (u ∈ fe.blossom.verts)) = j := by
  have hex : ∃ fe ∈ st.entries, decide (u ∈ fe.blossom.verts) = true :=
    ⟨st.entries[j], List.getElem_mem hj, decide_eq_true hu⟩
  have hlt : (st.entries.findIdx fun fe => decide (u ∈ fe.blossom.verts)) < st.entries.length :=
    List.findIdx_lt_length_of_exists hex
  have hmem :
      u ∈ st.entries[st.entries.findIdx fun fe => decide (u ∈ fe.blossom.verts)].blossom.verts :=
    of_decide_eq_true (List.findIdx_getElem (w := hlt))
  exact hv.unique_entry_idx hlt hj hmem hu

/-- For a root entry (`parentEdge = none`), `rootPath` is the singleton `[i]`. -/
theorem rootPath_eq_singleton_of_none {entries : List (ForestEntry n)} {i : ℕ}
    (hi : i < entries.length) (hpar : entries[i].parentEdge = none) :
    rootPath entries i = [i] := by
  simp [rootPath, ancestorsOf, hi, hpar]

/-- For a non-root entry `i` in a valid state whose parent edge `(u, v)` has `u` in an earlier
entry `j < i`, `rootPath` appends `i` to the parent's root path. -/
theorem rootPath_eq_append_singleton_of_parent {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {i j : ℕ} (hi : i < st.entries.length) (hj_lt : j < i)
    {u v : Fin n} (hpar : st.entries[i].parentEdge = some (u, v))
    (hu : u ∈ st.entries[j].blossom.verts) :
    rootPath st.entries i = rootPath st.entries j ++ [i] := by
  have hfind : (st.entries.findIdx fun fe => decide (u ∈ fe.blossom.verts)) = j :=
    findIdx_verts_eq hv (by omega) hu
  rw [rootPath, ancestorsOf]
  simp only [hi, hpar, hfind, hj_lt, ↓reduceDIte, List.reverse_cons]
  rfl

private theorem rootPathSpec_append_singleton {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {i j : ℕ} (hi : i < st.entries.length) (hj_lt : j < i)
    (hrp_eq : rootPath st.entries i = rootPath st.entries j ++ [i])
    (hspec_j : RootPathSpec st δ hv (rootPath st.entries j))
    (hlast_j : (rootPath st.entries j).getLast? = some j)
    (hlabel_even : (rootPath st.entries j).length % 2 = 0 → st.entries[i].label = .outer)
    (hlabel_odd : (rootPath st.entries j).length % 2 = 1 → st.entries[i].label = .inner)
    (hinner_last : ((rootPath st.entries j).length - 1) % 2 = 0 →
      ∃ e, st.entries[i].parentEdge = some e ∧
        e.1 ∈ st.entries[j].blossom.verts ∧ e.2 ∈ st.entries[i].blossom.verts ∧
        (st.toDualState.toOddSetDual hv.isPart).edgeDual e = 2 * (δ e.1 e.2 : ℤ))
    (houter_last : ((rootPath st.entries j).length - 1) % 2 = 1 →
      st.entries[i].parentEdge = some (st.entries[j].blossom.base, st.entries[i].blossom.base) ∧
      PairMatched st.extMatch st.entries[j].blossom.base st.entries[i].blossom.base) :
    RootPathSpec st δ hv (rootPath st.entries i) := by
  have hj_pos : 0 < (rootPath st.entries j).length :=
    List.length_pos_of_ne_nil hspec_j.nonempty
  have hj_last : (rootPath st.entries j)[(rootPath st.entries j).length - 1]'(by omega) = j := by
    have h := List.getLast?_eq_some_getLast hspec_j.nonempty
    rw [hlast_j] at h
    simpa [List.getLast_eq_getElem] using (Option.some.inj h).symm
  have hlt_all : ∀ k ∈ rootPath st.entries j ++ [i], k < st.entries.length := by
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact hspec_j.lt_len k hk
    · exact List.mem_singleton.mp hk ▸ hi
  have hinc_all : (rootPath st.entries j ++ [i]).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨hspec_j.increasing, by simp, fun a ha b hb => ?_⟩
    rw [List.mem_singleton.mp hb]
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp ha
    by_cases hlast : t = (rootPath st.entries j).length - 1
    · subst hlast
      rw [hj_last]
      exact hj_lt
    · have hlt_t := List.pairwise_iff_getElem.mp hspec_j.increasing t
        ((rootPath st.entries j).length - 1) ht (by omega) (by omega)
      rw [hj_last] at hlt_t
      omega
  rw [hrp_eq]
  refine ⟨by simp, hlt_all, hinc_all,
    fun _ => by simp only [List.getElem_append_left hj_pos]; exact hspec_j.root_outer hj_pos,
    fun _ => by simp only [List.getElem_append_left hj_pos]; exact hspec_j.root_none hj_pos,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht hev
    by_cases hlt_t : t < (rootPath st.entries j).length
    · simp only [List.getElem_append_left hlt_t]
      exact hspec_j.label_even t hlt_t hev
    · have ht_eq : t = (rootPath st.entries j).length := by simp at ht; omega
      subst ht_eq
      simpa using hlabel_even hev
  · intro t ht hodd
    by_cases hlt_t : t < (rootPath st.entries j).length
    · simp only [List.getElem_append_left hlt_t]
      exact hspec_j.label_odd t hlt_t hodd
    · have ht_eq : t = (rootPath st.entries j).length := by simp at ht; omega
      subst ht_eq
      simpa using hlabel_odd hodd
  · intro t ht hev
    by_cases hlt_t : t + 1 < (rootPath st.entries j).length
    · simp only [List.getElem_append_left hlt_t,
        List.getElem_append_left (by omega : t < (rootPath st.entries j).length)]
      exact hspec_j.inner_step t hlt_t hev
    · have ht_eq : t = (rootPath st.entries j).length - 1 := by simp at ht; omega
      have hget_t : (rootPath st.entries j)[t]'(by omega) = j := by simpa [ht_eq] using hj_last
      simp only [List.getElem_append_left (by omega : t < (rootPath st.entries j).length),
        List.getElem_append_right (by omega : (rootPath st.entries j).length ≤ t + 1),
        show t + 1 - (rootPath st.entries j).length = 0 by omega, List.getElem_singleton, hget_t]
      exact hinner_last (ht_eq ▸ hev)
  · intro t ht hodd
    by_cases hlt_t : t + 1 < (rootPath st.entries j).length
    · simp only [List.getElem_append_left hlt_t,
        List.getElem_append_left (by omega : t < (rootPath st.entries j).length)]
      exact hspec_j.outer_step t hlt_t hodd
    · have ht_eq : t = (rootPath st.entries j).length - 1 := by simp at ht; omega
      have hget_t : (rootPath st.entries j)[t]'(by omega) = j := by simpa [ht_eq] using hj_last
      simp only [List.getElem_append_left (by omega : t < (rootPath st.entries j).length),
        List.getElem_append_right (by omega : (rootPath st.entries j).length ≤ t + 1),
        show t + 1 - (rootPath st.entries j).length = 0 by omega, List.getElem_singleton, hget_t]
      exact houter_last (ht_eq ▸ hodd)
  · intro t ht
    by_cases hlt_t : t < (rootPath st.entries j).length
    · rw [List.take_append_of_le_length (by omega), List.getElem_append_left hlt_t]
      exact hspec_j.prefix_det t hlt_t
    · have ht_eq : t = (rootPath st.entries j).length := by simp at ht; omega
      subst ht_eq
      rw [List.take_of_length_le (by simp), List.getElem_append_right le_rfl]
      simp [hrp_eq]

private theorem rootPath_spec_aux {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) :
    ∀ (i : ℕ) (hi : i < st.entries.length), st.entries[i].label ≠ .free →
      RootPathSpec st δ hv (rootPath st.entries i) ∧
      (rootPath st.entries i).getLast? = some i ∧
      ((st.entries[i].label = .outer → (rootPath st.entries i).length % 2 = 1) ∧
       (st.entries[i].label = .inner → (rootPath st.entries i).length % 2 = 0))
  | i, hi, hnf => by
    cases hlbl : st.entries[i].label with
    | free => exact absurd hlbl hnf
    | outer =>
      cases hpar : st.entries[i].parentEdge with
      | none =>
        have hrp : rootPath st.entries i = [i] := rootPath_eq_singleton_of_none hi hpar
        rw [hrp]
        refine ⟨⟨by simp, by simpa using hi, by simp,
          fun _ => by simpa using hlbl,
          fun _ => by simpa using hpar,
          fun t ht _ => by
            have ht0 : t = 0 := by simp at ht; omega
            subst ht0
            simpa using hlbl,
          fun t ht hodd => by simp at ht; omega,
          fun t ht _ => by simp at ht,
          fun t ht _ => by simp at ht,
          fun t ht => by
            have ht0 : t = 0 := by simp at ht; omega
            subst ht0
            simpa using hrp.symm⟩,
          rfl, ⟨fun _ => rfl, fun h => by cases h⟩⟩
      | some p =>
        obtain ⟨j, hj_lt, hj_in, hp_eq, hpm⟩ := hv.outerChildSpec i hi hlbl p hpar
        rcases p with ⟨pu, pv⟩
        have hrp_eq : rootPath st.entries i = rootPath st.entries j ++ [i] :=
          rootPath_eq_append_singleton_of_parent hv hi hj_lt hpar
            ((Prod.mk.inj hp_eq).1 ▸ Blossom.base_mem_verts _)
        obtain ⟨hspec_j, hlast_j, _, hj_even_len⟩ :=
          rootPath_spec_aux hv j (by omega) (by simp [hj_in])
        have hj_ev : (rootPath st.entries j).length % 2 = 0 := hj_even_len hj_in
        have hj_pos := List.length_pos_of_ne_nil hspec_j.nonempty
        refine ⟨rootPathSpec_append_singleton hv hi hj_lt hrp_eq hspec_j hlast_j
            (fun _ => hlbl) (fun h => by omega) (fun h => by omega)
            (fun _ => ⟨hp_eq ▸ hpar, (Prod.mk.inj hp_eq).1 ▸ (Prod.mk.inj hp_eq).2 ▸ hpm⟩),
          by rw [hrp_eq]; simp, ⟨fun _ => by rw [hrp_eq]; simp; omega, fun h => by cases h⟩⟩
    | inner =>
      obtain ⟨⟨p, hpar, j, hj_lt, hj_out, hp1, hp2, htp⟩, _⟩ := hv.innerSpec i hi hlbl
      rcases p with ⟨pu, pv⟩
      have hrp_eq : rootPath st.entries i = rootPath st.entries j ++ [i] :=
        rootPath_eq_append_singleton_of_parent hv hi hj_lt hpar hp1
      obtain ⟨hspec_j, hlast_j, hj_odd_len, _⟩ :=
        rootPath_spec_aux hv j (by omega) (by simp [hj_out])
      have hj_odd : (rootPath st.entries j).length % 2 = 1 := hj_odd_len hj_out
      have hj_pos := List.length_pos_of_ne_nil hspec_j.nonempty
      refine ⟨rootPathSpec_append_singleton hv hi hj_lt hrp_eq hspec_j hlast_j
          (fun h => by omega) (fun _ => hlbl) (fun _ => ⟨(pu, pv), hpar, hp1, hp2, htp⟩)
          (fun h => by omega),
        by rw [hrp_eq]; simp,
        ⟨(fun h => by cases h), (fun _ => by rw [hrp_eq]; simp; omega)⟩⟩
termination_by i => i

/-- Every `outer` entry has a valid odd-length alternating root path ending at itself. -/
theorem rootPath_outer_spec {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {i : ℕ} (hi : i < st.entries.length)
    (houter : st.entries[i].label = .outer) :
    RootPathSpec st δ hv (rootPath st.entries i) ∧
    (rootPath st.entries i).getLast? = some i ∧
    (rootPath st.entries i).length % 2 = 1 := by
  obtain ⟨hs, hlast, hodd, _⟩ := rootPath_spec_aux hv i hi (by simp [houter])
  exact ⟨hs, hlast, hodd houter⟩

/-- Two root paths with distinct roots are completely disjoint. -/
theorem rootPath_disjoint_of_ne_head {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {i₁ i₂ : ℕ} (h₁ : i₁ < st.entries.length) (h₂ : i₂ < st.entries.length)
    (ho₁ : st.entries[i₁].label = .outer) (ho₂ : st.entries[i₂].label = .outer)
    (hne : (rootPath st.entries i₁).head? ≠ (rootPath st.entries i₂).head?) :
    ∀ x ∈ rootPath st.entries i₁, x ∉ rootPath st.entries i₂ := by
  obtain ⟨hs₁, _, _⟩ := rootPath_outer_spec hv h₁ ho₁
  obtain ⟨hs₂, _, _⟩ := rootPath_outer_spec hv h₂ ho₂
  intro x hx₁ hx₂
  obtain ⟨t₁, ht₁, rfl⟩ := List.mem_iff_getElem.mp hx₁
  obtain ⟨t₂, ht₂, heq⟩ := List.mem_iff_getElem.mp hx₂
  have htake : (rootPath st.entries i₁).take (t₁ + 1) = (rootPath st.entries i₂).take (t₂ + 1) := by
    rw [hs₁.prefix_det t₁ ht₁, ← heq, hs₂.prefix_det t₂ ht₂]
  have hhd := congrArg List.head? htake
  rw [List.head?_take, List.head?_take] at hhd
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hhd
  exact hne hhd

/-- When two distinct `outer` entries share a root, their `splitCommonPrefix` yields a non-empty
odd-length common prefix ending at an `outer` LCA, plus disjoint even-length suffixes. -/
theorem lca_spec {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {i₁ i₂ : ℕ} (h₁ : i₁ < st.entries.length) (h₂ : i₂ < st.entries.length)
    (ho₁ : st.entries[i₁].label = .outer) (ho₂ : st.entries[i₂].label = .outer) (hne : i₁ ≠ i₂)
    (hsame : (rootPath st.entries i₁).head? = (rootPath st.entries i₂).head?) :
    let (common, rem₁, rem₂) :=
      splitCommonPrefix (rootPath st.entries i₁) (rootPath st.entries i₂)
    common ≠ [] ∧
    common.length % 2 = 1 ∧
    rem₁.length % 2 = 0 ∧
    rem₂.length % 2 = 0 ∧
    0 < rem₁.length + rem₂.length ∧
    (∀ x ∈ rem₁, x ∉ rem₂) ∧
    (∀ x ∈ rem₁, ∀ y ∈ common, y < x) ∧
    (∀ x ∈ rem₂, ∀ y ∈ common, y < x) := by
  obtain ⟨hs₁, hlast₁, hlen₁⟩ := rootPath_outer_spec hv h₁ ho₁
  obtain ⟨hs₂, hlast₂, hlen₂⟩ := rootPath_outer_spec hv h₂ ho₂
  set p₁ := rootPath st.entries i₁
  set p₂ := rootPath st.entries i₂
  have hspec := splitCommonPrefix_spec p₁ p₂
  rcases hres : splitCommonPrefix p₁ p₂ with ⟨common, rem₁, rem₂⟩
  rw [hres] at hspec
  obtain ⟨heq₁, heq₂, hdiv⟩ := hspec
  dsimp only
  have hget_l : ∀ {l a b : List ℕ} (h : a ++ b = l) (k : ℕ) (hk : k < a.length),
      l[k]'(by rw [← h, List.length_append]; omega) = a[k]'hk := fun h _ hk => by
    subst h
    exact List.getElem_append_left hk
  have hget_r : ∀ {l a b : List ℕ} (h : a ++ b = l) (k : ℕ) (hk : k < b.length),
      l[a.length + k]'(by rw [← h, List.length_append]; omega) = b[k]'hk := fun h _ hk => by
    subst h
    simp
  have hne_c : common ≠ [] := by
    intro hnil
    rw [hnil, List.nil_append] at heq₁ heq₂
    obtain ⟨a, ta, ha⟩ := List.exists_cons_of_ne_nil hs₁.nonempty
    obtain ⟨b, tb, hb⟩ := List.exists_cons_of_ne_nil hs₂.nonempty
    exact hdiv a ta b tb (heq₁.trans ha) (heq₂.trans hb)
      (Option.some.inj (by simpa [ha, hb] using hsame))
  have hc_pos : 0 < common.length := List.length_pos_of_ne_nil hne_c
  have hlen1_eq : common.length + rem₁.length = p₁.length := by rw [← List.length_append, heq₁]
  have hlen2_eq : common.length + rem₂.length = p₂.length := by rw [← List.length_append, heq₂]
  have hc_odd : common.length % 2 = 1 := by
    by_contra hnot
    obtain ⟨c₁, t₁, hr1⟩ :=
      List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < rem₁.length))
    obtain ⟨c₂, t₂, hr2⟩ :=
      List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < rem₂.length))
    have hstep1 := (hs₁.outer_step (common.length - 1) (by omega) (by omega)).2
    have hstep2 := (hs₂.outer_step (common.length - 1) (by omega) (by omega)).2
    have hgn1 : p₁[common.length - 1 + 1]'(by omega) = c₁ := by
      simpa [show common.length - 1 + 1 = common.length + 0 by omega, hr1] using
        hget_r heq₁ 0 (hr1 ▸ List.length_pos_of_ne_nil (List.cons_ne_nil c₁ t₁))
    have hgn2 : p₂[common.length - 1 + 1]'(by omega) = c₂ := by
      simpa [show common.length - 1 + 1 = common.length + 0 by omega, hr2] using
        hget_r heq₂ 0 (hr2 ▸ List.length_pos_of_ne_nil (List.cons_ne_nil c₂ t₂))
    simp only [hget_l heq₁ (common.length - 1) (by omega), hgn1] at hstep1
    simp only [hget_l heq₂ (common.length - 1) (by omega), hgn2] at hstep2
    have hc1_lt : c₁ < st.entries.length :=
      hs₁.lt_len c₁ (heq₁ ▸ List.mem_append_right _ (hr1 ▸ List.mem_cons_self))
    have hc2_lt : c₂ < st.entries.length :=
      hs₂.lt_len c₂ (heq₂ ▸ List.mem_append_right _ (hr2 ▸ List.mem_cons_self))
    exact hdiv c₁ t₁ c₂ t₂ hr1 hr2 (hv.unique_entry_idx hc1_lt hc2_lt (Blossom.base_mem_verts _)
      ((hstep1.unique_right hv.extNodup hstep2) ▸ Blossom.base_mem_verts _))
  have hsum_pos : 0 < rem₁.length + rem₂.length := by
    by_contra h0
    have hr1 : rem₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hr2 : rem₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hp_eq : p₁ = p₂ := by rw [← heq₁, ← heq₂, hr1, hr2]
    rw [hp_eq, hlast₂] at hlast₁
    exact hne (Option.some.inj hlast₁).symm
  have hdisj : ∀ x ∈ rem₁, x ∉ rem₂ := by
    intro x hx₁ hx₂
    obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.mp hx₁
    obtain ⟨k₂, hk₂, heqx⟩ := List.mem_iff_getElem.mp hx₂
    have htake : p₁.take (common.length + k₁ + 1) = p₂.take (common.length + k₂ + 1) := by
      rw [hs₁.prefix_det _ (by omega), hget_r heq₁ k₁ hk₁, ← heqx,
        ← hget_r heq₂ k₂ hk₂, hs₂.prefix_det _ (by omega)]
    have hget_at : p₁[common.length]'(by omega) = p₂[common.length]'(by omega) := by
      have h : (p₁.take (common.length + k₁ + 1))[common.length]'(by simp; omega) =
          (p₂.take (common.length + k₂ + 1))[common.length]'(by simp; omega) := by
        simp [htake]
      simpa only [List.getElem_take] using h
    obtain ⟨c₁, t₁, hr1⟩ :=
      List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < rem₁.length))
    obtain ⟨c₂, t₂, hr2⟩ :=
      List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < rem₂.length))
    have hc1 : p₁[common.length]'(by omega) = c₁ := by
      simpa [hr1] using hget_r heq₁ 0 (hr1 ▸ List.length_pos_of_ne_nil (List.cons_ne_nil c₁ t₁))
    have hc2 : p₂[common.length]'(by omega) = c₂ := by
      simpa [hr2] using hget_r heq₂ 0 (hr2 ▸ List.length_pos_of_ne_nil (List.cons_ne_nil c₂ t₂))
    exact hdiv c₁ t₁ c₂ t₂ hr1 hr2 (hc1.symm.trans (hget_at.trans hc2))
  have hgt1 : ∀ x ∈ rem₁, ∀ y ∈ common, y < x := fun x hx y hy =>
    (List.pairwise_append.mp (heq₁.symm ▸ hs₁.increasing)).2.2 y hy x hx
  have hgt2 : ∀ x ∈ rem₂, ∀ y ∈ common, y < x := fun x hx y hy =>
    (List.pairwise_append.mp (heq₂.symm ▸ hs₂.increasing)).2.2 y hy x hx
  exact ⟨hne_c, hc_odd, by omega, by omega, hsum_pos, hdisj, hgt1, hgt2⟩

end PhaseState

end Cslib.Algorithms.Lean.Matching
