/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.KtTournament.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.Data.Finset.OrderedFilter
import CslibFrontier.Foundations.Data.List.FoldMax
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 1-D ancestor-upset recurrence, exact DP, and DAG prefix bounds

This module develops the 1-D coupled ancestor-upset recurrence `step1D` / `eval1D`, its exact
dynamic-programming maximum `phi1DStar`, the adjacent-inversion sorting swap lemma
`step1D_swap_le`, prefix restrictions `TopoDAG.restrictPrefix` with capacity bounds, and the sharp
maximum direct in-degree trade-off bound `one_add_trChain_le_of_maxInDeg`.

All constructions and proofs in this module are original; background on negation-limited Boolean
circuit complexity appears in [Markov1958], [Fischer1975], and [BealsNishinoTanaka1998].

## Main definitions

* `Cslib.Circuits.Boolean.KtTournament.step1D`, `Cslib.Circuits.Boolean.KtTournament.eval1D`:
  1-D coupled ancestor-upset recurrence `Sᵢ = Sᵢ₋₁ + min (2 ^ dᵢ) Sᵢ₋₁`.
* `Cslib.Circuits.Boolean.KtTournament.phi1DStar`: exact DP maximum of `eval1D` over valid degree
  sequences.
* `Cslib.Circuits.Boolean.KtTournament.TopoDAG.restrictPrefix`: restriction of a topological DAG
  to its first `k` vertices.

## Main results

* `Cslib.Circuits.Boolean.KtTournament.TopoDAG.phiCap_le_eval1D_inDegs`:
  `G.phiCap ≤ eval1D 1 ((List.finRange t).map G.inDeg)`.
* `Cslib.Circuits.Boolean.KtTournament.TopoDAG.phiCap_le_phi1DStar`:
  `G.phiCap ≤ phi1DStar t G.edgeCount`.
* `Cslib.Circuits.Boolean.KtTournament.exists_degSeq_phi1DStar`: exact attainment of `phi1DStar`
  for every `0 ≤ E ≤ Nat.choose t 2`.
* `Cslib.Circuits.Boolean.KtTournament.phi1DStar_le_phiDegStar`:
  `phi1DStar t E ≤ phiDegStar t E`.
* `Cslib.Circuits.Boolean.KtTournament.step1D_swap_le`,
  `Cslib.Circuits.Boolean.KtTournament.eval1D_le_insertionSort`: sorting a degree list in
  nondecreasing order never decreases `eval1D`.
* `Cslib.Circuits.Boolean.KtTournament.one_add_trChain_le_of_maxInDeg`: sharp maximum direct
  in-degree upper bound `(p.notCount - k + 1) * 2 ^ k`.

## Implementation notes

* `phi1DStar` is kept opaque (not `@[expose]`) so downstream modules interact with it through its
  specification theorems (`eval1D_le_phi1DStar`, `exists_degSeq_phi1DStar`, `phi1DStar_zero_right`,
  `phi1DStar_six_five`) without unfolding the internal DP table `phi1DDP`.
* `TopoDAG.restrictPrefix` exposes its adjacency via the `@[simp]` lemma
  `TopoDAG.edge_restrictPrefix` rather than marking the definition `@[expose]`.

## References

* [R. Beals, T. Nishino, and K. Tanaka, *On the complexity of negation-limited Boolean
  networks*][BealsNishinoTanaka1998]
* [M. J. Fischer, *The complexity of negation-limited networks — a brief survey*][Fischer1975]
* [A. A. Markov, *On the inversion complexity of a system of functions* (J. ACM)][Markov1958]
-/

public section

namespace Cslib.Circuits.Boolean.KtTournament

open Finset

/-! ### 1-D ancestor-upset recurrence -/

/-- One step of the 1-D coupled recurrence `S ↦ S + min (2 ^ d) S`. -/
@[expose] def step1D (s d : ℕ) : ℕ :=
  s + min (2 ^ d) s

/-- Fold `step1D` over a list of direct in-degrees starting from `s`. -/
@[expose] def eval1D : ℕ → List ℕ → ℕ
  | s, [] => s
  | s, d :: ds => eval1D (step1D s d) ds

@[simp]
theorem eval1D_nil (s : ℕ) : eval1D s [] = s := rfl

@[simp]
theorem eval1D_cons (s d : ℕ) (ds : List ℕ) : eval1D s (d :: ds) = eval1D (step1D s d) ds := rfl

theorem eval1D_append (s : ℕ) (ds₁ ds₂ : List ℕ) :
    eval1D s (ds₁ ++ ds₂) = eval1D (eval1D s ds₁) ds₂ := by
  induction ds₁ generalizing s with
  | nil => rfl
  | cons d ds ih => exact ih (step1D s d)

theorem step1D_mono_left {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (d : ℕ) : step1D s₁ d ≤ step1D s₂ d := by
  unfold step1D
  exact Nat.add_le_add h (min_le_min le_rfl h)

theorem step1D_mono_right (s : ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : step1D s d₁ ≤ step1D s d₂ := by
  unfold step1D
  exact Nat.add_le_add_left (min_le_min (Nat.pow_le_pow_right (by omega) h) le_rfl) s

theorem eval1D_mono_left {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (ds : List ℕ) :
    eval1D s₁ ds ≤ eval1D s₂ ds := by
  induction ds generalizing s₁ s₂ with
  | nil => exact h
  | cons d ds ih => exact ih (step1D_mono_left h d)

theorem step1D_le_two_mul (s d : ℕ) : step1D s d ≤ 2 * s := by
  unfold step1D
  have hmin := Nat.min_le_right (2 ^ d) s
  omega

theorem step1D_le_add_pow (s d : ℕ) : step1D s d ≤ s + 2 ^ d := by
  unfold step1D
  have hmin := Nat.min_le_left (2 ^ d) s
  omega

theorem step1D_zero (s : ℕ) (hs : 1 ≤ s) : step1D s 0 = s + 1 := by
  unfold step1D
  rw [pow_zero, min_eq_left hs]

/-- Evaluating `eval1D` on `n` zeros increments `s ≥ 1` by `n`. -/
theorem eval1D_replicate_zero (s n : ℕ) (hs : 1 ≤ s) :
    eval1D s (List.replicate n 0) = s + n := by
  induction n generalizing s with
  | zero => simp only [List.replicate_zero, eval1D_nil, add_zero]
  | succ n ih =>
    simp only [List.replicate_succ, eval1D_cons, step1D_zero s hs]
    rw [ih (s + 1) (by omega)]
    omega

theorem eval1D_le_mul_two_pow (s : ℕ) (ds : List ℕ) : eval1D s ds ≤ s * 2 ^ ds.length := by
  induction ds generalizing s with
  | nil => simp only [eval1D_nil, List.length_nil, pow_zero, mul_one, le_rfl]
  | cons d ds ih =>
    simp only [eval1D_cons, List.length_cons, pow_succ]
    calc eval1D (step1D s d) ds
        ≤ step1D s d * 2 ^ ds.length := ih (step1D s d)
      _ ≤ (2 * s) * 2 ^ ds.length := Nat.mul_le_mul_right _ (step1D_le_two_mul s d)
      _ = s * (2 ^ ds.length * 2) := by ring

theorem eval1D_le_add_sum_pow (s : ℕ) (ds : List ℕ) :
    eval1D s ds ≤ s + (ds.map (fun d => 2 ^ d)).sum := by
  induction ds generalizing s with
  | nil => simp only [eval1D_nil, List.map_nil, List.sum_nil, add_zero, le_rfl]
  | cons d ds ih =>
    simp only [eval1D_cons, List.map_cons, List.sum_cons]
    have h1 := ih (step1D s d)
    have h2 := step1D_le_add_pow s d
    omega

/-- Uniform degree cap bound for `eval1D`: if every entry of `ds` is `≤ k`, then
`eval1D s ds ≤ s + ds.length * 2 ^ k`. -/
theorem eval1D_le_add_len_mul_pow (s k : ℕ) (ds : List ℕ) (h : ∀ d ∈ ds, d ≤ k) :
    eval1D s ds ≤ s + ds.length * 2 ^ k := by
  induction ds generalizing s with
  | nil => simp only [eval1D_nil, List.length_nil, zero_mul, add_zero, le_rfl]
  | cons d ds ih =>
    simp only [eval1D_cons, List.length_cons]
    have hd : d ≤ k := h d List.mem_cons_self
    have htail : ∀ x ∈ ds, x ≤ k := fun x hx => h x (List.mem_cons_of_mem d hx)
    have h1 := ih (step1D s d) htail
    have h2 : step1D s d ≤ s + 2 ^ k :=
      (step1D_le_add_pow s d).trans (Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) hd) s)
    rw [Nat.add_mul, one_mul]
    omega

private theorem eval1D_pos (s : ℕ) (xs : List ℕ) (hs : 0 < s) : 0 < eval1D s xs := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x xs ih =>
    apply ih (step1D s x)
    unfold step1D
    exact Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)

theorem TopoDAG.phiCap_le_eval1D_inDegs {t : ℕ} (G : TopoDAG t) :
    G.phiCap ≤ eval1D 1 ((List.finRange t).map G.inDeg) := by
  rw [← G.prefixSum_self]
  suffices h : ∀ k (hk : k ≤ t),
      G.prefixSum k ≤ eval1D 1
        ((List.finRange k).map fun m : Fin k => G.inDeg ⟨m.val, Nat.lt_of_lt_of_le m.isLt hk⟩) from
    h t le_rfl
  intro k hk
  induction k with
  | zero => simp [prefixSum_zero]
  | succ k ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, eval1D_append,
      List.map_map]
    dsimp only [Function.comp_def, Fin.val_castSucc, Fin.val_last, eval1D]
    have hprev := ih (Nat.le_of_succ_le hk)
    calc G.prefixSum (k + 1)
        ≤ step1D (G.prefixSum k) (G.inDeg ⟨k, hk⟩) := G.prefixSum_succ_le hk
      _ ≤ step1D _ (G.inDeg ⟨k, hk⟩) := step1D_mono_left hprev _

/-! ### Exact 1-D DP `phi1DStar` -/

/-- Candidate 1-D DP transitions into vertex `i` at edge budget `e` from the previous DP `row`. -/
private def phi1DCands (i : ℕ) (row : List ℕ) (e : ℕ) : List ℕ :=
  (List.range (i + 1)).map fun d =>
    if d ≤ e then
      match row[e - d]? with
      | some s => if 0 < s then step1D s d else 0
      | none => 0
    else 0

/-- One DP layer for `phi1DStar` at vertex index `i`. -/
private def phi1DDPStep (i : ℕ) (row : List ℕ) : List ℕ :=
  let maxE := row.length - 1 + i
  (List.range (maxE + 1)).map fun e => (phi1DCands i row e).foldl max 0

/-- Full 1-D DP table after `t` vertices. -/
private def phi1DDP : ℕ → List ℕ
  | 0 => [1]
  | i + 1 => phi1DDPStep i (phi1DDP i)

/-- Exact 1-D extremal value `Φ_1D*(t, E)`. -/
def phi1DStar (t E : ℕ) : ℕ :=
  (phi1DDP t).getD E 0

private theorem phi1DStar_succ_eq_foldl {t E : ℕ} (hlt : E < (phi1DDP t).length - 1 + t + 1) :
    phi1DStar (t + 1) E = (phi1DCands t (phi1DDP t) E).foldl max 0 := by
  unfold phi1DStar
  rw [phi1DDP, phi1DDPStep, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hlt, Option.map_some, Option.getD_some]

private theorem phi1DStar_step_ge {t e d : ℕ} (hd : d ≤ t) (hpos : 0 < phi1DStar t e) :
    step1D (phi1DStar t e) d ≤ phi1DStar (t + 1) (e + d) := by
  have he_lt : e < (phi1DDP t).length := by
    by_contra hge
    unfold phi1DStar at hpos
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge),
      Option.getD_none] at hpos
    omega
  rw [phi1DStar_succ_eq_foldl (by omega)]
  refine List.mem_le_foldl_max ?_
  refine List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), ?_⟩
  have hle : d ≤ e + d := Nat.le_add_left d e
  have hsome : (phi1DDP t)[e]? = some (phi1DStar t e) := by
    unfold phi1DStar
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he_lt, Option.getD_some]
  simp only [hle, ↓reduceIte, Nat.add_sub_cancel, hsome, hpos]

theorem eval1D_le_phi1DStar {t : ℕ} (d : Fin t → ℕ) (hd : ∀ i : Fin t, d i ≤ i.val) :
    eval1D 1 ((List.finRange t).map d) ≤ phi1DStar t (∑ i : Fin t, d i) := by
  induction t with
  | zero =>
    simp only [List.finRange_zero, List.map_nil, eval1D_nil, Finset.univ_eq_empty,
      Finset.sum_empty]
    decide
  | succ t ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, eval1D_append,
      List.map_map, Fin.sum_univ_castSucc]
    dsimp only [Function.comp_def, eval1D]
    let d' : Fin t → ℕ := fun i => d i.castSucc
    have hprev := ih d' (fun i => hd i.castSucc)
    have hpos : 0 < phi1DStar t (∑ i : Fin t, d' i) :=
      lt_of_lt_of_le (eval1D_pos 1 _ Nat.zero_lt_one) hprev
    calc step1D (eval1D 1 ((List.finRange t).map d')) (d (Fin.last t))
        ≤ step1D (phi1DStar t (∑ i : Fin t, d' i)) (d (Fin.last t)) :=
          step1D_mono_left hprev _
      _ ≤ phi1DStar (t + 1) ((∑ i : Fin t, d' i) + d (Fin.last t)) :=
          phi1DStar_step_ge (hd (Fin.last t)) hpos

/-- Every topological DAG obeys `phiCap G ≤ phi1DStar t G.edgeCount`. -/
theorem TopoDAG.phiCap_le_phi1DStar {t : ℕ} (G : TopoDAG t) :
    G.phiCap ≤ phi1DStar t G.edgeCount := by
  rw [G.edgeCount_eq_sum_inDeg]
  exact le_trans G.phiCap_le_eval1D_inDegs (eval1D_le_phi1DStar G.inDeg G.inDeg_le)

private theorem exists_degSeq_phi1DStar_of_pos {t E : ℕ} (hpos : 0 < phi1DStar t E) :
    ∃ d : Fin t → ℕ, (∀ i : Fin t, d i ≤ i.val) ∧ (∑ i : Fin t, d i = E) ∧
      eval1D 1 ((List.finRange t).map d) = phi1DStar t E := by
  induction t generalizing E with
  | zero =>
    cases E with
    | zero =>
      exact ⟨fun i => i.elim0, fun i => i.elim0,
        by simp only [Finset.univ_eq_empty, Finset.sum_empty], by decide⟩
    | succ k =>
      simp only [phi1DStar, phi1DDP, List.getD_cons_succ, List.getD_nil,
        lt_self_iff_false] at hpos
  | succ t ih =>
    -- Phase 1: extract the achieving last-vertex degree `d'` from the DP fold.
    have hlt : E < (phi1DDP t).length - 1 + t + 1 := by
      by_contra hge
      have hge' : (phi1DDP (t + 1)).length ≤ E := by
        simpa only [phi1DDP, phi1DDPStep, List.length_map, List.length_range] using
          Nat.le_of_not_lt hge
      unfold phi1DStar at hpos
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge', Option.getD_none] at hpos
      omega
    have hval : phi1DStar (t + 1) E = (phi1DCands t (phi1DDP t) E).foldl max 0 :=
      phi1DStar_succ_eq_foldl hlt
    have hmem_cons : phi1DStar (t + 1) E ∈ 0 :: phi1DCands t (phi1DDP t) E := by
      rw [hval]
      exact List.max_mem (List.cons_ne_nil 0 _)
    rcases List.mem_cons.mp hmem_cons with h0 | hmem
    · omega
    · -- Phase 2: unpack the candidate entry and recurse on the prefix of length `t`.
      obtain ⟨d', hd'_mem, hd'_eq⟩ := List.mem_map.mp hmem
      have hd'_le_t : d' ≤ t := Nat.lt_succ_iff.mp (List.mem_range.mp hd'_mem)
      split_ifs at hd'_eq with hd'_le_E
      swap
      · omega
      cases hsome : (phi1DDP t)[E - d']? with
      | none =>
        rw [hsome] at hd'_eq
        dsimp only at hd'_eq
        omega
      | some s =>
        rw [hsome] at hd'_eq
        dsimp only at hd'_eq
        split_ifs at hd'_eq with hs_pos
        swap
        · omega
        have hprev_eq : phi1DStar t (E - d') = s := by
          unfold phi1DStar
          rw [List.getD_eq_getElem?_getD, hsome, Option.getD_some]
        obtain ⟨d0, hd0_bd, hd0_sum, hd0_eval⟩ := ih (hprev_eq ▸ hs_pos)
        refine ⟨Fin.snoc d0 d', fun i => Fin.lastCases (by simp [hd'_le_t])
          (fun j => by simp [hd0_bd j]) i, ?_, ?_⟩
        · rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, hd0_sum]
          omega
        · rw [List.finRange_succ_last, List.map_append, List.map_singleton, eval1D_append,
            List.map_map]
          simp only [Function.comp_def, eval1D, Fin.snoc_castSucc, Fin.snoc_last, hd0_eval,
            hprev_eq, hd'_eq]

/-- Exact attainment of `phi1DStar t E` for every `0 ≤ E ≤ Nat.choose t 2`. -/
theorem exists_degSeq_phi1DStar {t E : ℕ} (hE : E ≤ Nat.choose t 2) :
    ∃ d : Fin t → ℕ, (∀ i : Fin t, d i ≤ i.val) ∧ (∑ i : Fin t, d i = E) ∧
      eval1D 1 ((List.finRange t).map d) = phi1DStar t E := by
  obtain ⟨d0, hd0_bd, hd0_sum, _⟩ := exists_degSeq_phiDegStar hE
  have hpos : 0 < phi1DStar t E :=
    lt_of_lt_of_le (eval1D_pos 1 _ Nat.zero_lt_one)
      (hd0_sum ▸ eval1D_le_phi1DStar d0 hd0_bd)
  exact exists_degSeq_phi1DStar_of_pos hpos

/-- At zero edges, the exact 1-D extremal value is `t + 1`. -/
@[simp]
theorem phi1DStar_zero_right (t : ℕ) : phi1DStar t 0 = t + 1 := by
  obtain ⟨d, _, hd_sum, hd_eq⟩ := exists_degSeq_phi1DStar (t := t) (Nat.zero_le _)
  have hd0 : ∀ i : Fin t, d i = 0 := fun i =>
    (Finset.sum_eq_zero_iff.mp hd_sum) i (Finset.mem_univ i)
  have hmap : (List.finRange t).map d = List.replicate t 0 := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [hd0]
  rw [← hd_eq, hmap, eval1D_replicate_zero 1 t le_rfl]
  omega

/-- `phi1DStar t E ≤ phiDegStar t E` for all `t, E`. -/
theorem phi1DStar_le_phiDegStar (t E : ℕ) : phi1DStar t E ≤ phiDegStar t E := by
  by_cases hpos : 0 < phi1DStar t E
  · obtain ⟨d, hd_bd, hd_sum, hd_eq⟩ := exists_degSeq_phi1DStar_of_pos hpos
    rw [← hd_eq]
    refine (eval1D_le_add_sum_pow 1 _).trans ?_
    rw [List.map_map]
    simpa only [Function.comp_def, ← Fin.sum_univ_def, hd_sum] using
      sum_two_pow_le_phiDegStar d hd_bd
  · have h0 : phi1DStar t E = 0 := by omega
    rw [h0]
    exact Nat.zero_le _

/-- Concrete 1-D extremal value at `(t, E) = (6, 5)`. -/
theorem phi1DStar_six_five : phi1DStar 6 5 = 17 := by decide

/-! ### Sorting swap lemma for `eval1D` -/

/-- **Sorting swap lemma.** Swapping an adjacent inversion `d₁ ≥ d₂` in `eval1D` never decreases the
resulting value. -/
theorem step1D_swap_le (s d₁ d₂ : ℕ) (h : d₂ ≤ d₁) :
    step1D (step1D s d₁) d₂ ≤ step1D (step1D s d₂) d₁ := by
  unfold step1D
  have hpow : 2 ^ d₂ ≤ 2 ^ d₁ := Nat.pow_le_pow_right (by omega) h
  by_cases h1 : 2 ^ d₁ ≤ s
  · have h2 : 2 ^ d₂ ≤ s := le_trans hpow h1
    have h1' : 2 ^ d₁ ≤ s + 2 ^ d₂ := le_trans h1 (Nat.le_add_right _ _)
    have h2' : 2 ^ d₂ ≤ s + 2 ^ d₁ := le_trans h2 (Nat.le_add_right _ _)
    rw [min_eq_left h1, min_eq_left h2', min_eq_left h2, min_eq_left h1']
    omega
  · by_cases h2 : 2 ^ d₂ ≤ s
    · have h2' : 2 ^ d₂ ≤ s + s := le_trans h2 (Nat.le_add_right _ _)
      rw [min_eq_right (Nat.le_of_not_le h1), min_eq_left h2', min_eq_left h2]
      rcases le_total (2 ^ d₁) (s + 2 ^ d₂) with hc | hc
      · rw [min_eq_left hc]
        omega
      · rw [min_eq_right hc]
        have hpos : 1 ≤ 2 ^ d₂ := Nat.one_le_two_pow
        linarith
    · rw [min_eq_right (Nat.le_of_not_le h1), min_eq_right (Nat.le_of_not_le h2)]
      exact Nat.add_le_add_left (min_le_min hpow le_rfl) (s + s)

private theorem eval1D_le_orderedInsert (s x : ℕ) (xs : List ℕ) :
    eval1D s (x :: xs) ≤ eval1D s (List.orderedInsert (· ≤ ·) x xs) := by
  induction xs generalizing s with
  | nil => rw [List.orderedInsert_nil]
  | cons y ys ih =>
    rw [List.orderedInsert_cons]
    split_ifs with hxy
    · exact le_rfl
    · calc eval1D s (x :: y :: ys)
          = eval1D (step1D (step1D s x) y) ys := rfl
        _ ≤ eval1D (step1D (step1D s y) x) ys :=
            eval1D_mono_left (step1D_swap_le s x y (by omega)) ys
        _ = eval1D (step1D s y) (x :: ys) := rfl
        _ ≤ eval1D (step1D s y) (List.orderedInsert (· ≤ ·) x ys) := ih (step1D s y)

/-- Sorting a degree sequence in nondecreasing order never decreases `eval1D`. -/
theorem eval1D_le_insertionSort (s : ℕ) (xs : List ℕ) :
    eval1D s xs ≤ eval1D s (xs.insertionSort (· ≤ ·)) := by
  induction xs generalizing s with
  | nil => rw [List.insertionSort_nil]
  | cons x xs ih =>
    rw [List.insertionSort_cons]
    calc eval1D s (x :: xs)
        = eval1D (step1D s x) xs := rfl
      _ ≤ eval1D (step1D s x) (xs.insertionSort (· ≤ ·)) := ih (step1D s x)
      _ = eval1D s (x :: xs.insertionSort (· ≤ ·)) := rfl
      _ ≤ eval1D s (List.orderedInsert (· ≤ ·) x (xs.insertionSort (· ≤ ·))) :=
            eval1D_le_orderedInsert s x (xs.insertionSort (· ≤ ·))

/-! ### Prefix restriction and capacity bounds for `TopoDAG` -/

section TopoDAGPrefix

variable {t : ℕ} (G : TopoDAG t)

/-- Universal upper bound `G.phiCap ≤ 2 ^ t` obtained by comparison with `completeDAG t`. -/
theorem TopoDAG.phiCap_le_two_pow : G.phiCap ≤ 2 ^ t :=
  (TopoDAG.phiCap_mono fun _ _ h => decide_eq_true (G.edge_lt _ _ h)).trans_eq
    (TopoDAG.phiCap_completeDAG t)

/-- Any non-complete topological DAG on `t ≥ 2` vertices satisfies `G.phiCap ≤ 3 * 2 ^ (t - 2)`. -/
theorem TopoDAG.phiCap_le_three_mul_pow_of_edgeCount_lt (ht : 2 ≤ t)
    (hE : G.edgeCount < Nat.choose t 2) :
    G.phiCap ≤ 3 * 2 ^ (t - 2) := by
  by_contra hgt
  have hcomp := TopoDAG.eq_completeDAG_of_phiCap_gt ht G (by omega)
  rw [hcomp, TopoDAG.edgeCount_completeDAG] at hE
  omega

/-- Restrict a topological DAG `G : TopoDAG t` to its first `k` vertices (`k ≤ t`). -/
def TopoDAG.restrictPrefix (k : ℕ) (hk : k ≤ t) : TopoDAG k where
  edge j i := G.edge ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩
  edge_lt _ _ h := G.edge_lt _ _ h

@[simp]
theorem TopoDAG.edge_restrictPrefix {k : ℕ} (hk : k ≤ t) (j i : Fin k) :
    (G.restrictPrefix k hk).edge j i =
      G.edge ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ := by
  rfl

theorem TopoDAG.inDeg_restrictPrefix {k : ℕ} (hk : k ≤ t) (i : Fin k) :
    (G.restrictPrefix k hk).inDeg i = G.inDeg ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ := by
  rfl

theorem TopoDAG.anc_restrictPrefix {k : ℕ} (hk : k ≤ t) (j i : Fin k) :
    (G.restrictPrefix k hk).anc j i =
      G.anc ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ := by
  suffices h : ∀ (m : ℕ) (i : Fin k), i.val = m →
      (G.restrictPrefix k hk).anc j i =
        G.anc ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ from
    h i.val i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hm
    subst hm
    apply Bool.eq_iff_iff.mpr
    rw [TopoDAG.anc_iff, TopoDAG.anc_iff]
    constructor
    · rintro (h | ⟨u, hlt, hu, hju⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨u.val, Nat.lt_of_lt_of_le u.isLt hk⟩, hlt, hu,
          by rwa [← ih u.val hlt u rfl]⟩
    · rintro (h | ⟨u, hlt, hu, hju⟩)
      · exact Or.inl h
      · have huk : u.val < k := Nat.lt_trans hlt i.isLt
        refine Or.inr ⟨⟨u.val, huk⟩, hlt, hu, ?_⟩
        rw [ih u.val hlt ⟨u.val, huk⟩ rfl]
        exact hju

theorem TopoDAG.capAt_restrictPrefix {k : ℕ} (hk : k ≤ t) (i : Fin k) :
    (G.restrictPrefix k hk).capAt i = G.capAt ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ := by
  suffices h : ∀ (m : ℕ) (i : Fin k), i.val = m →
      (G.restrictPrefix k hk).capAt i = G.capAt ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ from
    h i.val i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hm
    subst hm
    rw [TopoDAG.capAt_eq, TopoDAG.capAt_eq, G.inDeg_restrictPrefix hk i]
    congr 2
    refine Finset.sum_nbij (fun u : Fin k => (⟨u.val, Nat.lt_of_lt_of_le u.isLt hk⟩ : Fin t))
      ?_ ?_ ?_ ?_
    · intro u hu
      rw [TopoDAG.mem_ancFinset] at hu ⊢
      rwa [← G.anc_restrictPrefix hk u i]
    · intro a _ b _ hab
      exact Fin.ext (by simpa only [Fin.ext_iff] using hab)
    · intro u hu
      have hanc : G.anc u ⟨i.val,
          Nat.lt_of_lt_of_le i.isLt hk⟩ = true := TopoDAG.mem_ancFinset.mp hu
      have huk : u.val < k := Nat.lt_trans (TopoDAG.anc_lt hanc) i.isLt
      refine ⟨⟨u.val, huk⟩, ?_, Fin.ext rfl⟩
      rw [Finset.mem_coe, TopoDAG.mem_ancFinset, G.anc_restrictPrefix hk]
      exact hanc
    · intro u hu
      exact ih u.val (TopoDAG.anc_lt (TopoDAG.mem_ancFinset.mp hu)) u rfl

theorem TopoDAG.phiCap_restrictPrefix {k : ℕ} (hk : k ≤ t) :
    (G.restrictPrefix k hk).phiCap = G.prefixSum k := by
  rw [TopoDAG.phiCap_eq_one_add_sum, TopoDAG.prefixSum_eq]
  congr 1
  refine Finset.sum_nbij (fun i : Fin k => (⟨i.val,
      Nat.lt_of_lt_of_le i.isLt hk⟩ : Fin t)) ?_ ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_filter, Finset.mem_univ, i.isLt, and_self]
  · intro a _ b _ hab
    exact Fin.ext (by simpa only [Fin.ext_iff] using hab)
  · intro i hi
    have hik : i.val < k := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.val, hik⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
  · intro i _
    exact G.capAt_restrictPrefix hk i

theorem TopoDAG.edgeCount_restrictPrefix_succ {k : ℕ} (hk : k < t) :
    (G.restrictPrefix (k + 1) (Nat.succ_le_of_lt hk)).edgeCount =
      (G.restrictPrefix k (Nat.le_of_lt hk)).edgeCount + G.inDeg ⟨k, hk⟩ := by
  unfold TopoDAG.edgeCount
  rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.sum_append,
    List.sum_singleton, List.map_map]
  rfl

theorem TopoDAG.edgeCount_restrictPrefix_self :
    (G.restrictPrefix t le_rfl).edgeCount = G.edgeCount := by
  rfl

/-- If `w` has in-degree `2` and every strict ancestor of `w` has in-degree `0`, then
`G.capAt w ≤ 3`. -/
theorem TopoDAG.capAt_le_three_of_inDeg_two (w : Fin t)
    (hw2 : G.inDeg w = 2) (hanc0 : ∀ u ∈ G.ancFinset w, G.inDeg u = 0) : G.capAt w ≤ 3 := by
  have hanc_eq : G.ancFinset w = G.inNbrs w := by
    ext u
    simp only [TopoDAG.mem_ancFinset, TopoDAG.mem_inNbrs]
    refine ⟨fun h => ?_, TopoDAG.anc_of_edge⟩
    rcases TopoDAG.anc_iff.mp h with hedge | ⟨m, _, hm_edge, hanc⟩
    · exact hedge
    · have hm0 : G.inDeg m = 0 := hanc0 m (TopoDAG.mem_ancFinset.mpr (TopoDAG.anc_of_edge hm_edge))
      have hne_edge : ∀ v, G.edge v m = true → False := fun v hv => by
        have hpos : 0 < G.inDeg m :=
          TopoDAG.inDeg_eq_card_inNbrs G m ▸ Finset.card_pos.mpr ⟨v, TopoDAG.mem_inNbrs.mpr hv⟩
        omega
      rcases TopoDAG.anc_iff.mp hanc with h1 | ⟨_, _, h1, _⟩
      · exact (hne_edge _ h1).elim
      · exact (hne_edge _ h1).elim
  have hcap_anc : ∀ u ∈ G.inNbrs w, G.capAt u ≤ 1 := fun u hu => by
    have hle := G.capAt_le_two_pow_inDeg u
    have hu0 := hanc0 u (hanc_eq.symm ▸ hu)
    rw [hu0, pow_zero] at hle
    exact hle
  calc G.capAt w
      ≤ 1 + ∑ u ∈ G.ancFinset w, G.capAt u := G.capAt_le_one_add_sum_anc w
    _ = 1 + ∑ u ∈ G.inNbrs w, G.capAt u := by rw [hanc_eq]
    _ ≤ 1 + (G.inNbrs w).card • (1 : ℕ) :=
        Nat.add_le_add_left (Finset.sum_le_card_nsmul _ _ 1 hcap_anc) 1
    _ = 1 + G.inDeg w := by rw [smul_eq_mul, mul_one, ← TopoDAG.inDeg_eq_card_inNbrs]
    _ = 3 := by omega

end TopoDAGPrefix

/-! ### Maximum direct in-degree trade-off bound -/

private theorem sum_two_pow_fin_lt {t : ℕ} (k : ℕ) (hk : k ≤ t) :
    1 + ∑ i ∈ Finset.univ.filter (fun i : Fin t => i.val < k), 2 ^ i.val = 2 ^ k := by
  induction k with
  | zero => simp
  | succ s ih =>
    rw [Finset.filter_fin_lt_succ hk, Finset.sum_insert (by simp)]
    have hprev := ih (Nat.le_of_succ_le hk)
    dsimp only
    rw [pow_succ]
    omega

/-- If every negation gate of `p` has direct in-degree at most `k` (`k ≤ p.notCount`), then
`1 + trChain p X ≤ (p.notCount - k + 1) * 2 ^ k`. -/
theorem one_add_trChain_le_of_maxInDeg {n g m k : ℕ} (p : Program Boolean.signature n g)
    (hk : k ≤ p.notCount) (hdeg : ∀ i : Fin p.notCount, (directNotDAG p).inDeg i ≤ k)
    (X : MonoChain n m) :
    1 + trChain p X ≤ (p.notCount - k + 1) * 2 ^ k := by
  have hle : 1 + trChain p X ≤ (directNotDAG p).phiDeg :=
    le_trans (one_add_trChain_le_phiCap p X) (directNotDAG p).phiCap_le_phiDeg
  rw [TopoDAG.phiDeg_eq_one_add_sum] at hle
  -- Split vertices into the first `k` indices (≤ `2 ^ i`) and the rest (≤ `2 ^ k`).
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin p.notCount => i.val < k) (fun i => 2 ^ (directNotDAG p).inDeg i)).symm
  have hhead : 1 + ∑ i ∈ Finset.univ.filter (fun i : Fin p.notCount => i.val < k),
      2 ^ (directNotDAG p).inDeg i ≤ 2 ^ k := by
    calc 1 + ∑ i ∈ Finset.univ.filter (fun i : Fin p.notCount => i.val < k),
            2 ^ (directNotDAG p).inDeg i
        ≤ 1 + ∑ i ∈ Finset.univ.filter (fun i : Fin p.notCount => i.val < k), 2 ^ i.val :=
          Nat.add_le_add_left (Finset.sum_le_sum fun i _ =>
            Nat.pow_le_pow_right (by omega) ((directNotDAG p).inDeg_le i)) 1
      _ = 2 ^ k := sum_two_pow_fin_lt k hk
  have hcard_lt : (Finset.univ.filter (fun i : Fin p.notCount => i.val < k)).card = k :=
    Fin.card_filter_val_lt_of_le hk
  have hcard_ge : (Finset.univ.filter (fun i : Fin p.notCount => ¬(i.val < k))).card =
      p.notCount - k := by
    have hadd := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin p.notCount)) (fun i : Fin p.notCount => i.val < k) (fun _ =>
          (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_fin, hcard_lt] at hadd
    omega
  have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin p.notCount => ¬(i.val < k)),
      2 ^ (directNotDAG p).inDeg i ≤ (p.notCount - k) * 2 ^ k := by
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin p.notCount => ¬(i.val < k)),
            2 ^ (directNotDAG p).inDeg i
        ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin p.notCount => ¬(i.val < k)), 2 ^ k :=
          Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right (by omega) (hdeg i)
      _ = (p.notCount - k) * 2 ^ k := by rw [Finset.sum_const, smul_eq_mul, hcard_ge]
  rw [Nat.add_mul, one_mul]
  omega

end Cslib.Circuits.Boolean.KtTournament
