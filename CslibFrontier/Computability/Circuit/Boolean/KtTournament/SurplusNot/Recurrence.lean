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
import CslibFrontier.Foundations.Data.List.FoldMax
import Mathlib.Algebra.Order.BigOperators.Group.Finset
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

theorem step1D_mono_left {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (d : ℕ) : step1D s₁ d ≤ step1D s₂ d :=
  Nat.add_le_add h (min_le_min le_rfl h)

theorem step1D_mono_right (s : ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : step1D s d₁ ≤ step1D s d₂ :=
  Nat.add_le_add_left (min_le_min (Nat.pow_le_pow_right (by omega) h) le_rfl) s

theorem eval1D_mono_left {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (ds : List ℕ) :
    eval1D s₁ ds ≤ eval1D s₂ ds := by
  induction ds generalizing s₁ s₂ with
  | nil => exact h
  | cons d ds ih => exact ih (step1D_mono_left h d)

theorem step1D_le_two_mul (s d : ℕ) : step1D s d ≤ 2 * s := by
  grind [step1D]

theorem step1D_le_add_pow (s d : ℕ) : step1D s d ≤ s + 2 ^ d := by
  grind [step1D]

theorem step1D_zero (s : ℕ) (hs : 1 ≤ s) : step1D s 0 = s + 1 := by
  simp only [step1D, pow_zero, min_eq_left hs]

/-- Evaluating `eval1D` on `n` zeros increments `s ≥ 1` by `n`. -/
theorem eval1D_replicate_zero (s n : ℕ) (hs : 1 ≤ s) :
    eval1D s (List.replicate n 0) = s + n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, eval1D_cons, step1D_zero s hs, ih (s + 1) (by omega)]
    omega

theorem eval1D_le_mul_two_pow (s : ℕ) (ds : List ℕ) : eval1D s ds ≤ s * 2 ^ ds.length := by
  induction ds generalizing s with
  | nil => simp
  | cons d ds ih =>
    simp only [eval1D_cons, List.length_cons, pow_succ]
    exact (ih (step1D s d)).trans
      ((Nat.mul_le_mul_right _ (step1D_le_two_mul s d)).trans_eq (by ring))

theorem eval1D_le_add_sum_pow (s : ℕ) (ds : List ℕ) :
    eval1D s ds ≤ s + (ds.map (fun d => 2 ^ d)).sum := by
  induction ds generalizing s with
  | nil => simp
  | cons d ds ih =>
    have := ih (step1D s d)
    simp only [eval1D_cons, List.map_cons, List.sum_cons]
    grind [step1D]

/-- Uniform degree cap bound for `eval1D`: if every entry of `ds` is `≤ k`, then
`eval1D s ds ≤ s + ds.length * 2 ^ k`. -/
theorem eval1D_le_add_len_mul_pow (s k : ℕ) (ds : List ℕ) (h : ∀ d ∈ ds, d ≤ k) :
    eval1D s ds ≤ s + ds.length * 2 ^ k := by
  refine (eval1D_le_add_sum_pow s ds).trans (Nat.add_le_add_left ?_ s)
  rw [← smul_eq_mul, ← List.length_map (f := fun d => 2 ^ d)]
  exact List.sum_le_length_nsmul _ _ fun x hx => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact Nat.pow_le_pow_right (by omega) (h d hd)

private theorem eval1D_pos (s : ℕ) (xs : List ℕ) (hs : 0 < s) : 0 < eval1D s xs := by
  induction xs generalizing s with
  | nil => exact hs
  | cons x xs ih => exact ih _ (by grind [step1D])

theorem TopoDAG.phiCap_le_eval1D_inDegs {t : ℕ} (G : TopoDAG t) :
    G.phiCap ≤ eval1D 1 ((List.finRange t).map G.inDeg) := by
  rw [← G.prefixSum_self]
  suffices h : ∀ k (hk : k ≤ t), G.prefixSum k ≤ eval1D 1
      ((List.finRange k).map fun m : Fin k => G.inDeg ⟨m.val, m.isLt.trans_le hk⟩) from h t le_rfl
  intro k hk
  induction k with
  | zero => simp [prefixSum_zero]
  | succ k ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, eval1D_append, List.map_map]
    exact (G.prefixSum_succ_le hk).trans (step1D_mono_left (ih (Nat.le_of_succ_le hk)) _)

/-! ### Exact 1-D DP `phi1DStar` -/

/-- Candidate 1-D DP transitions into vertex `i` at edge budget `e` from the previous DP `row`. -/
private def phi1DCands (i : ℕ) (row : List ℕ) (e : ℕ) : List ℕ :=
  (List.range (i + 1)).map fun d =>
    if d ≤ e ∧ 0 < row.getD (e - d) 0 then step1D (row.getD (e - d) 0) d else 0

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
    by_contra h
    simp [phi1DStar, List.getElem?_eq_none (Nat.le_of_not_lt h)] at hpos
  rw [phi1DStar_succ_eq_foldl (by omega)]
  refine List.mem_le_foldl_max (List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), ?_⟩)
  simp only [Nat.le_add_left, Nat.add_sub_cancel, true_and, ↓reduceIte,
    show (phi1DDP t).getD e 0 = phi1DStar t e from rfl, hpos]

theorem eval1D_le_phi1DStar {t : ℕ} (d : Fin t → ℕ) (hd : ∀ i : Fin t, d i ≤ i.val) :
    eval1D 1 ((List.finRange t).map d) ≤ phi1DStar t (∑ i : Fin t, d i) := by
  induction t with
  | zero => simp [phi1DStar, phi1DDP]
  | succ t ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, eval1D_append,
      List.map_map, Fin.sum_univ_castSucc]
    have hprev := ih (fun i => d i.castSucc) (fun i => hd i.castSucc)
    exact (step1D_mono_left hprev _).trans (phi1DStar_step_ge (hd (Fin.last t))
      (lt_of_lt_of_le (eval1D_pos 1 _ Nat.zero_lt_one) hprev))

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
    | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, by simp, by decide⟩
    | succ k => simp [phi1DStar, phi1DDP] at hpos
  | succ t ih =>
    have hlt : E < (phi1DDP t).length - 1 + t + 1 := by
      by_contra h
      simp [phi1DStar, List.getElem?_eq_none (show (phi1DDP (t + 1)).length ≤ E by
        simpa [phi1DDP, phi1DDPStep] using Nat.le_of_not_lt h)] at hpos
    have hcons : phi1DStar (t + 1) E ∈ 0 :: phi1DCands t (phi1DDP t) E := by
      rw [phi1DStar_succ_eq_foldl hlt]
      exact List.max_mem (List.cons_ne_nil 0 _)
    obtain ⟨d', hd'_mem, hd'_eq⟩ :=
      List.mem_map.mp ((List.mem_cons.mp hcons).resolve_left (by omega))
    split_ifs at hd'_eq with hcond
    · obtain ⟨d0, hd0_bd, hd0_sum, hd0_eval⟩ := ih hcond.2
      refine ⟨Fin.snoc d0 d', Fin.lastCases
        (by simpa using Nat.lt_succ_iff.mp (List.mem_range.mp hd'_mem))
        (fun j => by simp [hd0_bd j]), ?_, ?_⟩
      · simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, hd0_sum]
        omega
      · simp only [List.finRange_succ_last, List.map_append, List.map_singleton, eval1D_append,
          List.map_map, Function.comp_def, eval1D, Fin.snoc_castSucc, Fin.snoc_last, hd0_eval,
          phi1DStar]
        exact hd'_eq
    · omega

/-- Exact attainment of `phi1DStar t E` for every `0 ≤ E ≤ Nat.choose t 2`. -/
theorem exists_degSeq_phi1DStar {t E : ℕ} (hE : E ≤ Nat.choose t 2) :
    ∃ d : Fin t → ℕ, (∀ i : Fin t, d i ≤ i.val) ∧ (∑ i : Fin t, d i = E) ∧
      eval1D 1 ((List.finRange t).map d) = phi1DStar t E := by
  obtain ⟨d0, hd0_bd, hd0_sum, _⟩ := exists_degSeq_phiDegStar hE
  exact exists_degSeq_phi1DStar_of_pos (lt_of_lt_of_le (eval1D_pos 1 _ Nat.zero_lt_one)
    (hd0_sum ▸ eval1D_le_phi1DStar d0 hd0_bd))

/-- At zero edges, the exact 1-D extremal value is `t + 1`. -/
@[simp]
theorem phi1DStar_zero_right (t : ℕ) : phi1DStar t 0 = t + 1 := by
  obtain ⟨d, _, hd_sum, hd_eq⟩ := exists_degSeq_phi1DStar (t := t) (Nat.zero_le _)
  have hd0 : ∀ i : Fin t, d i = 0 := fun i => (Finset.sum_eq_zero_iff.mp hd_sum) i (mem_univ i)
  rw [← hd_eq, show (List.finRange t).map d = List.replicate t 0 from
    List.ext_getElem (by simp) fun i _ _ => by simp [hd0], eval1D_replicate_zero 1 t le_rfl]
  omega

/-- `phi1DStar t E ≤ phiDegStar t E` for all `t, E`. -/
theorem phi1DStar_le_phiDegStar (t E : ℕ) : phi1DStar t E ≤ phiDegStar t E := by
  rcases Nat.eq_zero_or_pos (phi1DStar t E) with h0 | hpos
  · simp [h0]
  · obtain ⟨d, hd_bd, hd_sum, hd_eq⟩ := exists_degSeq_phi1DStar_of_pos hpos
    rw [← hd_eq]
    refine (eval1D_le_add_sum_pow 1 _).trans ?_
    simpa only [List.map_map, Function.comp_def, ← Fin.sum_univ_def, hd_sum] using
      sum_two_pow_le_phiDegStar d hd_bd

/-- Concrete 1-D extremal value at `(t, E) = (6, 5)`. -/
theorem phi1DStar_six_five : phi1DStar 6 5 = 17 := by decide

/-! ### Sorting swap lemma for `eval1D` -/

/-- **Sorting swap lemma.** Swapping an adjacent inversion `d₁ ≥ d₂` in `eval1D` never decreases the
resulting value. -/
theorem step1D_swap_le (s d₁ d₂ : ℕ) (h : d₂ ≤ d₁) :
    step1D (step1D s d₁) d₂ ≤ step1D (step1D s d₂) d₁ := by
  have : 2 ^ d₂ ≤ 2 ^ d₁ := Nat.pow_le_pow_right (by omega) h
  have : 1 ≤ 2 ^ d₂ := Nat.one_le_two_pow
  grind [step1D]

private theorem eval1D_le_orderedInsert (s x : ℕ) (xs : List ℕ) :
    eval1D s (x :: xs) ≤ eval1D s (List.orderedInsert (· ≤ ·) x xs) := by
  induction xs generalizing s with
  | nil => simp
  | cons y ys ih =>
    rw [List.orderedInsert_cons]
    split_ifs with hxy
    · exact le_rfl
    · exact (eval1D_mono_left (step1D_swap_le s x y (by omega)) ys).trans (ih (step1D s y))

/-- Sorting a degree sequence in nondecreasing order never decreases `eval1D`. -/
theorem eval1D_le_insertionSort (s : ℕ) (xs : List ℕ) :
    eval1D s xs ≤ eval1D s (xs.insertionSort (· ≤ ·)) := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.insertionSort_cons]
    exact (ih (step1D s x)).trans (eval1D_le_orderedInsert s x _)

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
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [Bool.eq_iff_iff, TopoDAG.anc_iff, TopoDAG.anc_iff]
    exact ⟨fun h => h.elim Or.inl fun ⟨u, hlt, hu, hju⟩ =>
        Or.inr ⟨⟨u.val, u.isLt.trans_le hk⟩, hlt, hu, ih u hlt ▸ hju⟩,
      fun h => h.elim Or.inl fun ⟨u, hlt, hu, hju⟩ =>
        Or.inr ⟨⟨u.val, hlt.trans i.isLt⟩, hlt, hu, (ih ⟨u.val, _⟩ hlt).symm ▸ hju⟩⟩

theorem TopoDAG.capAt_restrictPrefix {k : ℕ} (hk : k ≤ t) (i : Fin k) :
    (G.restrictPrefix k hk).capAt i = G.capAt ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [TopoDAG.capAt_eq, TopoDAG.capAt_eq, G.inDeg_restrictPrefix hk i]
    congr 2
    exact Finset.sum_nbij (fun u : Fin k => (⟨u.val, u.isLt.trans_le hk⟩ : Fin t))
      (fun u hu => by simpa [TopoDAG.mem_ancFinset, G.anc_restrictPrefix hk] using hu)
      (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
      (fun u hu => ⟨⟨u.val, (TopoDAG.anc_lt (TopoDAG.mem_ancFinset.mp hu)).trans i.isLt⟩,
        by simpa [TopoDAG.mem_ancFinset, G.anc_restrictPrefix hk] using hu, Fin.ext rfl⟩)
      fun u hu => ih u (TopoDAG.anc_lt (TopoDAG.mem_ancFinset.mp hu))

theorem TopoDAG.phiCap_restrictPrefix {k : ℕ} (hk : k ≤ t) :
    (G.restrictPrefix k hk).phiCap = G.prefixSum k := by
  rw [TopoDAG.phiCap_eq_one_add_sum, TopoDAG.prefixSum_eq]
  congr 1
  exact Finset.sum_nbij (fun i : Fin k => (⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ : Fin t))
    (fun i _ => by simp [i.isLt])
    (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
    (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, by simp, Fin.ext rfl⟩)
    fun i _ => G.capAt_restrictPrefix hk i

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
  have hanc_eq : G.ancFinset w = G.inNbrs w := Finset.ext fun u => by
    simp only [TopoDAG.mem_ancFinset, TopoDAG.mem_inNbrs]
    refine ⟨fun h => (TopoDAG.anc_iff.mp h).resolve_right ?_, TopoDAG.anc_of_edge⟩
    rintro ⟨m, _, hm_edge, hanc⟩
    have hm0 := hanc0 m (TopoDAG.mem_ancFinset.mpr (TopoDAG.anc_of_edge hm_edge))
    rcases TopoDAG.anc_iff.mp hanc with h1 | ⟨_, _, h1, _⟩ <;>
    · have : 0 < G.inDeg m :=
        TopoDAG.inDeg_eq_card_inNbrs G m ▸ Finset.card_pos.mpr ⟨_, TopoDAG.mem_inNbrs.mpr h1⟩
      omega
  refine (G.capAt_le_one_add_sum_anc w).trans ?_
  rw [hanc_eq]
  exact (Nat.add_le_add_left (Finset.sum_le_card_nsmul _ _ 1 fun u hu => by
    simpa [hanc0 u (hanc_eq.symm ▸ hu)] using G.capAt_le_two_pow_inDeg u) 1).trans_eq
    (by rw [smul_eq_mul, mul_one, ← TopoDAG.inDeg_eq_card_inNbrs, hw2])

end TopoDAGPrefix

/-! ### Maximum direct in-degree trade-off bound -/

/-- If every negation gate of `p` has direct in-degree at most `k` (`k ≤ p.notCount`), then
`1 + trChain p X ≤ (p.notCount - k + 1) * 2 ^ k`. -/
theorem one_add_trChain_le_of_maxInDeg {n g m k : ℕ} (p : Program Boolean.signature n g)
    (hk : k ≤ p.notCount) (hdeg : ∀ i : Fin p.notCount, (directNotDAG p).inDeg i ≤ k)
    (X : MonoChain n m) :
    1 + trChain p X ≤ (p.notCount - k + 1) * 2 ^ k := by
  set ds := (List.finRange p.notCount).map (directNotDAG p).inDeg
  have h1 : eval1D 1 ds ≤ 1 * 2 ^ (ds.take k).length + (ds.drop k).length * 2 ^ k := by
    conv_lhs => rw [← List.take_append_drop k ds, eval1D_append]
    exact (eval1D_le_add_len_mul_pow _ k _ fun d hd => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_of_mem_drop hd)
      exact hdeg i).trans (Nat.add_le_add_right (eval1D_le_mul_two_pow 1 _) _)
  refine ((one_add_trChain_le_phiCap p X).trans (directNotDAG p).phiCap_le_eval1D_inDegs).trans ?_
  simpa only [ds, List.length_take, List.length_drop, List.length_map, List.length_finRange,
    Nat.min_eq_left hk, one_mul, Nat.add_mul, Nat.add_comm] using h1

end Cslib.Circuits.Boolean.KtTournament
