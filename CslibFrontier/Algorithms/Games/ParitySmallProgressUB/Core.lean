/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Omega.ParityGameDeterminacy.Arena
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.WithBot
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Jurdziński Small Progress Measures for Parity Games — Core Definitions, Lattice, and Soundness

Core definitions and soundness theory for Jurdziński's small progress measures directly over
`Cslib.Automata.Omega.ParityGame (Fin n)`: finite graph degrees, the finite progress-measure
lattice `OddTuple`/`ProgVal` with exact cardinality and integer AM-GM / balanced / universal `2^n`
bounds, truncated progress steps (`progStep`), monotone lifting (`lift`, `liftAll`, `liftAt`),
strategy extraction (`evenStrategy`), soundness (`soundness_evenStrategy` yielding
`ParityGame.PosWinsEvenFrom`), and the computable least parity progress measure
(`leastProgressMeasure`).

Completeness, positional determinacy, asynchronous lifting-trace bounds/existence, and the 1-player
Even cycle-detection solver live in `CslibFrontier.Algorithms.Games.ParitySmallProgressUB`.

## Main definitions

* `Cslib.Algorithms.Games.ParitySPM.outNeighbors`, `inNeighbors`, `outdeg`, `indeg`, `edgeCount`:
  computable adjacency neighborhoods and edge counts on `ParityGame (Fin n)`.
* `Cslib.Algorithms.Games.ParitySPM.OddTuple`, `ProgVal`, `maxRank`, `maxTotalRank`:
  Jurdziński's bounded odd-priority counter lattice `M_G` with mixed-radix rank.
* `Cslib.Algorithms.Games.ParitySPM.EdgeProgress`, `progStep`, `prog`, `lift`, `liftAll`, `liftAt`,
  `IsParityProgressMeasure`: edge progress relation, computable lifting operators, and
  progress-measure predicate.
* `Cslib.Algorithms.Games.ParitySPM.evenStrategy`, `leastProgressMeasure`:
  computable positional strategy extraction and least fixed-point progress measure.

## Main results

* `Cslib.Algorithms.Games.ParitySPM.fintype_card_progVal`, `nat_am_gm`, `maxRank_am_gm_bound`,
  `maxRank_discrete_balanced_bound`, `maxRank_ceil_bound`, `maxRank_le_two_pow`: exact lattice
  cardinality and upper bounds.
* `Cslib.Algorithms.Games.ParitySPM.progStep_le_iff`, `isParityProgressMeasure_iff_lift_le`:
  universal least-element and pre-fixed-point characterizations.
* `Cslib.Algorithms.Games.ParitySPM.soundness_evenStrategy`, `no_odd_dominated_cycle`:
  soundness of progress measures against all history-dependent Odd strategies.
* `Cslib.Algorithms.Games.ParitySPM.leastProgressMeasure_isProgressMeasure`,
  `leastProgressMeasure_le`: exact least-fixed-point characterization.
-/

public section

namespace Cslib.Algorithms.Games.ParitySPM

open Finset Cslib.Automata.Omega

variable {n d : ℕ}

/-! ### 1. Finite Graph Degrees on `Cslib.Automata.Omega.ParityGame (Fin n)` -/

/-- The finite set of outgoing neighbors of vertex `v` in `G`. -/
@[expose] def outNeighbors (G : ParityGame (Fin n)) [DecidableRel G.adj] (v : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun w => G.adj v w

/-- Membership characterization for `outNeighbors`. -/
theorem mem_outNeighbors {G : ParityGame (Fin n)} [DecidableRel G.adj] {v w : Fin n} :
    w ∈ outNeighbors G v ↔ G.adj v w := by
  simp only [outNeighbors, mem_filter, mem_univ, true_and]

/-- Every vertex in a sink-free parity game has at least one outgoing neighbor. -/
theorem outNeighbors_nonempty (G : ParityGame (Fin n)) [DecidableRel G.adj] (v : Fin n) :
    (outNeighbors G v).Nonempty := by
  obtain ⟨w, hw⟩ := G.sinkFree v
  exact ⟨w, mem_outNeighbors.mpr hw⟩

/-- The finite set of incoming neighbors of vertex `v` in `G`. -/
@[expose] def inNeighbors (G : ParityGame (Fin n)) [DecidableRel G.adj] (v : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun u => G.adj u v

/-- Out-degree of vertex `v`. -/
@[expose] def outdeg (G : ParityGame (Fin n)) [DecidableRel G.adj] (v : Fin n) : ℕ :=
  (outNeighbors G v).card

/-- In-degree of vertex `v`. -/
@[expose] def indeg (G : ParityGame (Fin n)) [DecidableRel G.adj] (v : Fin n) : ℕ :=
  (inNeighbors G v).card

/-- Total number of directed edges `|E|` in `G`. -/
@[expose] def edgeCount (G : ParityGame (Fin n)) [DecidableRel G.adj] : ℕ :=
  ∑ v : Fin n, outdeg G v

/-- The sum of in-degrees equals `edgeCount G`. -/
theorem sum_indeg_eq_edgeCount (G : ParityGame (Fin n)) [DecidableRel G.adj] :
    ∑ v : Fin n, indeg G v = edgeCount G := by
  simp only [indeg, edgeCount, outdeg, inNeighbors, outNeighbors, Finset.card_filter]
  rw [Finset.sum_comm]

/-! ### 2. Jurdziński Small Progress Measure Lattice (`M_G`) -/

/-- The `j`-th odd priority below `d`, ordered from highest (`j = 0`) to lowest (`j = d / 2 - 1`).
Under the max-parity convention, standard lexicographic comparison from `j = 0` upward makes the
highest odd priority most significant. -/
@[expose] def oddPrio (d : ℕ) (j : Fin (d / 2)) : ℕ :=
  2 * (d / 2 - 1 - j.val) + 1

/-- Every `oddPrio d j` is odd. -/
theorem oddPrio_odd (d : ℕ) (j : Fin (d / 2)) : Odd (oddPrio d j) :=
  ⟨d / 2 - 1 - j.val, rfl⟩

private theorem oddPrio_injective (d : ℕ) : Function.Injective (oddPrio d) := by
  intro j₁ j₂ heq
  apply Fin.ext
  simp only [oddPrio] at heq
  omega

/-- `oddPrio d` is strictly antitone: smaller index corresponds to higher odd priority. -/
theorem oddPrio_strictAnti (d : ℕ) {j₁ j₂ : Fin (d / 2)} :
    j₁ < j₂ ↔ oddPrio d j₂ < oddPrio d j₁ := by
  simp only [Fin.lt_def, oddPrio]
  omega

/-- Number of odd-priority coordinates below `d` with priority `≥ p`: precisely `d / 2 - p / 2`. -/
@[expose] def truncLen (d p : ℕ) : ℕ :=
  d / 2 - p / 2

/-- `truncLen d p` is at most `d / 2`. -/
theorem truncLen_le (d p : ℕ) : truncLen d p ≤ d / 2 := by
  simp only [truncLen]
  omega

/-- `oddPrio d j ≥ p` holds iff `j < truncLen d p`. -/
theorem oddPrio_ge_iff (d p : ℕ) (j : Fin (d / 2)) :
    p ≤ oddPrio d j ↔ j.val < truncLen d p := by
  simp only [oddPrio, truncLen]
  omega

private theorem truncLen_antitone {d p q : ℕ} (h : p ≤ q) :
    truncLen d q ≤ truncLen d p := by
  simp only [truncLen]
  omega

/-- The coordinate index in `Fin (d / 2)` corresponding to an odd priority `p < d`. -/
@[expose] def oddIdx (d p : ℕ) (hp : Odd p) (hpd : p < d) : Fin (d / 2) :=
  ⟨d / 2 - 1 - p / 2, by obtain ⟨m, hm⟩ := hp; omega⟩

/-- `oddPrio` is a left inverse to `oddIdx`. -/
theorem oddPrio_oddIdx (d p : ℕ) (hp : Odd p) (hpd : p < d) :
    oddPrio d (oddIdx d p hp hpd) = p := by
  obtain ⟨m, hm⟩ := hp
  simp only [oddPrio, oddIdx]
  omega

/-- Number of vertices in `G` with the `j`-th odd priority below `d`. -/
@[expose] def oddCount (G : ParityGame (Fin n)) (d : ℕ) (j : Fin (d / 2)) : ℕ :=
  (Finset.univ.filter fun v : Fin n => G.prio v = oddPrio d j).card

/-- The sum of all odd-priority vertex counts is at most `n`. -/
theorem sum_oddCount_le (G : ParityGame (Fin n)) (d : ℕ) :
    ∑ j : Fin (d / 2), oddCount G d j ≤ n := by
  have hdisj : ∀ j₁ ∈ (Finset.univ : Finset (Fin (d / 2))),
      ∀ j₂ ∈ (Finset.univ : Finset (Fin (d / 2))), j₁ ≠ j₂ →
        Disjoint (Finset.univ.filter fun v : Fin n => G.prio v = oddPrio d j₁)
          (Finset.univ.filter fun v : Fin n => G.prio v = oddPrio d j₂) := by
    intro j₁ _ j₂ _ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne (oddPrio_injective d
      ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2))
  have hcard :
      ∑ j : Fin (d / 2), oddCount G d j =
        (Finset.univ.biUnion fun j : Fin (d / 2) =>
          Finset.univ.filter fun v : Fin n => G.prio v = oddPrio d j).card := by
    rw [Finset.card_biUnion hdisj]
    rfl
  rw [hcard]
  exact le_trans (Finset.card_le_univ _) (by simp only [Fintype.card_fin, le_refl])

/-- Number of finite tuples `∏ j, (oddCount G d j + 1)` in Jurdziński's lattice `M_G`. -/
@[expose] def maxRank (G : ParityGame (Fin n)) (d : ℕ) : ℕ :=
  ∏ j : Fin (d / 2), (oddCount G d j + 1)

/-- Upper bound `n * ∏ j, (oddCount G d j + 1)` on total strict lifts across all vertices. -/
@[expose] def maxTotalRank (G : ParityGame (Fin n)) (d : ℕ) : ℕ :=
  n * maxRank G d

/-- A bounded odd-priority counter tuple in Jurdziński's lattice `M_G \ {⊤}`. -/
structure OddTuple (G : ParityGame (Fin n)) (d : ℕ) where
  /-- Coordinate value at each odd priority `j` (`0` = highest odd priority). -/
  coord : ∀ j : Fin (d / 2), Fin (oddCount G d j + 1)

/-- Extensionality for `OddTuple`. -/
theorem OddTuple.ext {G : ParityGame (Fin n)} {t₁ t₂ : OddTuple G d}
    (h : ∀ j, t₁.coord j = t₂.coord j) : t₁ = t₂ := by
  cases t₁; cases t₂; congr; funext j; exact h j

/-- Structurally recursive equality check on `OddTuple G d` scanning `rem` coordinates from `i`. -/
@[expose] def OddTuple.eqAux {G : ParityGame (Fin n)} (t₁ t₂ : OddTuple G d) :
    (rem : ℕ) → (i : ℕ) → Bool
  | 0, _ => true
  | r + 1, i =>
    if h : i < d / 2 then
      decide (t₁.coord ⟨i, h⟩ = t₂.coord ⟨i, h⟩) && eqAux t₁ t₂ r (i + 1)
    else true

private theorem OddTuple.eqAux_eq_true_iff {G : ParityGame (Fin n)} (t₁ t₂ : OddTuple G d) :
    ∀ (rem i : ℕ), rem = d / 2 - i →
      (eqAux t₁ t₂ rem i = true ↔ ∀ j : Fin (d / 2), i ≤ j.val → t₁.coord j = t₂.coord j)
  | 0, i, hrem => by
    simp only [eqAux, true_iff]
    intro j hj; omega
  | m + 1, i, hrem => by
    have hlt : i < d / 2 := by omega
    simp only [eqAux, hlt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq,
      eqAux_eq_true_iff t₁ t₂ m (i + 1) (by omega)]
    constructor
    · rintro ⟨heq, hrest⟩ j hj
      rcases eq_or_lt_of_le hj with hji | hgt
      · have hjeq : j = ⟨i, hlt⟩ := Fin.ext hji.symm
        rw [hjeq]; exact heq
      · exact hrest j hgt
    · intro hall
      exact ⟨hall ⟨i, hlt⟩ le_rfl, fun j hj => hall j (by omega)⟩

/-- `eqAux` from `0` decides equality of `OddTuple`s. -/
theorem OddTuple.eqAux_zero_iff {G : ParityGame (Fin n)} (t₁ t₂ : OddTuple G d) :
    eqAux t₁ t₂ (d / 2) 0 = true ↔ t₁ = t₂ := by
  rw [eqAux_eq_true_iff t₁ t₂ (d / 2) 0 (Nat.sub_zero _).symm]
  exact ⟨fun h => OddTuple.ext fun j => h j (Nat.zero_le _), fun h j _ => h ▸ rfl⟩

instance OddTuple.instDecidableEq (G : ParityGame (Fin n)) (d : ℕ) :
    DecidableEq (OddTuple G d) :=
  fun t₁ t₂ => decidable_of_iff (eqAux t₁ t₂ (d / 2) 0 = true) (eqAux_zero_iff t₁ t₂)

/-- Structurally recursive lexicographic `<` check on `OddTuple G d` scanning `rem` coordinates
starting at index `i`. -/
@[expose] def OddTuple.ltAux {G : ParityGame (Fin n)} (t₁ t₂ : OddTuple G d) :
    (rem : ℕ) → (i : ℕ) → Bool
  | 0, _ => false
  | r + 1, i =>
    if h : i < d / 2 then
      if t₁.coord ⟨i, h⟩ < t₂.coord ⟨i, h⟩ then true
      else if t₁.coord ⟨i, h⟩ = t₂.coord ⟨i, h⟩ then ltAux t₁ t₂ r (i + 1)
      else false
    else false

/-- Computable lexicographic `<` check on `OddTuple G d` starting from coordinate `i`. -/
@[expose] def OddTuple.ltFrom {G : ParityGame (Fin n)} (t₁ t₂ : OddTuple G d) (i : ℕ) : Bool :=
  OddTuple.ltAux t₁ t₂ (d / 2 - i) i

private theorem OddTuple.ltAux_eq_true_iff {G : ParityGame (Fin n)} (t₁ t₂ : OddTuple G d) :
    ∀ (rem i : ℕ), rem = d / 2 - i →
      (ltAux t₁ t₂ rem i = true ↔
        ∃ j : Fin (d / 2), i ≤ j.val ∧
          (∀ r : Fin (d / 2), i ≤ r.val → r < j → t₁.coord r = t₂.coord r) ∧
          t₁.coord j < t₂.coord j)
  | 0, i, hrem => by
    have hge : ¬ (i < d / 2) := by omega
    simp only [ltAux, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j hj _; omega
  | m + 1, i, hrem => by
    have hlt : i < d / 2 := by omega
    simp only [ltAux, hlt, ↓reduceDIte]
    by_cases hc : t₁.coord ⟨i, hlt⟩ < t₂.coord ⟨i, hlt⟩
    · simp only [hc, ↓reduceIte]
      exact ⟨fun _ => ⟨⟨i, hlt⟩, le_rfl, fun r hr hrl => absurd hrl (not_lt_of_ge hr), hc⟩,
        fun _ => trivial⟩
    · simp only [hc, ↓reduceIte]
      by_cases heq : t₁.coord ⟨i, hlt⟩ = t₂.coord ⟨i, hlt⟩
      · simp only [heq, ↓reduceIte, ltAux_eq_true_iff t₁ t₂ m (i + 1) (by omega)]
        constructor
        · rintro ⟨j, hj, hpre, hcj⟩
          refine ⟨j, by omega, fun r hr hrl => ?_, hcj⟩
          rcases eq_or_lt_of_le hr with rfl | hgt
          · exact heq
          · exact hpre r hgt hrl
        · rintro ⟨j, hj, hpre, hcj⟩
          have hjne : j.val ≠ i := fun hji => by
            have hjeq : j = ⟨i, hlt⟩ := Fin.ext hji
            rw [hjeq] at hcj; exact hc hcj
          exact ⟨j, by omega, fun r hr hrl => hpre r (by omega) hrl, hcj⟩
      · simp only [heq, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists, not_and]
        intro j hj hpre hcj
        rcases eq_or_lt_of_le hj with hji | hgt
        · have hjeq : j = ⟨i, hlt⟩ := Fin.ext hji.symm
          rw [hjeq] at hcj; exact hc hcj
        · exact heq (hpre ⟨i, hlt⟩ le_rfl hgt)

private theorem OddTuple.ltFrom_eq_true_iff {G : ParityGame (Fin n)} (t₁ t₂ : OddTuple G d)
    (i : ℕ) :
    ltFrom t₁ t₂ i = true ↔
      ∃ j : Fin (d / 2), i ≤ j.val ∧
        (∀ r : Fin (d / 2), i ≤ r.val → r < j → t₁.coord r = t₂.coord r) ∧
        t₁.coord j < t₂.coord j :=
  OddTuple.ltAux_eq_true_iff t₁ t₂ (d / 2 - i) i rfl

/-- Strict lexicographic order on `OddTuple G d` (most significant = highest odd priority). -/
instance OddTuple.instLT (G : ParityGame (Fin n)) (d : ℕ) : LT (OddTuple G d) where
  lt t₁ t₂ :=
    ∃ j : Fin (d / 2), (∀ r : Fin (d / 2), r < j → t₁.coord r = t₂.coord r) ∧
      t₁.coord j < t₂.coord j

/-- Weak lexicographic order on `OddTuple G d`. -/
instance OddTuple.instLE (G : ParityGame (Fin n)) (d : ℕ) : LE (OddTuple G d) where
  le t₁ t₂ := t₁ < t₂ ∨ t₁ = t₂

/-- `ltFrom` from `0` decides `<` on `OddTuple`. -/
theorem OddTuple.ltFrom_zero_iff {G : ParityGame (Fin n)} (t₁ t₂ : OddTuple G d) :
    ltFrom t₁ t₂ 0 = true ↔ t₁ < t₂ := by
  rw [ltFrom_eq_true_iff]
  simp only [Nat.zero_le, true_and, true_implies]
  rfl

instance OddTuple.instDecidableLT (G : ParityGame (Fin n)) (d : ℕ) :
    DecidableRel (· < · : OddTuple G d → OddTuple G d → Prop) :=
  fun t₁ t₂ => decidable_of_iff (ltFrom t₁ t₂ 0 = true) (ltFrom_zero_iff t₁ t₂)

instance OddTuple.instDecidableLE (G : ParityGame (Fin n)) (d : ℕ) :
    DecidableRel (· ≤ · : OddTuple G d → OddTuple G d → Prop) :=
  fun _ _ => instDecidableOr

private theorem OddTuple.lt_irrefl {G : ParityGame (Fin n)} (t : OddTuple G d) : ¬ (t < t) := by
  rintro ⟨j, _, hj⟩
  exact _root_.lt_irrefl _ hj

private theorem OddTuple.lt_trans {G : ParityGame (Fin n)} {a b c : OddTuple G d}
    (hab : a < b) (hbc : b < c) : a < c := by
  obtain ⟨j₁, hpre₁, hlt₁⟩ := hab
  obtain ⟨j₂, hpre₂, hlt₂⟩ := hbc
  rcases lt_trichotomy j₁ j₂ with h12 | rfl | h21
  · refine ⟨j₁, fun r hr => (hpre₁ r hr).trans (hpre₂ r (_root_.lt_trans hr h12)), ?_⟩
    rw [← hpre₂ j₁ h12]; exact hlt₁
  · exact ⟨j₁, fun r hr => (hpre₁ r hr).trans (hpre₂ r hr), _root_.lt_trans hlt₁ hlt₂⟩
  · refine ⟨j₂, fun r hr => (hpre₁ r (_root_.lt_trans hr h21)).trans (hpre₂ r hr), ?_⟩
    rw [hpre₁ j₂ h21]; exact hlt₂

private theorem OddTuple.lt_trichotomy_aux {G : ParityGame (Fin n)} (a b : OddTuple G d) :
    a < b ∨ a = b ∨ b < a := by
  by_cases heq : a = b
  · exact Or.inr (Or.inl heq)
  · have hdiff : ∃ j : Fin (d / 2), a.coord j ≠ b.coord j := by
      by_contra hall; push Not at hall; exact heq (OddTuple.ext hall)
    let diffs : Finset (Fin (d / 2)) := Finset.univ.filter fun j => a.coord j ≠ b.coord j
    have hne : diffs.Nonempty := by
      obtain ⟨j, hj⟩ := hdiff
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let j := diffs.min' hne
    have hj_ne : a.coord j ≠ b.coord j := (Finset.mem_filter.mp (Finset.min'_mem diffs hne)).2
    have hpre : ∀ r : Fin (d / 2), r < j → a.coord r = b.coord r := by
      intro r hr; by_contra hrne
      have hrmem : r ∈ diffs := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrne⟩
      exact not_lt_of_ge (Finset.min'_le diffs r hrmem) hr
    rcases lt_or_gt_of_ne hj_ne with hlt | hgt
    · exact Or.inl ⟨j, hpre, hlt⟩
    · exact Or.inr (Or.inr ⟨j, fun r hr => (hpre r hr).symm, hgt⟩)

instance OddTuple.instLinearOrder (G : ParityGame (Fin n)) (d : ℕ) :
    LinearOrder (OddTuple G d) where
  le_refl _ := Or.inr rfl
  le_trans _ _ _ hab hbc := by
    rcases hab with hab | rfl
    · rcases hbc with hbc | rfl
      · exact Or.inl (OddTuple.lt_trans hab hbc)
      · exact Or.inl hab
    · exact hbc
  le_antisymm a _ hab hba := by
    rcases hab with hab | rfl
    · rcases hba with hba | rfl
      · exact absurd (OddTuple.lt_trans hab hba) (OddTuple.lt_irrefl a)
      · rfl
    · rfl
  le_total a b := by
    rcases OddTuple.lt_trichotomy_aux a b with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl h)
  lt_iff_le_not_ge a b := by
    constructor
    · intro hab
      refine ⟨Or.inl hab, ?_⟩
      rintro (hba | rfl)
      · exact OddTuple.lt_irrefl a (OddTuple.lt_trans hab hba)
      · exact OddTuple.lt_irrefl _ hab
    · rintro ⟨hab | rfl, hnot⟩
      · exact hab
      · exact absurd (Or.inr rfl) hnot
  toDecidableLE := OddTuple.instDecidableLE G d
  toDecidableEq := inferInstance
  toDecidableLT := OddTuple.instDecidableLT G d

/-- The all-zeros tuple (bottom element of `OddTuple G d`). -/
@[expose] def OddTuple.zero (G : ParityGame (Fin n)) (d : ℕ) : OddTuple G d where
  coord _ := ⟨0, Nat.succ_pos _⟩

instance OddTuple.instOrderBot (G : ParityGame (Fin n)) (d : ℕ) : OrderBot (OddTuple G d) where
  bot := OddTuple.zero G d
  bot_le t := by
    rcases OddTuple.lt_trichotomy_aux (OddTuple.zero G d) t with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · obtain ⟨_, _, hlt⟩ := h
      exact absurd hlt (Fin.not_lt_zero _)

/-- Equivalence between `OddTuple G d` and its dependent coordinate tuple type. -/
@[expose] def OddTuple.equivPi (G : ParityGame (Fin n)) (d : ℕ) :
    OddTuple G d ≃ ∀ j : Fin (d / 2), Fin (oddCount G d j + 1) where
  toFun := OddTuple.coord
  invFun := OddTuple.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

instance OddTuple.instFintype (G : ParityGame (Fin n)) (d : ℕ) : Fintype (OddTuple G d) :=
  Fintype.ofEquiv (∀ j : Fin (d / 2), Fin (oddCount G d j + 1)) (OddTuple.equivPi G d).symm

/-- Exact cardinality of the finite tuple space `OddTuple G d`. -/
theorem fintype_card_oddTuple (G : ParityGame (Fin n)) (d : ℕ) :
    Fintype.card (OddTuple G d) = maxRank G d := by
  rw [Fintype.card_congr (OddTuple.equivPi G d)]
  simp only [Fintype.card_pi, Fintype.card_fin, maxRank]

/-- Jurdziński's progress-measure codomain `M_G = OddTuple G d ∪ {⊤}`. -/
abbrev ProgVal (G : ParityGame (Fin n)) (d : ℕ) := WithTop (OddTuple G d)

instance ProgVal.instFintype (G : ParityGame (Fin n)) (d : ℕ) : Fintype (ProgVal G d) :=
  inferInstanceAs (Fintype (Option (OddTuple G d)))

/-- Exact finite cardinality of `ProgVal G d = M_G`: `1 + ∏ j, (oddCount G d j + 1)`. -/
theorem fintype_card_progVal (G : ParityGame (Fin n)) (d : ℕ) :
    Fintype.card (ProgVal G d) = 1 + maxRank G d := by
  change Fintype.card (Option (OddTuple G d)) = 1 + maxRank G d
  rw [Fintype.card_option, fintype_card_oddTuple, Nat.add_comm]

/-! #### Mixed-radix rank of `OddTuple G d` and `ProgVal G d` -/

/-- Mixed-radix prefix product `∏_{j < m} (oddCount G d j + 1)`. -/
@[expose] def prefixRadixProd (G : ParityGame (Fin n)) (d : ℕ) : (m : ℕ) → m ≤ d / 2 → ℕ
  | 0, _ => 1
  | m + 1, hm => prefixRadixProd G d m (by omega) * (oddCount G d ⟨m, hm⟩ + 1)

/-- Mixed-radix prefix rank of `t` on coordinates `0 .. m - 1`. -/
@[expose] def prefixRank {G : ParityGame (Fin n)} (t : OddTuple G d) : (m : ℕ) → m ≤ d / 2 → ℕ
  | 0, _ => 0
  | m + 1, hm => prefixRank t m (by omega) * (oddCount G d ⟨m, hm⟩ + 1) + (t.coord ⟨m, hm⟩).val

private theorem prefixRadixProd_eq_prod (G : ParityGame (Fin n)) (d : ℕ) (m : ℕ) (hm : m ≤ d / 2) :
    prefixRadixProd G d m hm =
      ∏ j : Fin m, (oddCount G d ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ + 1) := by
  induction m with
  | zero => simp only [prefixRadixProd, Finset.univ_eq_empty, Finset.prod_empty]
  | succ m ih => rw [prefixRadixProd, ih (by omega), Fin.prod_univ_castSucc]; rfl

private theorem prefixRank_lt_prod {G : ParityGame (Fin n)} (t : OddTuple G d) (m : ℕ)
    (hm : m ≤ d / 2) :
    prefixRank t m hm < prefixRadixProd G d m hm := by
  induction m with
  | zero => simp only [prefixRank, prefixRadixProd, Nat.zero_lt_one]
  | succ m ih =>
    simp only [prefixRank, prefixRadixProd]
    have h1 : prefixRank t m (by omega) + 1 ≤ prefixRadixProd G d m (by omega) := ih (by omega)
    have h2 : (t.coord ⟨m, hm⟩).val < oddCount G d ⟨m, hm⟩ + 1 := (t.coord ⟨m, hm⟩).isLt
    nlinarith

private theorem prefixRank_eq_of_agree {G : ParityGame (Fin n)} {t₁ t₂ : OddTuple G d} (m : ℕ)
    (hm : m ≤ d / 2) (h : ∀ r : Fin (d / 2), r.val < m → t₁.coord r = t₂.coord r) :
    prefixRank t₁ m hm = prefixRank t₂ m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [prefixRank]
    rw [ih (by omega) (fun r hr => h r (by omega)), h ⟨m, hm⟩ (Nat.lt_succ_self m)]

private theorem prefixRank_lt_of_lt_at {G : ParityGame (Fin n)} {t₁ t₂ : OddTuple G d}
    {j : Fin (d / 2)}
    (hpre : ∀ r : Fin (d / 2), r < j → t₁.coord r = t₂.coord r) (hj : t₁.coord j < t₂.coord j)
    (m : ℕ) (hm : m ≤ d / 2) (hjm : j.val < m) :
    prefixRank t₁ m hm < prefixRank t₂ m hm := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [prefixRank]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hlt | heq
    · have h1 : prefixRank t₁ m (by omega) + 1 ≤ prefixRank t₂ m (by omega) := ih (by omega) hlt
      have h2 : (t₁.coord ⟨m, hm⟩).val < oddCount G d ⟨m, hm⟩ + 1 := (t₁.coord ⟨m, hm⟩).isLt
      nlinarith
    · have hjeq : j = ⟨m, hm⟩ := Fin.ext heq
      have hagree : prefixRank t₁ m (by omega) = prefixRank t₂ m (by omega) :=
        prefixRank_eq_of_agree m (by omega) fun r hr =>
          hpre r (by simp only [Fin.lt_def, heq]; exact hr)
      rw [hagree]
      have hval : (t₁.coord ⟨m, hm⟩).val < (t₂.coord ⟨m, hm⟩).val := hjeq ▸ hj
      exact Nat.add_lt_add_left hval _

private theorem prefixRank_zero (G : ParityGame (Fin n)) (d : ℕ) (m : ℕ) (hm : m ≤ d / 2) :
    prefixRank (OddTuple.zero G d) m hm = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [prefixRank, ih (by omega), zero_mul, zero_add]
    rfl

/-- Mixed-radix integer rank of a finite progress tuple in `{0, ..., maxRank G d - 1}`. -/
@[expose] def OddTuple.rank {G : ParityGame (Fin n)} (t : OddTuple G d) : ℕ :=
  prefixRank t (d / 2) le_rfl

/-- Every finite `OddTuple` has mixed-radix rank strictly below `maxRank G d`. -/
theorem OddTuple.rank_lt_maxRank {G : ParityGame (Fin n)} (t : OddTuple G d) :
    t.rank < maxRank G d := by
  have hfull : prefixRadixProd G d (d / 2) le_rfl = maxRank G d := by
    rw [prefixRadixProd_eq_prod]; rfl
  rw [rank, ← hfull]
  exact prefixRank_lt_prod t (d / 2) le_rfl

private theorem OddTuple.rank_strictMono {G : ParityGame (Fin n)} :
    StrictMono (OddTuple.rank (G := G) (d := d)) := by
  intro t₁ t₂ ⟨j, hpre, hj⟩
  exact prefixRank_lt_of_lt_at hpre hj (d / 2) le_rfl j.isLt

private theorem OddTuple.rank_bot (G : ParityGame (Fin n)) (d : ℕ) : (⊥ : OddTuple G d).rank = 0 :=
  prefixRank_zero G d (d / 2) le_rfl

/-- Mixed-radix integer rank of `x : ProgVal G d` in `{0, ..., maxRank G d}`,
with `⊤ ↦ maxRank G d`. -/
@[expose] def ProgVal.rank {G : ParityGame (Fin n)} : ProgVal G d → ℕ
  | (t : OddTuple G d) => t.rank
  | ⊤ => maxRank G d

private theorem ProgVal.rank_strictMono {G : ParityGame (Fin n)} :
    StrictMono (ProgVal.rank (G := G) (d := d)) := by
  intro x y hxy
  cases x with
  | none => exact absurd hxy not_top_lt
  | some t₁ =>
    cases y with
    | none => exact t₁.rank_lt_maxRank
    | some t₂ => exact OddTuple.rank_strictMono (WithTop.coe_lt_coe.mp hxy)

/-- Strict order-preserving equivalence for `ProgVal.rank`. -/
theorem ProgVal.rank_lt_iff {G : ParityGame (Fin n)} {x y : ProgVal G d} :
    x.rank < y.rank ↔ x < y :=
  ProgVal.rank_strictMono.lt_iff_lt

/-- Order-preserving equivalence for `ProgVal.rank`. -/
theorem ProgVal.rank_le_iff {G : ParityGame (Fin n)} {x y : ProgVal G d} :
    x.rank ≤ y.rank ↔ x ≤ y :=
  ProgVal.rank_strictMono.le_iff_le

/-- Every progress value has rank at most `maxRank G d`. -/
theorem ProgVal.rank_le_maxRank {G : ParityGame (Fin n)} (x : ProgVal G d) :
    x.rank ≤ maxRank G d := by
  cases x with
  | none => exact le_rfl
  | some t => exact le_of_lt t.rank_lt_maxRank

/-- Bottom progress value `⊥` has rank `0`. -/
theorem ProgVal.rank_bot (G : ParityGame (Fin n)) (d : ℕ) : (⊥ : ProgVal G d).rank = 0 :=
  OddTuple.rank_bot G d

/-! #### Exact Integer AM-GM and Balanced Discrete Ceiling Product Bounds -/

private theorem int_bernoulli_nonneg (u δ : ℤ) (hu : 0 ≤ u) (hsum : 0 ≤ u + δ) :
    ∀ m : ℕ, 1 ≤ m → u ^ m + (m : ℤ) * u ^ (m - 1) * δ ≤ (u + δ) ^ m
  | 0, hm => by omega
  | 1, _ => by
    simp only [pow_one, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul, le_refl]
  | m + 2, _ => by
    have ih := int_bernoulli_nonneg u δ hu hsum (m + 1) (by omega)
    have hmul : (u ^ (m + 1) + ((m + 1 : ℕ) : ℤ) * u ^ m * δ) * (u + δ) ≤
        (u + δ) ^ (m + 1) * (u + δ) :=
      mul_le_mul_of_nonneg_right ih hsum
    have hsq : 0 ≤ ((m + 1 : ℕ) : ℤ) * u ^ m * (δ * δ) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu m)) (mul_self_nonneg δ)
    have hexp :
        (u ^ (m + 1) + ((m + 1 : ℕ) : ℤ) * u ^ m * δ) * (u + δ) =
          u ^ (m + 2) + ((m + 2 : ℕ) : ℤ) * u ^ (m + 1) * δ +
            ((m + 1 : ℕ) : ℤ) * u ^ m * (δ * δ) := by
      push_cast; ring
    have hrhs : (u + δ) ^ (m + 1) * (u + δ) = (u + δ) ^ (m + 2) := by ring
    change u ^ (m + 2) + ((m + 2 : ℕ) : ℤ) * u ^ (m + 1) * δ ≤ (u + δ) ^ (m + 2)
    linarith

private theorem nat_am_gm_step (k A B : ℕ) :
    (k + 1) ^ (k + 1) * A ^ k * B ≤ (k * A + B) ^ (k + 1) := by
  have hZ : (((k + 1) ^ (k + 1) * A ^ k * B : ℕ) : ℤ) ≤ (((k * A + B) ^ (k + 1) : ℕ) : ℤ) := by
    let u : ℤ := ((k + 1 : ℕ) : ℤ) * (A : ℤ)
    let δ : ℤ := (B : ℤ) - (A : ℤ)
    have hu : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hsum : u + δ = ((k * A + B : ℕ) : ℤ) := by simp only [u, δ]; push_cast; ring
    have hbern := int_bernoulli_nonneg u δ hu (hsum ▸ Nat.cast_nonneg _) (k + 1) (by omega)
    rw [hsum] at hbern
    have hup : u ^ k = ((k + 1 : ℕ) : ℤ) ^ k * (A : ℤ) ^ k := mul_pow _ _ k
    have hlhs : u ^ (k + 1) + ((k + 1 : ℕ) : ℤ) * u ^ k * δ =
        (((k + 1) ^ (k + 1) * A ^ k * B : ℕ) : ℤ) := by
      calc u ^ (k + 1) + ((k + 1 : ℕ) : ℤ) * u ^ k * δ
          = u ^ k * (u + ((k + 1 : ℕ) : ℤ) * δ) := by ring
        _ = ((k + 1 : ℕ) : ℤ) ^ k * (A : ℤ) ^ k *
              (((k + 1 : ℕ) : ℤ) * (A : ℤ) + ((k + 1 : ℕ) : ℤ) * ((B : ℤ) - (A : ℤ))) := by
            rw [hup]
        _ = (((k + 1) ^ (k + 1) * A ^ k * B : ℕ) : ℤ) := by push_cast; ring
    have hrhs : (((k * A + B : ℕ) : ℤ)) ^ (k + 1) = (((k * A + B) ^ (k + 1) : ℕ) : ℤ) := by
      push_cast; rfl
    change u ^ (k + 1) + ((k + 1 : ℕ) : ℤ) * u ^ k * δ ≤ _ at hbern
    linarith
  exact_mod_cast hZ

/-- Purely elementary integer AM-GM inequality: `k^k * ∏ a_j ≤ (∑ a_j)^k`. -/
theorem nat_am_gm (k : ℕ) (a : Fin k → ℕ) :
    k ^ k * ∏ j : Fin k, a j ≤ (∑ j : Fin k, a j) ^ k := by
  induction k with
  | zero => simp only [pow_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one, le_refl]
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    set P := ∏ j : Fin k, a j.castSucc
    set S := ∑ j : Fin k, a j.castSucc
    set x := a (Fin.last k)
    have hih : k ^ k * P ≤ S ^ k := ih (fun j => a j.castSucc)
    by_cases hk : k = 0
    · subst hk
      simp only [pow_one, one_mul, Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty,
        zero_add, le_refl, P, S]
    · have hk1 : 0 < k := Nat.pos_of_ne_zero hk
      have hmul : k ^ k * ((k + 1) ^ (k + 1) * (P * x)) ≤ k ^ k * (S + x) ^ (k + 1) := by
        have h1 : k * (k ^ k * ((k + 1) ^ (k + 1) * (P * x))) ≤
            k * (k ^ k * (S + x) ^ (k + 1)) := by
          calc k * (k ^ k * ((k + 1) ^ (k + 1) * (P * x)))
              = (k + 1) ^ (k + 1) * (k ^ k * P) * (k * x) := by ring
            _ ≤ (k + 1) ^ (k + 1) * S ^ k * (k * x) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hih)
            _ ≤ (k * S + k * x) ^ (k + 1) := nat_am_gm_step k S (k * x)
            _ = (k * (S + x)) ^ (k + 1) := by rw [Nat.mul_add]
            _ = k ^ (k + 1) * (S + x) ^ (k + 1) := Nat.mul_pow k (S + x) (k + 1)
            _ = k * (k ^ k * (S + x) ^ (k + 1)) := by ring
        exact Nat.le_of_mul_le_mul_left h1 hk1
      exact Nat.le_of_mul_le_mul_left hmul (pow_pos hk1 k)

/-- Exact integer AM-GM bound on Jurdziński's lattice size:
`(d / 2)^(d / 2) * ∏ (oddCount G d j + 1) ≤ (n + d / 2)^(d / 2)`. -/
theorem maxRank_am_gm_bound (G : ParityGame (Fin n)) (d : ℕ) :
    (d / 2) ^ (d / 2) * maxRank G d ≤ (n + d / 2) ^ (d / 2) := by
  have hsum : ∑ j : Fin (d / 2), (oddCount G d j + 1) ≤ n + d / 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
    exact Nat.add_le_add_right (sum_oddCount_le G d) (d / 2)
  calc (d / 2) ^ (d / 2) * maxRank G d
      ≤ (∑ j : Fin (d / 2), (oddCount G d j + 1)) ^ (d / 2) :=
        nat_am_gm (d / 2) (fun j => oddCount G d j + 1)
    _ ≤ (n + d / 2) ^ (d / 2) := Nat.pow_le_pow_left hsum (d / 2)

private theorem exists_balanced_max_prod (k S : ℕ) (a : Fin k → ℕ)
    (hsum : ∑ j : Fin k, a j = S) :
    ∃ f : Fin k → Fin (S + 1),
      ∑ j : Fin k, (f j).val = S ∧
      ∏ j : Fin k, a j ≤ ∏ j : Fin k, (f j).val ∧
      (∏ j : Fin k, (f j).val = 0 ∨ ∀ i j : Fin k, (f i).val ≤ (f j).val + 1) := by
  classical
  let dom : Finset (Fin k → Fin (S + 1)) :=
    Finset.univ.filter fun f => ∑ j : Fin k, (f j).val = S
  have ha_mem : (fun j : Fin k => (⟨a j, by
      have hle : a j ≤ ∑ i : Fin k, a i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega⟩ : Fin (S + 1))) ∈ dom := by
    simp only [dom, mem_filter, mem_univ, true_and]; exact hsum
  obtain ⟨f, hf_mem, hf_max⟩ :=
    Finset.exists_max_image dom (fun g => ∏ j : Fin k, (g j).val) ⟨_, ha_mem⟩
  have hf_sum : ∑ j : Fin k, (f j).val = S := (Finset.mem_filter.mp hf_mem).2
  refine ⟨f, hf_sum, hf_max _ ha_mem, ?_⟩
  by_cases hzero : ∏ j : Fin k, (f j).val = 0
  · exact Or.inl hzero
  · refine Or.inr fun i j => ?_
    have hpos : ∀ r : Fin k, 0 < (f r).val := fun r => Nat.pos_of_ne_zero fun hr0 =>
      hzero (Finset.prod_eq_zero (Finset.mem_univ r) hr0)
    by_contra hbig
    have hne_ij : i ≠ j := by intro heq; subst heq; omega
    have hpair_le : (f i).val + (f j).val ≤ S :=
      calc (f i).val + (f j).val
          = ∑ r ∈ ({i, j} : Finset (Fin k)), (f r).val :=
            (Finset.sum_pair (f := fun r => (f r).val) hne_ij).symm
        _ ≤ ∑ r : Fin k, (f r).val := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = S := hf_sum
    let g : Fin k → Fin (S + 1) := fun r =>
      if r = i then ⟨(f i).val - 1, by omega⟩
      else if r = j then ⟨(f j).val + 1, by omega⟩
      else f r
    have hgi : (g i).val = (f i).val - 1 := by simp only [g, ↓reduceIte]
    have hgj : (g j).val = (f j).val + 1 := by simp only [g, hne_ij.symm, ↓reduceIte]
    have hrest_eq : ∀ r ∈ (Finset.univ.erase i).erase j, (g r).val = (f r).val := fun r hr => by
      have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
      have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp only [g, hri, hrj, ↓reduceIte]
    have hg_sum : ∑ r : Fin k, (g r).val = S := by
      have hsplit (h : Fin k → ℕ) :
          ∑ r : Fin k, h r = h i + h j + ∑ r ∈ (Finset.univ.erase i).erase j, h r := by
        rw [← Finset.add_sum_erase _ h (Finset.mem_univ i),
          ← Finset.add_sum_erase _ h (Finset.mem_erase.mpr ⟨hne_ij.symm, Finset.mem_univ j⟩)]
        ring
      have h1 := hsplit (fun r => (g r).val)
      have h2 := hsplit (fun r => (f r).val)
      rw [Finset.sum_congr rfl hrest_eq, hgi, hgj] at h1; omega
    have hstrict : (f i).val * (f j).val < (g i).val * (g j).val := by
      rw [hgi, hgj]
      obtain ⟨u, hu⟩ : ∃ u, (f i).val = (f j).val + u + 2 := ⟨(f i).val - (f j).val - 2, by omega⟩
      rw [hu, show (f j).val + u + 2 - 1 = (f j).val + u + 1 by omega]; nlinarith
    have hlt_prod : ∏ r : Fin k, (f r).val < ∏ r : Fin k, (g r).val := by
      have hsplit (h : Fin k → ℕ) :
          ∏ r : Fin k, h r = h i * h j * ∏ r ∈ (Finset.univ.erase i).erase j, h r := by
        rw [← Finset.mul_prod_erase _ h (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ h (Finset.mem_erase.mpr ⟨hne_ij.symm, Finset.mem_univ j⟩)]
        ring
      rw [hsplit (fun r => (f r).val), hsplit (fun r => (g r).val), Finset.prod_congr rfl hrest_eq]
      exact Nat.mul_lt_mul_of_pos_right hstrict (Finset.prod_pos fun r _ => hpos r)
    exact not_lt_of_ge (hf_max g (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg_sum⟩)) hlt_prod

/-- Discrete smoothing: the product of `k` naturals summing to `S` is maximized by the balanced
tuple with `S % k` entries of `S / k + 1` and `k - S % k` entries of `S / k`. -/
private theorem nat_prod_le_balanced (k : ℕ) (hk : 1 ≤ k) (S : ℕ) (a : Fin k → ℕ)
    (hsum : ∑ j : Fin k, a j = S) :
    ∏ j : Fin k, a j ≤ (S / k + 1) ^ (S % k) * (S / k) ^ (k - S % k) := by
  obtain ⟨f, hf_sum, ha_le, hzero | hbal⟩ := exists_balanced_max_prod k S a hsum
  · rw [hzero] at ha_le; exact le_trans ha_le (Nat.zero_le _)
  · obtain ⟨imin, _, hmin⟩ :=
      Finset.exists_min_image Finset.univ (fun r : Fin k => (f r).val) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    let q := (f imin).val
    let hiSet : Finset (Fin k) := Finset.univ.filter fun r => (f r).val = q + 1
    let loSet : Finset (Fin k) := Finset.univ.filter fun r => (f r).val = q
    have hdisj : Disjoint hiSet loSet := Finset.disjoint_left.mpr fun r hr1 hr2 => by
      have h1 := (Finset.mem_filter.mp hr1).2; have h2 := (Finset.mem_filter.mp hr2).2; omega
    have hunion : hiSet ∪ loSet = Finset.univ := by
      ext r; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, hiSet, loSet]
      have h1 := hmin r (Finset.mem_univ r); have h2 := hbal r imin; omega
    have hcard_sum : hiSet.card + loSet.card = k := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hsum_eq : S = k * q + hiSet.card := by
      have h1 : ∑ r ∈ hiSet, (f r).val = hiSet.card * (q + 1) := by
        rw [Finset.sum_congr rfl (fun r hr => (Finset.mem_filter.mp hr).2),
          Finset.sum_const, smul_eq_mul]
      have h2 : ∑ r ∈ loSet, (f r).val = loSet.card * q := by
        rw [Finset.sum_congr rfl (fun r hr => (Finset.mem_filter.mp hr).2),
          Finset.sum_const, smul_eq_mul]
      calc S = hiSet.card * (q + 1) + loSet.card * q := by
            rw [← hf_sum, ← hunion, Finset.sum_union hdisj, h1, h2]
        _ = (hiSet.card + loSet.card) * q + hiSet.card := by ring
        _ = k * q + hiSet.card := by rw [hcard_sum]
    have hhi_lt : hiSet.card < k := by
      have hlo_pos : 0 < loSet.card :=
        Finset.card_pos.mpr ⟨imin, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      omega
    have hq_eq : S / k = q := by
      rw [hsum_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hhi_lt, add_zero]
    have hr_eq : S % k = hiSet.card := by
      rw [hsum_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hhi_lt]
    have hprod_eq : ∏ r : Fin k, (f r).val = (q + 1) ^ hiSet.card * q ^ loSet.card := by
      rw [← hunion, Finset.prod_union hdisj,
        Finset.prod_congr rfl (fun r hr => (Finset.mem_filter.mp hr).2),
        Finset.prod_congr rfl (fun r hr => (Finset.mem_filter.mp hr).2),
        Finset.prod_const, Finset.prod_const]
    have hlo_eq : k - hiSet.card = loSet.card := by omega
    rw [hq_eq, hr_eq, hlo_eq, ← hprod_eq]
    exact ha_le

/-- Balanced discrete ceiling bound on Jurdziński's lattice size with zero `ℕ` truncation loss:
`∏ (oddCount G d j + 1) ≤ (n / k + 2)^(n % k) * (n / k + 1)^(k - n % k)` for `k = d / 2 ≥ 1`. -/
theorem maxRank_discrete_balanced_bound (G : ParityGame (Fin n)) (d : ℕ) (hk : 1 ≤ d / 2) :
    maxRank G d ≤
      (n / (d / 2) + 2) ^ (n % (d / 2)) * (n / (d / 2) + 1) ^ (d / 2 - n % (d / 2)) := by
  let k := d / 2
  let S := ∑ j : Fin k, (oddCount G d j + 1)
  have hS_le : S ≤ n + k := by
    simp only [S]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
    exact Nat.add_le_add_right (sum_oddCount_le G d) k
  let idx0 : Fin k := ⟨0, hk⟩
  let b : Fin k → ℕ :=
    fun j => if j = idx0 then oddCount G d j + 1 + (n + k - S) else oddCount G d j + 1
  have hb_sum : ∑ j : Fin k, b j = n + k := by
    have h1 := Finset.add_sum_erase Finset.univ b (Finset.mem_univ idx0)
    have h2 := Finset.add_sum_erase Finset.univ (fun j : Fin k => oddCount G d j + 1)
      (Finset.mem_univ idx0)
    have hrest : ∑ j ∈ Finset.univ.erase idx0, b j =
        ∑ j ∈ Finset.univ.erase idx0, (oddCount G d j + 1) :=
      Finset.sum_congr rfl fun j hj => by simp only [b, (Finset.mem_erase.mp hj).1, ↓reduceIte]
    have hb0 : b idx0 = oddCount G d idx0 + 1 + (n + k - S) := by simp only [b, ↓reduceIte]
    rw [← h1, hrest, hb0]
    omega
  have hprod_le : maxRank G d ≤ ∏ j : Fin k, b j :=
    Finset.prod_le_prod fun j _ => by simp only [b]; split_ifs <;> omega
  have hbal := nat_prod_le_balanced k hk (n + k) b hb_sum
  rw [Nat.add_div_right n hk, Nat.add_mod_right n k] at hbal
  exact le_trans hprod_le hbal

/-- Truncation-free `ℕ` ceiling power bound `∏ (oddCount G d j + 1) ≤ (⌈n / k⌉ + 1)^k`
(written in exact `ℕ` arithmetic as `((n + k - 1) / k + 1)^k`). -/
theorem maxRank_ceil_bound (G : ParityGame (Fin n)) (d : ℕ) (hk : 1 ≤ d / 2) :
    maxRank G d ≤ ((n + d / 2 - 1) / (d / 2) + 1) ^ (d / 2) := by
  let k := d / 2
  have hbal := maxRank_discrete_balanced_bound G d hk
  by_cases hmod : n % k = 0
  · rw [hmod, pow_zero, one_mul, Nat.sub_zero] at hbal
    exact le_trans hbal
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1) k)
  · have hlt : n % k < k := Nat.mod_lt n hk
    have hdiv := Nat.div_add_mod n k
    have hmpos : 1 ≤ n % k := Nat.pos_of_ne_zero hmod
    have heq : n + k - 1 = k * (n / k + 1) + (n % k - 1) := by
      have hmul : k * (n / k + 1) = k * (n / k) + k := by ring
      omega
    have hrem : n % k - 1 < k := by omega
    have hceil : (n + k - 1) / k = n / k + 1 := by
      rw [heq, Nat.mul_add_div hk, Nat.div_eq_of_lt hrem, add_zero]
    have h1 : n / k + 2 = (n + k - 1) / k + 1 := by omega
    have h2 : n / k + 1 ≤ (n + k - 1) / k + 1 := by omega
    calc maxRank G d
        ≤ (n / k + 2) ^ (n % k) * (n / k + 1) ^ (k - n % k) := hbal
      _ ≤ ((n + k - 1) / k + 1) ^ (n % k) * ((n + k - 1) / k + 1) ^ (k - n % k) := by
          rw [h1]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
      _ = ((n + k - 1) / k + 1) ^ (n % k + (k - n % k)) := (pow_add _ _ _).symm
      _ = ((n + k - 1) / k + 1) ^ k := by rw [Nat.add_sub_of_le (le_of_lt hlt)]

/-- When `d / 2` divides `n`, the balanced bound simplifies directly to
`(n / (d / 2) + 1)^(d / 2)`. -/
theorem maxRank_div_exact_of_dvd (G : ParityGame (Fin n)) (d : ℕ) (hk : 1 ≤ d / 2)
    (hdvd : d / 2 ∣ n) :
    maxRank G d ≤ (n / (d / 2) + 1) ^ (d / 2) := by
  have hbal := maxRank_discrete_balanced_bound G d hk
  have hmod : n % (d / 2) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  simpa only [hmod, pow_zero, one_mul, Nat.sub_zero] using hbal

/-- Coarse power bound in `n` for fixed priority bound `d`: `maxRank G d ≤ (n + 1)^(d / 2)`. -/
theorem maxRank_le_succ_pow (G : ParityGame (Fin n)) (d : ℕ) :
    maxRank G d ≤ (n + 1) ^ (d / 2) := by
  calc maxRank G d
      ≤ ∏ _j : Fin (d / 2), (n + 1) := Finset.prod_le_prod fun j _ => by
        have hle : oddCount G d j ≤ n := by
          simpa only [oddCount, Fintype.card_fin] using
            (Finset.card_le_univ (Finset.univ.filter fun v : Fin n => G.prio v = oddPrio d j))
        omega
    _ = (n + 1) ^ (d / 2) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Universal priority-independent upper bound on Jurdziński's lattice size:
`maxRank G d ≤ 2 ^ n` for all `n, d` (via `a + 1 ≤ 2 ^ a` and `∑ oddCount G d j ≤ n`). -/
theorem maxRank_le_two_pow (G : ParityGame (Fin n)) (d : ℕ) : maxRank G d ≤ 2 ^ n := by
  have hle : ∀ a : ℕ, a + 1 ≤ 2 ^ a := fun a => by
    induction a with
    | zero => decide
    | succ a ih => rw [pow_succ]; omega
  calc maxRank G d
      ≤ ∏ j : Fin (d / 2), 2 ^ (oddCount G d j) := Finset.prod_le_prod fun j _ =>
        hle (oddCount G d j)
    _ = 2 ^ (∑ j : Fin (d / 2), oddCount G d j) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (sum_oddCount_le G d)

/-! ### 3. Truncated Comparison, `prog`, and Monotone `lift` Operators -/

/-- Truncate a finite progress tuple `t` to priority `p`: retain odd-priority coordinates `≥ p`
(`j < truncLen d p`) and zero out lower coordinates. -/
@[expose] def OddTuple.trunc (G : ParityGame (Fin n)) (d p : ℕ) (t : OddTuple G d) :
    OddTuple G d where
  coord j := if j.val < truncLen d p then t.coord j else ⟨0, Nat.succ_pos _⟩

/-- Truncation preserves coordinates strictly below `truncLen d p`. -/
theorem OddTuple.trunc_coord_lt {G : ParityGame (Fin n)} {p : ℕ} {t : OddTuple G d}
    {j : Fin (d / 2)} (hj : j.val < truncLen d p) :
    (t.trunc G d p).coord j = t.coord j := by
  simp only [trunc, hj, ↓reduceIte]

/-- Truncation zeroes coordinates at or above `truncLen d p`. -/
theorem OddTuple.trunc_coord_ge {G : ParityGame (Fin n)} {p : ℕ} {t : OddTuple G d}
    {j : Fin (d / 2)} (hj : truncLen d p ≤ j.val) :
    (t.trunc G d p).coord j = ⟨0, Nat.succ_pos _⟩ := by
  simp only [trunc, not_lt_of_ge hj, ↓reduceIte]

private theorem OddTuple.trunc_le_self (G : ParityGame (Fin n)) (d p : ℕ) (t : OddTuple G d) :
    t.trunc G d p ≤ t := by
  rcases OddTuple.lt_trichotomy_aux (t.trunc G d p) t with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr heq
  · obtain ⟨j, _, hj⟩ := hgt
    by_cases hlt : j.val < truncLen d p
    · rw [trunc_coord_lt hlt] at hj; exact absurd hj (_root_.lt_irrefl _)
    · rw [trunc_coord_ge (le_of_not_gt hlt)] at hj; exact absurd hj (Fin.not_lt_zero _)

private theorem OddTuple.trunc_mono (G : ParityGame (Fin n)) (d p : ℕ) :
    Monotone (OddTuple.trunc G d p) := by
  intro t₁ t₂ hle
  rcases hle with ⟨j, hpre, hj⟩ | rfl
  · by_cases hcut : j.val < truncLen d p
    · refine Or.inl ⟨j, fun r hr => ?_, ?_⟩
      · have hrcut : r.val < truncLen d p := Nat.lt_trans hr hcut
        rw [trunc_coord_lt hrcut, trunc_coord_lt hrcut]; exact hpre r hr
      · rw [trunc_coord_lt hcut, trunc_coord_lt hcut]; exact hj
    · refine Or.inr (OddTuple.ext fun r => ?_)
      by_cases hr : r.val < truncLen d p
      · have hrj : r < j := by simp only [Fin.lt_def]; omega
        rw [trunc_coord_lt hr, trunc_coord_lt hr]; exact hpre r hrj
      · rw [trunc_coord_ge (le_of_not_gt hr), trunc_coord_ge (le_of_not_gt hr)]
  · exact le_rfl

private theorem OddTuple.trunc_trunc_of_le {G : ParityGame (Fin n)} {p q : ℕ} (hpq : q ≤ p)
    (t : OddTuple G d) : (t.trunc G d q).trunc G d p = t.trunc G d p := by
  apply OddTuple.ext; intro j
  have hcut : truncLen d p ≤ truncLen d q := truncLen_antitone hpq
  by_cases hj : j.val < truncLen d p
  · rw [trunc_coord_lt hj, trunc_coord_lt (lt_of_lt_of_le hj hcut), trunc_coord_lt hj]
  · rw [trunc_coord_ge (le_of_not_gt hj), trunc_coord_ge (le_of_not_gt hj)]

private theorem OddTuple.trunc_le_iff_le_trunc (G : ParityGame (Fin n)) (d p : ℕ)
    (t u : OddTuple G d) :
    t.trunc G d p ≤ u ↔ t.trunc G d p ≤ u.trunc G d p := by
  constructor
  · intro hle
    have hmon := OddTuple.trunc_mono G d p hle
    rwa [OddTuple.trunc_trunc_of_le le_rfl] at hmon
  · intro hle
    exact le_trans hle (OddTuple.trunc_le_self G d p u)

/-- Truncate `ProgVal G d` to priority `p`, keeping `⊤ ↦ ⊤`. -/
@[expose] def ProgVal.trunc (G : ParityGame (Fin n)) (d p : ℕ) : ProgVal G d → ProgVal G d
  | (t : OddTuple G d) => (t.trunc G d p : OddTuple G d)
  | ⊤ => ⊤

private theorem ProgVal.trunc_mono (G : ParityGame (Fin n)) (d p : ℕ) :
    Monotone (ProgVal.trunc G d p) := by
  intro x y hle
  cases x with
  | none =>
    have hy : y = ⊤ := top_unique hle
    subst hy; exact le_rfl
  | some t₁ =>
    cases y with
    | none => exact le_top
    | some t₂ =>
      exact WithTop.coe_le_coe.mpr (OddTuple.trunc_mono G d p (WithTop.coe_le_coe.mp hle))

/-- Truncated weak comparison `x ≤_p y` (Jurdziński's `y ≥_p x`): `⊤` dominates everything,
including `⊤`. -/
@[expose] def TruncLe (G : ParityGame (Fin n)) (d p : ℕ) (x y : ProgVal G d) : Prop :=
  x.trunc G d p ≤ y.trunc G d p

/-- Truncated strict comparison `x <_p y` with `⊤` convention (Jurdziński's `y >_p x`):
either `y = ⊤`, or `x.trunc G d p < y.trunc G d p`. -/
@[expose] def TruncLtTop (G : ParityGame (Fin n)) (d p : ℕ) (x y : ProgVal G d) : Prop :=
  y = ⊤ ∨ x.trunc G d p < y.trunc G d p

/-- Parity progress requirement across an edge from a vertex of priority `p` with value `y`
to a successor with value `x`: `y ≥_p x` when `p` is even, `y >_p x` when `p` is odd. -/
@[expose] def EdgeProgress (G : ParityGame (Fin n)) (d p : ℕ) (x y : ProgVal G d) : Prop :=
  if Even p then TruncLe G d p x y else TruncLtTop G d p x y

/-- `⊤` satisfies `EdgeProgress` against every successor value `x`. -/
theorem edgeProgress_top (G : ParityGame (Fin n)) (d p : ℕ) (x : ProgVal G d) :
    EdgeProgress G d p x ⊤ := by
  unfold EdgeProgress TruncLe TruncLtTop
  split_ifs
  · exact le_top
  · exact Or.inl rfl

private theorem edgeProgress_mono_left {G : ParityGame (Fin n)} {p : ℕ}
    {x₁ x₂ y : ProgVal G d} (hx : x₁ ≤ x₂) (h : EdgeProgress G d p x₂ y) :
    EdgeProgress G d p x₁ y := by
  unfold EdgeProgress TruncLe TruncLtTop at *
  split_ifs at h ⊢
  · exact le_trans (ProgVal.trunc_mono G d p hx) h
  · rcases h with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (lt_of_le_of_lt (ProgVal.trunc_mono G d p hx) hlt)

/-- Largest coordinate index `i < bound` where `t.coord i < oddCount G d i`, packaged with its
strict-bound proof for computable mixed-radix increment in `progStep`. -/
@[expose] def findIncIdx (G : ParityGame (Fin n)) (d : ℕ) (t : OddTuple G d) :
    (bound : ℕ) → bound ≤ d / 2 → Option { i : Fin (d / 2) // (t.coord i).val < oddCount G d i }
  | 0, _ => none
  | b + 1, hb =>
    let idx : Fin (d / 2) := ⟨b, hb⟩
    if hlt : (t.coord idx).val < oddCount G d idx then some ⟨idx, hlt⟩
    else findIncIdx G d t b (by omega)

private theorem findIncIdx_some {G : ParityGame (Fin n)} {t : OddTuple G d} {bound : ℕ}
    {hb : bound ≤ d / 2} {res : { i : Fin (d / 2) // (t.coord i).val < oddCount G d i }}
    (h : findIncIdx G d t bound hb = some res) :
    res.val.val < bound ∧
      ∀ j : Fin (d / 2), res.val < j → j.val < bound → (t.coord j).val = oddCount G d j := by
  induction bound with
  | zero => simp only [findIncIdx, reduceCtorEq] at h
  | succ b ih =>
    simp only [findIncIdx] at h
    split_ifs at h with hlt
    · cases h
      exact ⟨Nat.lt_succ_self b, fun j hjb hjb' => by
        have hlt_v : b < j.val := hjb; omega⟩
    · obtain ⟨h1, h2⟩ := ih (hb := by omega) h
      refine ⟨by omega, fun j hij hjb => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjb with hlt' | heq
      · exact h2 j hij hlt'
      · have hjeq : j = ⟨b, hb⟩ := Fin.ext heq
        rw [hjeq]
        have hle := Nat.le_of_lt_succ (t.coord ⟨b, hb⟩).isLt
        omega

private theorem findIncIdx_none {G : ParityGame (Fin n)} {t : OddTuple G d} {bound : ℕ}
    {hb : bound ≤ d / 2} (h : findIncIdx G d t bound hb = none) :
    ∀ j : Fin (d / 2), j.val < bound → (t.coord j).val = oddCount G d j := by
  induction bound with
  | zero => intro j hj; omega
  | succ b ih =>
    simp only [findIncIdx] at h
    by_cases hlt : (t.coord ⟨b, hb⟩).val < oddCount G d ⟨b, hb⟩
    · simp only [hlt, ↓reduceDIte, reduceCtorEq] at h
    · simp only [hlt, ↓reduceDIte] at h
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt' | heq
      · exact ih (hb := by omega) h j hlt'
      · have hjeq : j = ⟨b, hb⟩ := Fin.ext heq
        rw [hjeq]
        have hle := Nat.le_of_lt_succ (t.coord ⟨b, hb⟩).isLt
        omega

/-- Construct the incremented tuple at coordinate `i` (keeping `< i`, adding `1` at `i`,
zeroing `> i`). -/
@[expose] def OddTuple.incAt {G : ParityGame (Fin n)} (t : OddTuple G d) (i : Fin (d / 2))
    (hi : (t.coord i).val < oddCount G d i) : OddTuple G d where
  coord j :=
    if j < i then t.coord j
    else if hji : j = i then hji ▸ ⟨(t.coord i).val + 1, Nat.succ_lt_succ hi⟩
    else ⟨0, Nat.succ_pos _⟩

/-- Computable least progress-measure value `m` satisfying `EdgeProgress G d p x m`. -/
@[expose] def progStep (G : ParityGame (Fin n)) (d p : ℕ) (x : ProgVal G d) : ProgVal G d :=
  match x with
  | ⊤ => ⊤
  | (t : OddTuple G d) =>
    if p % 2 = 0 then
      (t.trunc G d p : OddTuple G d)
    else
      match findIncIdx G d t (truncLen d p) (truncLen_le d p) with
      | none => ⊤
      | some res => (t.incAt res.val res.property : OddTuple G d)

/-- Vertex-priority progress step `progStep G d (G.prio v) x` (matching Jurdziński's `Prog(ρ, v, w)`
when applied to `x = ρ w`). -/
@[expose] def prog (G : ParityGame (Fin n)) (d : ℕ) (v : Fin n) (x : ProgVal G d) : ProgVal G d :=
  progStep G d (G.prio v) x

private theorem incAt_trunc_and_lt {G : ParityGame (Fin n)} {p : ℕ} {t : OddTuple G d}
    {i : Fin (d / 2)} (hi_prop : (t.coord i).val < oddCount G d i) (hi_cut : i.val < truncLen d p) :
    (t.incAt i hi_prop).trunc G d p = t.incAt i hi_prop ∧
      t.trunc G d p < t.incAt i hi_prop := by
  refine ⟨OddTuple.ext fun j => ?_, ⟨i, fun r hr => ?_, ?_⟩⟩
  · by_cases hj : j.val < truncLen d p
    · exact OddTuple.trunc_coord_lt hj
    · rw [OddTuple.trunc_coord_ge (le_of_not_gt hj)]
      have hnotlt : ¬ (j < i) := by simp only [Fin.lt_def]; omega
      have hne : j ≠ i := fun heq => hj (heq ▸ hi_cut)
      simp only [OddTuple.incAt, hnotlt, hne, ↓reduceIte, ↓reduceDIte]
  · rw [OddTuple.trunc_coord_lt (Nat.lt_trans hr hi_cut)]
    simp only [OddTuple.incAt, hr, ↓reduceIte]
  · rw [OddTuple.trunc_coord_lt hi_cut]
    simp only [OddTuple.incAt, _root_.lt_irrefl i, ↓reduceIte, ↓reduceDIte]
    exact Nat.lt_succ_self _

private theorem incAt_le_of_trunc_lt {G : ParityGame (Fin n)} {p : ℕ} {t u : OddTuple G d}
    {i : Fin (d / 2)} (hi_prop : (t.coord i).val < oddCount G d i)
    (hi_max : ∀ j : Fin (d / 2), i < j → j.val < truncLen d p → (t.coord j).val = oddCount G d j)
    (hlt : t.trunc G d p < u.trunc G d p) :
    t.incAt i hi_prop ≤ u := by
  obtain ⟨r, hpre, hr⟩ := hlt
  have hr_cut : r.val < truncLen d p := by
    by_contra hnot
    rw [OddTuple.trunc_coord_ge (le_of_not_gt hnot),
      OddTuple.trunc_coord_ge (le_of_not_gt hnot)] at hr
    exact _root_.lt_irrefl _ hr
  rw [OddTuple.trunc_coord_lt hr_cut, OddTuple.trunc_coord_lt hr_cut] at hr
  have hr_le_i : r ≤ i := by
    by_contra hgt
    have hmax := hi_max r (lt_of_not_ge hgt) hr_cut
    have hule := Nat.le_of_lt_succ (u.coord r).isLt
    have hrv : (t.coord r).val < (u.coord r).val := hr
    omega
  have hpre_eq : ∀ s : Fin (d / 2), s < r → (t.incAt i hi_prop).coord s = u.coord s :=
    fun s hs => by
    have hs_cut : s.val < truncLen d p := Nat.lt_trans hs hr_cut
    have hst := hpre s hs
    rw [OddTuple.trunc_coord_lt hs_cut, OddTuple.trunc_coord_lt hs_cut] at hst
    simp only [OddTuple.incAt, lt_of_lt_of_le hs hr_le_i, ↓reduceIte, hst]
  rcases lt_or_eq_of_le hr_le_i with hri | hreq
  · exact Or.inl ⟨r, hpre_eq, by simp only [OddTuple.incAt, hri, ↓reduceIte]; exact hr⟩
  · subst hreq
    have hrv : (t.coord r).val < (u.coord r).val := hr
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hrv) with hgt | heq
    · exact Or.inl ⟨r, hpre_eq,
        by simp only [OddTuple.incAt, _root_.lt_irrefl r, ↓reduceIte, ↓reduceDIte]; exact hgt⟩
    · rcases OddTuple.lt_trichotomy_aux (t.incAt r hi_prop) u with hlt' | heq' | ⟨s, _, hs⟩
      · exact Or.inl hlt'
      · exact Or.inr heq'
      · exfalso
        rcases lt_trichotomy s r with hsr | rfl | hrs
        · rw [hpre_eq s hsr] at hs; exact _root_.lt_irrefl _ hs
        · simp only [OddTuple.incAt, _root_.lt_irrefl s, ↓reduceIte, ↓reduceDIte] at hs
          have hsv : (u.coord s).val < (t.coord s).val + 1 := hs; omega
        · simp only [OddTuple.incAt, not_lt_of_gt hrs, ne_of_gt hrs, ↓reduceIte, ↓reduceDIte] at hs
          exact Fin.not_lt_zero _ hs

/-- Least-element / universal-property characterization of `progStep`: `progStep G d p x` is the
exact least element `y` satisfying `EdgeProgress G d p x y`. -/
theorem progStep_le_iff (G : ParityGame (Fin n)) (d p : ℕ) (x y : ProgVal G d) :
    progStep G d p x ≤ y ↔ EdgeProgress G d p x y := by
  induction x using WithTop.recTopCoe with
  | top =>
    simp only [progStep, top_le_iff, EdgeProgress, TruncLe, TruncLtTop]
    split_ifs <;> induction y using WithTop.recTopCoe <;> simp [ProgVal.trunc]
  | coe t =>
    by_cases hev : Even p
    · have hmod : p % 2 = 0 := Nat.even_iff.mp hev
      simp only [progStep, hmod, ↓reduceIte, EdgeProgress, hev, TruncLe]
      induction y using WithTop.recTopCoe with
      | top => simp only [ProgVal.trunc, le_top]
      | coe u =>
        simp only [ProgVal.trunc, WithTop.coe_le_coe]
        exact OddTuple.trunc_le_iff_le_trunc G d p t u
    · have hmod : ¬ (p % 2 = 0) := fun h0 => hev (Nat.even_iff.mpr h0)
      simp only [progStep, hmod, ↓reduceIte, EdgeProgress, hev, TruncLtTop]
      cases hfind : findIncIdx G d t (truncLen d p) (truncLen_le d p) with
      | none =>
        have hall := findIncIdx_none hfind
        simp only [top_le_iff]
        refine ⟨fun h => Or.inl h, ?_⟩
        rintro (rfl | hlt)
        · rfl
        · induction y using WithTop.recTopCoe with
          | top => rfl
          | coe u =>
            exfalso
            obtain ⟨j, _, hj⟩ := WithTop.coe_lt_coe.mp hlt
            by_cases hcut : j.val < truncLen d p
            · rw [OddTuple.trunc_coord_lt hcut, OddTuple.trunc_coord_lt hcut] at hj
              have hmax := hall j hcut; have hule := Nat.le_of_lt_succ (u.coord j).isLt
              have hjv : (t.coord j).val < (u.coord j).val := hj; omega
            · rw [OddTuple.trunc_coord_ge (le_of_not_gt hcut),
                OddTuple.trunc_coord_ge (le_of_not_gt hcut)] at hj
              exact _root_.lt_irrefl _ hj
      | some res =>
        obtain ⟨hi_cut, hi_max⟩ := findIncIdx_some hfind
        obtain ⟨i, hi_prop⟩ := res
        dsimp only at hi_cut hi_max ⊢
        obtain ⟨hm_trunc, ht_lt_m⟩ := incAt_trunc_and_lt hi_prop hi_cut
        induction y using WithTop.recTopCoe with
        | top => simp only [le_top, true_or]
        | coe u =>
          simp only [WithTop.coe_le_coe, ProgVal.trunc, WithTop.coe_lt_coe, WithTop.coe_ne_top,
            false_or]
          exact ⟨fun hmu => lt_of_lt_of_le ht_lt_m (hm_trunc ▸ OddTuple.trunc_mono G d p hmu),
            incAt_le_of_trunc_lt hi_prop hi_max⟩

/-- Monotonicity of `progStep G d p`. -/
theorem progStep_mono (G : ParityGame (Fin n)) (d p : ℕ) : Monotone (progStep G d p) := by
  intro x y hxy
  rw [progStep_le_iff]
  exact edgeProgress_mono_left hxy ((progStep_le_iff G d p y (progStep G d p y)).mp le_rfl)

private theorem foldl_min_le_iff {α : Type*} [LinearOrder α] (l : List (Fin n)) (f : Fin n → α)
    (init y : α) :
    l.foldl (fun acc w => min acc (f w)) init ≤ y ↔ init ≤ y ∨ ∃ w ∈ l, f w ≤ y := by
  induction l generalizing init with
  | nil => simp only [List.foldl_nil, List.not_mem_nil, false_and, exists_false, or_false]
  | cons a l ih =>
    simp only [List.foldl_cons, ih, min_le_iff, List.mem_cons, exists_eq_or_imp, or_assoc]

private theorem foldl_max_le_iff {α : Type*} [LinearOrder α] (l : List (Fin n)) (f : Fin n → α)
    (init y : α) :
    l.foldl (fun acc w => max acc (f w)) init ≤ y ↔ init ≤ y ∧ ∀ w ∈ l, f w ≤ y := by
  induction l generalizing init with
  | nil => simp only [List.foldl_nil, List.not_mem_nil, false_implies, implies_true, and_true]
  | cons a l ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons, forall_eq_or_imp, and_assoc]

private theorem foldl_min_mono {α : Type*} [LinearOrder α] (l : List (Fin n)) {f g : Fin n → α}
    (h : ∀ w, f w ≤ g w) : ∀ init₁ init₂ : α, init₁ ≤ init₂ →
      l.foldl (fun acc w => min acc (f w)) init₁ ≤ l.foldl (fun acc w => min acc (g w)) init₂ := by
  induction l with
  | nil => intro _ _ h0; exact h0
  | cons a l ih =>
    intro init₁ init₂ h0
    simp only [List.foldl_cons]
    exact ih _ _ (min_le_min h0 (h a))

private theorem foldl_max_mono {α : Type*} [LinearOrder α] (l : List (Fin n)) {f g : Fin n → α}
    (h : ∀ w, f w ≤ g w) : ∀ init₁ init₂ : α, init₁ ≤ init₂ →
      l.foldl (fun acc w => max acc (f w)) init₁ ≤ l.foldl (fun acc w => max acc (g w)) init₂ := by
  induction l with
  | nil => intro _ _ h0; exact h0
  | cons a l ih =>
    intro init₁ init₂ h0
    simp only [List.foldl_cons]
    exact ih _ _ (max_le_max h0 (h a))

private theorem exists_mem_eq_foldl_min {α : Type*} [LinearOrder α] [OrderTop α]
    (l : List (Fin n)) (f : Fin n → α) (hne : l ≠ []) :
    ∃ w ∈ l, f w = l.foldl (fun acc u => min acc (f u)) ⊤ := by
  have haux : ∀ (xs : List (Fin n)) (init : α),
      (xs.foldl (fun acc u => min acc (f u)) init = init) ∨
        ∃ w ∈ xs, f w = xs.foldl (fun acc u => min acc (f u)) init := by
    intro xs
    induction xs with
    | nil => intro init; exact Or.inl rfl
    | cons a xs ih =>
      intro init
      simp only [List.foldl_cons]
      rcases ih (min init (f a)) with heq | ⟨w, hw, hfw⟩
      · rcases min_choice init (f a) with hmin | hmin
        · exact Or.inl (heq.trans hmin)
        · exact Or.inr ⟨a, List.mem_cons_self, (heq.trans hmin).symm⟩
      · exact Or.inr ⟨w, List.mem_cons_of_mem a hw, hfw⟩
  cases l with
  | nil => exact absurd rfl hne
  | cons a xs =>
    simp only [List.foldl_cons, min_eq_right le_top]
    rcases haux xs (f a) with heq | ⟨w, hw, hfw⟩
    · exact ⟨a, List.mem_cons_self, heq.symm⟩
    · exact ⟨w, List.mem_cons_of_mem a hw, hfw⟩

/-- Single-vertex computable lift operator: `min` over out-neighbors for Even (`owner = true`),
`max` over out-neighbors for Odd (`owner = false`), implemented via `List.finRange` for direct
kernel reduction. -/
@[expose] def lift (G : ParityGame (Fin n)) [DecidableRel G.adj] (d : ℕ)
    (ρ : Fin n → ProgVal G d) (v : Fin n) : ProgVal G d :=
  if G.owner v = true then
    ((List.finRange n).filter fun w => decide (G.adj v w)).foldl
      (fun acc w => min acc (prog G d v (ρ w))) ⊤
  else
    ((List.finRange n).filter fun w => decide (G.adj v w)).foldl
      (fun acc w => max acc (prog G d v (ρ w))) ⊥

/-- Synchronous full-game lift operator applying `lift` at every vertex. -/
@[expose] def liftAll (G : ParityGame (Fin n)) [DecidableRel G.adj] (d : ℕ)
    (ρ : Fin n → ProgVal G d) : Fin n → ProgVal G d :=
  fun v => lift G d ρ v

/-- Inflationary single-vertex update used in asynchronous lifting schedules. -/
@[expose] def liftAt (G : ParityGame (Fin n)) [DecidableRel G.adj] (d : ℕ)
    (ρ : Fin n → ProgVal G d) (v : Fin n) : Fin n → ProgVal G d :=
  Function.update ρ v (max (ρ v) (lift G d ρ v))

/-- Predicate asserting that `ρ` is a valid Jurdziński parity progress measure for `G` at priority
cutoff `d`. -/
@[expose] def IsParityProgressMeasure (G : ParityGame (Fin n)) (d : ℕ)
    (ρ : Fin n → ProgVal G d) : Prop :=
  ∀ v : Fin n,
    if G.owner v = true then
      ∃ w : Fin n, G.adj v w ∧ EdgeProgress G d (G.prio v) (ρ w) (ρ v)
    else
      ∀ w : Fin n, G.adj v w → EdgeProgress G d (G.prio v) (ρ w) (ρ v)

/-- Monotonicity of `lift G d` at a vertex. -/
theorem lift_mono (G : ParityGame (Fin n)) [DecidableRel G.adj] (d : ℕ) (v : Fin n) :
    Monotone fun ρ : Fin n → ProgVal G d => lift G d ρ v := by
  intro ρ₁ ρ₂ hle
  dsimp only
  unfold lift
  split_ifs
  · exact foldl_min_mono _ (fun w => progStep_mono G d (G.prio v) (hle w)) ⊤ ⊤ le_rfl
  · exact foldl_max_mono _ (fun w => progStep_mono G d (G.prio v) (hle w)) ⊥ ⊥ le_rfl

/-- Monotonicity of synchronous lifting `liftAll G d`. -/
theorem liftAll_mono (G : ParityGame (Fin n)) [DecidableRel G.adj] (d : ℕ) :
    Monotone (liftAll G d) :=
  fun _ _ hle v => lift_mono G d v hle

/-- Single-vertex lifting `liftAt G d ρ v` is inflationary (`ρ ≤ liftAt G d ρ v`). -/
theorem le_liftAt (G : ParityGame (Fin n)) [DecidableRel G.adj] (d : ℕ)
    (ρ : Fin n → ProgVal G d) (v : Fin n) :
    ρ ≤ liftAt G d ρ v := by
  intro u
  dsimp only [liftAt]
  by_cases huv : u = v
  · subst huv; simp only [Function.update_self, le_max_left]
  · simp only [Function.update_of_ne huv, le_refl]

/-- Pre-fixed-point characterization of parity progress measures. -/
theorem isParityProgressMeasure_iff_lift_le (G : ParityGame (Fin n)) [DecidableRel G.adj] (d : ℕ)
    (ρ : Fin n → ProgVal G d) :
    IsParityProgressMeasure G d ρ ↔ ∀ v : Fin n, lift G d ρ v ≤ ρ v := by
  constructor
  · intro hpm v
    have hv := hpm v
    unfold lift
    by_cases hown : G.owner v = true
    · simp only [hown, ↓reduceIte] at hv ⊢
      obtain ⟨w, hw, hprog⟩ := hv
      rw [foldl_min_le_iff]
      refine Or.inr ⟨w, List.mem_filter.mpr ⟨List.mem_finRange w, decide_eq_true hw⟩, ?_⟩
      exact (progStep_le_iff G d (G.prio v) (ρ w) (ρ v)).mpr hprog
    · simp only [hown, Bool.false_eq_true, ↓reduceIte] at hv ⊢
      rw [foldl_max_le_iff]
      refine ⟨bot_le, fun w hw => ?_⟩
      exact (progStep_le_iff G d (G.prio v) (ρ w) (ρ v)).mpr
        (hv w (decide_eq_true_eq.mp (List.mem_filter.mp hw).2))
  · intro hle v
    have hv := hle v
    unfold lift at hv
    by_cases hown : G.owner v = true
    · simp only [hown, ↓reduceIte] at hv ⊢
      rw [foldl_min_le_iff] at hv
      rcases hv with htop | ⟨w, hw, hprog⟩
      · obtain ⟨w, hw⟩ := G.sinkFree v
        have hρtop : ρ v = ⊤ := top_unique htop
        rw [hρtop]
        exact ⟨w, hw, edgeProgress_top G d (G.prio v) (ρ w)⟩
      · exact ⟨w, decide_eq_true_eq.mp (List.mem_filter.mp hw).2,
          (progStep_le_iff G d (G.prio v) (ρ w) (ρ v)).mp hprog⟩
    · simp only [hown, Bool.false_eq_true, ↓reduceIte] at hv ⊢
      rw [foldl_max_le_iff] at hv
      intro w hw
      exact (progStep_le_iff G d (G.prio v) (ρ w) (ρ v)).mp
        (hv.2 w (List.mem_filter.mpr ⟨List.mem_finRange w, decide_eq_true hw⟩))

/-- Pre-fixed-point characterization in terms of `liftAll`. -/
theorem isParityProgressMeasure_iff_liftAll_le (G : ParityGame (Fin n)) [DecidableRel G.adj]
    (d : ℕ) (ρ : Fin n → ProgVal G d) :
    IsParityProgressMeasure G d ρ ↔ liftAll G d ρ ≤ ρ :=
  isParityProgressMeasure_iff_lift_le G d ρ

/-! ### 4. Soundness, Strategy Extraction, and Computable Least Fixed Point -/

/-- Explicit computable positional strategy for Even extracted from a progress measure `ρ`:
at each Even vertex `v`, picks the smallest out-neighbor minimizing `prog G d v (ρ w)` (matching
`lift G d ρ v`); at Odd vertices `v`, picks the smallest out-neighbor matching `lift G d ρ v`
(i.e. maximizing `prog G d v (ρ w)`), which is unused by Even. -/
@[expose] def evenStrategy (G : ParityGame (Fin n)) [DecidableRel G.adj] (d : ℕ)
    (ρ : Fin n → ProgVal G d) : PosStrategy (Fin n) := fun v =>
  match (List.finRange n).filter fun w =>
      decide (G.adj v w) && decide (prog G d v (ρ w) = lift G d ρ v) with
  | w :: _ => w
  | [] =>
    match (List.finRange n).filter fun w => decide (G.adj v w) with
    | w :: _ => w
    | [] => v

/-- `evenStrategy G d ρ` is a legal positional strategy for Even (`true`). -/
theorem evenStrategy_valid (G : ParityGame (Fin n)) [DecidableRel G.adj] (d : ℕ)
    (ρ : Fin n → ProgVal G d) :
    G.IsLegalPos true (evenStrategy G d ρ) := by
  intro v _
  unfold evenStrategy
  cases hbest : (List.finRange n).filter
      fun w => decide (G.adj v w) && decide (prog G d v (ρ w) = lift G d ρ v) with
  | cons w _ =>
    have hw : w ∈ (List.finRange n).filter
        fun u => decide (G.adj v u) && decide (prog G d v (ρ u) = lift G d ρ v) := by
      rw [hbest]; exact List.mem_cons_self
    exact decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hw).2).1
  | nil =>
    cases hnbr : (List.finRange n).filter fun w => decide (G.adj v w) with
    | cons w _ =>
      have hw : w ∈ (List.finRange n).filter fun u => decide (G.adj v u) := by
        rw [hnbr]; exact List.mem_cons_self
      exact decide_eq_true_eq.mp (List.mem_filter.mp hw).2
    | nil =>
      obtain ⟨w, hw⟩ := G.sinkFree v
      have hmem : w ∈ (List.finRange n).filter fun u => decide (G.adj v u) :=
        List.mem_filter.mpr ⟨List.mem_finRange w, decide_eq_true hw⟩
      rw [hnbr] at hmem
      exact absurd hmem List.not_mem_nil

private theorem evenStrategy_edgeProgress {G : ParityGame (Fin n)} [DecidableRel G.adj]
    {ρ : Fin n → ProgVal G d} (hpm : IsParityProgressMeasure G d ρ) {v w : Fin n}
    (he : G.adj v w) (hconf : G.owner v = true → w = evenStrategy G d ρ v) :
    EdgeProgress G d (G.prio v) (ρ w) (ρ v) := by
  have hle := (isParityProgressMeasure_iff_lift_le G d ρ).mp hpm v
  by_cases hown : G.owner v = true
  · have hw : w = evenStrategy G d ρ v := hconf hown
    subst hw
    let nbrs := (List.finRange n).filter fun u => decide (G.adj v u)
    have hnbrs_ne : nbrs ≠ [] := by
      obtain ⟨u, hu⟩ := G.sinkFree v
      exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true hu⟩)
    have hlift_eq : lift G d ρ v = nbrs.foldl (fun acc u => min acc (prog G d v (ρ u))) ⊤ := by
      simp only [lift, hown, ↓reduceIte, nbrs]
    obtain ⟨u, hu_mem, huf⟩ := exists_mem_eq_foldl_min nbrs (fun u => prog G d v (ρ u)) hnbrs_ne
    have hbest_mem : u ∈ (List.finRange n).filter
        fun x => decide (G.adj v x) && decide (prog G d v (ρ x) = lift G d ρ v) := by
      refine List.mem_filter.mpr ⟨List.mem_finRange u, Bool.and_eq_true _ _ |>.mpr ?_⟩
      exact ⟨(List.mem_filter.mp hu_mem).2, decide_eq_true (huf.trans hlift_eq.symm)⟩
    have hprog_eq : progStep G d (G.prio v) (ρ (evenStrategy G d ρ v)) = lift G d ρ v := by
      unfold evenStrategy
      cases hbest : (List.finRange n).filter
          fun x => decide (G.adj v x) && decide (prog G d v (ρ x) = lift G d ρ v) with
      | nil => rw [hbest] at hbest_mem; exact absurd hbest_mem List.not_mem_nil
      | cons w₀ _ =>
        have hw₀ : w₀ ∈ (List.finRange n).filter
            fun x => decide (G.adj v x) && decide (prog G d v (ρ x) = lift G d ρ v) := by
          rw [hbest]; exact List.mem_cons_self
        exact decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hw₀).2).2
    exact (progStep_le_iff G d (G.prio v) _ (ρ v)).mp (hprog_eq.symm ▸ hle)
  · have hv := hpm v
    simp only [hown, Bool.false_eq_true, ↓reduceIte] at hv
    exact hv w he

private theorem ne_top_of_edgeProgress {G : ParityGame (Fin n)} {p : ℕ} {x y : ProgVal G d}
    (h : EdgeProgress G d p x y) (hy : y ≠ ⊤) : x ≠ ⊤ := by
  intro hx; subst hx
  unfold EdgeProgress TruncLe TruncLtTop at h
  induction y using WithTop.recTopCoe with
  | top => exact hy rfl
  | coe u =>
    split_ifs at h
    · exact absurd h (not_le_of_gt (WithTop.coe_lt_top _))
    · rcases h with htop | hlt
      · exact WithTop.coe_ne_top htop
      · exact absurd hlt not_top_lt

private theorem trunc_step_of_edgeProgress {G : ParityGame (Fin n)} {q p : ℕ} (hqp : q ≤ p)
    {a b : OddTuple G d} (h : EdgeProgress G d q (a : ProgVal G d) (b : ProgVal G d)) :
    a.trunc G d p ≤ b.trunc G d p ∧ (q = p → Odd p → a.trunc G d p < b.trunc G d p) := by
  have hle_q : a.trunc G d q ≤ b.trunc G d q := by
    unfold EdgeProgress TruncLe TruncLtTop at h
    split_ifs at h
    · exact WithTop.coe_le_coe.mp h
    · rcases h with htop | hlt
      · exact absurd htop WithTop.coe_ne_top
      · exact le_of_lt (WithTop.coe_lt_coe.mp hlt)
  have hle_p : a.trunc G d p ≤ b.trunc G d p := by
    rw [← OddTuple.trunc_trunc_of_le hqp a, ← OddTuple.trunc_trunc_of_le hqp b]
    exact OddTuple.trunc_mono G d p hle_q
  refine ⟨hle_p, fun heq hodd => ?_⟩
  subst heq
  unfold EdgeProgress TruncLtTop at h
  simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte] at h
  rcases h with htop | hlt
  · exact absurd htop WithTop.coe_ne_top
  · exact WithTop.coe_lt_coe.mp hlt

/-- Soundness of Jurdziński progress measures: if `ρ` is a parity progress measure, then the
computable positional strategy `evenStrategy G d ρ` wins for Even against every history-dependent
Odd strategy from every vertex with `ρ v₀ ≠ ⊤`. -/
theorem soundness_evenStrategy {G : ParityGame (Fin n)} [DecidableRel G.adj]
    {ρ : Fin n → ProgVal G d} (hpm : IsParityProgressMeasure G d ρ)
    {v₀ : Fin n} (hv₀ : ρ v₀ ≠ ⊤) :
    G.PosWinsEvenFrom (evenStrategy G d ρ) v₀ := by
  refine ⟨evenStrategy_valid G d ρ, fun τ hτ => ?_⟩
  let σ := evenStrategy G d ρ
  let π : ℕ → Fin n := G.playOf σ.toHist τ v₀
  have hstep : ∀ t : ℕ, EdgeProgress G d (G.prio (π t)) (ρ (π (t + 1))) (ρ (π t)) := fun t =>
    evenStrategy_edgeProgress hpm
      (G.playOf_adj (evenStrategy_valid G d ρ).toHist hτ v₀ t)
      (fun hown => G.playOf_posEven_succ σ τ v₀ t hown)
  have hfin : ∀ t : ℕ, ρ (π t) ≠ ⊤ := by
    intro t
    induction t with
    | zero => simpa only [π, ParityGame.playOf_zero] using hv₀
    | succ t ih => exact ne_top_of_edgeProgress (hstep t) ih
  let μ : ℕ → OddTuple G d := fun t => (ρ (π t)).untop (hfin t)
  have hμ : ∀ t : ℕ, (μ t : ProgVal G d) = ρ (π t) := fun t => WithTop.coe_untop _ (hfin t)
  rcases G.evenWinsPlay_iff_limSup_and_not_odd π with ⟨_, _, hnot⟩
  rw [hnot]
  rintro ⟨p, hodd, hinf, T, hT⟩
  let f : ℕ → ℕ := fun k => ((μ (T + k)).trunc G d p).rank
  have hf_antitone : Antitone f := antitone_nat_of_succ_le fun k => by
    have hst := hstep (T + k)
    rw [← hμ (T + k + 1), ← hμ (T + k)] at hst
    exact OddTuple.rank_strictMono.monotone
      (trunc_step_of_edgeProgress (hT (T + k) (by omega)) hst).1
  let S : Set ℕ := Set.range f
  have hSne : S.Nonempty := ⟨f 0, 0, rfl⟩
  obtain ⟨k₀, hk₀⟩ := WellFounded.min_mem Nat.lt_wfRel.wf S hSne
  obtain ⟨s, hs, hps⟩ := hinf (T + k₀)
  let u := s - T
  have hsu : T + u = s := by omega
  have hst := hstep (T + u)
  rw [← hμ (T + u + 1), ← hμ (T + u)] at hst
  have hlt_val : f (u + 1) < f u := OddTuple.rank_strictMono
    ((trunc_step_of_edgeProgress (hT (T + u) (by omega)) hst).2 (hsu.symm ▸ hps) hodd)
  have hle_m : f u ≤ WellFounded.min Nat.lt_wfRel.wf S hSne := hk₀ ▸ hf_antitone (by omega)
  exact WellFounded.not_lt_min Nat.lt_wfRel.wf S (x := f (u + 1)) ⟨u + 1, rfl⟩
    (lt_of_lt_of_le hlt_val hle_m)

private theorem nat_add_one_mod (x m : ℕ) : (x % m + 1) % m = (x + 1) % m := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- No-odd-dominated-cycle theorem: any nonempty cyclic sequence `c` whose consecutive steps satisfy
`EdgeProgress` and starts at a finite vertex `ρ (c ⟨0, hL⟩) ≠ ⊤` has an even maximum priority. -/
theorem no_odd_dominated_cycle {G : ParityGame (Fin n)} {ρ : Fin n → ProgVal G d}
    {L : ℕ} (hL : 0 < L) (c : Fin L → Fin n)
    (hedge : ∀ i : Fin L,
      EdgeProgress G d (G.prio (c i)) (ρ (c ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩)) (ρ (c i)))
    (hfin0 : ρ (c ⟨0, hL⟩) ≠ ⊤) :
    ∃ i_max : Fin L, Even (G.prio (c i_max)) ∧
      ∀ j : Fin L, G.prio (c j) ≤ G.prio (c i_max) := by
  obtain ⟨i_max, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin L => G.prio (c i)) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  refine ⟨i_max, ?_, fun j => hmax j (Finset.mem_univ j)⟩
  have hfin : ∀ i : Fin L, ρ (c i) ≠ ⊤ := by
    have hwalk : ∀ k : ℕ, ρ (c ⟨k % L, Nat.mod_lt _ hL⟩) ≠ ⊤ := by
      intro k
      induction k with
      | zero => simpa only [Nat.zero_mod] using hfin0
      | succ k ih =>
        have hstep := hedge ⟨k % L, Nat.mod_lt _ hL⟩
        simp only [nat_add_one_mod] at hstep
        exact ne_top_of_edgeProgress hstep ih
    intro i
    simpa only [Nat.mod_eq_of_lt i.isLt] using hwalk i.val
  let μ : Fin L → OddTuple G d := fun i => (ρ (c i)).untop (hfin i)
  have hμ : ∀ i : Fin L, (μ i : ProgVal G d) = ρ (c i) := fun i => WithTop.coe_untop _ (hfin i)
  let p := G.prio (c i_max)
  by_contra hnoteven
  have hodd : Odd p := Nat.not_even_iff_odd.mp hnoteven
  have hstep_le : ∀ k : ℕ,
      (μ ⟨(k + 1) % L, Nat.mod_lt _ hL⟩).trunc G d p ≤
        (μ ⟨k % L, Nat.mod_lt _ hL⟩).trunc G d p := by
    intro k
    have hst := hedge ⟨k % L, Nat.mod_lt _ hL⟩
    simp only [nat_add_one_mod] at hst
    rw [← hμ _, ← hμ _] at hst
    exact (trunc_step_of_edgeProgress (hmax _ (Finset.mem_univ _)) hst).1
  have hchain : ∀ k : ℕ,
      (μ ⟨(i_max.val + 1 + k) % L, Nat.mod_lt _ hL⟩).trunc G d p ≤
        (μ ⟨(i_max.val + 1) % L, Nat.mod_lt _ hL⟩).trunc G d p := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have h1 := hstep_le (i_max.val + 1 + k)
      have hadd : i_max.val + 1 + k + 1 = i_max.val + 1 + (k + 1) := by omega
      rw [hadd] at h1
      exact le_trans h1 ih
  have hback := hchain (L - 1)
  have hwrap : (i_max.val + 1 + (L - 1)) % L = i_max.val := by
    have : i_max.val + 1 + (L - 1) = i_max.val + L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i_max.isLt]
  have hback' :
      (μ i_max).trunc G d p ≤ (μ ⟨(i_max.val + 1) % L, Nat.mod_lt _ hL⟩).trunc G d p := by
    have hidx : (⟨(i_max.val + 1 + (L - 1)) % L, Nat.mod_lt _ hL⟩ : Fin L) = i_max :=
      Fin.ext hwrap
    rwa [hidx] at hback
  have hstrict :
      (μ ⟨(i_max.val + 1) % L, Nat.mod_lt _ hL⟩).trunc G d p < (μ i_max).trunc G d p := by
    have hst := hedge i_max
    rw [← hμ _, ← hμ _] at hst
    exact (trunc_step_of_edgeProgress le_rfl hst).2 rfl hodd
  exact not_lt_of_ge hback' hstrict

/-! #### Computable Least Parity Progress Measure via Fixed-Point Iteration -/

/-- Sum of mixed-radix ranks across all vertices, bounded by `maxTotalRank G d`. -/
@[expose] def potential (G : ParityGame (Fin n)) (d : ℕ) (ρ : Fin n → ProgVal G d) : ℕ :=
  ∑ v : Fin n, (ρ v).rank

/-- Every progress measure assignment has potential at most `maxTotalRank G d`. -/
theorem potential_le_maxTotalRank (G : ParityGame (Fin n)) (d : ℕ) (ρ : Fin n → ProgVal G d) :
    potential G d ρ ≤ maxTotalRank G d := by
  calc potential G d ρ
      ≤ ∑ _v : Fin n, maxRank G d := Finset.sum_le_sum fun v _ => (ρ v).rank_le_maxRank
    _ = maxTotalRank G d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, maxTotalRank]

/-- Strictly increasing a progress-measure assignment strictly increases its total potential. -/
theorem potential_lt_of_lt {G : ParityGame (Fin n)} {ρ₁ ρ₂ : Fin n → ProgVal G d}
    (hle : ρ₁ ≤ ρ₂) (hne : ρ₁ ≠ ρ₂) : potential G d ρ₁ < potential G d ρ₂ := by
  have hex : ∃ v : Fin n, ρ₁ v < ρ₂ v := by
    by_contra hall; push Not at hall
    exact hne (funext fun v => le_antisymm (hle v) (hall v))
  obtain ⟨v, hv⟩ := hex
  exact Finset.sum_lt_sum (fun u _ => ProgVal.rank_le_iff.mpr (hle u))
    ⟨v, Finset.mem_univ v, ProgVal.rank_lt_iff.mpr hv⟩

/-- Computable least parity progress measure obtained by iterating `liftAll G d` from `⊥`
for `maxTotalRank G d` rounds. -/
@[expose] def leastProgressMeasure (G : ParityGame (Fin n)) [DecidableRel G.adj] (d : ℕ) :
    Fin n → ProgVal G d :=
  (liftAll G d)^[maxTotalRank G d] (fun _ => ⊥)

private theorem liftAll_iter_mono (G : ParityGame (Fin n)) [DecidableRel G.adj] (d : ℕ) (t : ℕ) :
    (liftAll G d)^[t] (fun _ => ⊥) ≤ (liftAll G d)^[t + 1] (fun _ => ⊥) := by
  induction t with
  | zero => intro v; exact bot_le
  | succ t ih =>
    rw [Function.iterate_succ_apply' (liftAll G d) t,
      Function.iterate_succ_apply' (liftAll G d) (t + 1)]
    exact liftAll_mono G d ih

private theorem liftAll_iter_fixed_of_eq {G : ParityGame (Fin n)} [DecidableRel G.adj] {t : ℕ}
    (heq : (liftAll G d)^[t] (fun _ => ⊥) = (liftAll G d)^[t + 1] (fun _ => ⊥)) :
    ∀ k : ℕ, (liftAll G d)^[t + k] (fun _ => ⊥) = (liftAll G d)^[t] (fun _ => ⊥)
  | 0 => rfl
  | k + 1 => by
    have ih := liftAll_iter_fixed_of_eq heq k
    rw [← Nat.add_assoc, Function.iterate_succ_apply' (liftAll G d), ih,
      ← Function.iterate_succ_apply' (liftAll G d), ← heq]

/-- `leastProgressMeasure G d` is a fixed point of synchronous lifting `liftAll G d`. -/
theorem leastProgressMeasure_fixed (G : ParityGame (Fin n)) [DecidableRel G.adj] (d : ℕ) :
    liftAll G d (leastProgressMeasure G d) = leastProgressMeasure G d := by
  have hex : ∃ t ≤ maxTotalRank G d,
      (liftAll G d)^[t] (fun _ => ⊥) = (liftAll G d)^[t + 1] (fun _ => ⊥) := by
    by_contra hnone; push Not at hnone
    have hpot : ∀ t ≤ maxTotalRank G d + 1,
        t ≤ potential G d ((liftAll G d)^[t] (fun _ => ⊥)) := by
      intro t ht
      induction t with
      | zero => exact Nat.zero_le _
      | succ t ih =>
        have hlt := potential_lt_of_lt (liftAll_iter_mono G d t) (hnone t (by omega))
        have hih := ih (by omega); omega
    have hbig := hpot (maxTotalRank G d + 1) le_rfl
    have hcap := potential_le_maxTotalRank G d ((liftAll G d)^[maxTotalRank G d + 1] (fun _ => ⊥))
    omega
  obtain ⟨t, ht, heq⟩ := hex
  have h1 : leastProgressMeasure G d = (liftAll G d)^[t] (fun _ => ⊥) := by
    unfold leastProgressMeasure
    rw [← Nat.add_sub_of_le ht]
    exact liftAll_iter_fixed_of_eq heq (maxTotalRank G d - t)
  rw [h1, ← Function.iterate_succ_apply' (liftAll G d) t, ← heq]

/-- `leastProgressMeasure G d` is a valid parity progress measure. -/
theorem leastProgressMeasure_isProgressMeasure (G : ParityGame (Fin n)) [DecidableRel G.adj]
    (d : ℕ) :
    IsParityProgressMeasure G d (leastProgressMeasure G d) := by
  rw [isParityProgressMeasure_iff_liftAll_le, leastProgressMeasure_fixed]

/-- `leastProgressMeasure G d` is pointwise least among all parity progress measures of `G`. -/
theorem leastProgressMeasure_le {G : ParityGame (Fin n)} [DecidableRel G.adj]
    {ρ : Fin n → ProgVal G d} (hpm : IsParityProgressMeasure G d ρ) :
    leastProgressMeasure G d ≤ ρ := by
  have hle : liftAll G d ρ ≤ ρ := (isParityProgressMeasure_iff_liftAll_le G d ρ).mp hpm
  have hiter : ∀ t : ℕ, (liftAll G d)^[t] (fun _ => ⊥) ≤ ρ := by
    intro t
    induction t with
    | zero => intro v; exact bot_le
    | succ t ih =>
      rw [Function.iterate_succ_apply' (liftAll G d) t]
      exact le_trans (liftAll_mono G d ih) hle
  exact hiter (maxTotalRank G d)

end Cslib.Algorithms.Games.ParitySPM
