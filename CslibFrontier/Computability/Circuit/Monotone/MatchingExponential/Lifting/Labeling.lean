/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Lifting.Approximation
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Circuits.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ExpectCalculus
import CslibFrontier.Probability.PMF.Union

/-!
# Labeling a small circuit

We go through the gates in order, and at each one we delete a few positive and a few negative
inputs, so that what the gate
accepts and what it rejects become narrow DNFs. A circuit with at most `2ᵛ` gates deletes so little
that everything is still
possible at its output. The walk then catches the liar. This is the argument of Proposition 4.8, for
any gadget.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open _root_.Finset Cslib.Probability

variable {V A R X : Type} [Fintype V] {k s : ℕ}

/-- The `k`-DNFs `D g` stand for the sets of inputs `S g`, and inherit their relations. -/
private structure Tracks (k : ℕ) (encode : (V → A) → PMF X) (S : Fin s → Set X) (D : Fin s → Set (V
    → A)) : Prop where
  dnf : ∀ g, IsDNF k (D g)
  sound : ∀ g, D g ⊆ possible encode (S g)
  full : ∀ g, (∀ x, x ∈ S g) → ∀ a, a ∈ D g
  /-- If a set is covered by earlier ones, then so is its DNF. -/
  cover : ∀ g (G : Set (Fin s)), (∀ g' ∈ G, g' < g) → (∀ x ∈ S g, ∃ g' ∈ G, x ∈ S g') → ∀ a ∈ D g,
      ∃ g' ∈ G, a ∈ D g'

omit [Fintype V] in
private theorem Tracks.subset {encode : (V → A) → PMF X} {S : Fin s → Set X} {D : Fin s → Set (V
    → A)} (h : Tracks k encode S D)
    {g g' : Fin s} (earlier : g' < g) (hS : S g ⊆ S g') : D g ⊆ D g' := fun a ha => by
  simpa using h.cover g {g'} (by simpa) (fun x hx => ⟨g', rfl, hS hx⟩) a ha

/-- For most positions, any `2ᵛ` sets of inputs are tracked by `k`-DNFs. -/
private theorem Approximable.tracks {ρ : PMF R} {encode : R → (V → A) → PMF X}
    (h : Approximable ρ encode k) (hs : s ≤ 2 ^ Fintype.card V) (S : Fin s → Set X) :
    (ρ.toOuterMeasure {r | ¬∃ D, Tracks k (encode r) S D}).toReal ≤ 3 / 2 ^ Fintype.card V := by
  obtain ⟨ν, δ, dnf, full⟩ := h
  choose remove few approximates using dnf
  replace hs : (s : ℝ) ≤ 2 ^ Fintype.card V := by exact_mod_cast hs
  -- The inputs that are deleted at the first `n` sets. They do not depend on the positions.
  obtain ⟨deleted, zero, succ⟩ : ∃ deleted : ℕ → Set X, deleted 0 = ∅ ∧
      ∀ g : Fin s, deleted (g + 1) = deleted g ∪ remove (S g \ deleted g) :=
    ⟨Nat.rec ∅ fun n Z =>
        if h : n < s then Z ∪ remove (S ⟨n, h⟩ \ Z) else Z, rfl, fun g => dite_eq_left g.isLt⟩
  have grows {m n} (hmn : m ≤ n) (hn : n ≤ s) : deleted m ⊆ deleted n := by
    induction hmn with
    | refl => exact subset_rfl
    | @step n _ ih => exact (ih (by omega)).trans (succ ⟨n, hn⟩ ▸ Set.subset_union_left)
  have measure (n) (hn : n ≤ s) :
      (ν.toOuterMeasure (deleted n)).toReal ≤ n * (δ / 2 ^ Fintype.card V) := by
    induction n with
    | zero => simp [zero]
    | succ n ih =>
      rw [succ ⟨n, hn⟩, Nat.cast_succ, add_one_mul]
      exact (PMF.toOuterMeasure_toReal_le_add ν (s := deleted n)
        (t := remove (S ⟨n, hn⟩ \ deleted n)) fun x hx => hx).trans
        (add_le_add (ih (by omega)) (few _))
  have all_possible := full (deleted s) <| (measure s le_rfl).trans <|
    (mul_le_mul_of_nonneg_right hs (ENNReal.toReal_nonneg.trans (few ∅))).trans_eq
      (by field_simp)
  have all_dnfs := (PMF.toOuterMeasure_toReal_le_card_mul ρ univ (c := 2 / 4 ^ Fintype.card V)
      (fun g : Fin s => {r | ¬∃ D, IsDNF k D ∧
        possible (encode r) ((S g \ deleted g) \ remove (S g \ deleted g)) ⊆ D ∧
          D ⊆ possible (encode r) (S g \ deleted g)})
      (E := {r | ∃ g : Fin s, ¬∃ D, IsDNF k D ∧
        possible (encode r) ((S g \ deleted g) \ remove (S g \ deleted g)) ⊆ D ∧
          D ⊆ possible (encode r) (S g \ deleted g)})
      (fun r ⟨g, hg⟩ => ⟨g, mem_univ g, hg⟩) fun g _ => approximates (S g \ deleted g)).trans <|
    mul_le_mul_of_nonneg_right (b := (Fintype.card (Fin s) : ℝ)) (c :=
        2 ^ Fintype.card V) (by simpa using hs) (by positivity)
  refine (PMF.toOuterMeasure_toReal_le_add ρ fun r fails => ?_).trans
    ((add_le_add all_possible all_dnfs).trans_eq ?_)
  · by_contra good
    simp only [Set.mem_ofPred_eq, not_or, not_exists_not] at fails good
    choose D narrow lower upper using good.2
    have kept {g : Fin s} {n : ℕ} {a x} (hg : g < n) (hn : n
        ≤ s) (hx : x ∈ (encode r a).support) (mem : x ∈ S g)
        (h : x ∉ deleted n) : a ∈ D g := by
      have h' := mt (@grows (g + 1) n hg hn x) h
      rw [succ, Set.mem_union, not_or] at h'
      exact lower g ⟨x, hx, ⟨mem, h'.1⟩, h'.2⟩
    refine fails ⟨D, narrow, fun g a ha =>
        ?_, fun g all a => ?_, fun g G earlier covered a ha => ?_⟩
    · obtain ⟨x, hx, mem, -⟩ := upper g ha
      exact ⟨x, hx, mem⟩
    · obtain ⟨x, hx, h⟩ := good.1 a
      exact kept g.isLt le_rfl hx (all x) h
    · obtain ⟨x, hx, mem, h⟩ := upper g ha
      obtain ⟨g', hg', mem'⟩ := covered x mem
      exact ⟨g', hg', kept (earlier g' hg') g.isLt.le hx mem' h⟩
  · rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    field_simp
    norm_num

variable [AddCommGroup A] {K Ξ ι Constraint : Type}

/-- A way to hide the liar's answers `a + b` in the inputs of a circuit whose variables are `ι`. A
positive input consists of
a parameter `κ` and of tables `ξ`, and a negative input of a parameter `ρ` and of tables `x`. Each
parameter holds the
positions in the tables of the other side. So the set of tables that a gate accepts is fixed before
their positions `ρ` are
drawn, and the set that it rejects is fixed before `κ` is drawn. -/
structure Hiding (Violates : (V → A) → Constraint → Prop) (k : ℕ) (positive : K → Ξ
    → Set ι) (negative : R → X → Set ι) where
  /-- The law of the parameter `κ` of a positive input. -/
  lawκ : PMF K
  /-- The law of the parameter `ρ` of a negative input. -/
  lawρ : PMF R
  /-- Random tables that represent `a`. -/
  encodePos : R → (V → A) → PMF Ξ
  /-- Random tables that represent `b`. -/
  encodeNeg : R → K → (V → A) → PMF X
  approximablePos : Approximable lawρ encodePos k
  approximableNeg : ∀ ρ, Approximable lawκ (encodeNeg ρ) k
  /-- A variable that is 1 in the positive input and 0 in the negative input points to a violated
  constraint. -/
  conflict : ∀ κ ρ a, ∀ ξ ∈ (encodePos ρ a).support, ∀ i ∈ positive κ ξ,
    ∃ c, ∀ b, ∀ x ∈ (encodeNeg ρ κ b).support, i ∉ negative ρ x → Violates (a + b) c

/-- **A small circuit would catch the liar.** If the liar survives while we hold `4 k` answers, then
a circuit that accepts
the positive inputs and rejects the negative ones has more than `2ᵛ` gates. -/
theorem Hiding.size_gt [Finite K] [Finite R] {Violates : (V → A) → Constraint → Prop}
    {positive : K → Ξ → Set ι} {negative : R → X → Set ι}
    (G : Hiding Violates k positive negative) (liar : Liar Violates (4 * k)) (hv : 3
        ≤ Fintype.card V) {C : MonotoneCircuit ι}
    (accepts : ∀ κ ξ, C.Accepts (positive κ ξ)) (rejects : ∀ ρ x,
        ¬C.Accepts (negative ρ x)) : 2 ^ Fintype.card V < C.size := by
  by_contra! small
  -- For some parameters, narrow DNFs track both what the gates accept and what they reject.
  obtain ⟨⟨κ, ρ⟩, ⟨pos, hpos⟩, neg, hneg⟩ : ∃ p : K × R,
      (∃ D, Tracks k (G.encodePos p.2) (fun g => {ξ | C.Fires (positive p.1 ξ) g}) D) ∧
        ∃ D, Tracks k (G.encodeNeg p.2 p.1) (fun g => {x | ¬C.Fires (negative p.2 x) g}) D := by
    classical
    have := Fintype.ofFinite K
    have := Fintype.ofFinite R
    by_contra never
    let failPos (κ : K) (r : R) : Prop :=
      ¬∃ D, Tracks k (G.encodePos r) (fun g => {ξ | C.Fires (positive κ ξ) g}) D
    let failNeg (κ : K) (r : R) : Prop :=
      ¬∃ D, Tracks k (G.encodeNeg r κ) (fun g => {x | ¬C.Fires (negative r x) g}) D
    have posSmall (κ : K) :
        (PMF.expect G.lawρ fun r => if failPos κ r then (1 : ℝ) else 0) ≤
          3 / 2 ^ Fintype.card V := by
      simpa only [PMF.toOuterMeasure_toReal_eq_sum_ite, ← PMF.expect.eq_1, Set.mem_ofPred_eq] using
        G.approximablePos.tracks small fun g => {ξ | C.Fires (positive κ ξ) g}
    have negSmall (r : R) :
        (PMF.expect G.lawκ fun κ => if failNeg κ r then (1 : ℝ) else 0) ≤
          3 / 2 ^ Fintype.card V := by
      simpa only [PMF.toOuterMeasure_toReal_eq_sum_ite, ← PMF.expect.eq_1, Set.mem_ofPred_eq] using
        (G.approximableNeg r).tracks small fun g => {x | ¬C.Fires (negative r x) g}
    -- For all parameters, the positive or the negative side is not tracked.
    have one : (1 : ℝ) ≤ (PMF.expect G.lawκ fun κ => PMF.expect G.lawρ fun r =>
        if failPos κ r then (1 : ℝ) else 0) + PMF.expect G.lawρ fun r =>
          PMF.expect G.lawκ fun κ => if failNeg κ r then (1 : ℝ) else 0 := by
      rw [← PMF.expect_comm G.lawκ G.lawρ fun κ r => if failNeg κ r then (1 : ℝ) else 0,
        ← PMF.expect_add]
      refine (PMF.expect_const G.lawκ 1).symm.le.trans (PMF.expect_mono _ fun κ => ?_)
      rw [← PMF.expect_add]
      refine (PMF.expect_const G.lawρ 1).symm.le.trans (PMF.expect_mono _ fun r => ?_)
      by_cases hp : failPos κ r
      · split_ifs <;> norm_num
      · have hn : failNeg κ r := fun h => never ⟨(κ, r), not_not.1 hp, h⟩
        simp [hp, hn]
    have : PMF.expect G.lawκ _ ≤ _ := PMF.sum_toReal_mul_le_of_support G.lawκ fun κ _ => posSmall κ
    have : PMF.expect G.lawρ _ ≤ _ := PMF.sum_toReal_mul_le_of_support G.lawρ fun r _ => negSmall r
    have : (3 : ℝ) / 2 ^ Fintype.card V ≤ 3 / 2 ^ 3 := by gcongr; norm_num
    linarith
  refine liar.no_labeling (C := C)
    { pos, neg, pos_dnf := hpos.dnf, neg_dnf := hneg.dnf
      output := fun a => ⟨hpos.full _ (accepts κ) a, hneg.full _ (rejects ρ) a⟩
      or := fun g s h => ?_, and := fun g s h => ?_, input := fun g i h a ha => ?_ }
  · have earlier : ∀ g' ∈ s, g' < g := by simpa only [h, Gate.children] using C.acyclic g
    exact ⟨hpos.cover g s earlier fun _ => (C.fires_or h).1,
      fun g' child => hneg.subset (earlier g' child) fun _ => mt (.or h child)⟩
  · have earlier : ∀ g' ∈ s, g' < g := by simpa only [h, Gate.children] using C.acyclic g
    exact ⟨hneg.cover g s earlier fun x hx => by simpa [C.fires_and h] using hx,
      fun g' child =>
          hpos.subset (earlier g' child) fun _ fires => (C.fires_and h).1 fires g' child⟩
  · obtain ⟨ξ, hξ, fires⟩ := hpos.sound g ha
    obtain ⟨c, violated⟩ := G.conflict κ ρ a ξ hξ i ((C.fires_input h).1 fires)
    refine ⟨c, fun b hb => ?_⟩
    obtain ⟨x, hx, silent⟩ := hneg.sound g hb
    exact violated b x hx (mt (.input h) silent)

end MonotoneMatching

end Cslib.CryptoNotes
