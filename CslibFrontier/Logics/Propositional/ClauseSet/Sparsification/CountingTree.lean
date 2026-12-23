/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.Counting
public import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.Tree
public import Mathlib.Data.Finset.Powerset
import CslibFrontier.Foundations.Data.List.Counting
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Defs

/-!
# Recursive counting-sparsification tree

The decision sparsification tree (`BranchingRule` in
`CslibFrontier/Logics/Propositional/ClauseSet/Sparsification/Tree.lean`) fixes its step to
`child`, whose branches cover the parent's satisfying assignments but may overlap. For exact model
counting (`Counting.lean`), `countingChild` refines the petal branch (`true`) by adjoining the unit
clauses `negatedHeartUnits H` requiring every literal of `H` to be false, matching equation (A.2)
in Appendix A.1 of [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH] (pp. 44–45).

Adding `negatedHeartUnits H` contributes up to `2 |H|` to the clause-width potential
`∑_{C ∈ ψ} 2 ^ |C|`. A single width-two clause (`z = 1`, `c = 2`, `|H| = 1`) can therefore be
replaced by one petal unit and one negated-heart unit of equal total potential `2 + 2 = 4`.
Whenever the selected flower has at least two clauses (`2 ≤ (flower ψ c H).card`), however,
removing the flower subtracts `z · 2 ^ c` while the petals and negated-heart units add at most
`z · 2 ^ (c - |H|) + 2 |H| < z · 2 ^ c` (`potential_countingChild_lt_of_two_le_card_flower`). Any
threshold schedule satisfying `2 ≤ θ j` for `1 ≤ j`—in particular the geometric schedule
`θ j = M ^ j` with `2 ≤ M` in Appendix A.1—guarantees `2 ≤ (flower ψ c H).card` at every heavy
heart (`potential_countingChild_lt`, `potential_countingChild_lt_pow`).

Using this strict potential decrease, `countingLeaves` recursively enumerates the finite list of
leaves obtained from `chooseBranch` and `countingChild`. Along the recursion we establish:
* leaf sparsity (`sparse_of_mem_countingLeaves`) whenever `2 ≤ θ j` for `1 ≤ j`;
* inheritance at every leaf of any property preserved by the branching steps
  (`of_mem_countingLeaves`), giving preservation of declared variable support
  (`support_of_mem_countingLeaves`), clause width (`card_le_of_mem_countingLeaves`), and
  reducedness (`reduced_of_mem_countingLeaves`);
* exact assignment partition: every satisfying assignment of the root satisfies a unique leaf
  occurrence (`countP_sat_countingLeaves`, `sat_iff_existsUnique_fin_countingLeaves`,
  `sat_iff_existsUnique_mem_countingLeaves`), while unsatisfying assignments satisfy none;
* exact additive conservation of `CNF.modelCountOn` on a single common declared variable set
  (`sum_modelCountOn_countingLeaves`, `sum_modelCountOn_countingLeaves_toClauseSet`), including
  unused declared variables, empty formulas, unit clauses, and contradictory formulas.

Quantitative insertion, path-length, and `2 ^ (σ n)` leaf-count bounds (Appendix A.2–A.3,
Lemmas A.1–A.3) are separate results not claimed in this module.

## Main definitions

* `Cslib.Logic.PL.ClauseSet.Sparsification.countingLeaves`: well-founded recursive leaf enumeration
  for disjoint counting sparsification.

## Main results

* `Cslib.Logic.PL.ClauseSet.Sparsification.potential_countingChild_lt_of_two_le_card_flower`:
  strict potential decrease when the flower has at least two clauses.
* `Cslib.Logic.PL.ClauseSet.Sparsification.potential_countingChild_lt`: strict potential decrease
  under `2 ≤ θ j` for `1 ≤ j`.
* `Cslib.Logic.PL.ClauseSet.Sparsification.potential_countingChild_lt_pow`: strict potential
  decrease for the geometric schedule `θ j = M ^ j` with `2 ≤ M`.
* `Cslib.Logic.PL.ClauseSet.Sparsification.sparse_of_mem_countingLeaves`: every leaf is sparse when
  `2 ≤ θ j` for `1 ≤ j`.
* `Cslib.Logic.PL.ClauseSet.Sparsification.of_mem_countingLeaves`: a property preserved by every
  branching step holds at every leaf.
* `Cslib.Logic.PL.ClauseSet.Sparsification.support_of_mem_countingLeaves`: declared-variable
  support is preserved at every leaf.
* `Cslib.Logic.PL.ClauseSet.Sparsification.countP_sat_countingLeaves`: exact `0`/`1`
  leaf-occurrence multiplicity for every assignment.
* `Cslib.Logic.PL.ClauseSet.Sparsification.sum_modelCountOn_countingLeaves`: additive conservation
  of `CNF.modelCountOn` across all leaves on a common declared variable set.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*, Appendix A.1, pp. 44–45][OpenAI2026ETH]
* [C. Calabro, R. Impagliazzo, R. Paturi, *A duality between clause width and clause density for
  SAT*][CalabroImpagliazzoPaturi2006]
-/

@[expose] public section

namespace Cslib.Logic.PL.ClauseSet.Sparsification

open Finset

variable {V : Type*} [DecidableEq V]

/-! ### Negated-heart units and counting-child potential -/

private theorem mem_negatedHeartUnits {H : Finset (Literal V)} {C : Finset (Literal V)} :
    C ∈ negatedHeartUnits H ↔ ∃ l ∈ H, {Std.Internal.Sat.Literal.negate l} = C :=
  mem_image

/-- Each singleton clause in `negatedHeartUnits H` has cardinality `1`. -/
theorem card_of_mem_negatedHeartUnits {H : Finset (Literal V)} {C : Finset (Literal V)}
    (hC : C ∈ negatedHeartUnits H) : C.card = 1 := by
  obtain ⟨l, -, rfl⟩ := mem_negatedHeartUnits.mp hC
  exact card_singleton _

private theorem card_negatedHeartUnits (H : Finset (Literal V)) :
    (negatedHeartUnits H).card = H.card := by
  refine card_image_of_injective H fun ⟨va, ba⟩ ⟨vb, bb⟩ hab => ?_
  simpa [Std.Internal.Sat.Literal.negate] using singleton_inj.mp hab

private theorem potential_negatedHeartUnits (H : Finset (Literal V)) :
    potential (negatedHeartUnits H) = 2 * H.card := by
  unfold potential
  calc ∑ C ∈ negatedHeartUnits H, 2 ^ C.card
      = ∑ _C ∈ negatedHeartUnits H, 2 ^ 1 :=
        sum_congr rfl fun C hC => by rw [card_of_mem_negatedHeartUnits hC]
    _ = 2 * H.card := by
        rw [sum_const, card_negatedHeartUnits, smul_eq_mul, pow_one, Nat.mul_comm]

private theorem reduced_countingChild (ψ : ClauseSet V) (c : ℕ) (H : Finset (Literal V))
    (b : Bool) : Reduced (countingChild ψ c H b) := by
  cases b <;> exact reduced_reduce _

/-- The flower `flower ψ c H` is disjoint from both counting children `countingChild ψ c H b`:
on `false` every flower clause strictly contains `H`, and on `true` every flower clause `C`
strictly contains its petal `C \ H`. -/
theorem disjoint_flower_countingChild (ψ : ClauseSet V) {c : ℕ} {H : Finset (Literal V)}
    (h1 : 1 ≤ H.card) (hlt : H.card < c) (b : Bool) :
    Disjoint (flower ψ c H) (countingChild ψ c H b) := by
  refine Finset.disjoint_left.mpr fun C hC hCchild => ?_
  obtain ⟨-, hcard, hHC⟩ := mem_flower.mp hC
  cases b with
  | false =>
    exact (mem_reduce.mp hCchild).2 H (mem_union_right _ (by simp [intro]))
      (ssubset_of_subset_of_ne hHC fun heq => hlt.ne (heq ▸ hcard))
  | true =>
    exact (mem_reduce.mp hCchild).2 (C \ H)
      (mem_union_left _ (mem_union_right _ (mem_petals.mpr ⟨C, hC, rfl⟩)))
      (sdiff_ssubset hHC (card_pos.mp h1))

/-- Counting children keep the clause width `≤ k` when the flower `flower ψ c H` is nonempty. -/
theorem card_le_of_mem_countingChild {ψ : ClauseSet V} {c k : ℕ} {H : Finset (Literal V)}
    (h1 : 1 ≤ H.card) (hlt : H.card < c) (hF : (flower ψ c H).Nonempty)
    (hk : ∀ C ∈ ψ, C.card ≤ k) {b : Bool} {C : Finset (Literal V)}
    (hC : C ∈ countingChild ψ c H b) : C.card ≤ k := by
  obtain ⟨D₀, hD₀⟩ := hF
  have hck : c ≤ k := (mem_flower.mp hD₀).2.1 ▸ hk D₀ (flower_subset ψ c H hD₀)
  cases b with
  | false =>
    refine (mem_union.mp (child_subset ψ c H false hC)).elim (hk C) fun hCH => ?_
    obtain rfl : C = H := by simpa [intro] using hCH
    omega
  | true =>
    rcases mem_union.mp (reduce_subset _ hC) with hC' | hCneg
    · exact (mem_union.mp hC').elim (hk C) fun hCpet => by rw [card_of_mem_petals hCpet]; omega
    · rw [card_of_mem_negatedHeartUnits hCneg]; omega

private theorem petal_unit_potential_bound {c h z : ℕ} (h1 : 1 ≤ h) (hlt : h < c) (hz : 2 ≤ z) :
    z * 2 ^ (c - h) + 2 * h < z * 2 ^ c := by
  have hpow_j : 2 ^ (c - h) ≤ 2 ^ (c - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hh_lt : h < 2 ^ (c - 1) := lt_of_le_of_lt (by omega : h ≤ c - 1) Nat.lt_two_pow_self
  have hc_pow : 2 ^ c = 2 * 2 ^ (c - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  calc z * 2 ^ (c - h) + 2 * h
      ≤ z * 2 ^ (c - 1) + 2 * h :=
        Nat.add_le_add_right (Nat.mul_le_mul_left z hpow_j) _
    _ < z * 2 ^ (c - 1) + 2 * 2 ^ (c - 1) :=
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hh_lt (by omega)) _
    _ ≤ z * 2 ^ (c - 1) + z * 2 ^ (c - 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hz) _
    _ = z * 2 ^ c := by rw [hc_pow, Nat.two_mul, Nat.mul_add]

/-- **Strict potential decrease for `countingChild`.** When `1 ≤ |H| < c` and `flower ψ c H` has at
least two clauses, both counting branches strictly decrease `potential`. On the petal branch
(`true`), removing `z ≥ 2` clauses of width `c` subtracts `z · 2 ^ c` while adding at most `z`
petals of width `c - |H|` and `|H|` negated units of width `1`, and
`z · 2 ^ (c - |H|) + 2 |H| < z · 2 ^ c`. -/
theorem potential_countingChild_lt_of_two_le_card_flower
    {ψ : ClauseSet V} {c : ℕ} {H : Finset (Literal V)}
    (h1 : 1 ≤ H.card) (hlt : H.card < c) (hz : 2 ≤ (flower ψ c H).card) (b : Bool) :
    potential (countingChild ψ c H b) < potential ψ := by
  have hdisj := disjoint_flower_countingChild ψ h1 hlt b
  cases b with
  | false =>
    exact potential_lt_of_flower_exchange (child_subset ψ c H false) hdisj
      (potential_heart_lt hlt (by omega))
  | true =>
    refine potential_lt_of_flower_exchange (X := petals ψ c H ∪ negatedHeartUnits H)
      (by rw [← union_assoc]; exact reduce_subset _) hdisj ?_
    calc potential (petals ψ c H ∪ negatedHeartUnits H)
        ≤ potential (petals ψ c H) + potential (negatedHeartUnits H) := potential_union_le _ _
      _ = (flower ψ c H).card * 2 ^ (c - H.card) + 2 * H.card := by
          rw [potential_petals, potential_negatedHeartUnits]
      _ < (flower ψ c H).card * 2 ^ c := petal_unit_potential_bound h1 hlt hz

/-- Any threshold schedule satisfying `2 ≤ θ j` for `1 ≤ j` guarantees at least two clauses in the
flower of every heavy heart. -/
theorem two_le_card_flower_of_heavy {θ : ℕ → ℕ} (hθ : ∀ j, 1 ≤ j → 2 ≤ θ j)
    {ψ : ClauseSet V} {c : ℕ} {H : Finset (Literal V)} (h : Heavy θ ψ c H) :
    2 ≤ (flower ψ c H).card :=
  (hθ (c - H.card) (by have := h.2.1; omega)).trans h.2.2

/-- **Termination under `2 ≤ θ j` (`1 ≤ j`).** Every heavy heart has a flower of size at least `2`,
so both counting children strictly decrease `potential`. -/
theorem potential_countingChild_lt {θ : ℕ → ℕ} (hθ : ∀ j, 1 ≤ j → 2 ≤ θ j)
    {ψ : ClauseSet V} {c : ℕ} {H : Finset (Literal V)} (h : Heavy θ ψ c H) (b : Bool) :
    potential (countingChild ψ c H b) < potential ψ :=
  potential_countingChild_lt_of_two_le_card_flower h.1 h.2.1
    (two_le_card_flower_of_heavy hθ h) b

/-- **Termination for geometric thresholds `θ j = M ^ j` (`2 ≤ M`)** (Appendix A.1, p. 44). -/
theorem potential_countingChild_lt_pow {M : ℕ} (hM : 2 ≤ M)
    {ψ : ClauseSet V} {c : ℕ} {H : Finset (Literal V)}
    (h : Heavy (M ^ ·) ψ c H) (b : Bool) :
    potential (countingChild ψ c H b) < potential ψ :=
  potential_countingChild_lt (fun _ hj => hM.trans (Nat.le_self_pow (by omega) M)) h b

/-! ### Finite characterization of sparsity and unique choices -/

/-- When `1 ≤ θ j` for `1 ≤ j`, sparsity depends only on nonempty proper subsets of clauses present
in `ψ`, giving a finite criterion on any variable type with decidable equality. -/
theorem sparse_iff_forall_mem_powerset {θ : ℕ → ℕ} (hθ : ∀ j, 1 ≤ j → 1 ≤ θ j)
    (ψ : ClauseSet V) :
    Sparse θ ψ ↔ ∀ C ∈ ψ, ∀ H ∈ C.powerset, ¬ Heavy θ ψ C.card H := by
  refine ⟨fun hs C _ H _ => hs C.card H, fun h c H hheavy => ?_⟩
  obtain ⟨C, hC⟩ := card_pos.mp
    (lt_of_lt_of_le (hθ (c - H.card) (Nat.sub_pos_of_lt hheavy.2.1)) hheavy.2.2)
  obtain ⟨hCψ, rfl, hHC⟩ := mem_flower.mp hC
  exact h C hCψ H (mem_powerset.mpr hHC) hheavy

/-- If `(c, H)` is a valid `Choice` and no other heavy heart at width `c` has size at least `|H|`,
`chooseBranch` must select `(c, H)`. -/
theorem chooseBranch_eq_of_choice_unique {θ : ℕ → ℕ} {ψ : ClauseSet V} {c : ℕ}
    {H : Finset (Literal V)} (hch : Choice θ ψ c H)
    (huniq : ∀ H', Heavy θ ψ c H' → H.card ≤ H'.card → H' = H) :
    chooseBranch θ ψ = (c, H) := by
  have hns : ¬ Sparse θ ψ := fun hs => hs c H hch.1
  have hcb : Choice θ ψ (chooseBranch θ ψ).1 (chooseBranch θ ψ).2 := choice_chooseBranch hns
  have hc_eq : (chooseBranch θ ψ).1 = c :=
    le_antisymm (hcb.2.1 c H hch.1) (hch.2.1 _ _ hcb.1)
  have hH_le : H.card ≤ (chooseBranch θ ψ).2.card := (hc_eq ▸ hcb.2.2) H hch.1
  exact Prod.ext hc_eq (huniq _ (hc_eq ▸ hcb.1) hH_le)

/-! ### Recursive leaf enumeration -/

/-- Recursively enumerate the leaves of the disjoint counting-sparsification tree of `ψ` using
`chooseBranch θ` and `countingChild`. At any non-sparse state whose chosen flower has at least two
clauses (which holds automatically whenever `2 ≤ θ j` for `1 ≤ j`), `potential` strictly decreases
in both children. -/
noncomputable def countingLeaves (θ : ℕ → ℕ) (ψ : ClauseSet V) : List (ClauseSet V) :=
  open Classical in
  if ¬ Sparse θ ψ ∧ 2 ≤ (flower ψ (chooseBranch θ ψ).1 (chooseBranch θ ψ).2).card then
    let ch := chooseBranch θ ψ
    countingLeaves θ (countingChild ψ ch.1 ch.2 false) ++
      countingLeaves θ (countingChild ψ ch.1 ch.2 true)
  else
    [ψ]
termination_by potential ψ
decreasing_by
  all_goals
    rename_i h
    exact potential_countingChild_lt_of_two_le_card_flower
      (choice_chooseBranch h.1).1.1 (choice_chooseBranch h.1).1.2.1 h.2 _

/-- At a sparse clause set, `countingLeaves` terminates immediately with `[ψ]`. -/
theorem countingLeaves_of_sparse {θ : ℕ → ℕ} {ψ : ClauseSet V} (h : Sparse θ ψ) :
    countingLeaves θ ψ = [ψ] := by
  rw [countingLeaves]
  exact ite_eq_right fun h' => h'.1 h

/-- When `2 ≤ θ j` for `1 ≤ j` and `ψ` is not sparse, `countingLeaves` branches into the heart
(`false`) and petal-plus-negated-units (`true`) subtrees for `chooseBranch θ ψ`. -/
theorem countingLeaves_of_not_sparse {θ : ℕ → ℕ} (hθ : ∀ j, 1 ≤ j → 2 ≤ θ j)
    {ψ : ClauseSet V} (h : ¬ Sparse θ ψ) :
    countingLeaves θ ψ =
      countingLeaves θ (countingChild ψ (chooseBranch θ ψ).1 (chooseBranch θ ψ).2 false) ++
        countingLeaves θ (countingChild ψ (chooseBranch θ ψ).1 (chooseBranch θ ψ).2 true) := by
  rw [countingLeaves]
  exact ite_eq_left ⟨h, two_le_card_flower_of_heavy hθ (choice_chooseBranch h).1⟩

/-- Unfolding `countingLeaves` when the valid `Choice` at `ψ` is uniquely `(c, H)` and
`flower ψ c H` has at least two clauses. -/
theorem countingLeaves_of_choice_unique {θ : ℕ → ℕ} {ψ : ClauseSet V} {c : ℕ}
    {H : Finset (Literal V)} (hch : Choice θ ψ c H) (hz : 2 ≤ (flower ψ c H).card)
    (huniq : ∀ H', Heavy θ ψ c H' → H.card ≤ H'.card → H' = H) :
    countingLeaves θ ψ =
      countingLeaves θ (countingChild ψ c H false) ++
        countingLeaves θ (countingChild ψ c H true) := by
  have hcb := chooseBranch_eq_of_choice_unique hch huniq
  rw [countingLeaves, ite_eq_left ⟨fun hs => hs c H hch.1, hcb ▸ hz⟩, hcb]

/-- Finite criterion for unfolding `countingLeaves` at a unique valid choice `(c, H)` when
`1 ≤ θ j` for `1 ≤ j`, inspecting only clauses `C ∈ ψ` and subsets `H' ∈ C.powerset`. -/
theorem countingLeaves_of_mem_powerset_unique {θ : ℕ → ℕ} (hθ : ∀ j, 1 ≤ j → 1 ≤ θ j)
    {ψ : ClauseSet V} {c : ℕ} {H : Finset (Literal V)}
    (hheavy : Heavy θ ψ c H) (hz : 2 ≤ (flower ψ c H).card)
    (hmin : ∀ C ∈ ψ, C.card < c → ∀ H' ∈ C.powerset, ¬ Heavy θ ψ C.card H')
    (huniq : ∀ C ∈ ψ, C.card = c → ∀ H' ∈ C.powerset,
      Heavy θ ψ c H' → H.card ≤ H'.card → H' = H) :
    countingLeaves θ ψ =
      countingLeaves θ (countingChild ψ c H false) ++
        countingLeaves θ (countingChild ψ c H true) := by
  have hex_clause : ∀ {c' : ℕ} {H' : Finset (Literal V)}, Heavy θ ψ c' H' →
      ∃ C ∈ ψ, C.card = c' ∧ H' ∈ C.powerset := fun hh => by
    obtain ⟨C, hC⟩ := card_pos.mp (lt_of_lt_of_le (hθ _ (Nat.sub_pos_of_lt hh.2.1)) hh.2.2)
    obtain ⟨hCψ, hCcard, hHC⟩ := mem_flower.mp hC
    exact ⟨C, hCψ, hCcard, mem_powerset.mpr hHC⟩
  have huniq' : ∀ H', Heavy θ ψ c H' → H.card ≤ H'.card → H' = H := fun H' hh hle =>
    let ⟨C, hCψ, hCcard, hH'pow⟩ := hex_clause hh
    huniq C hCψ hCcard H' hH'pow hh hle
  refine countingLeaves_of_choice_unique ⟨hheavy, fun c' H' hh => by_contra fun hlt => ?_,
    fun H' hh => by_contra fun hlt => ?_⟩ hz huniq'
  · obtain ⟨C, hCψ, hCcard, hH'pow⟩ := hex_clause hh
    exact hmin C hCψ (by omega) H' hH'pow (hCcard ▸ hh)
  · exact hlt (huniq' H' hh (Nat.le_of_not_ge hlt) ▸ le_rfl)

/-- `countingLeaves` never returns the empty list. -/
theorem countingLeaves_ne_nil (θ : ℕ → ℕ) (ψ : ClauseSet V) :
    countingLeaves θ ψ ≠ [] := by
  fun_induction countingLeaves θ ψ with
  | case1 ψ h ch ih₀ ih₁ => exact List.append_ne_nil_of_left_ne_nil ih₀ _
  | case2 ψ h => exact List.cons_ne_nil _ _

/-! ### Structural invariants along the recursion -/

/-- **Leaf sparsity.** Whenever `2 ≤ θ j` for `1 ≤ j`, every clause set in `countingLeaves θ ψ` is
`θ`-sparse. -/
theorem sparse_of_mem_countingLeaves {θ : ℕ → ℕ} (hθ : ∀ j, 1 ≤ j → 2 ≤ θ j)
    {ψ L : ClauseSet V} (hL : L ∈ countingLeaves θ ψ) : Sparse θ L := by
  fun_induction countingLeaves θ ψ with
  | case1 ψ h ch ih₀ ih₁ => exact (List.mem_append.mp hL).elim ih₀ ih₁
  | case2 ψ h =>
    -- A leaf that is not sparse would have a heavy chosen heart, whose flower has two clauses.
    rw [List.mem_singleton.mp hL]
    by_contra hs
    exact h ⟨hs, two_le_card_flower_of_heavy hθ (choice_chooseBranch hs).1⟩

/-- **Leaf sparsity for geometric thresholds `θ j = M ^ j` (`2 ≤ M`).** -/
theorem sparse_of_mem_countingLeaves_pow {M : ℕ} (hM : 2 ≤ M)
    {ψ L : ClauseSet V} (hL : L ∈ countingLeaves (M ^ ·) ψ) : Sparse (M ^ ·) L :=
  sparse_of_mem_countingLeaves (fun _ hj => hM.trans (Nat.le_self_pow (by omega) M)) hL

/-- **Invariant inheritance.** A property of clause sets that holds at the root `ψ` and passes from
a node to both counting children at every branching step of `countingLeaves` (a valid `Choice` whose
flower has at least two clauses) holds at every leaf of `countingLeaves θ ψ`. -/
theorem of_mem_countingLeaves {θ : ℕ → ℕ} {P : ClauseSet V → Prop}
    (step : ∀ ψ c H, Choice θ ψ c H → 2 ≤ (flower ψ c H).card → P ψ →
      ∀ b, P (countingChild ψ c H b))
    {ψ L : ClauseSet V} (hψ : P ψ) (hL : L ∈ countingLeaves θ ψ) : P L := by
  fun_induction countingLeaves θ ψ with
  | case1 ψ h ch ih₀ ih₁ =>
    have hch := choice_chooseBranch h.1
    exact (List.mem_append.mp hL).elim (ih₀ (step _ _ _ hch h.2 hψ false))
      (ih₁ (step _ _ _ hch h.2 hψ true))
  | case2 ψ h => exact List.mem_singleton.mp hL ▸ hψ

/-- **Variable-support preservation.** If all variables occurring in `ψ` belong to `declared`, then
all variables occurring in every leaf `L ∈ countingLeaves θ ψ` belong to `declared`. -/
theorem support_of_mem_countingLeaves {θ : ℕ → ℕ} {ψ L : ClauseSet V} {declared : Finset V}
    (hψ : ∀ C ∈ ψ, ∀ l ∈ C, l.1 ∈ declared) (hL : L ∈ countingLeaves θ ψ) :
    ∀ C ∈ L, ∀ l ∈ C, l.1 ∈ declared := by
  refine of_mem_countingLeaves (P := fun L => ∀ C ∈ L, ∀ l ∈ C, l.1 ∈ declared)
    (fun ψ c H _ hz hψ b => ?_) hψ hL
  obtain ⟨D, hD⟩ := card_pos.mp (Nat.zero_lt_two.trans_le hz)
  obtain ⟨hDψ, -, hHD⟩ := mem_flower.mp hD
  exact support_countingChild ψ c H declared hψ (fun l hl => hψ D hDψ l (hHD hl)) b

/-- **Clause-width preservation.** If every clause of `ψ` has width at most `k`, then every clause
of every leaf `L ∈ countingLeaves θ ψ` has width at most `k`. -/
theorem card_le_of_mem_countingLeaves {θ : ℕ → ℕ} {ψ L : ClauseSet V} {k : ℕ}
    (hk : ∀ C ∈ ψ, C.card ≤ k) (hL : L ∈ countingLeaves θ ψ) :
    ∀ C ∈ L, C.card ≤ k :=
  of_mem_countingLeaves (P := fun L => ∀ C ∈ L, C.card ≤ k)
    (fun _ _ _ hch hz hk _ _ =>
      card_le_of_mem_countingChild hch.1.1 hch.1.2.1
        (card_pos.mp (Nat.zero_lt_two.trans_le hz)) hk)
    hk hL

/-- **Reducedness preservation.** From a reduced root `ψ`, every leaf in `countingLeaves θ ψ` is
reduced. -/
theorem reduced_of_mem_countingLeaves {θ : ℕ → ℕ} {ψ L : ClauseSet V}
    (hred : Reduced ψ) (hL : L ∈ countingLeaves θ ψ) : Reduced L :=
  of_mem_countingLeaves (fun ψ c H _ _ _ b => reduced_countingChild ψ c H b) hred hL

/-! ### Exact assignment partition and model-count conservation -/

/-- **Exact assignment partition (multiplicity form).** For every assignment `x : V → Bool`, the
number of leaf occurrences in `countingLeaves θ ψ` satisfied by `x` is `1` when `ψ.Sat x` holds and
`0` otherwise. -/
theorem countP_sat_countingLeaves (θ : ℕ → ℕ) (ψ : ClauseSet V) (x : V → Bool) :
    (countingLeaves θ ψ).countP (fun L => decide (L.Sat x)) =
      if ψ.Sat x then 1 else 0 := by
  fun_induction countingLeaves θ ψ with
  | case1 ψ h ch ih₀ ih₁ =>
    rw [List.countP_append, ih₀, ih₁]
    by_cases hsat : ψ.Sat x
    · by_cases hH : ∃ l ∈ ch.2, x l.1 = l.2
      · have h₀ := (sat_countingChild_false_iff ψ ch.1 ch.2 x).mpr ⟨hsat, hH⟩
        simp [hsat, h₀, not_and.mp (not_sat_both_countingChild ψ ch.1 ch.2 x) h₀]
      · have h₁ := (sat_countingChild_true_iff ψ ch.1 ch.2 x).mpr ⟨hsat, hH⟩
        simp [hsat, h₁, not_and'.mp (not_sat_both_countingChild ψ ch.1 ch.2 x) h₁]
    · simp [hsat, mt (fun hf => ((sat_countingChild_false_iff ψ ch.1 ch.2 x).mp hf).1) hsat,
        mt (fun ht => ((sat_countingChild_true_iff ψ ch.1 ch.2 x).mp ht).1) hsat]
  | case2 ψ h =>
    by_cases hsat : ψ.Sat x <;> simp [hsat]

/-- **Exact assignment partition (indexed leaf occurrence form).** An assignment `x` satisfies `ψ`
if and only if there is a unique index `i` into `countingLeaves θ ψ` whose leaf is satisfied by
`x`. -/
theorem sat_iff_existsUnique_fin_countingLeaves (θ : ℕ → ℕ) (ψ : ClauseSet V) (x : V → Bool) :
    ψ.Sat x ↔ ∃! i : Fin (countingLeaves θ ψ).length, ((countingLeaves θ ψ)[i]).Sat x := by
  have hc := countP_sat_countingLeaves θ ψ x
  refine ⟨fun hsat => ?_, fun ⟨i, hi, _⟩ => by_contra fun hnsat => ?_⟩
  · obtain ⟨i, hi, huniq⟩ := List.existsUnique_fin_of_countP_eq_one (ite_eq_left hsat ▸ hc)
    exact ⟨i, of_decide_eq_true hi, fun j hj => huniq j (decide_eq_true hj)⟩
  · rw [ite_eq_right hnsat, List.countP_eq_zero] at hc
    exact hc _ (List.getElem_mem i.isLt) (decide_eq_true hi)

/-- **Exact assignment partition (leaf membership form).** Because any satisfiable leaf occurs at
most once in `countingLeaves θ ψ`, `x` satisfies `ψ` if and only if there is a unique clause set
`L` satisfying `L ∈ countingLeaves θ ψ ∧ L.Sat x`. -/
theorem sat_iff_existsUnique_mem_countingLeaves (θ : ℕ → ℕ) (ψ : ClauseSet V) (x : V → Bool) :
    ψ.Sat x ↔ ∃! L, L ∈ countingLeaves θ ψ ∧ L.Sat x := by
  have hc := countP_sat_countingLeaves θ ψ x
  refine ⟨fun hsat => ?_, fun ⟨L, ⟨hLm, hLs⟩, _⟩ => by_contra fun hnsat => ?_⟩
  · obtain ⟨L, ⟨hLm, hLs⟩, huniq⟩ := List.existsUnique_mem_of_countP_eq_one (ite_eq_left hsat ▸ hc)
    exact ⟨L, ⟨hLm, of_decide_eq_true hLs⟩, fun L' ⟨hL'm, hL's⟩ =>
      huniq L' ⟨hL'm, decide_eq_true hL's⟩⟩
  · exact List.countP_eq_zero.mp (ite_eq_right hnsat ▸ hc) L hLm (decide_eq_true hLs)

/-- **Additive model-count conservation.** Summing `CNF.modelCountOn declared` over all leaves in
`countingLeaves θ ψ` recovers `ψ.toCNF.modelCountOn declared` on the same declared variable set,
preserving free choices for unused declared variables and handling empty or contradictory clause
sets without extra premises. -/
theorem sum_modelCountOn_countingLeaves (θ : ℕ → ℕ) (ψ : ClauseSet V) (declared : Finset V) :
    ((countingLeaves θ ψ).map fun L => L.toCNF.modelCountOn declared).sum =
      ψ.toCNF.modelCountOn declared := by
  fun_induction countingLeaves θ ψ with
  | case1 ψ h ch ih₀ ih₁ =>
    rw [List.map_append, List.sum_append, ih₀, ih₁]
    exact (modelCountOn_countingChild ψ ch.1 ch.2 declared).symm
  | case2 ψ h =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]

/-! ### Bridges to `CNF` formulas and `CNF.modelCountOn` -/

/-- Clause-set reduction `reduce` preserves `modelCountOn` on any declared variable set. -/
@[simp]
theorem modelCountOn_toCNF_reduce (ψ : ClauseSet V) (declared : Finset V) :
    (reduce ψ).toCNF.modelCountOn declared = ψ.toCNF.modelCountOn declared := by
  unfold CNF.modelCountOn
  congr 1
  ext σ
  simp only [mem_filter, mem_univ, true_and, ClauseSet.eval_toCNF_eq_true_iff, sat_reduce_iff]

/-- **CNF assignment partition, general root.** Evaluating `L.toCNF` across `countingLeaves θ ψ`
accepts `x` at `1` leaf occurrence when `φ.eval x = true` and `0` otherwise, for any CNF `φ` that
`x` satisfies exactly when it satisfies the root `ψ`. -/
theorem countP_eval_toCNF_countingLeaves_of_sat_iff (θ : ℕ → ℕ) {ψ : ClauseSet V} {φ : CNF V}
    {x : V → Bool} (h : ψ.Sat x ↔ φ.eval x = true) :
    ((countingLeaves θ ψ).map ClauseSet.toCNF).countP (fun F => F.eval x) =
      if φ.eval x then 1 else 0 := by
  have hcongr : (fun F : CNF V => F.eval x) ∘ ClauseSet.toCNF = fun L => decide (L.Sat x) :=
    funext fun L => Bool.eq_iff_iff.mpr (by simp [ClauseSet.eval_toCNF_eq_true_iff])
  rw [List.countP_map, hcongr, countP_sat_countingLeaves]
  exact if_congr h rfl rfl

/-- **CNF assignment partition.** Evaluating `L.toCNF` across `countingLeaves θ φ.toClauseSet`
accepts each assignment `x` at `1` leaf occurrence when `φ.eval x = true` and `0` otherwise. -/
theorem countP_eval_toCNF_countingLeaves (θ : ℕ → ℕ) (φ : CNF V) (x : V → Bool) :
    ((countingLeaves θ φ.toClauseSet).map ClauseSet.toCNF).countP (fun F => F.eval x) =
      if φ.eval x then 1 else 0 :=
  countP_eval_toCNF_countingLeaves_of_sat_iff θ (CNF.sat_toClauseSet_iff φ x)

/-- **CNF declared-variable support preservation.** If `φ.vars.toFinset ⊆ declared`, then every
leaf formula `L.toCNF` produced from `φ.toClauseSet` has its occurring variables contained in
`declared`. -/
theorem vars_toCNF_subset_of_mem_countingLeaves {θ : ℕ → ℕ} {φ : CNF V} {declared : Finset V}
    (hvars : φ.vars.toFinset ⊆ declared) {L : ClauseSet V}
    (hL : L ∈ countingLeaves θ φ.toClauseSet) :
    L.toCNF.vars.toFinset ⊆ declared := by
  intro v hv
  obtain ⟨c, hc, b, hvb⟩ := CNF.mem_vars.mp (List.mem_toFinset.mp hv)
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hc
  refine support_of_mem_countingLeaves (fun D hD l hl => ?_) hL
    C (Finset.mem_toList.mp hC) (v, b) (Finset.mem_toList.mp hvb)
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hD)
  exact hvars (List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨d, hd, l.2, List.mem_toFinset.mp hl⟩))

/-- **CNF additive model-count conservation.** Summing `modelCountOn declared` over the leaf
formulas of `countingLeaves θ φ.toClauseSet` recovers `φ.modelCountOn declared`. -/
theorem sum_modelCountOn_countingLeaves_toClauseSet (θ : ℕ → ℕ) (φ : CNF V)
    (declared : Finset V) :
    ((countingLeaves θ φ.toClauseSet).map fun L => L.toCNF.modelCountOn declared).sum =
      φ.modelCountOn declared := by
  rw [sum_modelCountOn_countingLeaves, modelCountOn_toCNF_toClauseSet]

/-- **Reduced CNF additive model-count conservation.** Normalizing the root clause set with
`reduce` before enumerating `countingLeaves` likewise preserves `φ.modelCountOn declared`. -/
theorem sum_modelCountOn_countingLeaves_reduce_toClauseSet (θ : ℕ → ℕ) (φ : CNF V)
    (declared : Finset V) :
    ((countingLeaves θ (reduce φ.toClauseSet)).map fun L => L.toCNF.modelCountOn declared).sum =
      φ.modelCountOn declared := by
  rw [sum_modelCountOn_countingLeaves, modelCountOn_toCNF_reduce, modelCountOn_toCNF_toClauseSet]

end Cslib.Logic.PL.ClauseSet.Sparsification
