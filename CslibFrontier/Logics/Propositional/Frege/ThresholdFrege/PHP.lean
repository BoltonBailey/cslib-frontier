/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Proof
public import CslibFrontier.Logics.Propositional.Pigeonhole
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Logics.Propositional.Frege.BoundedDepthPHP
import CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Internal
import Mathlib.Tactic.Ring

/-!
# Depth-`3`, polynomial-size `TC0Frege` refutations of `PHP^{n+1}_n` and separation from
`AC⁰`-Frege

This module constructs an explicit depth-`3`, `2000 * (n + 2)^5` tree-node-count refutation of the
pigeonhole principle `PHP^{n+1}_n` (`Cslib.Logic.PL.TC0Frege.phpHypotheses`) in the one-sided
Tait-style `TC0Frege` proof system (`Cslib.Logic.PL.TC0Frege.pigeonhole_refutableInDepthAndSize`),
and combines it with the bounded-depth `AC⁰`-Frege lower bound in `BoundedDepthPHP.lean` to prove
the unconditional stretched-exponential separation and non-polynomial simulation over bounded-depth
`PHP.DMFrege`.

## Main definitions

* `Cslib.Logic.PL.TC0Frege.phpHypotheses`: the `PHP^{n+1}_n` clauses encoded as `TCFormula`s.
* `Cslib.Logic.PL.TC0Frege.phpSizeBound`: explicit `2000 * (n + 2)^5` tree-node-count size bound.

## Main results

* `Cslib.Logic.PL.TC0Frege.pigeonhole_refutableInDepthAndSize`: explicit depth-`3`,
  `2000 * (n + 2)^5` tree-node-count `TC0Frege` refutation of `PHP^{n+1}_n`.
* `Cslib.Logic.PL.TC0Frege.polynomiallyBounded_phpSizeBound`: polynomial boundedness of
  `phpSizeBound`.
* `Cslib.Logic.PL.TC0Frege.stretchedExponential_separation_from_DMFrege`,
  `Cslib.Logic.PL.TC0Frege.not_exists_polynomiallyBounded_dmFrege_simulates_pigeonhole`:
  unconditional stretched-exponential separation and non-polynomial simulation of depth-`3`
  `TC0Frege` over bounded-depth `PHP.DMFrege` on `PHP^{n+1}_n`.

## References

* [M. L. Bonet, T. Pitassi, R. Raz, *On interpolation and automatization for Frege systems*]
  [BonetPitassiRaz2000]
* [T. Pitassi, P. Beame, R. Impagliazzo, *Exponential lower bounds for the pigeonhole
  principle*][PitassiBeameImpagliazzo1993]
* [J. Krajíček, P. Pudlák, A. Woods, *An exponential lower bound to the size of bounded depth
  Frege proofs of the pigeonhole principle*][KrajicekPudlakWoods1995]
-/

public section

namespace Cslib.Logic.PL

open Cslib.Logic.PL.PHP

namespace TC0Frege

/-- Pigeonhole hypotheses `PHP^{n+1}_n` in `TCFormula`, matching
`((CNF.pigeonhole (n + 1) n).map DMFormula.ofClause).map TCFormula.ofDM` via `List.map_map`. -/
@[expose] def phpHypotheses (n : ℕ) : List (TCFormula (Fin (n + 1) × Fin n)) :=
  (CNF.pigeonhole (n + 1) n).map TCFormula.ofClause

private theorem mem_phpHypotheses_pigeon {n : ℕ} (i : Fin (n + 1)) :
    TCFormula.or ((List.finRange n).map fun j => .lit (i, j) true) ∈ phpHypotheses n :=
  List.mem_map.mpr ⟨CNF.pigeonClause n i, CNF.mem_pigeonhole.mpr (Or.inl ⟨i, rfl⟩),
    by simp [TCFormula.ofClause_eq_or, CNF.pigeonClause, List.map_map, Function.comp_def]⟩

private theorem mem_phpHypotheses_hole {n : ℕ} {i i' : Fin (n + 1)} (hii' : i < i') (j : Fin n) :
    TCFormula.or [.lit (i, j) false, .lit (i', j) false] ∈ phpHypotheses n :=
  List.mem_map.mpr ⟨CNF.holeClause i i' j, CNF.mem_pigeonhole.mpr (Or.inr ⟨i, i', j, hii', rfl⟩),
    by simp [TCFormula.ofClause_eq_or, CNF.holeClause]⟩

section PHPRefutation

open Cslib.Logic.PL.TC0Frege.Internal

private abbrev PHPProof (n : ℕ) := DepthProof (phpHypotheses n) 3

/-- Shared quadratic row-size budget `B = 3 * (n + 1)^2 + 10` for the PHP derivation. -/
private abbrev phpRowB (n : ℕ) : ℕ := 3 * (n + 1) ^ 2 + 10

/-- Hole-occupancy list for hole `j` among pigeons `0, …, r - 1`: `[p_{r-1, j}, …, p_{0, j}]`. -/
private def occList (n : ℕ) : (r : ℕ) → r ≤ n + 1 → Fin n → List (TCFormula (Fin (n + 1) × Fin n))
  | 0, _, _ => []
  | r + 1, hr, j => .lit (⟨r, hr⟩, j) true :: occList n r (Nat.le_of_succ_le hr) j

/-- Hole-occupancy indicator `occ n r hr j = ⋁_{i < r} p_{i, j}`. -/
private def occ (n r : ℕ) (hr : r ≤ n + 1) (j : Fin n) : TCFormula (Fin (n + 1) × Fin n) :=
  .or (occList n r hr j)

private theorem subSize_occ (n : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ n + 1) (j : Fin n), (occ n r hr j).subSize = 1 + r
  | 0, _, _ => by simp [occ, occList]
  | r + 1, hr, j => by
    have ih := subSize_occ n r (Nat.le_of_succ_le hr) j
    simp only [occ, occList, TCFormula.subSize_or, List.map_cons, List.sum_cons,
      TCFormula.subSize_lit] at ih ⊢
    omega

private theorem mem_occList_iff {n : ℕ} :
    ∀ {r : ℕ} {hr : r ≤ n + 1} {j : Fin n} {f : TCFormula (Fin (n + 1) × Fin n)},
      f ∈ occList n r hr j ↔ ∃ (i : Fin (n + 1)), i.val < r ∧ f = .lit (i, j) true
  | 0, _, _, _ => by simp [occList]
  | r + 1, hr, j, f => by
    simp only [occList, List.mem_cons, mem_occList_iff]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨⟨r, hr⟩, Nat.lt_succ_self r, rfl⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (fun h => Or.inr ⟨i, h, rfl⟩)
        fun h => Or.inl (by congr 2; exact Fin.ext h)

private theorem depth1_occList (n r : ℕ) (hr : r ≤ n + 1) (j : Fin n) :
    Depth1 (occList n r hr j) := fun _ hf => by
  obtain ⟨_, -, rfl⟩ := mem_occList_iff.mp hf
  simp

private theorem depth_occ_le (n r : ℕ) (hr : r ≤ n + 1) (j : Fin n) : (occ n r hr j).depth ≤ 1 :=
  TCFormula.depth_or_le fun _ hf => by
    obtain ⟨_, -, rfl⟩ := mem_occList_iff.mp hf
    simp

/-- Suffix of hole-occupancy indicators for holes `t, t + 1, …, n - 1`. -/
private def occRowFrom (n r : ℕ) (hr : r ≤ n + 1) (t : ℕ) :
    List (TCFormula (Fin (n + 1) × Fin n)) :=
  ((List.finRange n).drop t).map (occ n r hr)

private theorem occRowFrom_eq_nil (n r : ℕ) (hr : r ≤ n + 1) : occRowFrom n r hr n = [] := by
  simp [occRowFrom]

private theorem occRowFrom_cons {n r t : ℕ} (hr : r ≤ n + 1) (ht : t < n) :
    occRowFrom n r hr t = occ n r hr ⟨t, ht⟩ :: occRowFrom n r hr (t + 1) := by
  unfold occRowFrom
  have hget : (List.finRange n)[t]'(by simp [ht]) = ⟨t, ht⟩ := by simp
  rw [← hget, List.drop_eq_getElem_cons, List.map_cons]

private theorem depth1_occRowFrom (n r : ℕ) (hr : r ≤ n + 1) (t : ℕ) :
    Depth1 (occRowFrom n r hr t) := fun _ hf => by
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hf
  exact depth_occ_le n r hr j

private theorem subSize_or_occRowFrom_le (n r : ℕ) (hr : r ≤ n + 1) (t : ℕ) :
    (TCFormula.or (occRowFrom n r hr t)).subSize ≤ 1 + n * (n + 2) := by
  rw [TCFormula.subSize_or]
  have hsum : ((occRowFrom n r hr t).map TCFormula.subSize).sum ≤
      (occRowFrom n r hr t).length * (n + 2) := by
    simpa [List.length_map, smul_eq_mul] using
      List.sum_le_length_nsmul ((occRowFrom n r hr t).map TCFormula.subSize) (n + 2) fun _ hs => by
        obtain ⟨_, hf, rfl⟩ := List.mem_map.mp hs
        obtain ⟨_, -, rfl⟩ := List.mem_map.mp hf
        rw [subSize_occ]
        omega
  have hlen : (occRowFrom n r hr t).length ≤ n := by
    simp only [occRowFrom, List.length_map, List.length_drop, List.length_finRange]
    omega
  exact Nat.add_le_add_left (hsum.trans (Nat.mul_le_mul_right _ hlen)) 1

/-- Prefix of pigeon `i`'s positive literals for holes `0, …, t - 1`. -/
private def pigeonPrefix (n : ℕ) (i : Fin (n + 1)) (t : ℕ) :
    List (TCFormula (Fin (n + 1) × Fin n)) :=
  ((List.finRange n).take t).map fun j => .lit (i, j) true

private theorem pigeonPrefix_succ {n t : ℕ} (i : Fin (n + 1)) (ht : t < n) :
    pigeonPrefix n i (t + 1) = pigeonPrefix n i t ++ [.lit (i, ⟨t, ht⟩) true] := by
  unfold pigeonPrefix
  have htake : (List.finRange n).take (t + 1) = (List.finRange n).take t ++ [⟨t, ht⟩] := by
    rw [List.take_add_one]
    simp [ht]
  rw [htake, List.map_append, List.map_cons, List.map_nil]

private theorem depth1_pigeonPrefix (n : ℕ) (i : Fin (n + 1)) (t : ℕ) :
    Depth1 (pigeonPrefix n i t) := fun _ hf => by
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp hf
  simp

private theorem subSize_or_pigeonPrefix_le (n : ℕ) (i : Fin (n + 1)) (t : ℕ) :
    (TCFormula.or (pigeonPrefix n i t)).subSize ≤ n + 1 := by
  rw [TCFormula.subSize_or, pigeonPrefix, List.map_map]
  have hconst : (TCFormula.subSize ∘ fun j : Fin n => TCFormula.lit (i, j) true) = fun _ => 1 :=
    funext fun _ => TCFormula.subSize_lit _ _
  rw [hconst, List.map_const', List.sum_replicate_nat, Nat.mul_one, List.length_take,
    List.length_finRange]
  omega

/-- Local transition triple for pigeon `r` at hole `j`. -/
private abbrev LocalRow {n r : ℕ} (hr : r < n + 1) (j : Fin n)
    (L : List (TCFormula (Fin (n + 1) × Fin n))) : Prop :=
  .or [(occ n r (Nat.le_of_lt hr) j).neg, .lit (⟨r, hr⟩, j) false] ∈ L ∧
  .or [(occ n r (Nat.le_of_lt hr) j).neg, occ n (r + 1) hr j] ∈ L ∧
  .or [.lit (⟨r, hr⟩, j) false, occ n (r + 1) hr j] ∈ L

private theorem LocalRow.mono {n r : ℕ} {hr : r < n + 1} {j : Fin n}
    {L₁ L₂ : List (TCFormula (Fin (n + 1) × Fin n))} (hsub : L₁ ⊆ L₂)
    (h : LocalRow hr j L₁) : LocalRow hr j L₂ :=
  ⟨hsub h.1, hsub h.2.1, hsub h.2.2⟩

/-- Monotonicity clause `¬Th_k(occRowFrom r t) ∨ Th_k(occRowFrom (r + 1) t)`. -/
private abbrev monoClause {n r : ℕ} (hr : r < n + 1) (t k : ℕ) :
    TCFormula (Fin (n + 1) × Fin n) :=
  .or [(TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) t)).neg,
       .atLeast k (occRowFrom n (r + 1) hr t)]

/-- Shifted clause `¬Th_k(occRowFrom r t) ∨ Th_{k+1}(occRowFrom (r + 1) t) ∨ pigeonPrefix r t`. -/
private abbrev shiftClause {n r : ℕ} (hr : r < n + 1) (t k : ℕ) :
    TCFormula (Fin (n + 1) × Fin n) :=
  .or ((TCFormula.atLeast k (occRowFrom n r (Nat.le_of_lt hr) t)).neg ::
       .atLeast (k + 1) (occRowFrom n (r + 1) hr t) :: pigeonPrefix n ⟨r, hr⟩ t)

/-- Top-contradiction clause `¬Th_k(occRowFrom (n + 1) t)`. -/
private abbrev topNegClause (n t k : ℕ) : TCFormula (Fin (n + 1) × Fin n) :=
  .or [(TCFormula.atLeast k (occRowFrom n (n + 1) le_rfl t)).neg]

private theorem quad_le_phpRowB (n : ℕ) : 2 * (1 + n * (n + 2)) + 3 * n + 8 ≤ phpRowB n := by
  have hnn : n ≤ n ^ 2 := by rw [sq]; exact Nat.le_mul_self n
  dsimp only [phpRowB]
  ring_nf
  omega

private theorem stepB_occ_le {n r t₀ : ℕ} (hr : r < n + 1) (ht₀ : t₀ < n)
    {ctx : List (TCFormula (Fin (n + 1) × Fin n))} (hctx : (TCFormula.or ctx).subSize ≤ n + 2) :
    stepB (occ n r (Nat.le_of_lt hr) ⟨t₀, ht₀⟩) (occ n (r + 1) hr ⟨t₀, ht₀⟩)
      (occRowFrom n r (Nat.le_of_lt hr) (t₀ + 1)) (occRowFrom n (r + 1) hr (t₀ + 1)) ctx ≤
      phpRowB n := by
  have := subSize_occ n r (Nat.le_of_lt hr) ⟨t₀, ht₀⟩
  have := subSize_occ n (r + 1) hr ⟨t₀, ht₀⟩
  have := subSize_or_occRowFrom_le n r (Nat.le_of_lt hr) (t₀ + 1)
  have := subSize_or_occRowFrom_le n (r + 1) hr (t₀ + 1)
  have := quad_le_phpRowB n
  dsimp only [stepB]
  omega

private theorem subSize_or_occRowFrom_add_one_le (n r : ℕ) (hr : r ≤ n + 1) (t : ℕ) :
    (TCFormula.or (occRowFrom n r hr t)).subSize + 1 ≤ phpRowB n := by
  have := subSize_or_occRowFrom_le n r hr t
  have := quad_le_phpRowB n
  omega

/-- From hole clauses, derive `¬occ(r, j) ∨ ¬p_{r, j}` in depth `≤ 2` and size `O(r)`. -/
private theorem derive_not_occ_of_pLit {n r : ℕ} (hr : r < n + 1) (j : Fin n) (st : PHPProof n) :
    ∃ st' : PHPProof n, st.Extends st' (4 * n + 8) ∧
      .or [(occ n r (Nat.le_of_lt hr) j).neg, .lit (⟨r, hr⟩, j) false] ∈ st'.lines := by
  let P : ℕ → List (TCFormula (Fin (n + 1) × Fin n)) → Prop := fun m L =>
    ∀ i : Fin (n + 1), i.val = m → .or [.lit (i, j) false, .lit (⟨r, hr⟩, j) false] ∈ L
  obtain ⟨st1, e1, hholes⟩ := DepthProof.foldRange P (fun hsub hp i hi => hsub (hp i hi))
    3 r st fun m hm s _ _ => by
      let i₀ : Fin (n + 1) := ⟨m, by omega⟩
      obtain ⟨s', e', hm'⟩ := s.stepPush
        (s.proof.hyp (mem_phpHypotheses_hole (i := i₀) (i' := ⟨r, hr⟩) (by change m < r; omega) j))
        (depth_or_pair_le_three (by simp) (by simp))
      exact ⟨s', e'.mono (by simp), fun i hi => (Fin.ext hi : i = i₀) ▸ hm'⟩
  have hprem : ∀ g ∈ (occList n r (Nat.le_of_lt hr) j).map TCFormula.neg,
      TCFormula.or (g :: [.lit (⟨r, hr⟩, j) false]) ∈ st1.lines := by
    intro g hg
    obtain ⟨_, hx, rfl⟩ := List.mem_map.mp hg
    obtain ⟨i, hi, rfl⟩ := mem_occList_iff.mp hx
    simpa only [TCFormula.neg_lit, Bool.not_true] using hholes i.val hi i rfl
  have hp : IsProof (phpHypotheses n)
      (TCFormula.or [(occ n r (Nat.le_of_lt hr) j).neg, .lit (⟨r, hr⟩, j) false] :: st1.lines) := by
    simpa only [occ, TCFormula.neg_or] using st1.proof.andIntro hprem
  obtain ⟨st2, e2, hm2⟩ := st1.stepPush hp
    (depth_or_pair_le_three (depth_neg_le ((depth_occ_le n r _ j).trans (by omega))) (by simp))
  refine ⟨st2, (e1.trans e2).mono ?_, hm2⟩
  have := subSize_occ n r (Nat.le_of_lt hr) j
  simp only [subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg, TCFormula.subSize_lit]
  omega

/-- Precompute all local hole-transition clauses for pigeon `r < n + 1`. -/
private theorem derive_row_local {n r : ℕ} (hr : r < n + 1) (st : PHPProof n) :
    ∃ st' : PHPProof n, st.Extends st' (n * (22 * n + 80)) ∧
      ∀ j : Fin n, LocalRow hr j st'.lines := by
  let P : ℕ → List (TCFormula (Fin (n + 1) × Fin n)) → Prop :=
    fun m L => ∀ j : Fin n, j.val = m → LocalRow hr j L
  obtain ⟨st', e, hall⟩ := DepthProof.foldRange P
    (fun hsub hp j hj => (hp j hj).mono hsub)
    (22 * n + 80) n st fun m hm s _ _ => by
      let j₀ : Fin n := ⟨m, hm⟩
      obtain ⟨s1, e1, hm1⟩ := derive_not_occ_of_pLit hr j₀ s
      obtain ⟨s2, e2, hm2⟩ := step_or_subset s1
        (fs := occList n r (Nat.le_of_lt hr) j₀) (gs := occList n (r + 1) hr j₀)
        (fun _ hx => List.mem_cons_of_mem _ hx) (depth1_occList n (r + 1) hr j₀)
      obtain ⟨s3, e3, hm3⟩ := step_mem_imp_or s2
        (p := .lit (⟨r, hr⟩, j₀) true) (gs := occList n (r + 1) hr j₀)
        List.mem_cons_self (depth1_occList n (r + 1) hr j₀)
      refine ⟨s3, ((e1.trans e2).trans e3).mono ?_, fun j hj => ?_⟩
      · have h1 := subSize_occ n r (Nat.le_of_lt hr) j₀
        have h2 := subSize_occ n (r + 1) hr j₀
        simp only [occ, TCFormula.subSize_lit] at h1 h2 ⊢
        omega
      · obtain rfl : j = j₀ := Fin.ext hj
        exact ⟨e3.mem (e2.mem hm1), e3.mem hm2, by simpa [occ] using hm3⟩
  exact ⟨st', e, fun j => hall j.val j.isLt j rfl⟩

private theorem derive_suffix_mono_row {n r t₀ : ℕ} (hr : r < n + 1) (ht₀ : t₀ < n)
    (st : PHPProof n)
    (hab : .or [(occ n r (Nat.le_of_lt hr) ⟨t₀, ht₀⟩).neg, occ n (r + 1) hr ⟨t₀, ht₀⟩] ∈ st.lines)
    (hprev : ∀ k ≤ n, monoClause hr (t₀ + 1) k ∈ st.lines) :
    ∃ st' : PHPProof n, st.Extends st' ((n + 1) * (120 * phpRowB n)) ∧
      ∀ k ≤ n, monoClause hr t₀ k ∈ st'.lines := by
  have ha_eq : occRowFrom n r (Nat.le_of_lt hr) t₀ =
      occ n r (Nat.le_of_lt hr) ⟨t₀, ht₀⟩ :: occRowFrom n r (Nat.le_of_lt hr) (t₀ + 1) :=
    occRowFrom_cons _ ht₀
  have hb_eq : occRowFrom n (r + 1) hr t₀ =
      occ n (r + 1) hr ⟨t₀, ht₀⟩ :: occRowFrom n (r + 1) hr (t₀ + 1) :=
    occRowFrom_cons hr ht₀
  have hB_ge := stepB_occ_le hr ht₀ (ctx := []) (by simp)
  obtain ⟨st', e, hm⟩ := DepthProof.foldRangeMem (monoClause hr t₀) (120 * phpRowB n) (n + 1) st
    fun k hk s hs _ => by
      cases k with
      | zero =>
        obtain ⟨s1, e1, hm1⟩ := step_atLeastZero s (depth1_occRowFrom n (r + 1) hr t₀)
        have hd0 : (monoClause hr t₀ 0).depth ≤ 3 :=
          depth_or_pair_le_three
            (depth_neg_le (TCFormula.depth_atLeast_le (depth1_occRowFrom n r _ t₀)))
            (TCFormula.depth_atLeast_le (depth1_occRowFrom n (r + 1) hr t₀))
        obtain ⟨s2, e2, hm2⟩ := step_weaken s1 hm1 (fun _ hx => by simp_all) hd0
        refine ⟨s2, (e1.trans e2).mono ?_, hm2⟩
        simp only [ha_eq, hb_eq, stepB, subSize_or_cons, subSize_or_nil, TCFormula.subSize_neg,
          subSize_atLeast_eq_or] at hB_ge ⊢
        omega
      | succ k' =>
        obtain ⟨s1, e1, hm1⟩ := step_atLeast_cons_mono s (ctx := []) (hs hab)
          (hs (hprev (k' + 1) (by omega))) (hs (hprev k' (by omega)))
          (depth_occ_le _ _ _ _) (depth_occ_le _ _ _ _)
        exact ⟨s1, e1.mono (Nat.mul_le_mul_left 120 hB_ge), by
          simpa only [monoClause, ha_eq, hb_eq] using hm1⟩
  exact ⟨st', e, fun k hk => hm k (Nat.lt_succ_of_le hk)⟩

/-- Suffix monotonicity table for pigeon `r`: derives `monoClause hr t k` for all `t, k ≤ n`. -/
private theorem derive_suffix_mono {n r : ℕ} (hr : r < n + 1) (st : PHPProof n)
    (himp : ∀ j : Fin n, .or [(occ n r (Nat.le_of_lt hr) j).neg, occ n (r + 1) hr j] ∈ st.lines) :
    ∃ st' : PHPProof n, st.Extends st' ((n + 1) * ((n + 1) * (120 * phpRowB n))) ∧
      ∀ t ≤ n, ∀ k ≤ n, monoClause hr t k ∈ st'.lines := by
  let P : ℕ → List (TCFormula (Fin (n + 1) × Fin n)) → Prop :=
    fun len L => ∀ k ≤ n, monoClause hr (n - len) k ∈ L
  obtain ⟨st', e, hall⟩ := DepthProof.foldRange P (fun hsub hp k hk => hsub (hp k hk))
    ((n + 1) * (120 * phpRowB n)) (n + 1) st fun len hlen s hs hprev => by
      cases len with
      | zero =>
        obtain ⟨s1, e1, hm1⟩ := DepthProof.foldRangeMem (monoClause hr n) 6 (n + 1) s
          fun k _ s0 _ _ => by
            have hd : (monoClause hr n k).depth ≤ 3 :=
              depth_or_pair_le_three (by simp [occRowFrom_eq_nil]) (by simp [occRowFrom_eq_nil])
            cases k with
            | zero =>
              obtain ⟨sA, eA, hmA⟩ := step_atLeastZero s0 (depth1_occRowFrom n (r + 1) hr n)
              obtain ⟨sB, eB, hmB⟩ := step_weaken sA hmA (fun _ hx => by simp_all) hd
              exact ⟨sB, (eA.trans eB).mono (by simp [occRowFrom_eq_nil]), hmB⟩
            | succ k' =>
              obtain ⟨sA, eA, hmA⟩ := step_atLeastNil s0 k'
              have hmA' : TCFormula.or [(TCFormula.atLeast (k' + 1)
                  (occRowFrom n r (Nat.le_of_lt hr) n)).neg] ∈ sA.lines := by
                simpa only [occRowFrom_eq_nil] using hmA
              obtain ⟨sB, eB, hmB⟩ := step_weaken sA hmA' (fun _ hx => by simp_all) hd
              exact ⟨sB, (eA.trans eB).mono (by simp [occRowFrom_eq_nil]), hmB⟩
        exact ⟨s1, e1.mono (Nat.mul_le_mul_left (n + 1) (by dsimp only [phpRowB]; omega)),
          fun k hk => hm1 k (Nat.lt_succ_of_le hk)⟩
      | succ len' =>
        have ht₀ : n - (len' + 1) < n := by omega
        have hsucc : n - (len' + 1) + 1 = n - len' := by omega
        exact derive_suffix_mono_row hr ht₀ s (hs (himp ⟨_, ht₀⟩))
          (fun k hk => hsucc ▸ hprev len' (Nat.lt_succ_self _) k hk)
  exact ⟨st', e, fun t ht k hk => (show n - (n - t) = t by omega) ▸ hall (n - t) (by omega) k hk⟩

private theorem derive_shift_row {n r t₀ : ℕ} (hr : r < n + 1) (ht₀ : t₀ < n)
    (st : PHPProof n) (hloc : LocalRow hr ⟨t₀, ht₀⟩ st.lines)
    (hmono : ∀ k ≤ n, monoClause hr (t₀ + 1) k ∈ st.lines)
    (hprev : ∀ k ≤ n, shiftClause hr (t₀ + 1) k ∈ st.lines) :
    ∃ st' : PHPProof n, st.Extends st' ((n + 1) * (240 * phpRowB n)) ∧
      ∀ k ≤ n, shiftClause hr t₀ k ∈ st'.lines := by
  let pLit : TCFormula (Fin (n + 1) × Fin n) := .lit (⟨r, hr⟩, ⟨t₀, ht₀⟩) true
  have ha_eq := occRowFrom_cons (n := n) (Nat.le_of_lt hr) ht₀
  have hb_eq := occRowFrom_cons (n := n) hr ht₀
  have hps_eq : pigeonPrefix n ⟨r, hr⟩ (t₀ + 1) = pigeonPrefix n ⟨r, hr⟩ t₀ ++ [pLit] :=
    pigeonPrefix_succ _ ht₀
  have hB_ge := stepB_occ_le hr ht₀ (ctx := pLit :: pigeonPrefix n ⟨r, hr⟩ t₀) (by
    have := subSize_or_pigeonPrefix_le n ⟨r, hr⟩ t₀
    rw [subSize_or_cons]
    simp only [pLit, TCFormula.subSize_lit]
    omega)
  obtain ⟨st', e, hm⟩ := DepthProof.foldRangeMem (shiftClause hr t₀) (240 * phpRowB n) (n + 1) st
    fun k hk s hs _ => by
      cases k with
      | zero =>
        obtain ⟨sFin, eFin, hmFin⟩ := step_shift_zero s
          (a := occ n r (Nat.le_of_lt hr) ⟨t₀, ht₀⟩) (b := occ n (r + 1) hr ⟨t₀, ht₀⟩)
          (pLit := pLit) (hs (by simpa [pLit] using hloc.2.2))
          (hs (by simpa only [shiftClause, hps_eq] using hprev 0 (Nat.zero_le n)))
          (depth_occ_le _ _ _ _) (depth_occ_le _ _ _ _)
        exact ⟨sFin, eFin.mono (Nat.mul_le_mul_left 240 hB_ge), by
          simpa only [shiftClause, ha_eq, hb_eq] using hmFin⟩
      | succ k' =>
        obtain ⟨sFin, eFin, hmFin⟩ := step_shift_succ s k'
          (a := occ n r (Nat.le_of_lt hr) ⟨t₀, ht₀⟩) (b := occ n (r + 1) hr ⟨t₀, ht₀⟩)
          (pLit := pLit) (hs (by simpa [pLit] using hloc.1)) (hs hloc.2.1)
          (hs (by simpa [pLit] using hloc.2.2)) (hs (hmono (k' + 1) (by omega)))
          (hs (by simpa only [shiftClause, hps_eq] using hprev (k' + 1) (by omega)))
          (hs (by simpa only [shiftClause, hps_eq] using hprev k' (by omega)))
          (depth_occ_le _ _ _ _) (depth_occ_le _ _ _ _)
        exact ⟨sFin, eFin.mono (Nat.mul_le_mul_left 240 hB_ge), by
          simpa only [shiftClause, ha_eq, hb_eq] using hmFin⟩
  exact ⟨st', e, fun k hk => hm k (Nat.lt_succ_of_le hk)⟩

/-- Base row `t = n` of the shifted-threshold table for pigeon `r < n + 1`. -/
private theorem derive_shift_base_row {n r : ℕ} (hr : r < n + 1) (st : PHPProof n) :
    ∃ st' : PHPProof n, st.Extends st' ((n + 1) * (n + 6)) ∧
      ∀ k ≤ n, shiftClause hr n k ∈ st'.lines := by
  have hpig_mem : TCFormula.or (pigeonPrefix n ⟨r, hr⟩ n) ∈ phpHypotheses n := by
    simpa [pigeonPrefix, List.take_of_length_le] using mem_phpHypotheses_pigeon ⟨r, hr⟩
  obtain ⟨st1, e1, hm1⟩ := st.stepPush (st.proof.hyp hpig_mem)
    ((TCFormula.depth_or_le (depth1_pigeonPrefix n ⟨r, hr⟩ n)).trans (by omega))
  obtain ⟨st2, e2, hbase⟩ := DepthProof.foldRangeMem (shiftClause hr n) (n + 5) (n + 1) st1
    fun k _ s hs _ => by
      have hd : (shiftClause hr n k).depth ≤ 3 := TCFormula.depth_or_le fun x hx => by
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · simp [occRowFrom_eq_nil]
        · simp [occRowFrom_eq_nil]
        · exact (depth1_pigeonPrefix n ⟨r, hr⟩ n x hx).trans (by omega)
      obtain ⟨s', e', hm'⟩ := step_weaken s (hs hm1)
        (fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) hd
      refine ⟨s', e'.mono ?_, hm'⟩
      have := subSize_or_pigeonPrefix_le n ⟨r, hr⟩ n
      simp only [occRowFrom_eq_nil, subSize_or_cons, TCFormula.subSize_neg,
        TCFormula.subSize_atLeast, List.map_nil, List.sum_nil]
      omega
  refine ⟨st2, (e1.trans e2).mono ?_, fun k hk => hbase k (Nat.lt_succ_of_le hk)⟩
  have := subSize_or_pigeonPrefix_le n ⟨r, hr⟩ n
  have hmul : (n + 1) * (n + 6) = (n + 1) * (n + 5) + (n + 1) := by ring
  omega

/-- Inductive step `I(r) ⊢ I(r + 1)` for pigeon `r < n + 1`. -/
private theorem derive_level_step {n r : ℕ} (hr : r < n + 1) (st : PHPProof n)
    (hIr : .or [.atLeast r (occRowFrom n r (Nat.le_of_lt hr) 0)] ∈ st.lines) :
    ∃ st' : PHPProof n,
      st.Extends st'
        (3 * (n + 1) * (n + 1) * (120 * phpRowB n) + n * (22 * n + 80) + 20 * phpRowB n) ∧
      .or [.atLeast (r + 1) (occRowFrom n (r + 1) hr 0)] ∈ st'.lines := by
  obtain ⟨st1, e1, hloc⟩ := derive_row_local hr st
  obtain ⟨st2, e2, hmono⟩ := derive_suffix_mono hr st1 (fun j => (hloc j).2.1)
  obtain ⟨st3, e3, hbase⟩ := derive_shift_base_row hr st2
  let I : ℕ → List (TCFormula (Fin (n + 1) × Fin n)) → Prop :=
    fun len L => ∀ k ≤ n, shiftClause hr (n - len) k ∈ L
  obtain ⟨st4, e4, h4⟩ := DepthProof.foldChain I ((n + 1) * (240 * phpRowB n)) n st3 hbase
    fun len hlen s hs hprev => by
      have ht₀ : n - (len + 1) < n := by omega
      have hsucc : n - (len + 1) + 1 = n - len := by omega
      exact derive_shift_row hr ht₀ s
        ((hloc ⟨_, ht₀⟩).mono (e2.subset.trans (e3.subset.trans hs)))
        (fun k hk => hs (e3.mem (hmono (n - (len + 1) + 1) (by omega) k hk)))
        (fun k hk => hsucc ▸ hprev k hk)
  have hH_final : .or [(TCFormula.atLeast r (occRowFrom n r (Nat.le_of_lt hr) 0)).neg,
      .atLeast (r + 1) (occRowFrom n (r + 1) hr 0)] ∈ st4.lines := by
    simpa [shiftClause, pigeonPrefix] using h4 r (Nat.le_of_lt_succ hr)
  obtain ⟨st5, e5, hm5⟩ := step_cut_sub st4
    (.atLeast r (occRowFrom n r (Nat.le_of_lt hr) 0))
    [.atLeast (r + 1) (occRowFrom n (r + 1) hr 0)]
    (e4.mem (e3.mem (e2.mem (e1.mem hIr)))) hH_final
  refine ⟨st5, (((e1.trans e2).trans e3).trans e4 |>.trans e5).mono ?_, hm5⟩
  have hsz_a := subSize_or_occRowFrom_add_one_le n r (Nat.le_of_lt hr) 0
  have hsz_b := subSize_or_occRowFrom_add_one_le n (r + 1) hr 0
  have hbase_le : (n + 1) * (n + 6) ≤ (n + 1) * (240 * phpRowB n) :=
    Nat.mul_le_mul_left (n + 1) (by have := quad_le_phpRowB n; omega)
  have htot_rows : (n + 1) * ((n + 1) * (120 * phpRowB n)) + (n + 1) * (240 * phpRowB n) +
      n * ((n + 1) * (240 * phpRowB n)) = 3 * (n + 1) * (n + 1) * (120 * phpRowB n) := by ring
  simp only [subSize_or_cons, subSize_or_nil, subSize_atLeast_eq_or] at hsz_a hsz_b ⊢
  omega

private theorem derive_top_contradiction_row {n len : ℕ} (hlen : len + 1 ≤ n)
    (st : PHPProof n) (hprev : ∀ k, len < k → k ≤ n + 1 → topNegClause n (n - len) k ∈ st.lines) :
    ∃ st' : PHPProof n, st.Extends st' ((n + 2) * (24 * phpRowB n)) ∧
      ∀ k, len + 1 < k → k ≤ n + 1 → topNegClause n (n - (len + 1)) k ∈ st'.lines := by
  have ht₀ : n - (len + 1) < n := by omega
  have ht₀_succ : n - (len + 1) + 1 = n - len := by omega
  have ha_eq := occRowFrom_cons (n := n) (r := n + 1) le_rfl ht₀
  have hsz_aas : (TCFormula.or (occ n (n + 1) le_rfl ⟨_, ht₀⟩ ::
      occRowFrom n (n + 1) le_rfl (n - (len + 1) + 1))).subSize ≤ phpRowB n := by
    rw [← ha_eq]
    have := subSize_or_occRowFrom_add_one_le n (n + 1) le_rfl (n - (len + 1))
    omega
  let P : ℕ → List (TCFormula (Fin (n + 1) × Fin n)) → Prop :=
    fun k L => len + 1 < k → topNegClause n (n - (len + 1)) k ∈ L
  obtain ⟨st', e, hall⟩ := DepthProof.foldRange P (fun hsub hp hk => hsub (hp hk))
    (24 * phpRowB n) (n + 2) st fun k hk s hs _ => by
      by_cases hgt : len + 1 < k
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        obtain ⟨s', e', hm'⟩ := step_top_contradiction_cons s k'
          (hs (ht₀_succ.symm ▸ hprev (k' + 1) (by omega) (by omega)))
          (hs (ht₀_succ.symm ▸ hprev k' (by omega) (by omega)))
          (depth_occ_le n (n + 1) le_rfl ⟨_, ht₀⟩)
        exact ⟨s', e'.mono (by omega), fun _ => by simpa only [topNegClause, ha_eq] using hm'⟩
      · exact ⟨s, (DepthProof.Extends.refl s).mono (Nat.zero_le _), fun h => absurd h hgt⟩
  exact ⟨st', e, fun k h1 h2 => hall k (Nat.lt_succ_of_le h2) h1⟩

/-- Derive `¬Th_{n + 1}(occRowFrom n (n + 1) le_rfl 0)` (threshold exceeds list length `n`)
in depth `≤ 3` and size `O(n^4)`. -/
private theorem derive_top_contradiction (n : ℕ) (st : PHPProof n) :
    ∃ st' : PHPProof n, st.Extends st' ((n + 1) * (n + 2) * (24 * phpRowB n)) ∧
      topNegClause n 0 (n + 1) ∈ st'.lines := by
  let P0 : ℕ → List (TCFormula (Fin (n + 1) × Fin n)) → Prop :=
    fun k L => 0 < k → topNegClause n n k ∈ L
  obtain ⟨st0, e0, h0⟩ := DepthProof.foldRange P0 (fun hsub hp hk => hsub (hp hk)) 2 (n + 2) st
    fun k _ s _ _ => by
      cases k with
      | zero => exact ⟨s, (DepthProof.Extends.refl s).mono (by omega), fun h => by omega⟩
      | succ k' =>
        obtain ⟨s', e', hm'⟩ := step_atLeastNil s k'
        exact ⟨s', e', fun _ => by simpa only [topNegClause, occRowFrom_eq_nil] using hm'⟩
  let I : ℕ → List (TCFormula (Fin (n + 1) × Fin n)) → Prop :=
    fun len L => ∀ k, len < k → k ≤ n + 1 → topNegClause n (n - len) k ∈ L
  obtain ⟨st', e1, hall⟩ := DepthProof.foldChain I ((n + 2) * (24 * phpRowB n)) n st0
    (fun k hk1 hk2 => h0 k (Nat.lt_succ_of_le hk2) hk1) fun len hlen s _ hprev =>
      derive_top_contradiction_row hlen s hprev
  refine ⟨st', (e0.trans e1).mono ?_, by simpa using hall (n + 1) (Nat.lt_succ_self n) le_rfl⟩
  have h0_le : (n + 2) * 2 ≤ (n + 2) * (24 * phpRowB n) :=
    Nat.mul_le_mul_left (n + 2) (by dsimp only [phpRowB]; omega)
  have hmul : (n + 2) * (24 * phpRowB n) + n * ((n + 2) * (24 * phpRowB n)) =
      (n + 1) * (n + 2) * (24 * phpRowB n) := by ring
  omega

end PHPRefutation

/-- Explicit polynomial `O((n + 1)^5)` tree-node-count size upper bound for our depth-`3`
one-sided Tait-style `TC0Frege` refutation of `PHP^{n+1}_n`. -/
@[expose] def phpSizeBound (n : ℕ) : ℕ :=
  2000 * (n + 2) ^ 5

/-- **Constant-depth, polynomial-size one-sided Tait-style `TC0Frege` refutation of `PHP^{n+1}_n`**:
for every `n : ℕ`, `phpHypotheses n = (CNF.pigeonhole (n + 1) n).map TCFormula.ofClause` has a
`TC0Frege` refutation (ordered inputs, pushed-down negation, six one-sided threshold axiom
schemata) of **depth `≤ 3`** and total tree-node-count size (`proofSize`, treating each indexed
threshold gate as one symbol) at most `phpSizeBound n = 2000 * (n + 2) ^ 5`.

Original depth-`3` construction for this calculus, inspired by the threshold-Frege calculus and
background PHP remark in [Bonet, Pitassi, and Raz][BonetPitassiRaz2000] (§2, Definitions 2.1–2.2,
pp. 1944–1945; proof of Claim 7.41, final paragraph, p. 1964), which uses a two-sided
unordered-multiset calculus with separate negation and binary parity (`⊕_0`, `⊕_1`) connectives and
does not supply this explicit construction or its depth/size constants. -/
theorem pigeonhole_refutableInDepthAndSize (n : ℕ) :
    RefutableInDepthAndSize (phpHypotheses n) 3 (phpSizeBound n) := by
  open Cslib.Logic.PL.TC0Frege.Internal in
  let st0 : PHPProof n := DepthProof.empty
  obtain ⟨st1, e1, hm1⟩ := step_atLeastZero st0 (depth1_occRowFrom n 0 (Nat.zero_le _) 0)
  let I : ℕ → List (TCFormula (Fin (n + 1) × Fin n)) → Prop := fun r L =>
    ∃ hr : r ≤ n + 1, .or [.atLeast r (occRowFrom n r hr 0)] ∈ L
  obtain ⟨st2, e2, ⟨_, hm2⟩⟩ := DepthProof.foldChain I
    (3 * (n + 1) * (n + 1) * (120 * phpRowB n) + n * (22 * n + 80) + 20 * phpRowB n)
    (n + 1) st1 ⟨Nat.zero_le _, hm1⟩ fun r hr s _ ⟨_, hIr⟩ => by
      obtain ⟨s', e', hm'⟩ := derive_level_step hr s hIr
      exact ⟨s', e', ⟨hr, hm'⟩⟩
  obtain ⟨st3, e3, hm3⟩ := derive_top_contradiction n st2
  obtain ⟨st4, e4, hm4⟩ := step_cut_sub st3
    (.atLeast (n + 1) (occRowFrom n (n + 1) le_rfl 0)) [] (e3.mem hm2) hm3
  refine ⟨st4.lines, st4.proof, hm4, st4.depth_le, ?_⟩
  have htot := (((e1.trans e2).trans e3).trans e4).size_le
  have hsz0 : proofSize st0.lines = 0 := rfl
  have hsz_i0 := subSize_or_occRowFrom_add_one_le n 0 (Nat.zero_le _) 0
  have hsz_top := subSize_or_occRowFrom_add_one_le n (n + 1) le_rfl 0
  have hbound :
      phpRowB n +
        (n + 1) * (3 * (n + 1) * (n + 1) * (120 * phpRowB n) + n * (22 * n + 80) +
          20 * phpRowB n) +
        (n + 1) * (n + 2) * (24 * phpRowB n) + (2 * phpRowB n + 5) ≤ phpSizeBound n := by
    dsimp only [phpSizeBound, phpRowB]
    ring_nf
    omega
  simp only [hsz0, subSize_or_cons, subSize_or_nil, subSize_atLeast_eq_or] at htot
  omega

/-- `phpSizeBound` is polynomially bounded. -/
theorem polynomiallyBounded_phpSizeBound : Cslib.PolynomiallyBounded phpSizeBound := by
  rw [Cslib.polynomiallyBounded_iff_le]
  refine ⟨2000 * 2 ^ 5, 5, fun n => ?_⟩
  simp only [phpSizeBound]
  have h : n + 2 ≤ 2 * (n + 1) := by omega
  calc 2000 * (n + 2) ^ 5
      ≤ 2000 * (2 * (n + 1)) ^ 5 := Nat.mul_le_mul_left 2000 (Nat.pow_le_pow_left h 5)
    _ = 2000 * 2 ^ 5 * (n + 1) ^ 5 := by ring

/-- **Unconditional stretched-exponential separation between depth-`3` one-sided Tait-style
`TC0Frege` and bounded-depth `PHP.DMFrege` on `PHP^{n+1}_n`**: for every fixed `DMFrege` depth `d`
and every `n : ℕ`, `PHP^{n+1}_n` has a depth-`3` `TC0Frege` refutation of tree-node-count size at
most `phpSizeBound n = 2000 * (n + 2) ^ 5` (counting each indexed threshold gate as a single
symbol), while every depth-`d` unbounded-fan-in `PHP.DMFrege` refutation of the exact same
`PHP^{n+1}_n` clauses has tree-node-count size at least `2 ^ (⌊n ^ (1 / (2 * 4 ^ d))⌋ / 64)` (which
exceeds `1` and grows stretched-exponentially once `n ≥ 64 ^ (2 * 4 ^ d)`).

Combines our original depth-`3` construction `pigeonhole_refutableInDepthAndSize` (inspired by
[Bonet, Pitassi, and Raz][BonetPitassiRaz2000], §2 Defs. 2.1–2.2 and the final paragraph of the
proof of Claim 7.41, p. 1964) directly with the existing Lean `PHP.DMFrege` lower bound
`PHP.DMFrege.two_pow_le_proofSize_of_pigeonhole_refutation` in `BoundedDepthPHP.lean` (whose
background sources [Pitassi, Beame, and Impagliazzo][PitassiBeameImpagliazzo1993] and
[Krajíček, Pudlák, and Woods][KrajicekPudlakWoods1995] use different proof systems, PHP variants,
and depth/size conventions). -/
theorem stretchedExponential_separation_from_DMFrege (d n : ℕ) :
    RefutableInDepthAndSize (phpHypotheses n) 3 (phpSizeBound n) ∧
    ∀ L : List (DMFormula (Fin (n + 1) × Fin n)),
      PHP.DMFrege.IsProof ((CNF.pigeonhole (n + 1) n).map DMFormula.ofClause) L →
      .or [] ∈ L →
      (∀ f ∈ L, f.depth ≤ d) →
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ d : ℝ))) / 64) ≤ PHP.DMFrege.proofSize L :=
  ⟨pigeonhole_refutableInDepthAndSize n, fun _ hproof href hdepth =>
    PHP.DMFrege.two_pow_le_proofSize_of_pigeonhole_refutation hproof href hdepth⟩

/-- **Bounded-depth `PHP.DMFrege` does not polynomially simulate depth-`3` one-sided Tait-style
`TC0Frege` on `PHP^{n+1}_n`**: for every fixed `DMFrege` depth `d`, no polynomially bounded
function `f` maps the tree-node-count size (treating each indexed threshold gate as one symbol) of
a depth-`3` `TC0Frege` refutation of `PHP^{n+1}_n` to an upper bound on depth-`d` `PHP.DMFrege`
refutation size. Directly combines `pigeonhole_refutableInDepthAndSize` with
`PHP.DMFrege.exists_forall_pow_lt_proofSize_of_pigeonhole_refutation` in `BoundedDepthPHP.lean`. -/
theorem not_exists_polynomiallyBounded_dmFrege_simulates_pigeonhole (d : ℕ) :
    ¬ ∃ f : ℕ → ℕ, Cslib.PolynomiallyBounded f ∧
      ∀ n, ∀ s, RefutableInDepthAndSize (phpHypotheses n) 3 s →
        ∃ L : List (DMFormula (Fin (n + 1) × Fin n)),
          PHP.DMFrege.IsProof ((CNF.pigeonhole (n + 1) n).map DMFormula.ofClause) L ∧
          .or [] ∈ L ∧ (∀ g ∈ L, g.depth ≤ d) ∧ PHP.DMFrege.proofSize L ≤ f s := by
  rintro ⟨f, hf, hsim⟩
  obtain ⟨c, k, hfk⟩ := Cslib.polynomiallyBounded_iff_le.mp hf
  let e : ℕ := 6 * k + 1
  obtain ⟨n₀, hn₀⟩ := PHP.DMFrege.exists_forall_pow_lt_proofSize_of_pigeonhole_refutation d e
  let N : ℕ := max n₀ (c + 64002)
  obtain ⟨L, hL, href, hdep, hsz⟩ := hsim N (phpSizeBound N) (pigeonhole_refutableInDepthAndSize N)
  have hlb : N ^ e < PHP.DMFrege.proofSize L := hn₀ N (le_max_left _ _) L hL href hdep
  have hNc : c + 64002 ≤ N := le_max_right _ _
  have hpb : phpSizeBound N + 1 ≤ N ^ 6 := by
    have hN2 : N + 2 ≤ 2 * N := by omega
    have hN5 : 1 ≤ N ^ 5 := Nat.one_le_pow 5 N (by omega)
    calc phpSizeBound N + 1
        = 2000 * (N + 2) ^ 5 + 1 := rfl
      _ ≤ 2000 * (2 * N) ^ 5 + 1 := by
          have := Nat.pow_le_pow_left hN2 5
          omega
      _ = 64000 * N ^ 5 + 1 := by ring
      _ ≤ 64001 * N ^ 5 := by omega
      _ ≤ N * N ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ = N ^ 6 := by ring
  have hub : f (phpSizeBound N) ≤ N ^ e := by
    calc f (phpSizeBound N)
        ≤ c * (phpSizeBound N + 1) ^ k := hfk (phpSizeBound N)
      _ ≤ N * (N ^ 6) ^ k := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hpb k)
      _ = N ^ e := by rw [← pow_mul, ← pow_succ']
  omega

end TC0Frege

end Cslib.Logic.PL
