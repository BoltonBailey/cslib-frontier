/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.OracleLog

/-!
# Weighted Bipartite Graph Lemmas and Single-Query Hitting Distributions

This module establishes two core ingredients for the multi-round random-oracle attack in the
roadmap tracked at https://github.com/cslib-community/cslib-frontier/issues/13735:

## Main definitions

* `Cslib.Crypto.KeyExchange.RandomOracle.roFirstQueryProb`: oracle-independent weight of the first
  (and only, under `ProbOracleComp.IsQueryBounded 1`) external oracle query issued by a
  `ProbOracleComp`.

## Main results

* `Cslib.Crypto.KeyExchange.RandomOracle.bmGraph_minDegree_ge`: in any nonnegatively weighted
  bipartite graph with total edge weight `WE > 0` where every vertex's non-adjacent weighted degree
  sum is at most `η * WE`, every vertex has weighted degree at least `(1 - 2 * η)` times the
  opposite side's total weight.
* `Cslib.Crypto.KeyExchange.RandomOracle.bmGraph_query_cond_le`: for `2 * η < 1`, any `δ`-light
  event `S` on `β` conditioned on edges incident to `a : α` has total weight at most
  `(δ / (1 - 2 * η) ^ 2) * ∑ b, if E a b then u b else 0`.
* `Cslib.Crypto.KeyExchange.RandomOracle.roFirstQueryProb_sum_le_one`,
  `Cslib.Crypto.KeyExchange.RandomOracle.roFirstQueryProb_ne_top`,
  `Cslib.Crypto.KeyExchange.RandomOracle.roFirstQueryProb_eq_zero_of_isQueryBounded_zero`,
  `Cslib.Crypto.KeyExchange.RandomOracle.roFirstQueryProb_sum_toReal_le`: normalization,
  finiteness, zero-budget vanishing, and budget bounds for `roFirstQueryProb`.
* `Cslib.Crypto.KeyExchange.RandomOracle.eval_runLog_hit_of_isQueryBounded_one`,
  `Cslib.Crypto.KeyExchange.RandomOracle.eval_runLog_hit_toReal_of_isQueryBounded_le_one`: exact
  hitting probability of `ProbComp.eval (prog.runLog fun q => pure (H q))` against any fixed
  oracle `H` for `IsQueryBounded b` (`b ≤ 1`) programs.

## References

Citations use bibliographic metadata only (`references.bib`); full texts were not inspected
locally and no paper-internal numbering is claimed:

* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Weighted Bipartite Graph Lemmas -/

section BipartiteGraph

variable {α β : Type*} [Fintype α] [Fintype β]

/-- One-sided step of `bmGraph_minDegree_ge` when `dA a₀ * W ≤ dB b₀ * U`. -/
private theorem bmGraph_minDegree_step
    (w : α → ℝ) (u : β → ℝ) (E : α → β → Prop) [∀ a b, Decidable (E a b)]
    (hw : ∀ a, 0 ≤ w a) (hu : ∀ b, 0 ≤ u b) (η : ℝ)
    (hWE_pos : 0 < ∑ a, ∑ b, if E a b then w a * u b else 0)
    (hA : ∀ a, (∑ b, if ¬ E a b then u b * (∑ a', if E a' b then w a' else 0) else 0) ≤
      η * (∑ a', ∑ b, if E a' b then w a' * u b else 0))
    (a₀ : α) (b₀ : β)
    (hb₀ : ∀ b, (∑ a, if E a b₀ then w a else 0) ≤ ∑ a, if E a b then w a else 0)
    (hcmp : (∑ b, if E a₀ b then u b else 0) * (∑ a, w a) ≤
      (∑ a, if E a b₀ then w a else 0) * (∑ b, u b)) :
    (1 - 2 * η) * (∑ b, u b) ≤ (∑ b, if E a₀ b then u b else 0) ∧
      (1 - 2 * η) * (∑ a, w a) ≤ (∑ a, if E a b₀ then w a else 0) := by
  let W := ∑ a, w a
  let U := ∑ b, u b
  let dA := ∑ b, if E a₀ b then u b else 0
  let dB := fun b => ∑ a, if E a b then w a else 0
  let WE := ∑ a, ∑ b, if E a b then w a * u b else 0
  let WE_a := ∑ b, if E a₀ b then u b * dB b else 0
  let Wnot_a := ∑ b, if ¬ E a₀ b then u b * dB b else 0
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun a _ => hw a
  have hU_pos : 0 < U := pos_of_mul_pos_right (hWE_pos.trans_le <| by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
      split_ifs <;> [exact le_rfl; exact mul_nonneg (hw a) (hu b)]) hW_nn
  have hsum_split : WE_a + Wnot_a = WE := by
    simp only [WE_a, Wnot_a, ← Finset.sum_filter]
    rw [Finset.sum_filter_add_sum_filter_not]
    simp only [dB, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      split_ifs <;> simp only [mul_comm, mul_zero]
  have hWE_a_le : WE_a ≤ dA * W :=
    (Finset.sum_le_sum (g := fun b => if E a₀ b then u b * W else 0) fun b _ => by
      split_ifs <;> [exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun a _ => by split_ifs <;> [exact le_rfl; exact hw a]) (hu b);
        exact le_rfl]).trans_eq <| by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp only [zero_mul]
  have hWnot_ge : (U - dA) * dB b₀ ≤ Wnot_a := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (E a₀) u
    simp only [Finset.sum_filter] at hsplit
    rw [(eq_sub_of_add_eq' hsplit).symm, Finset.sum_mul]
    exact Finset.sum_le_sum fun b _ => by
      split_ifs <;> [exact (zero_mul _).le; exact mul_le_mul_of_nonneg_left (hb₀ b) (hu b)]
  have hη0 : 0 ≤ η := nonneg_of_mul_nonneg_left ((Finset.sum_nonneg fun b _ => by
    split_ifs <;> [exact le_rfl; exact mul_nonneg (hu b) (Finset.sum_nonneg fun a _ => by
      split_ifs <;> [exact hw a; exact le_rfl])]).trans (hA a₀)) hWE_pos
  have hdA_ge : (1 - 2 * η) * U ≤ dA := le_of_not_gt fun hlt => by
    have h2η : 0 < 1 - 2 * η := pos_of_mul_pos_left ((Finset.sum_nonneg fun b _ => by
      split_ifs <;> [exact hu b; exact le_rfl]).trans_lt hlt) hU_pos.le
    have hWE_a_ge : (1 - η) * WE ≤ dA * W :=
      (by rw [sub_mul, one_mul] : (1 - η) * WE = WE - η * WE) ▸
        (sub_le_sub_left (hA a₀) WE).trans ((eq_sub_of_add_eq hsum_split).symm.le.trans hWE_a_le)
    have hη_le : η ≤ 2 * η * (1 - η) := (le_add_of_nonneg_right (mul_nonneg hη0 h2η.le)).trans_eq
      (by rw [mul_sub, mul_one, ← add_sub_assoc, ← two_mul, mul_comm η (2 * η), mul_sub, mul_one])
    rw [sub_mul, one_mul] at hlt
    exact lt_irrefl (η * WE) <|
      calc η * WE ≤ 2 * η * ((1 - η) * WE) :=
            mul_assoc (2 * η) (1 - η) WE ▸ mul_le_mul_of_nonneg_right hη_le hWE_pos.le
        _ ≤ (2 * η * U) * dB b₀ :=
            (mul_le_mul_of_nonneg_left (hWE_a_ge.trans hcmp) (mul_nonneg two_pos.le hη0)).trans_eq
              (by rw [mul_comm (dB b₀) U, ← mul_assoc])
        _ < (U - dA) * dB b₀ := mul_lt_mul_of_pos_right
            (lt_sub_iff_add_lt.mpr ((add_comm _ _).trans_lt (lt_sub_iff_add_lt.mp hlt)))
            (pos_of_mul_pos_left ((mul_pos (h2η.trans_le (sub_le_sub_left
              (two_mul η ▸ le_add_of_nonneg_left hη0) 1)) hWE_pos).trans_le
              (hWE_a_ge.trans hcmp)) hU_pos.le)
        _ ≤ η * WE := hWnot_ge.trans (hA a₀)
  exact ⟨hdA_ge, le_of_mul_le_mul_right
    ((mul_right_comm (1 - 2 * η) W U ▸ mul_le_mul_of_nonneg_right hdA_ge hW_nn).trans hcmp)
    hU_pos⟩

/-- **Weighted Bipartite Graph Min-Degree Lemma**: if every vertex's non-adjacent weighted degree
sum is at most `η * WE`, then every vertex has weighted degree at least `(1 - 2 * η)` times the
opposite side's total weight. -/
theorem bmGraph_minDegree_ge
    (w : α → ℝ) (u : β → ℝ) (E : α → β → Prop) [∀ a b, Decidable (E a b)]
    (hw : ∀ a, 0 ≤ w a) (hu : ∀ b, 0 ≤ u b) (η : ℝ)
    (hWE_pos : 0 < ∑ a, ∑ b, if E a b then w a * u b else 0)
    (hA : ∀ a, (∑ b, if ¬ E a b then u b * (∑ a', if E a' b then w a' else 0) else 0) ≤
      η * (∑ a', ∑ b, if E a' b then w a' * u b else 0))
    (hB : ∀ b, (∑ a, if ¬ E a b then w a * (∑ b', if E a b' then u b' else 0) else 0) ≤
      η * (∑ a, ∑ b', if E a b' then w a * u b' else 0)) :
    (∀ a, (1 - 2 * η) * (∑ b, u b) ≤ ∑ b, if E a b then u b else 0) ∧
      (∀ b, (1 - 2 * η) * (∑ a, w a) ≤ ∑ a, if E a b then w a else 0) := by
  have hneA : (Finset.univ : Finset α).Nonempty := by
    by_contra hemp
    simp only [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty,
      lt_self_iff_false] at hWE_pos
  have hneB : (Finset.univ : Finset β).Nonempty := by
    by_contra hemp
    simp only [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty, Finset.sum_const_zero,
      lt_self_iff_false] at hWE_pos
  obtain ⟨a₀, _, ha₀⟩ := Finset.exists_min_image Finset.univ
    (fun a => ∑ b, if E a b then u b else 0) hneA
  obtain ⟨b₀, _, hb₀⟩ := Finset.exists_min_image Finset.univ
    (fun b => ∑ a, if E a b then w a else 0) hneB
  rcases le_total ((∑ b, if E a₀ b then u b else 0) * (∑ a, w a))
      ((∑ a, if E a b₀ then w a else 0) * (∑ b, u b)) with hle | hge
  · have ⟨h1, h2⟩ := bmGraph_minDegree_step w u E hw hu η hWE_pos hA a₀ b₀
      (fun b => hb₀ b (Finset.mem_univ b)) hle
    exact ⟨fun a => h1.trans (ha₀ a (Finset.mem_univ a)),
      fun b => h2.trans (hb₀ b (Finset.mem_univ b))⟩
  · have hswap : (∑ a, ∑ b, if E a b then w a * u b else 0) =
        ∑ b, ∑ a, if E a b then u b * w a else 0 := by
      rw [Finset.sum_comm]
      simp only [mul_comm]
    rw [hswap] at hWE_pos hB
    have ⟨h2, h1⟩ := bmGraph_minDegree_step u w (fun b a => E a b) hu hw η hWE_pos hB
      b₀ a₀ (fun a => ha₀ a (Finset.mem_univ a)) hge
    exact ⟨fun a => h1.trans (ha₀ a (Finset.mem_univ a)),
      fun b => h2.trans (hb₀ b (Finset.mem_univ b))⟩

/-- **Query-Conditioning Bound**: in a weighted bipartite graph with min-degree parameter `η`
(`2 * η < 1`), any `δ`-light event `S` on `β` conditioned on edges incident to `a : α` has total
weight at most `(δ / (1 - 2 * η) ^ 2) * ∑ b, if E a b then u b else 0`. -/
theorem bmGraph_query_cond_le
    (w : α → ℝ) (u : β → ℝ) (E : α → β → Prop) [∀ a b, Decidable (E a b)]
    (hw : ∀ a, 0 ≤ w a) (hu : ∀ b, 0 ≤ u b)
    (η δ : ℝ) (hη : 2 * η < 1)
    (hWE_pos : 0 < ∑ a, ∑ b, if E a b then w a * u b else 0)
    (hA : ∀ a, (∑ b, if ¬ E a b then u b * (∑ a', if E a' b then w a' else 0) else 0) ≤
      η * (∑ a', ∑ b, if E a' b then w a' * u b else 0))
    (hB : ∀ b, (∑ a, if ¬ E a b then w a * (∑ b', if E a b' then u b' else 0) else 0) ≤
      η * (∑ a, ∑ b', if E a b' then w a * u b' else 0))
    (S : β → Prop) [∀ b, Decidable (S b)]
    (hS : (∑ b, if S b then u b * (∑ a, if E a b then w a else 0) else 0) ≤
      δ * (∑ a, ∑ b, if E a b then w a * u b else 0))
    (a : α) :
    (∑ b, if S b ∧ E a b then u b else 0) ≤
      (δ / (1 - 2 * η) ^ 2) * (∑ b, if E a b then u b else 0) := by
  have ⟨hdA, hdB⟩ := bmGraph_minDegree_ge w u E hw hu η hWE_pos hA hB
  let W := ∑ a, w a
  let U := ∑ b, u b
  let WE := ∑ a, ∑ b, if E a b then w a * u b else 0
  have h1m : 0 < 1 - 2 * η := sub_pos.mpr hη
  have hWE_le : WE ≤ W * U := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
      split_ifs <;> [exact le_rfl; exact mul_nonneg (hw a) (hu b)]
  have hW_pos : 0 < W :=
    pos_of_mul_pos_left (hWE_pos.trans_le hWE_le) (Finset.sum_nonneg fun b _ => hu b)
  have hδ : 0 ≤ δ := nonneg_of_mul_nonneg_left
    ((Finset.sum_nonneg fun b _ => by
      split_ifs <;> [exact mul_nonneg (hu b) (Finset.sum_nonneg fun a _ => by
        split_ifs <;> [exact hw a; exact le_rfl]); exact le_rfl]).trans hS) hWE_pos
  have hS_le1 : (∑ b, if S b ∧ E a b then u b else 0) ≤ ∑ b, if S b then u b else 0 :=
    Finset.sum_le_sum fun b _ => by
      by_cases h1 : S b <;> by_cases h2 : E a b <;>
        simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte, le_rfl, hu b]
  have hS_mul : ((1 - 2 * η) * W) * (∑ b, if S b then u b else 0) ≤ δ * (W * U) :=
    calc ((1 - 2 * η) * W) * (∑ b, if S b then u b else 0)
        = ∑ b, if S b then u b * ((1 - 2 * η) * W) else 0 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ => by
              split_ifs <;> [exact mul_comm _ _; exact mul_zero _]
      _ ≤ ∑ b, if S b then u b * (∑ a', if E a' b then w a' else 0) else 0 :=
            Finset.sum_le_sum fun b _ => by
              split_ifs <;> [exact mul_le_mul_of_nonneg_left (hdB b) (hu b); exact le_rfl]
      _ ≤ δ * (W * U) := hS.trans (mul_le_mul_of_nonneg_left hWE_le hδ)
  have hS_U : (1 - 2 * η) * (∑ b, if S b then u b else 0) ≤ δ * U :=
    le_of_mul_le_mul_right
      ((mul_right_comm (1 - 2 * η) _ W ▸ hS_mul).trans_eq (by rw [mul_comm W U, mul_assoc])) hW_pos
  rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos h1m 2)]
  have h1 := mul_le_mul_of_nonneg_left (hS_le1.trans ((le_div_iff₀' h1m).mpr hS_U))
    (sq_nonneg (1 - 2 * η))
  have h2 : (1 - 2 * η) ^ 2 * (δ * U / (1 - 2 * η)) = δ * ((1 - 2 * η) * U) := by
    rw [sq, mul_assoc, mul_div_cancel₀ _ h1m.ne', mul_left_comm]
  exact (h2 ▸ h1).trans (mul_le_mul_of_nonneg_left (hdA a) hδ)

end BipartiteGraph

/-! ### Oracle-Independent First-Query Distribution for `IsQueryBounded b` (`b ≤ 1`) -/

section FirstQueryProb

variable {Query Digest α : Type}

/-- Oracle-independent distribution of the first (and only, when `IsQueryBounded 1`) external
query made by a `ProbOracleComp`. -/
@[expose] noncomputable def roFirstQueryProb [DecidableEq Query] :
    ProbOracleComp (ROSpec Query Digest) α → Query → ℝ≥0∞
  | .pure _, _ => 0
  | .liftBind (.inl n) cont, q =>
      ∑ a : Fin (n + 1), PMF.uniformOfFintype (Fin (n + 1)) a * roFirstQueryProb (cont a) q
  | .liftBind (.inr q₀) _, q => if q = q₀ then 1 else 0

private theorem roFirstQueryProb_pure [DecidableEq Query] (a : α) (q : Query) :
    roFirstQueryProb (Query := Query) (Digest := Digest) (pure a) q = 0 := rfl

private theorem roFirstQueryProb_sample_bind [DecidableEq Query] (n : ℕ)
    (cont : Fin (n + 1) → ProbOracleComp (ROSpec Query Digest) α) (q : Query) :
    roFirstQueryProb (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) q =
      ∑ a : Fin (n + 1), PMF.uniformOfFintype (Fin (n + 1)) a * roFirstQueryProb (cont a) q := by
  rw [ProbOracleComp.sample_unifFin]; rfl

private theorem roFirstQueryProb_query_bind [DecidableEq Query] (q₀ : Query)
    (cont : Digest → ProbOracleComp (ROSpec Query Digest) α) (q : Query) :
    roFirstQueryProb (ProbOracleComp.query q₀ >>= cont) q = if q = q₀ then 1 else 0 := by
  have h : (ProbOracleComp.query q₀ >>= cont) =
      (PFunctor.FreeM.liftBind (Sum.inr q₀) cont : ProbOracleComp (ROSpec Query Digest) α) := by
    simp [ProbOracleComp.query, OracleComp.query, PFunctor.FreeM.bind_eq_bind]
  rw [h]; rfl

private theorem isQueryBounded_sample_cont {n b : ℕ}
    {cont : Fin (n + 1) → ProbOracleComp (ROSpec Query Digest) α}
    (hb : (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont).IsQueryBounded b)
    (a : Fin (n + 1)) :
    (cont a).IsQueryBounded b := by
  have h' : ProbOracleComp.IsQueryBounded (spec := ROSpec Query Digest)
      (PFunctor.FreeM.liftBind (Sum.inl n) cont) b := by
    simpa [ProbOracleComp.sample_unifFin, OracleComp.query, PFunctor.FreeM.bind_eq_bind] using hb
  simpa [ProbOracleComp.IsQueryBounded] using (OracleComp.IsCostBounded.liftBind_iff.mp h').2 a

private theorem isQueryBounded_query_cont {q₀ : Query} {b : ℕ}
    {cont : Digest → ProbOracleComp (ROSpec Query Digest) α}
    (hb : (ProbOracleComp.query q₀ >>= cont : ProbOracleComp (ROSpec Query Digest) α).IsQueryBounded
      (b + 1)) (d : Digest) :
    (cont d).IsQueryBounded b := by
  have h' : ProbOracleComp.IsQueryBounded (spec := ROSpec Query Digest)
      (PFunctor.FreeM.liftBind (Sum.inr q₀) cont) (b + 1) := by
    simpa [ProbOracleComp.query, OracleComp.query, PFunctor.FreeM.bind_eq_bind] using hb
  simpa [ProbOracleComp.IsQueryBounded] using (OracleComp.IsCostBounded.liftBind_iff.mp h').2 d

private theorem not_isQueryBounded_query_zero {q₀ : Query}
    {cont : Digest → ProbOracleComp (ROSpec Query Digest) α} :
    ¬ (ProbOracleComp.query q₀ >>= cont : ProbOracleComp (ROSpec Query Digest) α).IsQueryBounded
        0 := by
  intro h0
  have h' : ProbOracleComp.IsQueryBounded (spec := ROSpec Query Digest)
      (PFunctor.FreeM.liftBind (Sum.inr q₀) cont) 0 := by
    simpa [ProbOracleComp.query, OracleComp.query, PFunctor.FreeM.bind_eq_bind] using h0
  have hle := (OracleComp.IsCostBounded.liftBind_iff.mp h').1
  simp at hle

/-- Pointwise upper bound `roFirstQueryProb prog q ≤ 1`. -/
private theorem roFirstQueryProb_le_one [DecidableEq Query]
    (prog : ProbOracleComp (ROSpec Query Digest) α) (q : Query) :
    roFirstQueryProb prog q ≤ 1 := by
  induction prog using ProbOracleComp.induction with
  | pure _ => simp only [roFirstQueryProb_pure, zero_le]
  | sample_bind n cont ih =>
    rw [roFirstQueryProb_sample_bind]
    calc ∑ a : Fin (n + 1), PMF.uniformOfFintype (Fin (n + 1)) a * roFirstQueryProb (cont a) q
        ≤ ∑ a : Fin (n + 1), PMF.uniformOfFintype (Fin (n + 1)) a * 1 :=
          Finset.sum_le_sum fun a _ => mul_le_mul_right (ih a) _
      _ = 1 := by
          simp only [mul_one]
          simpa only [tsum_fintype] using (PMF.uniformOfFintype (Fin (n + 1))).tsum_coe
  | query_bind q₀ cont _ =>
    rw [roFirstQueryProb_query_bind]
    split_ifs <;> [exact le_rfl; exact zero_le_one]

/-- Total mass of `roFirstQueryProb` over all queries is at most `1`. -/
theorem roFirstQueryProb_sum_le_one [Fintype Query] [DecidableEq Query]
    (prog : ProbOracleComp (ROSpec Query Digest) α) :
    ∑ q : Query, roFirstQueryProb prog q ≤ 1 := by
  induction prog using ProbOracleComp.induction with
  | pure _ => simp only [roFirstQueryProb_pure, Finset.sum_const_zero, zero_le]
  | sample_bind n cont ih =>
    simp only [roFirstQueryProb_sample_bind]
    rw [Finset.sum_comm]
    calc ∑ a : Fin (n + 1),
            ∑ q : Query, PMF.uniformOfFintype (Fin (n + 1)) a * roFirstQueryProb (cont a) q
        = ∑ a : Fin (n + 1),
            PMF.uniformOfFintype (Fin (n + 1)) a * ∑ q : Query, roFirstQueryProb (cont a) q :=
            Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ a : Fin (n + 1), PMF.uniformOfFintype (Fin (n + 1)) a * 1 :=
            Finset.sum_le_sum fun a _ => mul_le_mul_right (ih a) _
      _ = 1 := by
            simp only [mul_one]
            simpa only [tsum_fintype] using (PMF.uniformOfFintype (Fin (n + 1))).tsum_coe
  | query_bind q₀ cont _ =>
    simp only [roFirstQueryProb_query_bind, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_rfl]

/-- Every entry `roFirstQueryProb prog q` is finite (`≠ ⊤`). -/
theorem roFirstQueryProb_ne_top [DecidableEq Query]
    (prog : ProbOracleComp (ROSpec Query Digest) α) (q : Query) :
    roFirstQueryProb prog q ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (roFirstQueryProb_le_one prog q)

/-- A `0`-query-bounded program has `roFirstQueryProb = 0`. -/
theorem roFirstQueryProb_eq_zero_of_isQueryBounded_zero [DecidableEq Query]
    {prog : ProbOracleComp (ROSpec Query Digest) α} (h0 : prog.IsQueryBounded 0) (q : Query) :
    roFirstQueryProb prog q = 0 := by
  induction prog using ProbOracleComp.induction with
  | pure _ => simp only [roFirstQueryProb_pure]
  | sample_bind n cont ih =>
    simp only [roFirstQueryProb_sample_bind, fun a => ih a (isQueryBounded_sample_cont h0 a),
      mul_zero, Finset.sum_const_zero]
  | query_bind q₀ cont _ =>
    exact absurd h0 not_isQueryBounded_query_zero

/-- Real-valued sum of `roFirstQueryProb` is bounded by the program's query budget `b`. -/
theorem roFirstQueryProb_sum_toReal_le [Fintype Query] [DecidableEq Query]
    {prog : ProbOracleComp (ROSpec Query Digest) α} {b : ℕ} (hb : prog.IsQueryBounded b) :
    (∑ q : Query, (roFirstQueryProb prog q).toReal) ≤ (b : ℝ) := by
  cases b with
  | zero =>
    simp only [roFirstQueryProb_eq_zero_of_isQueryBounded_zero hb, ENNReal.toReal_zero,
      Finset.sum_const_zero, Nat.cast_zero, le_rfl]
  | succ b' =>
    have h1 : (∑ q : Query, (roFirstQueryProb prog q).toReal) ≤ 1 := by
      rw [← ENNReal.toReal_sum fun q _ => roFirstQueryProb_ne_top prog q, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (roFirstQueryProb_sum_le_one prog)
    exact h1.trans (Nat.one_le_cast.mpr (Nat.succ_pos b'))

/-- **Oracle-Independent Hitting Law (`IsQueryBounded 1`)**: for any program making at most `1`
external query, its probability of hitting any set `S : Finset Query` against any fixed oracle `H`
equals `∑ q ∈ S, roFirstQueryProb prog q`. -/
theorem eval_runLog_hit_of_isQueryBounded_one [DecidableEq Query]
    (H : Query → Digest) {prog : ProbOracleComp (ROSpec Query Digest) α}
    (h1 : prog.IsQueryBounded 1) (S : Finset Query) :
    (ProbComp.eval (prog.runLog fun q => pure (H q))).toOuterMeasure
        {p | ∃ q ∈ roLogQueries p.2, q ∈ S} =
      ∑ q ∈ S, roFirstQueryProb prog q := by
  induction prog using ProbOracleComp.induction with
  | pure a =>
    rw [show ProbComp.eval ((pure a : ProbOracleComp (ROSpec Query Digest) α).runLog
        fun q => pure (H q)) = PMF.pure (a, []) from by
      rw [ProbOracleComp.runLog, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure],
      PMF.toOuterMeasure_pure_apply]
    simp only [Set.mem_ofPred_eq, roLogQueries, List.map_nil, List.toFinset_nil, notMem_empty,
      false_and, exists_false, ↓reduceIte, roFirstQueryProb_pure, Finset.sum_const_zero]
  | sample_bind n cont ih =>
    rw [eval_runLog_sample_bind, PMF.toOuterMeasure_bind_apply, tsum_fintype]
    simp_rw [fun a => ih a (isQueryBounded_sample_cont h1 a), Finset.mul_sum,
      roFirstQueryProb_sample_bind]
    rw [Finset.sum_comm]
  | query_bind q₀ cont _ =>
    have hcont0 : (cont (H q₀)).IsQueryBounded 0 := isQueryBounded_query_cont h1 (H q₀)
    rw [eval_runLog_query_bind, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    have hterm (p : α × List (Query × Digest)) :
        Set.indicator ((fun x : α × List (Query × Digest) => (x.1, (q₀, H q₀) :: x.2)) ⁻¹'
          {x | ∃ q ∈ roLogQueries x.2, q ∈ S})
          (ProbComp.eval ((cont (H q₀)).runLog fun q => pure (H q))) p =
        if q₀ ∈ S then ProbComp.eval ((cont (H q₀)).runLog fun q => pure (H q)) p else 0 := by
      by_cases hmem : p ∈ (ProbComp.eval ((cont (H q₀)).runLog fun q => pure (H q))).support
      · have hq : roLogQueries ((q₀, H q₀) :: p.2) = {q₀} := by
          simp only [List.eq_nil_of_length_eq_zero
              (Nat.le_zero.mp (hcont0.length_runLog_le _ _ hmem)),
            roLogQueries, List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
            insert_empty_eq]
        by_cases hS : q₀ ∈ S
        · rw [ite_eq_left hS, Set.indicator_of_mem]
          exact ⟨q₀, hq ▸ mem_singleton_self q₀, hS⟩
        · rw [ite_eq_right hS, Set.indicator_of_notMem]
          exact fun ⟨q, hqm, hqS⟩ => hS (mem_singleton.mp (hq ▸ hqm) ▸ hqS)
      · rw [Set.indicator_apply_eq_zero.mpr fun _ => (PMF.apply_eq_zero_iff _ _).mpr hmem,
          (PMF.apply_eq_zero_iff _ _).mpr hmem, ite_self]
    simp_rw [hterm]
    by_cases hS : q₀ ∈ S <;>
      simp only [hS, ↓reduceIte,
        (ProbComp.eval ((cont (H q₀)).runLog fun q => pure (H q))).tsum_coe,
        tsum_zero, roFirstQueryProb_query_bind, Finset.sum_ite_eq']

/-- Real-valued hitting law for any program making at most `b ≤ 1` external queries. -/
theorem eval_runLog_hit_toReal_of_isQueryBounded_le_one [DecidableEq Query]
    (H : Query → Digest) {prog : ProbOracleComp (ROSpec Query Digest) α}
    {b : ℕ} (hb : prog.IsQueryBounded b) (hb1 : b ≤ 1) (S : Finset Query) :
    ((ProbComp.eval (prog.runLog fun q => pure (H q))).toOuterMeasure
        {p | ∃ q ∈ roLogQueries p.2, q ∈ S}).toReal =
      ∑ q ∈ S, (roFirstQueryProb prog q).toReal := by
  rw [eval_runLog_hit_of_isQueryBounded_one H (hb.mono hb1) S,
    ENNReal.toReal_sum fun q _ => roFirstQueryProb_ne_top prog q]

end FirstQueryProb

end Cslib.Crypto.KeyExchange.RandomOracle
