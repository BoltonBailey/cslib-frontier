/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.HeavyQuery

import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Identical-Until-Bad Hitting Invariance and Two-Turn Heavy-Query Attack

This module establishes hitting-probability invariance for random-oracle completions via
`Cslib.ProbOracleComp.IdenticalUntilBad.of_flag` and `bad_eq`
(`Cslib.Crypto.KeyExchange.RandomOracle.eager_complete_hit_eq_of_agree_outside`), and applies it
to prove the Layer 2 2-turn (`rounds = 2`, `speaker = ![false, true]`) key-recovery bound
(`heavyQueryEve_twoTurn_success_ge`) and Markov-truncated `ProbOracleComp.IsQueryBounded` attack
(`heavyQueryEve_twoTurn_truncated_attack`), stepping toward the general multi-round separation
attacks tracked at https://github.com/cslib-community/cslib-frontier/issues/13735. In
`ROMKeyAgreement`, parties query the random oracle only during speaking turns while `aliceKey` and
`bobKey` are pure oracle-free functions, so `rounds = 2` covers 2-turn protocols with oracle-free
final key derivation (general 1-round / 2-message protocols where Alice also queries the oracle
after receiving Bob's message require `rounds = 3` (`speaker = ![false, true, false]`) under
`#13735`). Citations to `[ImpagliazzoRudich1989]` and `[BarakMahmoody2009]` reflect bibliographic
metadata only (`references.bib`).

## Main results

* `Cslib.Crypto.KeyExchange.RandomOracle.eager_complete_hit_eq_of_agree_outside`:
  hitting invariance for programs querying a completed random oracle agreeing outside `S`.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.`
  `heavyQueryEve_twoTurn_real_intersection_le`:
  2-turn (`rounds = 2`) real-intersection bound `≤ P.partyBudget true * δ`.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.heavyQueryEve_twoTurn_success_ge`:
  key recovery `Pr[k_E = k_B] ≥ P.agreementProb - P.totalBudget * δ` for any 2-turn protocol.
* `Cslib.Crypto.KeyExchange.RandomOracle.ROMKeyAgreement.heavyQueryEve_twoTurn_truncated_attack`:
  Markov-truncated `IsQueryBounded` 2-turn eavesdropper summing over all output caches `E'`,
  achieving error `≤ ε` against `P.agreementProb`.

## References

* [R. Impagliazzo, S. Rudich, *Limits on the Provable Consequences of One-Way
  Permutations*][ImpagliazzoRudich1989], STOC 1989, 44–61.
* [B. Barak, M. Mahmoody-Ghidary, *Merkle Puzzles Are Optimal -- An O(n²)-Query Attack on Any
  Key Exchange from a Random Oracle*][BarakMahmoody2009], CRYPTO 2009, LNCS 5677, 374–390.
-/

public section

namespace Cslib.Crypto.KeyExchange.RandomOracle

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal

section HittingInvariance

variable {Query Digest : Type}

/-! ### Identical-Until-Bad Hitting Invariance -/

/-- Overlay cache `c` on top of a fixed base cache `E_base`. -/
private def roOverlayCache (E_base c : ROCache Query Digest) : ROCache Query Digest :=
  fun x => (c x).or (E_base x)

/-- Lazy random-oracle handler over base cache `E_base` latching `true` on hitting `S`. -/
private noncomputable def roHitOverlayHandler [DecidableEq Query]
    (dist : Query → PMF Digest) (E_base : ROCache Query Digest) (S : Finset Query) :
    (q : Query) → StateT (ROCache Query Digest × Bool) PMF Digest :=
  fun q ⟨c, hit⟩ =>
    let hit' := hit || decide (q ∈ S)
    match roOverlayCache E_base c q with
    | some d => PMF.pure (d, (c, hit'))
    | none => (dist q).map fun d =>
        (d, (Function.update c q (some d), hit'))

/-- Two overlay handlers whose base caches agree outside `S` are `ProbOracleComp.IdenticalUntilBad`
for `FlagBad`. -/
private theorem roHitOverlay_identicalUntilBad [DecidableEq Query]
    (dist : Query → PMF Digest) (E₁ E₂ : ROCache Query Digest) (S : Finset Query)
    (hagree : ∀ q, q ∉ S → E₁ q = E₂ q) :
    ProbOracleComp.IdenticalUntilBad (roHitOverlayHandler dist E₁ S)
      (roHitOverlayHandler dist E₂ S) OracleComp.FlagBad := by
  have hmono (E : ROCache Query Digest) :
      OracleComp.IsFlagMonotone (roHitOverlayHandler dist E S) := fun q c x hx => by
    dsimp only [roHitOverlayHandler, Bool.true_or] at hx
    cases h : roOverlayCache E c q with
    | none =>
      simp only [h, PMF.mem_support_map_iff] at hx
      rcases hx with ⟨_, _, rfl⟩
      rfl
    | some d =>
      simp only [h, PMF.mem_support_pure_iff] at hx
      exact hx ▸ rfl
  refine ProbOracleComp.IdenticalUntilBad.of_flag (hmono E₁) (hmono E₂) fun q c a c' => ?_
  by_cases hq : q ∈ S
  · have hzero (E : ROCache Query Digest) :
        roHitOverlayHandler dist E S q (c, false) (a, (c', false)) = 0 := by
      simp only [roHitOverlayHandler, hq, decide_true, Bool.or_true]
      cases roOverlayCache E c q <;>
        simp only [PMF.map_apply, PMF.pure_apply, Prod.mk.injEq, Bool.false_eq_true, and_false,
          ↓reduceIte, tsum_zero]
    exact (hzero E₁).trans (hzero E₂).symm
  · simp only [roHitOverlayHandler, roOverlayCache, hagree q hq]

/-- Lazy `RandomOracle.answer` handler tracking whether a query in `S` was made. -/
private noncomputable def roHitLazy [DecidableEq Query]
    (dist : Query → PMF Digest) (S : Finset Query) :
    Query → StateT (ROCache Query Digest × Bool) PMF Digest :=
  fun q ⟨c, hit⟩ =>
    (Cslib.RandomOracle.answer dist q c).map
      fun (d, c') => (d, (c', hit || decide (q ∈ S)))

/-- Overlay handler maps onto lazy `RandomOracle.answer` with hitting flag. -/
private theorem roHitOverlay_eq_hitLazy [DecidableEq Query]
    (dist : Query → PMF Digest) {α : Type} (E_base : ROCache Query Digest) (S : Finset Query)
    (prog : ProbOracleComp (ROSpec Query Digest) α) :
    (ProbOracleComp.runWith (roHitOverlayHandler dist E_base S) prog
        (fun _ => none, false)).map (fun (_, _, hit) => hit) =
      (ProbOracleComp.runWith (roHitLazy dist S) prog (E_base, false)).map
        (fun (_, _, hit) => hit) := by
  have hmap := ProbOracleComp.runWith_map_state (roHitOverlayHandler dist E_base S)
    (roHitLazy dist S) (fun (c, hit) => (roOverlayCache E_base c, hit))
    (fun q ⟨c, hit⟩ => by
      simp only [roHitOverlayHandler, roHitLazy]
      cases h : roOverlayCache E_base c q with
      | some d =>
        rw [Cslib.RandomOracle.answer_of_some _ _ _ _ h]
        simp only [PMF.pure_map]
      | none =>
        rw [Cslib.RandomOracle.answer_of_none _ _ _ h]
        simp only [PMF.map_comp, Function.comp_def]
        refine congrArg (PMF.map · _) (funext fun d => ?_)
        have hupd : roOverlayCache E_base (Function.update c q (some d)) =
            Function.update (roOverlayCache E_base c) q (some d) := funext fun z => by
          rcases eq_or_ne z q with rfl | hne
          · simp only [roOverlayCache, Function.update_self, Option.some_or]
          · simp only [roOverlayCache, Function.update_of_ne hne]
        rw [hupd])
    prog (fun _ => none, false)
  have hbase : roOverlayCache E_base (fun _ => none) = E_base := funext fun x => rfl
  dsimp only at hmap
  rw [hbase] at hmap
  simpa only [PMF.map_comp, Function.comp_def] using
    congrArg (PMF.map fun (_, _, hit) => hit) hmap

/-- Eager completion from base cache `E_base` hits target set `S` with the exact same probability
as `roHitOverlayHandler dist E_base S` reaching `hit = true`. -/
private theorem eager_complete_hit_eq_overlay [Fintype Query] [DecidableEq Query]
    [Finite Digest] (dist : Query → PMF Digest) {α : Type}
    (E_base : ROCache Query Digest) (S : Finset Query)
    (prog : ProbOracleComp (ROSpec Query Digest) α) :
    ((Cslib.RandomOracle.complete dist E_base).bind fun H =>
      (ProbComp.eval (prog.runLog fun q => pure (H q))).map
        fun (_, tr) => decide (∃ x ∈ roLogQueries tr, x ∈ S)) =
    (ProbOracleComp.runWith (roHitOverlayHandler dist E_base S) prog
      (fun _ => none, false)).map (fun (_, _, hit) => hit) := by
  rw [roHitOverlay_eq_hitLazy]
  let hitEager : Query → StateT ((Query → Digest) × Bool) PMF Digest :=
    fun q ⟨H, hit⟩ => PMF.pure (H q, (H, hit || decide (q ∈ S)))
  let relate : ROCache Query Digest × Bool → PMF ((Query → Digest) × Bool) :=
    fun ⟨c, hit⟩ => (Cslib.RandomOracle.complete dist c).map (·, hit)
  have hsim := ProbOracleComp.runWith_simulation (roHitLazy dist S) hitEager relate
    (fun q ⟨c, hit⟩ => by
      have h1 := congrArg (PMF.map fun (d, H) => (d, (H, hit || decide (q ∈ S))))
        (Cslib.RandomOracle.answer_complete dist c q)
      simpa only [roHitLazy, hitEager, relate, PMF.map_bind, PMF.bind_map, PMF.map_comp,
        PMF.monad_bind_eq_bind, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using h1)
    prog (E_base, false)
  have hlhs : (((ProbOracleComp.runWith (roHitLazy dist S) prog (E_base, false)).bind
      fun (a, st) => (relate st).map (a, ·)).map fun (_, _, hit) => hit) =
      (ProbOracleComp.runWith (roHitLazy dist S) prog (E_base, false)).map
        (fun (_, _, hit) => hit) := by
    rw [PMF.map_bind]
    simp only [relate, PMF.map_comp, Function.comp_def]
    exact congrArg (PMF.bind _) (funext fun ⟨_, c, hit⟩ => PMF.map_const _ hit)
  have hsim' := congrArg (PMF.map fun (_, _, hit) => hit) hsim
  rw [← hlhs, hsim']
  simp only [relate, PMF.bind_map, PMF.map_bind, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun H => ?_)
  rw [ProbOracleComp.runLog, ProbOracleComp.eval_runState]
  have hlog := ProbOracleComp.runWith_map_state
    (fun q s => ProbComp.eval ((fun r => (r, s ++ [(q, r)])) <$> pure (H q))) hitEager
    (fun log => (H, decide (∃ x ∈ roLogQueries log, x ∈ S)))
    (fun q log => by
      have hq_iff : (∃ x ∈ roLogQueries (log ++ [(q, H q)]), x ∈ S) ↔
          (∃ x ∈ roLogQueries log, x ∈ S) ∨ q ∈ S := by
        simp only [roLogQueries, List.map_append, List.map_cons, List.map_nil,
          List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          mem_union, mem_singleton]
        exact ⟨fun ⟨x, hx, hxS⟩ => hx.elim (fun h => .inl ⟨x, h, hxS⟩) (fun h => .inr (h ▸ hxS)),
          fun h => h.elim (fun ⟨x, hx, hxS⟩ => ⟨x, .inl hx, hxS⟩) (fun hqS => ⟨q, .inr rfl, hqS⟩)⟩
      by_cases h1 : ∃ x ∈ roLogQueries log, x ∈ S <;> by_cases h2 : q ∈ S <;>
        simp only [hitEager, PMF.pure_map, ProbComp.eval_map, ProbComp.eval_pure, hq_iff, h1, h2,
          or_true, or_false, decide_true, decide_false, Bool.or_true, Bool.true_or,
          Bool.false_or])
    prog []
  simpa only [PMF.map_comp, Function.comp_def, roLogQueries, List.map_nil, List.toFinset_nil,
    notMem_empty, false_and, exists_false, decide_false] using
    congrArg (PMF.map fun (_, _, hit) => hit) hlog

/-- **Hitting-Probability Invariance** (via `ProbOracleComp.IdenticalUntilBad.of_flag` / `bad_eq`):
if base caches `E₁` and `E₂` agree outside `S`, then any oracle program `prog` hits `S` with the
exact same probability under `complete dist E₁` and `complete dist E₂`. -/
theorem eager_complete_hit_eq_of_agree_outside [Fintype Query] [DecidableEq Query]
    [Finite Digest] (dist : Query → PMF Digest) {α : Type}
    (E₁ E₂ : ROCache Query Digest) (S : Finset Query)
    (hagree : ∀ q, q ∉ S → E₁ q = E₂ q)
    (prog : ProbOracleComp (ROSpec Query Digest) α) :
    ((Cslib.RandomOracle.complete dist E₁).bind fun H =>
      (ProbComp.eval (prog.runLog fun q => pure (H q))).map
        fun (_, tr) => decide (∃ x ∈ roLogQueries tr, x ∈ S)) true =
    ((Cslib.RandomOracle.complete dist E₂).bind fun H =>
      (ProbComp.eval (prog.runLog fun q => pure (H q))).map
        fun (_, tr) => decide (∃ x ∈ roLogQueries tr, x ∈ S)) true := by
  rw [eager_complete_hit_eq_overlay dist E₁ S prog, eager_complete_hit_eq_overlay dist E₂ S prog]
  have hbad := (roHitOverlay_identicalUntilBad dist E₁ E₂ S hagree).bad_eq prog
    (fun _ => none, false)
  have hconv (E : ROCache Query Digest) :
      ((ProbOracleComp.runWith (roHitOverlayHandler dist E S) prog
        (fun _ => none, false)).map fun (_, _, hit) => hit) true =
      (ProbOracleComp.runWith (roHitOverlayHandler dist E S) prog
        (fun _ => none, false)).toOuterMeasure
        {x | OracleComp.FlagBad x.2} := by
    rw [PMF.toOuterMeasure_apply, PMF.map_apply]
    exact tsum_congr fun ⟨a, c, hit⟩ => by
      dsimp only [OracleComp.FlagBad]
      by_cases hx : hit = true <;>
        simp only [hx, Set.indicator_apply, Set.mem_ofPred_eq, Bool.true_eq_false,
          Bool.false_eq_true, ↓reduceIte]
  rw [hconv E₁, hconv E₂]
  exact hbad

end HittingInvariance

namespace ROMKeyAgreement

variable {Query Digest Msg Key : Type}

/-! ### Two-Turn Attack Helper Lemmas -/

/-- Extend a cache `E` with a consistent log `tr`. -/
private def extendCacheByLog [DecidableEq Query]
    (E : ROCache Query Digest) : List (Query × Digest) → ROCache Query Digest
  | [] => E
  | (q, d) :: rest => Function.update (extendCacheByLog E rest) q (some d)

/-- `extendCacheByLog` agrees with `E` outside `roLogQueries tr` and on all `H₀`-consistent
entries already in `E`. -/
private theorem extendCacheByLog_agree_outside [DecidableEq Query]
    (E : ROCache Query Digest) (tr : List (Query × Digest)) (H₀ : Query → Digest)
    (hE : roAgreesCache H₀ E) (htr : roAgreesLog H₀ tr)
    (q : Query) (hq : q ∈ roLogQueries tr → (E q).isSome) :
    extendCacheByLog E tr q = E q := by
  induction tr with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨q', d'⟩
    have hrest : roAgreesLog H₀ rest := fun e he => htr e (by simp [he])
    rcases eq_or_ne q q' with rfl | hne
    · simp only [extendCacheByLog, Function.update_self]
      rcases Option.isSome_iff_exists.mp (hq (by simp [roLogQueries])) with ⟨d0, hd0⟩
      rw [hd0, ← hE q d0 hd0, htr (q, d') (by simp)]
    · simp only [extendCacheByLog, Function.update_of_ne hne]
      exact ih hrest fun h => hq (by simp only [roLogQueries, List.map_cons,
        List.toFinset_cons, mem_insert]; exact Or.inr h)

/-- If `H₀` agrees with both `E` and `tr`, then `roAgreesCache H (extendCacheByLog E tr)` holds iff
`roAgreesCache H E ∧ roAgreesLog H tr`. -/
private theorem roAgreesCache_extendCacheByLog_iff [DecidableEq Query]
    (E : ROCache Query Digest) (tr : List (Query × Digest))
    (H₀ H : Query → Digest) (hE : roAgreesCache H₀ E) (htr : roAgreesLog H₀ tr) :
    roAgreesCache H (extendCacheByLog E tr) ↔ roAgreesCache H E ∧ roAgreesLog H tr := by
  induction tr generalizing H with
  | nil => simp [extendCacheByLog, roAgreesLog]
  | cons p rest ih =>
    rcases p with ⟨q', d'⟩
    have hq' : H₀ q' = d' := htr (q', d') (by simp)
    have hrest : roAgreesLog H₀ rest := fun e he => htr e (by simp [he])
    have ihH := ih H hrest
    have ih0 := ih H₀ hrest
    constructor
    · intro h
      have hHq' : H q' = d' := h q' d' (by simp [extendCacheByLog])
      have hsub : roAgreesCache H (extendCacheByLog E rest) := fun y d hy => by
        rcases eq_or_ne y q' with rfl | hne
        · rw [hHq', ← hq', (ih0.mpr ⟨hE, hrest⟩) y d hy]
        · exact h y d (by simpa [extendCacheByLog, Function.update_of_ne hne] using hy)
      obtain ⟨h1, h2⟩ := ihH.mp hsub
      exact ⟨h1, fun e he => (List.mem_cons.mp he).elim (· ▸ hHq') (h2 e)⟩
    · rintro ⟨h1, h2⟩ y d hy
      rcases eq_or_ne y q' with rfl | hne
      · simp only [extendCacheByLog, Function.update_self, Option.some.injEq] at hy
        rw [← hy]; exact h2 (y, d') (by simp)
      · simp only [extendCacheByLog, Function.update_of_ne hne] at hy
        exact (ihH.mpr ⟨h1, fun e he => h2 e (by simp [he])⟩) y d hy

/-- Conditioning uniform oracle `PMF.uniformOfFintype (Query → Digest)` on `roAgreesCache H E`
equals `complete (Function.const Query (PMF.uniformOfFintype Digest)) E`. -/
private theorem uniform_agrees_sum_eq_complete [Fintype Query] [DecidableEq Query]
    [Fintype Digest] [Nonempty Digest]
    (E : ROCache Query Digest) (f : (Query → Digest) → ℝ) :
    (∑ H : Query → Digest,
      open Classical in
      if roAgreesCache H E then
        (PMF.uniformOfFintype (Query → Digest) H).toReal * f H else 0) =
    ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure {H | roAgreesCache H E}).toReal *
      ∑ H : Query → Digest,
        ((Cslib.RandomOracle.complete
          (Function.const Query (PMF.uniformOfFintype Digest)) E) H).toReal * f H := by
  classical
  have hcompl (H : Query → Digest) :
      Cslib.RandomOracle.complete (Function.const Query (PMF.uniformOfFintype Digest)) E H =
        if roAgreesCache H E then
          ((Fintype.card Digest : ℝ≥0∞) ^ (Fintype.card Query - (roCacheDom E).card))⁻¹
        else 0 := by
    rw [Cslib.RandomOracle.complete, PMF.pi_apply]
    dsimp only [Function.const_apply]
    split_ifs with hE
    · rw [← Finset.prod_sdiff (Finset.subset_univ (roCacheDom E))]
      have hdom : ∀ q ∈ roCacheDom E,
          (E q).elim (PMF.uniformOfFintype Digest) PMF.pure (H q) = 1 := fun q hq => by
        cases h : E q with
        | none => simp [roCacheDom, h] at hq
        | some d => simp [hE q d h]
      have hout : ∀ q ∈ Finset.univ \ roCacheDom E,
          (E q).elim (PMF.uniformOfFintype Digest) PMF.pure (H q) =
            (Fintype.card Digest : ℝ≥0∞)⁻¹ := fun q hq => by
        cases h : E q with
        | none => simp [PMF.uniformOfFintype_apply]
        | some d => exact absurd (by simp [roCacheDom, h]) (Finset.mem_sdiff.mp hq).2
      rw [Finset.prod_congr rfl hout, Finset.prod_congr rfl hdom, Finset.prod_const_one, mul_one,
        Finset.prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        ENNReal.inv_pow]
    · dsimp only [roAgreesCache] at hE
      push Not at hE
      rcases hE with ⟨q, d, hqd, hne⟩
      exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hqd, hne])
  rw [roAgreesCache_prob_toReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [hcompl H]
  by_cases hE : roAgreesCache H E
  · simp only [hE, ↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_fun,
      ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]
    have hle : (roCacheDom E).card ≤ Fintype.card Query := Finset.card_le_univ _
    have hexp : Fintype.card Query =
        (roCacheDom E).card + (Fintype.card Query - (roCacheDom E).card) := by omega
    rw [hexp, pow_add, Nat.cast_mul, mul_inv, Nat.cast_pow, Nat.cast_pow,
      Nat.add_sub_cancel_left, mul_assoc]
  · simp only [hE, ↓reduceIte, ENNReal.toReal_zero, zero_mul, mul_zero]

/-- When Alice speaks on turn `0`, every `PartyRun P true` of length `1` other than the idle run
has weight `0`. -/
private theorem twoTurn_bobRun_weight_zero (P : ROMKeyAgreement Query Digest Msg Key)
    [DecidableEq Query] [DecidableEq Digest] [DecidableEq Msg] [DecidableEq P.StateB]
    (hk1 : 1 ≤ P.rounds) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (T1 : Fin 1 → Msg) (vB1 : PartyRun P true 1 hk1)
    (hne : vB1 ≠ ⟨fun _ => P.partyInit true, fun _ => BoundedLog.nil⟩) :
    partyRunWeight P true 1 hk1 T1 vB1 = 0 := by
  have hne_st : vB1.state 0 ≠ P.partyInit true ∨ vB1.state 1 ≠ vB1.state 0 := by
    by_contra hall; push Not at hall; apply hne
    rcases hall with ⟨h0, h1⟩
    cases vB1 with
    | mk st lg =>
      simp only [PartyRun.mk.injEq]
      refine ⟨funext fun i => by fin_cases i <;> [exact h0; exact h1.trans h0], funext fun r => ?_⟩
      have hb0 : P.partyTurnBound true ⟨r.val, lt_of_lt_of_le r.isLt hk1⟩ = 0 := by
        fin_cases r; simp [partyTurnBound, hsp0]
      cases hlr : lg r with
      | mk e hl =>
        rw [hb0] at hl
        simp [BoundedLog.nil, List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)]
  rcases hne_st with h0 | h1
  · simp [partyRunWeight, h0]
  · simp [partyRunWeight, hsp0, h1]

/-- Expand `complete E`-bind hitting probability into a finite sum over `H` (`ENNReal` or `ℝ`). -/
private theorem twoTurn_hit_indep_of_vA1 (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    {hk1 : 1 ≤ P.rounds} (E1 : ROCache Query Digest)
    (progB : ProbOracleComp (ROSpec Query Digest) (Msg × P.StateB))
    (vA1 : PartyRun P false 1 hk1) :
    (∑ H : Query → Digest,
      open Classical in
      if roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog then
        (PMF.uniformOfFintype (Query → Digest) H).toReal *
          (((ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
            decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal
      else 0) =
    ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure
      {H | roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog}).toReal *
      (((Cslib.RandomOracle.complete
          (Function.const Query (PMF.uniformOfFintype Digest)) E1).bind fun H =>
        (ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
          decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal := by
  classical
  have hbind : ∀ E, (∑ H, ((Cslib.RandomOracle.complete
        (Function.const Query (PMF.uniformOfFintype Digest)) E) H).toReal *
      (((ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
        decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal) =
      (((Cslib.RandomOracle.complete
        (Function.const Query (PMF.uniformOfFintype Digest)) E).bind fun H =>
        (ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
          decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal :=
    fun E => by
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
      simp only [ENNReal.toReal_mul]
  by_cases hex : ∃ H0, roAgreesCache H0 E1 ∧ roAgreesLog H0 vA1.allLog
  · rcases hex with ⟨H0, hH0E, hH0A⟩
    let EA := extendCacheByLog E1 vA1.allLog
    have hiff := fun H => roAgreesCache_extendCacheByLog_iff E1 vA1.allLog H0 H hH0E hH0A
    rw [show {H | roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog} = {H | roAgreesCache H EA} from
      Set.ext fun H => (hiff H).symm]
    refine ((Finset.sum_congr rfl fun H _ =>
      ite_congr (propext (hiff H).symm) (fun _ => rfl) (fun _ => rfl)).trans
      (uniform_agrees_sum_eq_complete EA _)).trans (congrArg (_ * ·) ?_)
    rw [hbind EA]
    refine congrArg ENNReal.toReal (eager_complete_hit_eq_of_agree_outside
      (Function.const Query (PMF.uniformOfFintype Digest)) EA E1
      (vA1.queries \ roCacheDom E1) (fun q hq => ?_) progB)
    refine extendCacheByLog_agree_outside E1 vA1.allLog H0 hH0E hH0A q fun hmem => ?_
    by_contra hn
    exact hq (mem_sdiff.mpr ⟨hmem, by
      simpa only [roCacheDom, mem_filter, mem_univ, true_and] using hn⟩)
  · push Not at hex
    have h0 (H : Query → Digest) : ¬ (roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog) :=
      fun h => hex H h.1 h.2
    simp only [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Set.mem_ofPred_eq, h0,
      ↓reduceIte, Finset.sum_const_zero, zero_mul]

/-- Fixed-oracle marginalization of `execPrefix` onto a fixed turn-0 transcript and Alice run. -/
private theorem twoTurn_alice_exec_marginal (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Fintype P.StateB]
    (hk1 : 1 ≤ P.rounds) (m0 : Msg) (vA1 : PartyRun P false 1 hk1) (H : Query → Digest) :
    (∑ T : Fin P.rounds → Msg, ∑ vA : PartyRun P false P.rounds le_rfl,
      ∑ vB : PartyRun P true P.rounds le_rfl,
        if truncateTranscript hk1 T = (fun _ => m0) ∧ vA.truncate hk1 le_rfl = vA1 then
          (execPrefix P P.rounds le_rfl H (T, vA, vB)).toReal else 0) =
    ∑ vB1 : PartyRun P true 1 hk1, (execPrefix P 1 hk1 H (fun _ => m0, vA1, vB1)).toReal := by
  classical
  have heq := congrArg (fun p => (p.toOuterMeasure
      {y : (Fin 1 → Msg) × PartyRun P false 1 hk1 × PartyRun P true 1 hk1 |
        let (T1, vA1', _) := y; T1 = (fun _ => m0) ∧ vA1' = vA1}).toReal)
    (map_truncate_execPrefix P hk1 le_rfl H)
  rw [PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at heq
  simp only [Fintype.sum_prod_type, Set.mem_preimage, Set.mem_ofPred_eq] at heq
  refine heq.trans ?_
  rw [Finset.sum_eq_single (fun _ => m0)
    (fun _ _ ht => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      simp only [ht, false_and, ↓reduceIte])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single vA1
    (fun _ _ ha => Finset.sum_eq_zero fun _ _ => by simp only [ha, and_false, ↓reduceIte])
    (fun h => absurd (Finset.mem_univ _) h)]
  exact Finset.sum_congr rfl fun _ _ => by simp only [and_self, ↓reduceIte]

/-- Marginal turn-0 weight identity for `vA1` under `fullPrefixLaw`. -/
private theorem twoTurn_alice_marginal_weight (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Fintype P.StateB]
    (hk1 : 1 ≤ P.rounds) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (m0 : Msg) (E1 : ROCache Query Digest) (vA1 : PartyRun P false 1 hk1) :
    (partyRunWeight P false 1 hk1 (fun _ => m0) vA1).toReal *
      ((PMF.uniformOfFintype (Query → Digest)).toOuterMeasure
        {H | roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog}).toReal =
    ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, _) := x
      open Classical in
      if roAgreesCache H E1 ∧ truncateTranscript hk1 T = (fun _ => m0) ∧
          vA.truncate hk1 le_rfl = vA1 then
        (fullPrefixLaw P P.rounds le_rfl x).toReal else 0 := by
  classical
  let vB0 : PartyRun P true 1 hk1 := ⟨fun _ => P.partyInit true, fun _ => BoundedLog.nil⟩
  have hB0_wt : partyRunWeight P true 1 hk1 (fun _ => m0) vB0 = 1 := by
    simp only [partyRunWeight, vB0, ↓reduceIte, one_mul]
    exact Finset.prod_eq_one fun r _ => by
      fin_cases r
      simp only [hsp0, Bool.false_eq_true, ↓reduceIte]
  have hB0_log : ∀ H, roAgreesLog H vB0.allLog := fun _ e he => by
    simp only [PartyRun.allLog, vB0, BoundedLog.nil, List.mem_flatMap, List.not_mem_nil,
      and_false, exists_false] at he
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
  simp only [Set.mem_ofPred_eq, Fintype.sum_prod_type]
  symm
  refine Finset.sum_congr rfl fun H _ => ?_
  by_cases hH : roAgreesCache H E1
  · have hm := congrArg ((PMF.uniformOfFintype (Query → Digest) H).toReal * ·)
      (twoTurn_alice_exec_marginal P hk1 m0 vA1 H)
    rw [Finset.sum_eq_single vB0
      (fun vB1 _ hne => by
        simp only [execPrefix_apply, twoTurn_bobRun_weight_zero P hk1 hsp0 _ vB1 hne,
          mul_zero, ENNReal.toReal_zero])
      (fun h => absurd (mem_univ _) h)] at hm
    simp only [Finset.mul_sum, mul_ite, mul_zero] at hm
    simp only [hH, true_and, fullPrefixLaw, Cslib.Probability.PMF.bind_map_prodMk_apply,
      ENNReal.toReal_mul]
    rw [hm]
    simp only [execPrefix_apply, hB0_wt, hB0_log H, mul_one, ENNReal.toReal_mul]
    by_cases hA : roAgreesLog H vA1.allLog
    · simp only [hA, and_self, ↓reduceIte, ENNReal.toReal_one, one_mul, mul_comm]
    · simp only [hA, false_and, ↓reduceIte, ENNReal.toReal_zero, zero_mul, mul_zero]
  · simp only [hH, false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero]

/-- Single-step Bob execution hitting probability for `twoTurn_exec2_hit_gen`. -/
private theorem twoTurn_exec2_step_hit_eq (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query]
    (hk2 : 2 ≤ P.rounds) (hsp1 : P.speaker ⟨1, by omega⟩ = true)
    (m0 : Msg) (E1 : ROCache Query Digest) (H : Query → Digest)
    (vA1 : PartyRun P false 1 (by omega)) :
    let hk1 : 1 ≤ P.rounds := by omega
    let vB0 : PartyRun P true 1 hk1 := ⟨fun _ => P.partyInit true, fun _ => BoundedLog.nil⟩
    let progB := P.bobStep ⟨1, by omega⟩ P.initB [m0]
    (((ProbComp.eval (progB.runLog fun q => pure (H q))).map fun ((m, sB'), raw) =>
        (Fin.snoc (fun _ : Fin 1 => m0) m,
          vA1.snoc vA1.lastState BoundedLog.nil,
          vB0.snoc sB' (if hlen : raw.length ≤ P.partyTurnBound true ⟨1, by omega⟩ then
            ⟨raw, hlen⟩ else BoundedLog.nil))).toOuterMeasure
      {p : (Fin 2 → Msg) × PartyRun P false 2 hk2 × PartyRun P true 2 hk2 |
        let (T2, vA2, vB2) := p
        T2 ⟨0, by omega⟩ = m0 ∧ HasIntersection vA2.queries vB2.queries (roCacheDom E1)}).toReal =
    (((ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
      decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal := by
  classical
  intro hk1 vB0 progB
  refine congrArg ENNReal.toReal ?_
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.map_apply]
  refine tsum_congr fun ⟨⟨m, sB'⟩, raw⟩ => ?_
  by_cases hmem : ((m, sB'), raw) ∈ (ProbComp.eval (progB.runLog fun q => pure (H q))).support
  · have hlen : raw.length ≤ P.partyTurnBound true ⟨1, by omega⟩ := by
      simpa only [partyTurnBound, hsp1, ↓reduceIte] using
        (P.bobStep_bounded ⟨1, by omega⟩ P.initB [m0] hsp1).length_runLog_le _ _ hmem
    have hqA : (vA1.snoc (hk := hk2) vA1.lastState BoundedLog.nil).queries = vA1.queries := by
      ext x
      simp only [PartyRun.queries, roLogQueries, PartyRun.allLog, PartyRun.snoc,
        List.finRange_succ_last, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.flatMap_map, Fin.snoc_castSucc, Fin.snoc_last, BoundedLog.nil]
    have hqB : (vB0.snoc (hk := hk2) sB' ⟨raw, hlen⟩).queries = roLogQueries raw := by
      ext x
      simp only [PartyRun.queries, roLogQueries, PartyRun.allLog, PartyRun.snoc,
        List.finRange_succ_last, List.finRange_zero, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.nil_append, List.flatMap_map, Fin.snoc_castSucc,
        Fin.snoc_last, vB0, BoundedLog.nil]
    have hiff_int : HasIntersection vA1.queries (roLogQueries raw) (roCacheDom E1) ↔
        ∃ q ∈ roLogQueries raw, q ∈ vA1.queries \ roCacheDom E1 := by
      simp only [HasIntersection, mem_sdiff]
      exact ⟨fun ⟨q, h1, h2, h3⟩ => ⟨q, h2, h1, h3⟩, fun ⟨q, h2, h1, h3⟩ => ⟨q, h1, h2, h3⟩⟩
    have hm0 : (Fin.snoc (α := fun _ : Fin 2 => Msg) (fun _ : Fin 1 => m0) m) ⟨0, by omega⟩ =
        m0 := Fin.snoc_castSucc (α := fun _ : Fin 2 => Msg) m (fun _ : Fin 1 => m0) (0 : Fin 1)
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq, hlen, ↓reduceDIte,
      hm0, hqA, hqB, true_and, hiff_int]
    by_cases hh : ∃ q ∈ roLogQueries raw, q ∈ vA1.queries \ roCacheDom E1 <;>
      simp only [hh, decide_true, decide_false, Bool.true_eq_false, ↓reduceIte]
  · simp only [Set.indicator_apply, (PMF.apply_eq_zero_iff _ _).mpr hmem, ite_self]

/-- Generalized fixed-oracle turn-1 hitting factorization at arbitrary `n = 2`. -/
private theorem twoTurn_exec2_hit_gen (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [DecidableEq Digest]
    [Finite Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA] [Finite P.StateB]
    (hk2 : 2 ≤ P.rounds) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (hsp1 : P.speaker ⟨1, by omega⟩ = true) (m0 : Msg) (E1 : ROCache Query Digest)
    (H : Query → Digest) (n : ℕ) (hn : n ≤ P.rounds) (h2 : n = 2) :
    let hk1 : 1 ≤ P.rounds := by omega
    let progB := P.bobStep ⟨1, by omega⟩ P.initB [m0]
    ((execPrefix P n hn H).toOuterMeasure
      {p : (Fin n → Msg) × PartyRun P false n hn × PartyRun P true n hn |
        let (T, vA, vB) := p
        T ⟨0, by omega⟩ = m0 ∧ HasIntersection vA.queries vB.queries (roCacheDom E1)}).toReal =
    ∑ vA1 : PartyRun P false 1 hk1, (partyRunWeight P false 1 hk1 (fun _ => m0) vA1).toReal *
      open Classical in
      if roAgreesLog H vA1.allLog then
        (((ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
          decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal
      else 0 := by
  classical
  have := Fintype.ofFinite Msg
  have := Fintype.ofFinite P.StateB
  subst h2
  intro hk1 progB
  rw [execPrefix, PMF.toOuterMeasure_bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  simp only [ENNReal.toReal_mul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (fun _ : Fin 1 => m0)]
  · refine Finset.sum_congr rfl fun vA1 _ => ?_
    let vB0 : PartyRun P true 1 hk1 := ⟨fun _ => P.partyInit true, fun _ => BoundedLog.nil⟩
    have hbobStep (sp : Bool) (hsp : sp = true) :
        ((ProbComp.eval ((P.partyStep sp ⟨1, hn⟩ (activeState vA1 vB0 sp) [m0]).runLog
            fun q => pure (H q))).map
            (fun (((m, s'), raw) : (Msg × P.partyState sp) × List (Query × Digest)) =>
              (Fin.snoc (α := fun _ : Fin 2 => Msg) (fun _ : Fin 1 => m0) m,
                extendRuns vA1 vB0 sp s'
                  (if hlen : raw.length ≤ P.partyTurnBound sp ⟨1, hn⟩ then
                    ⟨raw, hlen⟩ else BoundedLog.nil)))) =
        ((ProbComp.eval (progB.runLog fun q => pure (H q))).map
            (fun (((m, sB'), raw) : (Msg × P.StateB) × List (Query × Digest)) =>
              (Fin.snoc (α := fun _ : Fin 2 => Msg) (fun _ : Fin 1 => m0) m,
                vA1.snoc vA1.lastState BoundedLog.nil,
                vB0.snoc sB' (if hlen : raw.length ≤ P.partyTurnBound true ⟨1, hn⟩ then
                  ⟨raw, hlen⟩ else BoundedLog.nil)))) := by
      subst hsp
      rfl
    rw [Finset.sum_eq_single vB0]
    · have hB0_wt : partyRunWeight P true 1 hk1 (fun _ => m0) vB0 = 1 := by
        simp only [partyRunWeight, vB0, ↓reduceIte, one_mul]
        exact Finset.prod_eq_one fun r _ => by
          fin_cases r
          simp only [hsp0, Bool.false_eq_true, ↓reduceIte]
      have hB0_log : roAgreesLog H vB0.allLog := fun e he => by
        simp only [PartyRun.allLog, vB0, BoundedLog.nil, List.mem_flatMap, List.not_mem_nil,
          and_false, exists_false] at he
      rw [execPrefix_apply P 1 hk1 H (fun _ => m0) vA1 vB0, hB0_wt, mul_one]
      by_cases hAgA : roAgreesLog H vA1.allLog
      · simp only [hAgA, hB0_log, and_self, ↓reduceIte, one_mul]
        have hList : List.ofFn (fun _ : Fin 1 => m0) = [m0] := rfl
        rw [hList, hbobStep _ hsp1]
        exact congrArg (_ * ·) (twoTurn_exec2_step_hit_eq P hk2 hsp1 m0 E1 H vA1)
      · simp only [hAgA, false_and, ↓reduceIte, zero_mul, ENNReal.toReal_zero, mul_zero]
    · intro vB1 _ hne
      rw [execPrefix_apply, twoTurn_bobRun_weight_zero P hk1 hsp0 _ vB1 hne]
      simp only [mul_zero, ENNReal.toReal_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro T1 _ hne
    have hmne : T1 0 ≠ m0 := fun h => hne (funext fun i => by fin_cases i; exact h)
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    simp only [hsp1, extendRuns, mul_eq_zero, ENNReal.toReal_eq_zero_iff]
    right
    left
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro p hp hmem
    simp only [PMF.mem_support_map_iff] at hp
    rcases hp with ⟨⟨⟨m, _⟩, _⟩, _, rfl⟩
    exact hmne ((Fin.snoc_castSucc (α := fun _ : Fin 2 => Msg) m T1 0).symm.trans hmem.1)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Marginalized Alice turn-0 query weight is at most `realPrefixQueryProb`. -/
private theorem twoTurn_alice_query_sum_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hk1 : 1 ≤ P.rounds) (m0 : Msg) (E1 : ROCache Query Digest) (q : Query) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ vA1 : PartyRun P false 1 hk1, if q ∈ vA1.queries then
      ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
          PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
        let (H, T, vA, _) := x
        open Classical in
        if roAgreesCache H E1 ∧ truncateTranscript hk1 T = (fun _ => m0) ∧
          vA.truncate hk1 le_rfl = vA1 then (μ x).toReal else 0 else 0) ≤
    realPrefixQueryProb P 1 hk1 E1 (fun _ => m0) q := by
  classical
  intro μ
  have hpull : ∀ (p : Prop) [Decidable p] (f : (Query → Digest) × (Fin P.rounds → Msg) ×
      PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl → ℝ),
      (if p then ∑ x, f x else 0) = ∑ x, if p then f x else 0 := fun _ _ _ => by
    split_ifs <;> simp only [Finset.sum_const_zero]
  simp_rw [hpull]
  rw [realPrefixQueryProb, Finset.sum_comm]
  refine Finset.sum_le_sum fun ⟨H, T, vA, vB⟩ _ => ?_
  dsimp only
  rw [Finset.sum_eq_single (vA.truncate hk1 le_rfl)]
  · by_cases h1 : q ∈ (vA.truncate hk1 le_rfl).queries
    · by_cases h2 : roAgreesCache H E1 ∧ truncateTranscript hk1 T = (fun _ => m0)
      · simp only [h1, h2.1, h2.2, mem_union,
          PartyRun.truncate_queries_subset hk1 le_rfl vA h1, true_or, and_self,
          ↓reduceIte, μ, le_rfl]
      · simp only [h1, ↓reduceIte]
        rw [ite_eq_right fun h => h2 ⟨h.1, h.2.1⟩]
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    · simp only [h1, ↓reduceIte]
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  · intro vA1 _ hne
    by_cases hq' : q ∈ vA1.queries <;> simp only [hq', Ne.symm hne, and_false, ↓reduceIte]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Union bound over `Finset.univ \ roCacheDom E1` for `complete E1`-coupled oracle hitting. -/
private theorem twoTurn_complete_hit_union_le
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (E1 : ROCache Query Digest) {α : Type}
    (progB : ProbOracleComp (ROSpec Query Digest) α) (S : Finset Query) :
    let dist : Query → PMF Digest := Function.const Query (PMF.uniformOfFintype Digest)
    (((Cslib.RandomOracle.complete dist E1).bind fun H =>
      (ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
        decide (∃ q ∈ roLogQueries tr, q ∈ S \ roCacheDom E1)) true).toReal ≤
      ∑ q ∈ Finset.univ \ roCacheDom E1, if q ∈ S then
        (((Cslib.RandomOracle.complete dist E1).bind fun H =>
          (ProbComp.eval (progB.runLog fun q' => pure (H q'))).map fun (_, tr) =>
            decide (q ∈ roLogQueries tr)) true).toReal else 0 := by
  classical
  intro dist
  let p := (Cslib.RandomOracle.complete dist E1).bind fun H =>
    ProbComp.eval (progB.runLog fun q => pure (H q))
  have hENN : (p.map fun (_, tr) =>
        decide (∃ q ∈ roLogQueries tr, q ∈ S \ roCacheDom E1)) true ≤
      ∑ q ∈ Finset.univ \ roCacheDom E1,
        (p.map fun (_, tr) => decide (q ∈ S ∧ q ∈ roLogQueries tr)) true :=
    Cslib.Probability.PMF.map_true_le_sum p (Finset.univ \ roCacheDom E1) fun (_, tr) _ h => by
      obtain ⟨q, hqp, hqs1, hqs2⟩ := by
        simpa only [decide_eq_true_eq, mem_sdiff] using h
      exact ⟨q, mem_sdiff.mpr ⟨mem_univ q, hqs2⟩, by
        simp only [decide_eq_true_eq, hqs1, hqp, and_self]⟩
  dsimp only [p] at hENN
  simp_rw [PMF.map_bind] at hENN
  have hR := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _) hENN
  rw [ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _] at hR
  refine hR.trans_eq (Finset.sum_congr rfl fun q _ => ?_)
  by_cases hq : q ∈ S
  · simp only [hq, true_and, ↓reduceIte]
  · simp only [hq, false_and, ↓reduceIte, decide_false, PMF.bind_apply, PMF.map_apply,
      Bool.true_eq_false, mul_zero, tsum_zero, ENNReal.toReal_zero]

/-- Bob's turn-1 oracle-query sum outside `roCacheDom E1` is bounded by `P.partyBudget true`. -/
private theorem twoTurn_complete_hit_sum_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    (hk2 : 2 ≤ P.rounds) (hsp1 : P.speaker ⟨1, by omega⟩ = true)
    (m0 : Msg) (E1 : ROCache Query Digest) :
    let dist : Query → PMF Digest := Function.const Query (PMF.uniformOfFintype Digest)
    let progB := P.bobStep ⟨1, by omega⟩ P.initB [m0]
    (∑ q ∈ Finset.univ \ roCacheDom E1,
      (((Cslib.RandomOracle.complete dist E1).bind fun H =>
        (ProbComp.eval (progB.runLog fun q' => pure (H q'))).map fun (_, tr) =>
          decide (q ∈ roLogQueries tr)) true).toReal) ≤ (P.partyBudget true : ℝ) := by
  classical
  intro dist progB
  let p := (Cslib.RandomOracle.complete dist E1).bind fun H =>
    ProbComp.eval (progB.runLog fun q => pure (H q))
  have hENN : (∑ q ∈ Finset.univ \ roCacheDom E1,
        (p.map fun (_, tr) => decide (q ∈ roLogQueries tr)) true) ≤
      (P.partyBudget true : ℝ≥0∞) := by
    simp_rw [Cslib.Probability.PMF.map_apply_true]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    have hsum : ∀ z : (Msg × P.StateB) × List (Query × Digest),
        (∑ q ∈ Finset.univ \ roCacheDom E1,
          p z * (if decide (q ∈ roLogQueries z.2) then (1 : ℝ≥0∞) else 0)) =
          p z * ∑ q ∈ Finset.univ \ roCacheDom E1,
            if q ∈ roLogQueries z.2 then (1 : ℝ≥0∞) else 0 := fun z => by
      rw [← Finset.mul_sum]
      exact congrArg (p z * ·) (Finset.sum_congr rfl fun _ _ => by simp only [decide_eq_true_eq])
    simp_rw [hsum]
    refine Cslib.Probability.PMF.tsum_mul_le_of_support p fun z hz => ?_
    obtain ⟨H, _, hHz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    have hlen : z.2.length ≤ P.partyBudget true :=
      ((P.bobStep_bounded ⟨1, by omega⟩ P.initB [m0] hsp1).length_runLog_le _ _ hHz).trans
        (by
          simpa only [partyBudget, partyTurnBound, hsp1, ↓reduceIte] using
            Finset.single_le_sum (f := P.partyTurnBound true) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ (⟨1, by omega⟩ : Fin P.rounds)))
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr ((Finset.card_le_card (fun _ h => (Finset.mem_filter.mp h).2)).trans
      ((List.toFinset_card_le _).trans (by simpa only [List.length_map] using hlen)))
  dsimp only [p] at hENN
  simp_rw [PMF.map_bind] at hENN
  have hR := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hENN
  rw [ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ENNReal.toReal_natCast] at hR
  exact hR

/-- Factor the 2-turn intersection fiber by Alice's turn-0 run `vA1` and Bob's run under `H`. -/
private theorem twoTurn_real_inter_fiber_lhs (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hR : P.rounds = 2) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (hsp1 : P.speaker ⟨1, by omega⟩ = true) (T1 : Fin 1 → Msg) (E1 : ROCache Query Digest) :
    let hk1 : 1 ≤ P.rounds := by omega
    let μ := fullPrefixLaw P P.rounds le_rfl
    let progB := P.bobStep ⟨1, by omega⟩ P.initB [T1 0]
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, vB) := x
      open Classical in
      if roAgreesCache H E1 ∧ truncateTranscript hk1 T = T1 ∧
          HasIntersection vA.queries vB.queries (roCacheDom E1) then (μ x).toReal else 0) =
    ∑ vA1 : PartyRun P false 1 hk1, (partyRunWeight P false 1 hk1 (fun _ => T1 0) vA1).toReal *
      ∑ H : Query → Digest,
        open Classical in
        if roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog then
          (PMF.uniformOfFintype (Query → Digest) H).toReal *
            (((ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
              decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal
        else 0 := by
  classical
  intro hk1 μ progB
  have htr (T : Fin P.rounds → Msg) : truncateTranscript hk1 T = T1 ↔ T ⟨0, by omega⟩ = T1 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun ⟨0, _⟩ => h⟩
  simp only [Fintype.sum_prod_type, htr]
  have hH (H : Query → Digest) : (∑ T, ∑ vA, ∑ vB, if roAgreesCache H E1 ∧
          T ⟨0, by omega⟩ = T1 0 ∧ HasIntersection vA.queries vB.queries (roCacheDom E1) then
          (μ (H, T, vA, vB)).toReal else 0) =
      ∑ vA1 : PartyRun P false 1 hk1, (partyRunWeight P false 1 hk1 (fun _ => T1 0) vA1).toReal *
        if roAgreesCache H E1 ∧ roAgreesLog H vA1.allLog then
          (PMF.uniformOfFintype (Query → Digest) H).toReal *
            (((ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
              decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal
        else 0 := by
    by_cases hHE : roAgreesCache H E1
    · simp only [hHE, true_and]
      have hstep1 := (congrArg ((PMF.uniformOfFintype (Query → Digest) H).toReal * ·)
        (twoTurn_exec2_hit_gen P (by omega) hsp0 hsp1 (T1 0) E1 H P.rounds le_rfl hR))
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.mul_sum,
        Finset.mul_sum] at hstep1
      simp only [Fintype.sum_prod_type] at hstep1
      refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by
          simp only [Set.mem_ofPred_eq, μ, fullPrefixLaw,
            Cslib.Probability.PMF.bind_map_prodMk_apply, ENNReal.toReal_mul]
          split_ifs <;> [rfl; exact (mul_zero _).symm]).trans (hstep1.trans
            (Finset.sum_congr rfl fun _ _ => by
              split_ifs <;> [exact mul_left_comm _ _ _; simp only [mul_zero]]))
    · simp only [hHE, false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero]
  simp_rw [hH]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]

/-- Per-`(T1, E1)` fiber bound for 2-turn (`rounds = 2`, Alice then Bob) real intersection. -/
private theorem twoTurn_real_inter_fiber_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hR : P.rounds = 2) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (hsp1 : P.speaker ⟨1, by omega⟩ = true)
    (δ : ℝ) (hδ : 0 ≤ δ) (T1 : Fin 1 → Msg) (E1 : ROCache Query Digest)
    (hnoHeavy : ∀ q ∉ roCacheDom E1,
      realPrefixQueryProb P 1 (by omega) E1 T1 q ≤
        δ * realPrefixCacheProb P 1 (by omega) E1 T1) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, vB) := x
      open Classical in
      if roAgreesCache H E1 ∧ truncateTranscript (by omega) T = T1 ∧
          HasIntersection vA.queries vB.queries (roCacheDom E1) then
        (μ x).toReal else 0) ≤
      (P.partyBudget true : ℝ) * δ * realPrefixCacheProb P 1 (by omega) E1 T1 := by
  classical
  intro μ
  have hk1 : 1 ≤ P.rounds := by omega
  have hk2 : 2 ≤ P.rounds := by omega
  obtain ⟨m0, hm0⟩ : ∃ m0, T1 = fun _ => m0 := ⟨T1 0, funext fun ⟨0, _⟩ => rfl⟩
  rw [hm0] at hnoHeavy ⊢
  let progB := P.bobStep ⟨1, by omega⟩ P.initB [m0]
  let dist : Query → PMF Digest := Function.const Query (PMF.uniformOfFintype Digest)
  let hitOne (q : Query) : ℝ := (((Cslib.RandomOracle.complete dist E1).bind fun H =>
    (ProbComp.eval (progB.runLog fun q' => pure (H q'))).map fun (_, tr) =>
      decide (q ∈ roLogQueries tr)) true).toReal
  let w (vA1 : PartyRun P false 1 hk1) : ℝ :=
    ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H', T, vA, _) := x
      open Classical in
      if roAgreesCache H' E1 ∧ truncateTranscript hk1 T = (fun _ => m0) ∧
        vA.truncate hk1 le_rfl = vA1 then (μ x).toReal else 0
  have hw_nn (vA1 : PartyRun P false 1 hk1) : 0 ≤ w vA1 :=
    Finset.sum_nonneg fun ⟨_, _, _, _⟩ _ => by
      dsimp only
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hZ_nn : 0 ≤ realPrefixCacheProb P 1 hk1 E1 (fun _ => m0) :=
    Finset.sum_nonneg fun ⟨_, _, _, _⟩ _ => by
      dsimp only
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  rw [twoTurn_real_inter_fiber_lhs P hR hsp0 hsp1 (fun _ => m0) E1]
  dsimp only
  simp_rw [twoTurn_hit_indep_of_vA1 P E1, ← mul_assoc,
    twoTurn_alice_marginal_weight P hk1 hsp0 m0 E1]
  calc (∑ vA1 : PartyRun P false 1 hk1, w vA1 *
          (((Cslib.RandomOracle.complete dist E1).bind fun H =>
            (ProbComp.eval (progB.runLog fun q => pure (H q))).map fun (_, tr) =>
              decide (∃ q ∈ roLogQueries tr, q ∈ vA1.queries \ roCacheDom E1)) true).toReal)
      ≤ ∑ vA1 : PartyRun P false 1 hk1, w vA1 *
          ∑ q ∈ Finset.univ \ roCacheDom E1, if q ∈ vA1.queries then hitOne q else 0 :=
        Finset.sum_le_sum fun vA1 _ => mul_le_mul_of_nonneg_left
          (twoTurn_complete_hit_union_le E1 progB vA1.queries) (hw_nn vA1)
    _ = ∑ q ∈ Finset.univ \ roCacheDom E1,
          (∑ vA1 : PartyRun P false 1 hk1, if q ∈ vA1.queries then w vA1 else 0) * hitOne q := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun vA1 _ => by
          by_cases hq : q ∈ vA1.queries <;> simp only [hq, ↓reduceIte, zero_mul, mul_zero]
    _ ≤ ∑ _q ∈ Finset.univ \ roCacheDom E1,
          (δ * realPrefixCacheProb P 1 hk1 E1 (fun _ => m0)) * hitOne _q :=
        Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_right
          ((twoTurn_alice_query_sum_le P hk1 m0 E1 q).trans (hnoHeavy q (mem_sdiff.mp hq).2))
          ENNReal.toReal_nonneg
    _ = (δ * realPrefixCacheProb P 1 hk1 E1 (fun _ => m0)) *
          ∑ q ∈ Finset.univ \ roCacheDom E1, hitOne q := (Finset.mul_sum _ _ _).symm
    _ ≤ (P.partyBudget true : ℝ) * δ * realPrefixCacheProb P 1 hk1 E1 (fun _ => m0) :=
        (mul_le_mul_of_nonneg_left (twoTurn_complete_hit_sum_le P hk2 hsp1 m0 E1)
          (mul_nonneg hδ hZ_nn)).trans_eq (by rw [mul_comm, ← mul_assoc])

/-! ### Two-Turn Key-Recovery Theorem and Markov-Truncated Attack -/

/-- **Two-Turn Real-Intersection Bound**: for any 2-turn (`rounds = 2`, Alice turn `0` then Bob
turn `1`, with oracle-free final key derivation `aliceKey`/`bobKey`) protocol `P`,
`Pr_real[HasIntersection Q_A Q_B (roCacheDom (heavyQueryEve P δ H T))] ≤ P.partyBudget true * δ`.
By cache monotonicity from turn `1` and identical-until-bad hitting invariance, Bob's turn-`1`
oracle queries decouple from Alice's uncached queries, yielding a union bound by Bob's turn-`1`
query budget. -/
theorem heavyQueryEve_twoTurn_real_intersection_le (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest]
    [Fintype Msg] [Fintype P.StateA] [Fintype P.StateB]
    (hR : P.rounds = 2) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (hsp1 : P.speaker ⟨1, by omega⟩ = true)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    (∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, vA, vB) := x
      (μ x).toReal *
        (if HasIntersection vA.queries vB.queries
            (roCacheDom (heavyQueryEve P δ H T)) then 1 else 0)) ≤
      (P.partyBudget true : ℝ) * δ := by
  classical
  have hk1 : 1 ≤ P.rounds := by omega
  have hdom (H : Query → Digest) (T : Fin P.rounds → Msg) :
      roCacheDom (evePrefixCache P (heavyQueryPick P δ) H T 1 hk1) ⊆
        roCacheDom (heavyQueryEve P δ H T) := by
    have hgen (n : ℕ) (hn : n ≤ P.rounds) (h2 : n = 2) :
        roCacheDom (evePrefixCache P (heavyQueryPick P δ) H T 1 hk1) ⊆
          roCacheDom (evePrefixCache P (heavyQueryPick P δ) H T n hn) := by
      subst h2
      exact evePhaseLoop_dom_subset _ H (Fintype.card Query) _
    exact hgen P.rounds le_rfl hR
  refine (Finset.sum_le_sum fun ⟨H, T, vA, vB⟩ _ => mul_le_mul_of_nonneg_left (by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.choose, h1.choose_spec.1, h1.choose_spec.2.1,
        fun hm => h1.choose_spec.2.2 (hdom H T hm)⟩ h2
    · exact zero_le_one
    · exact le_rfl) ENNReal.toReal_nonneg).trans
    (evePrefix_expectation_le_of_fiber P (heavyQueryPick P δ) 1 hk1
      (fun _ _ E vA vB => if HasIntersection vA.queries vB.queries (roCacheDom E) then 1 else 0)
      ((P.partyBudget true : ℝ) * δ) ?_)
  rintro T1 E1 ⟨T, hT, hv⟩
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun ⟨H, T', vA, vB⟩ _ => ?_))
    (twoTurn_real_inter_fiber_le P hR hsp0 hsp1 δ hδ T1 E1 fun q hq => by
      simpa only [hT] using (heavyQueryPick_valid_no_heavy P ⟨0, hk1⟩ δ T E1 hv q hq).le)
  dsimp only
  by_cases h12 : roAgreesCache H E1 ∧ truncateTranscript hk1 T' = T1
  · by_cases h3 : HasIntersection vA.queries vB.queries (roCacheDom E1) <;>
      simp only [h12.1, h12.2, h3, and_self, and_false, ↓reduceIte, mul_one, mul_zero]
  · simp only [h12, ↓reduceIte]
    exact (ite_eq_right fun h => h12 ⟨h.1, h.2.1⟩).symm

/-- **Two-Turn Key-Recovery Theorem for `heavyQueryEve δ`** (Layer 2 specialization toward
`[ImpagliazzoRudich1989]` / `[BarakMahmoody2009]`, `#13735`): for any 2-turn (`rounds = 2`,
Alice turn `0` then Bob turn `1`, with oracle-free final `aliceKey`/`bobKey`) protocol `P` and
`δ ≥ 0`, sampling `k_E` from Alice's independent posterior yields
`Pr[k_E = k_B] ≥ P.agreementProb - P.totalBudget * δ`. General 1-round (2-message) protocols where
Alice also queries the oracle after receiving Bob's message require `rounds = 3` (`#13735`). -/
theorem heavyQueryEve_twoTurn_success_ge (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (hR : P.rounds = 2) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (hsp1 : P.speaker ⟨1, by omega⟩ = true)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    let μ := fullPrefixLaw P P.rounds le_rfl
    let prEve := ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal *
        alicePosteriorKeyProb P (heavyQueryEve P δ H T) T
          (P.bobKey vB.lastState (List.ofFn T))
    prEve ≥ P.agreementProb - (P.totalBudget : ℝ) * δ := by
  classical
  intro μ prEve
  have hrec := eve_key_recovery_ge P (heavyQueryEve P δ)
    (eveMultiRoundValid P (heavyQueryPick P δ))
    (fun H T E => eveMultiRoundCache_eq_iff P (heavyQueryPick P δ) H T E)
  have hreal := heavyQueryEve_twoTurn_real_intersection_le P hR hsp0 hsp1 δ hδ
  have hindep := heavyQueryEve_indep_intersection_le P δ hδ
  dsimp only [prEve] at *
  have hbud : (P.partyBudget true : ℝ) * δ + (P.partyBudget false : ℝ) * δ =
      (P.totalBudget : ℝ) * δ := by
    rw [← add_mul, add_comm, show (P.partyBudget false : ℝ) + (P.partyBudget true : ℝ) =
      (P.totalBudget : ℝ) from by exact_mod_cast P.partyBudget_add]
  have hsub : P.agreementProb - (P.totalBudget : ℝ) * δ =
      P.agreementProb - (P.partyBudget true : ℝ) * δ - (P.partyBudget false : ℝ) * δ := by
    rw [sub_sub, hbud]
  exact (hsub.le.trans (sub_le_sub (sub_le_sub_left hreal _) hindep)).trans hrec

/-- **Markov-Truncated Two-Turn Attack** (Layer 2 specialization toward `[ImpagliazzoRudich1989]` /
`[BarakMahmoody2009]`, `#13735`): for any 2-turn (`rounds = 2`, oracle-free `aliceKey`/`bobKey`)
protocol `P`, truncating `heavyQueryEve` at `Q_max = ⌈4 * q ^ 2 / ε ^ 2⌉` queries yields a
strict `ProbOracleComp.IsQueryBounded` eavesdropper achieving `Pr[k_E = k_B] ≥ P.agreementProb - ε`
when scoring output caches `E'` with `alicePosteriorKeyProb` (`0` when `aliceIndepTotal = 0`). -/
theorem heavyQueryEve_twoTurn_truncated_attack (P : ROMKeyAgreement Query Digest Msg Key)
    [Fintype Query] [DecidableEq Query] [Fintype Digest] [Nonempty Digest] [DecidableEq Digest]
    [Fintype Msg] [DecidableEq Msg] [Fintype P.StateA] [DecidableEq P.StateA]
    [Fintype P.StateB] [DecidableEq Key]
    (hR : P.rounds = 2) (hsp0 : P.speaker ⟨0, by omega⟩ = false)
    (hsp1 : P.speaker ⟨1, by omega⟩ = true)
    (ε : ℝ) (hε : 0 < ε) (hq : 0 < P.totalBudget) :
    let δ := ε / (2 * (P.totalBudget : ℝ))
    let Q_max := Nat.ceil (4 * (P.totalBudget : ℝ) ^ 2 / ε ^ 2)
    let μ := fullPrefixLaw P P.rounds le_rfl
    let prTruncEve := ∑ x : (Query → Digest) × (Fin P.rounds → Msg) ×
        PartyRun P false P.rounds le_rfl × PartyRun P true P.rounds le_rfl,
      let (H, T, _, vB) := x
      (μ x).toReal *
        ∑ E' : ROCache Query Digest,
          (((ProbComp.eval ((eveTruncatedOracleComp P (heavyQueryPick P δ) T Q_max).runLog
            fun q => pure (H q))).map Prod.fst) E').toReal *
            alicePosteriorKeyProb P E' T (P.bobKey vB.lastState (List.ofFn T))
    (∀ T, (eveTruncatedOracleComp P (heavyQueryPick P δ) T Q_max).IsQueryBounded Q_max) ∧
      prTruncEve ≥ P.agreementProb - ε := by
  classical
  intro δ Q_max μ prTruncEve
  refine ⟨fun T => eveTruncatedOracleComp_isQueryBounded P _ T Q_max, ?_⟩
  have hqR : (0 : ℝ) < P.totalBudget := Nat.cast_pos.mpr hq
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos hqR)
  have hQ_ge : 4 * (P.totalBudget : ℝ) ^ 2 / ε ^ 2 ≤ (Q_max : ℝ) := Nat.le_ceil _
  have hQ_pos : 0 < Q_max := Nat.cast_pos.mp
    (lt_of_lt_of_le (div_pos (mul_pos (by norm_num) (sq_pos_of_pos hqR)) (sq_pos_of_pos hε)) hQ_ge)
  have hsucc := heavyQueryEve_twoTurn_success_ge P hR hsp0 hsp1 δ hδ.le
  have hqd : (P.totalBudget : ℝ) * δ = ε / 2 := by
    dsimp only [δ]
    rw [mul_div_assoc', mul_comm (2 : ℝ), mul_div_mul_left _ _ hqR.ne']
  rw [hqd] at hsucc
  have htail_le : (P.totalBudget : ℝ) / (δ * (Q_max : ℝ)) ≤ ε / 2 :=
    (div_le_iff₀ (mul_pos hδ (Nat.cast_pos.mpr hQ_pos))).mpr <|
      (by
        dsimp only [δ]
        rw [div_mul_div_comm, div_mul_div_comm, sq, sq, show (4 : ℝ) = 2 * 2 by norm_num,
          ← mul_assoc ε ε, mul_comm (2 * (P.totalBudget : ℝ)) (ε * ε),
          mul_left_comm (2 : ℝ) (ε * ε), mul_div_mul_left _ _ (mul_pos hε hε).ne',
          ← mul_assoc (2 : ℝ) 2 (P.totalBudget : ℝ), ← mul_assoc (2 * 2 : ℝ),
          mul_div_cancel_left₀ _ (mul_pos (mul_pos two_pos two_pos) hqR).ne'] :
        (P.totalBudget : ℝ) = (ε / 2) * (δ * (4 * (P.totalBudget : ℝ) ^ 2 / ε ^ 2))).le.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ_ge hδ.le) (half_pos hε).le)
  have hdiff := truncated_eve_recovery_loss_le P (heavyQueryEve P δ)
    (fun T => eveTruncatedOracleComp P (heavyQueryPick P δ) T Q_max) Q_max
    (fun H T hfit => eveTruncatedOracleComp_eq_of_card_le P (heavyQueryPick P δ) H T Q_max hfit)
  have hε2 : P.agreementProb - ε = P.agreementProb - ε / 2 - ε / 2 := by
    rw [sub_sub, add_halves]
  refine (hε2.le.trans (sub_le_sub hsucc
    (hdiff.trans ((heavyQueryEve_markov_tail P δ hδ Q_max hQ_pos).trans htail_le)))).trans
    ((sub_sub_self _ _).le.trans (Finset.sum_le_sum fun ⟨H, T, _, vB⟩ _ => ?_))
  dsimp only
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (fun E' _ => mul_nonneg ENNReal.toReal_nonneg (alicePosteriorKeyProb_bounds P E' T _).1)
    (Finset.mem_univ _)) ENNReal.toReal_nonneg

end ROMKeyAgreement

end Cslib.Crypto.KeyExchange.RandomOracle
