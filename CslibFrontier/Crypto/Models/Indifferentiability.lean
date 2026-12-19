/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.Indifferentiability.SingleStage

import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMD
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Classical Indifferentiability Composition and Separations

This module re-exports the single-stage indifferentiability composition theorem and its concrete
prefix-free Merkle–Damgård and Sponge instantiations from
`CslibFrontier.Crypto.Models.Indifferentiability.SingleStage` (after
[MaurerRennerHolenstein2004], [CoronDodisMalinaudPuniya2005], and
[BertoniDaemenPeetersVanAssche2008]), and proves two complementary boundary separations:

1. **Plain Merkle–Damgård counterexample (secret-prefix MAC `H(k :: m)`):**
   `secretPrefixMacGame` is EUF-CMA secure in the ideal random-oracle world against every
   `qF`-RO-query adversary with forging probability at most `qF / |B| + 1 / |H|`
   (`succProbability_secretPrefixMacGame_ideal_le`, and exact probability `1 / |H|` for a
   1-MAC-query / 0-RO-query adversary in `pr_secretPrefixMacGame_ideal_singleQuery`), yet is
   broken with probability `1` by an explicit 2-query length-extension adversary when instantiated
   with unpadded plain Merkle–Damgård `mdIter` (`pr_secretPrefixMacGame_mdIter_eq_one`).
2. **Multi-stage separation (isolated two-stage prefix compression):**
   Even though prefix-free Merkle–Damgård (`stopBitEncode`) is provably indifferentiable from a
   random oracle with simulator `simPrefixFreeMD` (`QueryBounded 1`) and advantage at most
   `Q² / |H|`, an explicit `(L, 1)`-query isolated two-stage adversary wins
   `twoStageCompressionRealGame` with probability `1`
   (`pr_twoStageCompressionRealGame_prefixFreeMD_eq_one`), whereas every `(q₁, q₂)`-query
   isolated two-stage ideal adversary wins `twoStageCompressionIdealGame` with probability at most
   `q₁ / 2^n + |H| * q₂ / (2^n)^L + 1 / |H|` (`succProbability_twoStageCompressionIdealGame_le`,
   combined in `multiStage_composition_separation`). This shows mathematically why single-stage
   indifferentiability composition does not extend naively to multi-stage games whose stages
   cannot share simulator state.

## Scope

* **Information-theoretic / query-bounded model:** All cryptosystems, adversaries, and simulators
  are arbitrary probabilistic oracle programs (`ProbOracleComp`) constrained by query/cost budgets
  without computational runtime bounds.
* **Citation status (unregistered query-bounded steps, `#5293`):** `[MaurerRennerHolenstein2004]`,
  `[CoronDodisMalinaudPuniya2005]`, and `[BertoniDaemenPeetersVanAssche2008]` are cited as
  background from bibliographic metadata only; internal section, theorem, and page locators or
  `CslibFrontierResults/` entries are omitted (tracking issue `#5293`).

## Main definitions

* `Cslib.Crypto.SecretPrefixMacState`, `Cslib.Crypto.MacForgery`,
  `Cslib.Crypto.secretPrefixMacGame`, `Cslib.Crypto.secretPrefixMacLenExtAdversary`,
  `Cslib.Crypto.secretPrefixMacSingleQueryAdversary`: secret-prefix MAC game and adversaries.
* `Cslib.Crypto.TwoStageAdversary`, `Cslib.Crypto.TwoStageAdversary.QueryBounded`,
  `Cslib.Crypto.twoStageCompressionTarget`, `Cslib.Crypto.twoStageCompressionRealGame`,
  `Cslib.Crypto.twoStageCompressionIdealGame`, `Cslib.Crypto.twoStageCompressionMDAdversary`:
  isolated two-stage prefix-compression game and adversaries.

## Main results

* `Cslib.Crypto.secretPrefixMacGame_queryBounded`,
  `Cslib.Crypto.secretPrefixMacLenExtAdversary_queryBounded`,
  `Cslib.Crypto.secretPrefixMacGame_mdIter_eq_pure_true`,
  `Cslib.Crypto.pr_secretPrefixMacGame_mdIter_eq_one`: plain-MD length-extension break with
  probability `1`.
* `Cslib.Crypto.succProbability_secretPrefixMacGame_ideal_le`,
  `Cslib.Crypto.secretPrefixMacSingleQueryAdversary_queryBounded`,
  `Cslib.Crypto.pr_secretPrefixMacGame_ideal_singleQuery`: ideal-RO EUF-CMA security of the
  secret-prefix MAC.
* `Cslib.Crypto.twoStageCompressionMDAdversary_queryBounded`,
  `Cslib.Crypto.twoStageCompressionRealGame_prefixFreeMD_eq_pure_true`,
  `Cslib.Crypto.pr_twoStageCompressionRealGame_prefixFreeMD_eq_one`,
  `Cslib.Crypto.succProbability_twoStageCompressionIdealGame_le`,
  `Cslib.Crypto.multiStage_composition_separation`: multi-stage separation against indifferentiable
  prefix-free Merkle–Damgård.

## References

* [U. Maurer, R. Renner, and C. Holenstein, *Indifferentiability, Impossibility Results on
  Reductions, and Applications to the Random Oracle
  Methodology*][MaurerRennerHolenstein2004].
* [J.-S. Coron, Y. Dodis, C. Malinaud, and P. Puniya, *Merkle-Damgård Revisited: How to Construct
  a Hash Function*][CoronDodisMalinaudPuniya2005].
* [G. Bertoni, J. Daemen, M. Peeters, and G. Van Assche, *On the Indifferentiability of the Sponge
  Construction*][BertoniDaemenPeetersVanAssche2008].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Crypto.PRF
open scoped ENNReal

/-! ### Plain-MD Counterexample: Secret-Prefix MAC (`H(k :: m)`) -/

/-- Challenger state of the secret-prefix MAC EUF-CMA game: the uniformly sampled secret prefix
key block `key` and the list `queried` of messages authenticated so far. -/
structure SecretPrefixMacState (B : Type) where
  /-- Secret prefix key block. -/
  key : B
  /-- Messages submitted to the MAC oracle. -/
  queried : List (List B)

/-- Forgery output of a secret-prefix MAC adversary: a message block list `msg` and a candidate
authentication tag `tag`. -/
structure MacForgery (B H : Type) where
  /-- Forged message. -/
  msg : List B
  /-- Candidate authentication tag. -/
  tag : H

/-- Secret-prefix MAC EUF-CMA single-stage game (`mac(k, m) = H(k :: m)`): samples `k ← $ᵗ B`,
authenticates each queried message `m` as `H(k :: m)`, and accepts a forgery `⟨m*, t*⟩` iff
`m*` was never queried and `t* = H(k :: m*)`. -/
@[expose] noncomputable def secretPrefixMacGame {H B : Type}
    [Fintype B] [Nonempty B] [DecidableEq B] [DecidableEq H] :
    SingleStageGame (List B) H (List B) (fun _ => H) (MacForgery B H) where
  State := SecretPrefixMacState B
  init := do
    let k ← ProbOracleComp.sample ($ᵗ B)
    pure (SecretPrefixMacState.mk k [])
  answer m st := do
    let t ← ProbOracleComp.query (spec := fun _ : List B => H) (st.key :: m)
    pure (t, SecretPrefixMacState.mk st.key (m :: st.queried))
  finalize forgery st :=
    if forgery.msg ∈ st.queried then
      pure false
    else do
      let expected ← ProbOracleComp.query (spec := fun _ : List B => H) (st.key :: forgery.msg)
      pure (decide (forgery.tag = expected))

/-- `secretPrefixMacGame` makes `0` hash queries in `init`, `1` hash query per `answer` call,
and at most `1` hash query in `finalize`. -/
theorem secretPrefixMacGame_queryBounded {H B : Type}
    [Fintype B] [Nonempty B] [DecidableEq B] [DecidableEq H] :
    (secretPrefixMacGame (H := H) (B := B)).QueryBounded 0 1 1 where
  init_le := by
    exact (ProbOracleComp.isCostBounded_sample (fun _ => 1) ($ᵗ B)).bind
      fun k => .pure (SecretPrefixMacState.mk k []) 0
  answer_le m st := by
    exact ((ProbOracleComp.isCostBounded_query (fun _ => 1) (st.key :: m)).bind
      fun t => .pure (t, SecretPrefixMacState.mk st.key (m :: st.queried)) 0).mono (by simp)
  finalize_le forgery st := by
    dsimp only [secretPrefixMacGame]
    split_ifs
    · exact .pure false 1
    · exact ((ProbOracleComp.isCostBounded_query (spec := fun _ : List B => H)
          (fun _ => 1) (st.key :: forgery.msg)).bind
        fun expected => .pure (decide (forgery.tag = expected)) 0).mono (by simp)

/-- Explicit 2-query length-extension adversary breaking `secretPrefixMacGame` under plain
Merkle–Damgård (`mdIter`): queries the MAC oracle on `[m₁]` to obtain `t₁ = H([k, m₁])`, queries
the compression oracle `P` directly on `(t₁, m₂)` to obtain `t₂ = f(t₁, m₂) = H([k, m₁, m₂])`,
and outputs the fresh forgery `⟨[m₁, m₂], t₂⟩`. -/
@[expose] def secretPrefixMacLenExtAdversary {H B : Type} (m₁ m₂ : B) :
    SingleStageAdversary (fun _ : List B => H) (H × B) H (MacForgery B H) where
  run := do
    let t₁ ← singleStageQueryG (GSpec := fun _ : List B => H) (AuxQuery := H × B) (AuxResp := H)
      [m₁]
    let t₂ ← singleStageQueryAux (GSpec := fun _ : List B => H) (AuxQuery := H × B) (AuxResp := H)
      (t₁, m₂)
    pure (MacForgery.mk [m₁, m₂] t₂)

/-- `secretPrefixMacLenExtAdversary m₁ m₂` makes `1` MAC query and `1` compression query. -/
theorem secretPrefixMacLenExtAdversary_queryBounded {H B : Type} (m₁ m₂ : B) :
    (secretPrefixMacLenExtAdversary (H := H) m₁ m₂).QueryBounded 1 1 where
  game_le := by
    unfold secretPrefixMacLenExtAdversary singleStageQueryG singleStageQueryAux
    exact ((ProbOracleComp.isCostBounded_query singleStageCountG (.inl [m₁])).bind fun t₁ =>
      (ProbOracleComp.isCostBounded_query singleStageCountG (.inr (t₁, m₂))).bind fun t₂ =>
        .pure (MacForgery.mk [m₁, m₂] t₂) 0).mono (by simp)
  aux_le := by
    unfold secretPrefixMacLenExtAdversary singleStageQueryG singleStageQueryAux
    exact ((ProbOracleComp.isCostBounded_query singleStageCountAux (.inl [m₁])).bind fun t₁ =>
      (ProbOracleComp.isCostBounded_query singleStageCountAux (.inr (t₁, m₂))).bind fun t₂ =>
        .pure (MacForgery.mk [m₁, m₂] t₂) 0).mono (by simp)

/-- Under plain Merkle–Damgård (`mdIter iv`), `secretPrefixMacLenExtAdversary m₁ m₂` always forges
successfully (`PMF.pure true`). -/
theorem secretPrefixMacGame_mdIter_eq_pure_true {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [Nonempty B] [DecidableEq B]
    (iv : H) (m₁ m₂ : B) :
    singleStageRealGame secretPrefixMacGame (mdIter iv) (indiffEagerUniformFunc (H × B) H)
      (secretPrefixMacLenExtAdversary m₁ m₂) = PMF.pure true := by
  rw [indiffEagerUniformFunc, singleStageRealGame_eagerOracle]
  have hfixed (f : H × B → H) :
      ((OracleComp.interpret
          (sumHandler ProbComp.unifOracle
            (fun x => OracleComp.interpret (fun p => PMF.pure (f p)) (mdIter iv x)))
          secretPrefixMacGame.init).bind fun g₀ =>
        (ProbOracleComp.runWith
          (sumHandler (m := StateT (SecretPrefixMacState B) PMF)
            (fun gq gSt =>
              OracleComp.interpret
                (sumHandler ProbComp.unifOracle
                  (fun x => OracleComp.interpret (fun p => PMF.pure (f p)) (mdIter iv x)))
                ((secretPrefixMacGame.answer gq).run gSt))
            (fun pq gSt => PMF.pure (f pq, gSt)))
          (secretPrefixMacLenExtAdversary m₁ m₂).run g₀).bind fun (out, g₁) =>
            OracleComp.interpret
              (sumHandler ProbComp.unifOracle
                (fun x => OracleComp.interpret (fun p => PMF.pure (f p)) (mdIter iv x)))
              (secretPrefixMacGame.finalize out g₁)) = PMF.pure true := by
    unfold secretPrefixMacGame secretPrefixMacLenExtAdversary singleStageQueryG
      singleStageQueryAux
    simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, StateT.run_bind,
      StateT.run_pure]
    dsimp only [StateT.run]
    simp only [interp_norm, ProbComp.eval_uniform, interpret_mdIter_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, List.mem_singleton, List.cons.injEq,
      List.cons_ne_self, and_false, ↓reduceIte]
    have hall :
        (fun k : B => PMF.pure (decide (f (mdEval f iv [k, m₁], m₂) = mdEval f iv [k, m₁, m₂]))) =
        fun _ => PMF.pure true := by
      funext k
      simp [mdEval]
    rw [hall]
    exact PMF.bind_const _ _
  calc
    _ = (PMF.uniformOfFintype (H × B → H)).bind fun _ => PMF.pure true := by
          congr 1
          funext f
          exact hfixed f
    _ = PMF.pure true := PMF.bind_const _ _

/-- Under plain Merkle–Damgård (`mdIter iv`), the 2-query length-extension adversary breaks
`secretPrefixMacGame` with probability `1`. -/
theorem pr_secretPrefixMacGame_mdIter_eq_one {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [Nonempty B] [DecidableEq B]
    (iv : H) (m₁ m₂ : B) :
    Pr[singleStageRealGame secretPrefixMacGame (mdIter iv) (indiffEagerUniformFunc (H × B) H)
        (secretPrefixMacLenExtAdversary m₁ m₂)] = 1 := by
  rw [secretPrefixMacGame_mdIter_eq_pure_true]
  simp

section SecretPrefixMacIdeal

private structure MacBaseState (H B : Type) where
  macCache : RandomOracle.Cache (fun _ : List B => H)
  roCache : RandomOracle.Cache (fun _ : List B => H)
  queried : List (List B)

private def macInitState {H B : Type} : MacBaseState H B :=
  ⟨fun _ => none, fun _ => none, []⟩

private def macCombineCache {H B : Type} [DecidableEq B] (k : B)
    (mc rc : RandomOracle.Cache (fun _ : List B => H)) :
    RandomOracle.Cache (fun _ : List B => H)
  | [] => rc []
  | b :: rest => if b = k then mc rest else rc (b :: rest)

private noncomputable def macBaseHandler {H B : Type} [Fintype H] [Nonempty H] [DecidableEq B] :
    (q : List B ⊕ List B) →
      StateT (MacBaseState H B) PMF (SingleStageSpec (fun _ : List B => H) (List B) H q)
  | .inl m => fun st =>
      (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) m st.macCache).map
        fun (t, mc') => (t, ⟨mc', st.roCache, m :: st.queried⟩)
  | .inr q => fun st =>
      (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) q st.roCache).map
        fun (t, rc') => (t, ⟨st.macCache, rc', st.queried⟩)

private noncomputable def macStep1 {H B : Type} [Fintype H] [Nonempty H] [DecidableEq B] (k : B) :
    (q : List B ⊕ List B) → MacBaseState H B →
      PMF (SingleStageSpec (fun _ : List B => H) (List B) H q × (MacBaseState H B × Bool))
  | .inl m, st => (macBaseHandler (.inl m) st).map fun (t, st') => (t, (st', false))
  | .inr [], st => (macBaseHandler (.inr []) st).map fun (t, st') => (t, (st', false))
  | .inr (b :: rest), st =>
      if b = k then
        (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) rest st.macCache).map
          fun (t, mc') => (t, (⟨mc', st.roCache, st.queried⟩, true))
      else
        (macBaseHandler (.inr (b :: rest)) st).map fun (t, st') => (t, (st', false))

private noncomputable def macStep2 {H B : Type} [Fintype H] [Nonempty H] [DecidableEq B] (k : B) :
    (q : List B ⊕ List B) → MacBaseState H B →
      PMF (SingleStageSpec (fun _ : List B => H) (List B) H q × (MacBaseState H B × Bool))
  | .inl m, st => (macBaseHandler (.inl m) st).map fun (t, st') => (t, (st', false))
  | .inr q, st =>
      (macBaseHandler (.inr q) st).map fun (t, st') => (t, (st', decide (q.head? = some k)))

private theorem macCombineCache_answer_mac {H B : Type} [Fintype H] [Nonempty H] [DecidableEq B]
    (k : B) (mc rc : RandomOracle.Cache (fun _ : List B => H)) (m : List B) :
    (RandomOracle.answer (fun _ : List B => PMF.uniformOfFintype H) m mc).map
        (fun (t, mc') => (t, macCombineCache k mc' rc)) =
      RandomOracle.answer (fun _ : List B => PMF.uniformOfFintype H) (k :: m)
        (macCombineCache k mc rc) := by
  cases hc : mc m with
  | some v => simp [RandomOracle.answer, macCombineCache, hc]
  | none =>
    simp only [RandomOracle.answer, macCombineCache, ↓reduceIte, hc, PMF.map_comp,
      Function.comp_def]
    congr 1 with v : 1
    congr 1
    funext q
    rcases q with _ | ⟨b, rest⟩
    · rfl
    · by_cases hbk : b = k <;> by_cases hm : rest = m <;>
        simp [macCombineCache, hbk, hm, Function.update]

private theorem macCombineCache_answer_ro {H B : Type} [Fintype H] [Nonempty H] [DecidableEq B]
    (k : B) (mc rc : RandomOracle.Cache (fun _ : List B => H)) (q : List B)
    (hq : q.head? ≠ some k) :
    (RandomOracle.answer (fun _ : List B => PMF.uniformOfFintype H) q rc).map
        (fun (t, rc') => (t, macCombineCache k mc rc')) =
      RandomOracle.answer (fun _ : List B => PMF.uniformOfFintype H) q
        (macCombineCache k mc rc) := by
  have hcache : macCombineCache k mc rc q = rc q := by
    rcases q with _ | ⟨b, rest⟩
    · rfl
    · simp [macCombineCache, show b ≠ k from fun h => hq (by simp [h])]
  cases hc : rc q with
  | some v => simp [RandomOracle.answer, hcache, hc]
  | none =>
    simp only [RandomOracle.answer, hcache, hc, PMF.map_comp, Function.comp_def]
    congr 1 with v : 1
    congr 1
    funext q'
    rcases q' with _ | ⟨b, rest⟩
    · by_cases h0 : [] = q <;> simp [macCombineCache, h0, Function.update]
    · by_cases heq : b :: rest = q
      · subst heq
        simp [macCombineCache, show b ≠ k from fun h => hq (by simp [h]), Function.update]
      · by_cases hbk : b = k
        · subst hbk
          simp [macCombineCache, heq, Function.update]
        · simp [macCombineCache, hbk, heq, Function.update]

private theorem secretPrefixMac_ideal_eq {H B : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    [Fintype B] [Nonempty B] [DecidableEq B]
    (A' : SingleStageAdversary (fun _ : List B => H) (List B) H (MacForgery B H)) :
    singleStageIdealGame secretPrefixMacGame (indiffLazyUniformRO (List B) H) A' =
      (PMF.uniformOfFintype B).bind fun k =>
        (ProbOracleComp.runWith (withBadFlag (macStep1 k)) A'.run (macInitState, false)).bind
          fun (forgery, (st, _)) =>
            if forgery.msg ∈ st.queried then PMF.pure false
            else (RandomOracle.answer (fun _ => PMF.uniformOfFintype H)
              (k :: forgery.msg) (macCombineCache k st.macCache st.roCache)).map
              fun (expected, _) => decide (forgery.tag = expected) := by
  rw [singleStageIdealGame_eq_runWith]
  dsimp only [indiffLazyUniformRO]
  rw [PMF.pure_bind, show ProbOracleComp.runWith
      (RandomOracle.answer (fun _ : List B => PMF.uniformOfFintype H))
      (secretPrefixMacGame (H := H) (B := B)).init (fun _ => none) =
    (PMF.uniformOfFintype B).map
      (β := (secretPrefixMacGame (H := H) (B := B)).State ×
        RandomOracle.Cache (fun _ : List B => H))
      fun k => (SecretPrefixMacState.mk k [], fun _ => none) by
        simp [secretPrefixMacGame, ProbComp.eval_uniform, PMF.map, Function.comp_def], PMF.bind_map]
  congr 1 with k : 1
  dsimp only [Function.comp_def]
  have hcomb0 : macCombineCache (H := H) k (fun _ => none) (fun _ => none) = fun _ => none := by
    funext q
    rcases q with _ | ⟨_, _⟩ <;> simp [macCombineCache]
  have hmap := ProbOracleComp.runWith_map_state (withBadFlag (macStep1 k))
    (sumHandler (m := StateT ((secretPrefixMacGame (H := H) (B := B)).State ×
        RandomOracle.Cache (fun _ : List B => H)) PMF)
      (fun gq st => (ProbOracleComp.runWith (RandomOracle.answer (fun _ => PMF.uniformOfFintype H))
        ((secretPrefixMacGame.answer gq).run st.1) st.2).map fun ((r, g'), f') => (r, (g', f')))
      (fun aq st => (RandomOracle.answer (fun _ => PMF.uniformOfFintype H) aq st.2).map
        fun (r, f') => (r, (st.1, f'))))
    (fun (st, _) =>
      (SecretPrefixMacState.mk k st.queried, macCombineCache k st.macCache st.roCache))
    (fun q ⟨st, hit⟩ => by
      rcases q with m | q
      · simpa only [withBadFlag, macStep1, macBaseHandler, secretPrefixMacGame,
          OracleComp.sumHandler, StateT.run_bind, StateT.run_pure, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map,
          PMF.map_comp, Function.comp_def, Prod.map, id_eq, StateT.run, PMF.map, PMF.bind_bind,
          PMF.pure_bind] using congrArg
            (PMF.map fun (t, f') => (t, (SecretPrefixMacState.mk k (m :: st.queried), f')))
            (macCombineCache_answer_mac (H := H) k st.macCache st.roCache m)
      · by_cases hq : q.head? = some k
        · rcases q with _ | ⟨b, rest⟩
          · simp at hq
          · obtain rfl : b = k := by simpa using hq
            simpa only [withBadFlag, macStep1, secretPrefixMacGame, ↓reduceIte,
              OracleComp.sumHandler, PMF.map_comp, Function.comp_def, Prod.map, id_eq] using
                congrArg (PMF.map fun (t, f') => (t, (SecretPrefixMacState.mk b st.queried, f')))
                  (macCombineCache_answer_mac (H := H) b st.macCache st.roCache rest)
        · have hro := congrArg (PMF.map fun (t, f') =>
              (t, (SecretPrefixMacState.mk k st.queried, f')))
            (macCombineCache_answer_ro (H := H) k st.macCache st.roCache q hq)
          rcases q with _ | ⟨b, rest⟩
          · simpa only [withBadFlag, macStep1, macBaseHandler, secretPrefixMacGame,
              OracleComp.sumHandler, PMF.map_comp, Function.comp_def, Prod.map, id_eq] using hro
          · have hbk : b ≠ k := fun h => hq (by simp [h])
            simpa only [withBadFlag, macStep1, macBaseHandler, secretPrefixMacGame, hbk, ↓reduceIte,
              OracleComp.sumHandler, PMF.map_comp, Function.comp_def, Prod.map, id_eq] using hro)
    A'.run (macInitState, false)
  simp only [macInitState, hcomb0] at hmap
  rw [← hmap, PMF.bind_map]
  congr 1 with ⟨forgery, st, hit⟩ : 1
  dsimp only [Function.comp_def, secretPrefixMacGame]
  split_ifs
  · simp [ProbOracleComp.runWith_pure]
  · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
    rfl

private def macTranscriptHit {H B : Type} [DecidableEq B] (k : B)
    (tr : Transcript (SingleStageSpec (fun _ : List B => H) (List B) H)) : Bool :=
  tr.any fun e => match e.1 with
    | .inl _ => false
    | .inr q => decide (q.head? = some k)

/-- **Ideal-RO EUF-CMA security of the secret-prefix MAC**: against a lazy random oracle, every
ideal adversary making at most `qF` direct `F`-queries (and arbitrarily many MAC queries) forges
`secretPrefixMacGame` with probability at most `qF / |B| + 1 / |H|`. In particular, a `0`-RO-query
adversary succeeds with probability at most `1 / |H|`. -/
theorem succProbability_secretPrefixMacGame_ideal_le {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [Nonempty B] [DecidableEq B]
    (A' : SingleStageAdversary (fun _ : List B => H) (List B) H (MacForgery B H)) (qF : ℕ)
    (hA' : IsCostBounded (Sum.elim (fun _ => 0) singleStageCountAux) A'.run qF) :
    Pr[singleStageIdealGame secretPrefixMacGame (indiffLazyUniformRO (List B) H) A'] ≤
      (qF : ℝ) / Fintype.card B + 1 / Fintype.card H := by
  have henn :
      singleStageIdealGame secretPrefixMacGame (indiffLazyUniformRO (List B) H) A' true ≤
        (qF : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ + (Fintype.card H : ℝ≥0∞)⁻¹ := by
    rw [secretPrefixMac_ideal_eq]
    let runT := ProbOracleComp.runWith (withTranscript (macBaseHandler (H := H) (B := B)))
      A'.run (macInitState, [])
    let r2 (k : B) := ProbOracleComp.runWith (withBadFlag (macStep2 (H := H) k)) A'.run
      (macInitState, false)
    refine (Probability.PMF.bind_apply_le_add_const_on_support _
      (g := fun k => (r2 k).map fun (_, (_, hit)) => hit) true fun k _ => ?_).trans
      (add_le_add ?_ le_rfl)
    · let r1 := ProbOracleComp.runWith (withBadFlag (macStep1 (H := H) k)) A'.run
        (macInitState, false)
      have hiub : ProbOracleComp.IdenticalUntilBad
          (withBadFlag (macStep1 (H := H) k)) (withBadFlag (macStep2 (H := H) k)) FlagBad :=
        ProbOracleComp.identicalUntilBad_withBadFlag _ _ fun q st a st' => by
          rcases q with m | (_ | ⟨b, rest⟩)
          · rfl
          · simp [macStep1, macStep2]
          · by_cases hbk : b = k <;> simp [macStep1, macStep2, hbk, PMF.map_apply]
      rw [← PMF.toOuterMeasure_apply_singleton]
      refine (Probability.PMF.toOuterMeasure_bind_le_add r1 _ {x | FlagBad x.2} {true}
        (Fintype.card H : ℝ≥0∞)⁻¹ ?_).trans_eq
        (by rw [hiub.bad_eq, Probability.PMF.map_apply_eq_toOuterMeasure])
      rintro ⟨forgery, st, hit⟩ _ hnot
      have hmem2 : (forgery, (st, hit)) ∈ (r2 k).support := by
        rwa [PMF.mem_support_iff, ← hiub.run_apply A'.run _ forgery (st, hit) hnot,
          ← PMF.mem_support_iff]
      dsimp only
      split_ifs with hq
      · simp
      · have hnone : macCombineCache k st.macCache st.roCache (k :: forgery.msg) = none := by
          simp only [macCombineCache, ↓reduceIte]
          refine ProbOracleComp.runWith_invariant (withBadFlag (macStep2 k))
            (fun s => ∀ m, m ∉ s.1.queried → s.1.macCache m = none)
            (fun q s h0 x s' hp m' hm' => ?_) A'.run (macInitState, false) (fun _ _ => rfl)
            forgery (st, hit) hmem2 forgery.msg hq
          rcases q with m₀ | q₀
          · simp only [withBadFlag, macStep2, macBaseHandler, PMF.map_comp, Prod.map,
              Function.comp_def, id_eq, PMF.mem_support_map_iff, Prod.mk.injEq] at hp
            obtain ⟨⟨y, mc'⟩, hy, rfl, rfl, rfl⟩ := hp
            simp only [List.mem_cons, not_or] at hm'
            exact RandomOracle.answer_none_of_ne _ hy hm'.1 (h0 m' hm'.2)
          · simp only [withBadFlag, macStep2, macBaseHandler, PMF.map_comp, Prod.map,
              Function.comp_def, id_eq, PMF.mem_support_map_iff, Prod.mk.injEq] at hp
            obtain ⟨⟨y, rc'⟩, -, rfl, rfl, rfl⟩ := hp
            exact h0 m' hm'
        rw [PMF.toOuterMeasure_apply_singleton,
          RandomOracle.answer_decide_eq_true (fun _ : List B => PMF.uniformOfFintype H) _ _
            forgery.tag hnone,
          PMF.uniformOfFintype_apply]
    · have hmap (k : B) :
          (r2 k).map (fun (_, (_, hit)) => hit) = runT.map fun (_, (_, tr)) =>
            macTranscriptHit k tr := by
        have htr := ProbOracleComp.runWith_map_state
          (withTranscript (macBaseHandler (H := H) (B := B))) (withBadFlag (macStep2 k))
          (fun (st, tr) => (st, macTranscriptHit k tr))
          (fun q ⟨st, tr⟩ => by
            rcases q with m | q <;>
              simp [withTranscript, withBadFlag, macStep2, macTranscriptHit, PMF.map_comp,
                Function.comp_def, Bool.or_comm])
          A'.run (macInitState, [])
        dsimp only [macTranscriptHit, List.any_nil] at htr
        rw [show r2 k = _ from htr.symm, PMF.map_comp]
        rfl
      simp_rw [hmap]
      refine Probability.PMF.bind_uniformOfFintype_map_true_le runT
        (fun k (_, (_, tr)) => macTranscriptHit k tr) _ fun ⟨_, _, tr⟩ hmem => ?_
      refine Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_filterMap tr
        (fun e => match e.1 with | .inl _ => none | .inr q => q.head?)
        (fun e => singleStageCountAux e.1) _ qF (fun k hk => ?_) (fun e _ a he => ?_)
        (ProbOracleComp.transcript_cost_le hA' macBaseHandler hmem)
      · simp only [Set.mem_ofPred_eq, macTranscriptHit, List.any_eq_true] at hk
        obtain ⟨⟨m | q, r⟩, he, hhit⟩ := hk
        · simp at hhit
        · exact ⟨⟨.inr q, r⟩, he, by simpa using hhit⟩
      · rcases e with ⟨m | q, r⟩ <;> simp at he ⊢
  have hB : (Fintype.card B : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hH : (Fintype.card H : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ennreal_to_real at henn
  rw [← div_eq_mul_inv, ← one_div] at henn
  exact henn

/-- Concrete 1-MAC-query / 0-RO-query ideal adversary: queries the MAC oracle on `[m₁]` and outputs
the fresh message `[m₁, m₂]` with fixed candidate tag `tag`. -/
@[expose] def secretPrefixMacSingleQueryAdversary {H B : Type} (m₁ m₂ : B) (tag : H) :
    SingleStageAdversary (fun _ : List B => H) (List B) H (MacForgery B H) where
  run := do
    let _ ← singleStageQueryG (GSpec := fun _ : List B => H) (AuxQuery := List B) (AuxResp := H)
      [m₁]
    pure (MacForgery.mk [m₁, m₂] tag)

/-- `secretPrefixMacSingleQueryAdversary m₁ m₂ tag` makes `1` MAC query and `0` direct
`F`-queries. -/
theorem secretPrefixMacSingleQueryAdversary_queryBounded {H B : Type} (m₁ m₂ : B) (tag : H) :
    (secretPrefixMacSingleQueryAdversary m₁ m₂ tag).QueryBounded 1 0 where
  game_le := by
    unfold secretPrefixMacSingleQueryAdversary singleStageQueryG
    exact ((ProbOracleComp.isCostBounded_query singleStageCountG (.inl [m₁])).bind
      fun _ => .pure (MacForgery.mk [m₁, m₂] tag) 0).mono (by simp)
  aux_le := by
    unfold secretPrefixMacSingleQueryAdversary singleStageQueryG
    exact ((ProbOracleComp.isCostBounded_query singleStageCountAux (.inl [m₁])).bind
      fun _ => .pure (MacForgery.mk [m₁, m₂] tag) 0).mono (by simp)

/-- In the ideal random-oracle world, `secretPrefixMacSingleQueryAdversary m₁ m₂ tag` succeeds
with exact probability `1 / |H|`. -/
theorem pr_secretPrefixMacGame_ideal_singleQuery {H B : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [Nonempty B] [DecidableEq B]
    (m₁ m₂ : B) (tag : H) :
    Pr[singleStageIdealGame secretPrefixMacGame (indiffLazyUniformRO (List B) H)
        (secretPrefixMacSingleQueryAdversary m₁ m₂ tag)] =
      1 / Fintype.card H := by
  have heq :
      singleStageIdealGame secretPrefixMacGame (indiffLazyUniformRO (List B) H)
        (secretPrefixMacSingleQueryAdversary m₁ m₂ tag) true =
        (Fintype.card H : ℝ≥0∞)⁻¹ := by
    rw [secretPrefixMac_ideal_eq]
    refine Probability.PMF.bind_apply_of_forall _ fun k => ?_
    dsimp only [secretPrefixMacSingleQueryAdversary, singleStageQueryG]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    simp only [withBadFlag_false, macStep1, macBaseHandler, macInitState,
      RandomOracle.answer_of_none (fun _ : List B => PMF.uniformOfFintype H) (fun _ => none)
        [m₁] rfl, ProbOracleComp.runWith_pure, pmf_norm, Function.comp_def]
    refine Probability.PMF.bind_apply_of_forall _ fun v₁ => ?_
    simp only [List.mem_singleton, List.cons.injEq, List.cons_ne_self, and_false, ↓reduceIte]
    have hnone : macCombineCache k (Function.update (fun _ => none) [m₁] (some v₁))
        (fun _ => none) [k, m₁, m₂] = none := by
      simp [macCombineCache, Function.update_of_ne]
    rw [RandomOracle.answer_decide_eq_true (fun _ : List B => PMF.uniformOfFintype H) _
        [k, m₁, m₂] tag hnone,
      PMF.uniformOfFintype_apply]
  change (singleStageIdealGame secretPrefixMacGame (indiffLazyUniformRO (List B) H)
    (secretPrefixMacSingleQueryAdversary m₁ m₂ tag) true).toReal = 1 / Fintype.card H
  rw [heq, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

end SecretPrefixMacIdeal

/-! ### Multi-Stage Separation: Isolated Two-Stage Prefix-Compression Game -/

/-- An isolated two-stage adversary interacting with an auxiliary oracle `AuxQuery → AuxResp`:
Stage 1 receives `In₁` and outputs a bounded state/advice `Advice`; Stage 2 receives
`(Advice, In₂)` without direct access to Stage 1's internal state or simulator state, and outputs
`Out`. Unlike the non-oracle computational `Cslib.Crypto.TwoStage` in
`CslibFrontier.Crypto.Computational.TwoStage`, both stages here are adaptive `ProbOracleComp`
programs querying a shared auxiliary oracle. -/
structure TwoStageAdversary (AuxQuery AuxResp In₁ Advice In₂ Out : Type) where
  /-- First-stage adaptive oracle program. -/
  stage1 : In₁ → ProbOracleComp (fun _ : AuxQuery => AuxResp) Advice
  /-- Second-stage adaptive oracle program isolated from Stage 1 except via `Advice`. -/
  stage2 : Advice → In₂ → ProbOracleComp (fun _ : AuxQuery => AuxResp) Out

/-- Query budget predicate for an isolated two-stage adversary: Stage 1 makes at most `q₁`
auxiliary oracle queries and Stage 2 makes at most `q₂` auxiliary oracle queries (ignoring private
coin draws). -/
structure TwoStageAdversary.QueryBounded {AuxQuery AuxResp In₁ Advice In₂ Out : Type}
    (A : TwoStageAdversary AuxQuery AuxResp In₁ Advice In₂ Out) (q₁ q₂ : ℕ) : Prop where
  /-- Query budget for Stage 1. -/
  stage1_le : ∀ x, ProbOracleComp.IsQueryBounded (A.stage1 x) q₁
  /-- Query budget for Stage 2. -/
  stage2_le : ∀ a y, ProbOracleComp.IsQueryBounded (A.stage2 a y) q₂

/-- Target nonempty payload message `List.ofFn xs ++ [z]` of length `L + 1`. -/
@[expose] def twoStageCompressionTarget {n L : ℕ} (xs : Fin L → BitString n) (z : BitString n) :
    {m : List (BitString n) // m ≠ []} :=
  ⟨List.ofFn xs ++ [z], by simp⟩

/-- Real-world execution of the two-stage prefix-compression game against `(C^P, P)`:
1. Sample a uniform `L`-block prefix `xs ← $ᵗ (Fin L → BitString n)`.
2. Stage 1 runs `A.stage1 xs` with oracle `P` and outputs a digest-sized advice `advice : H`.
3. Sample a fresh uniform final block `z ← $ᵗ (BitString n)`.
4. Stage 2 runs `A.stage2 advice z` with oracle `P` and outputs a candidate digest `d : H`.
5. Win iff `d = C^P(List.ofFn xs ++ [z])`. -/
noncomputable def twoStageCompressionRealGame {n : ℕ} {H PQuery PResp : Type}
    [DecidableEq H]
    (C : IndiffConstruction {m : List (BitString n) // m ≠ []} H PQuery PResp)
    (P : IndiffOracle PQuery PResp) (L : ℕ)
    (A : TwoStageAdversary PQuery PResp (Fin L → BitString n) H (BitString n) H) : Game :=
  P.init.bind fun p₀ =>
    (PMF.uniformOfFintype (Fin L → BitString n)).bind fun xs =>
      (ProbOracleComp.runWith P.answer (A.stage1 xs) p₀).bind fun (advice, p₁) =>
        (PMF.uniformOfFintype (BitString n)).bind fun z =>
          (ProbOracleComp.runWith P.answer (A.stage2 advice z) p₁).bind fun (d, p₂) =>
            ((OracleComp.interpret P.answer (C (twoStageCompressionTarget xs z))).run p₂).map
              fun (expected, _) => decide (d = expected)

/-- Ideal-world execution of the two-stage prefix-compression game against `F`:
Stage 1 and Stage 2 interact with the shared ideal oracle `F`, passing only `advice : H` across
the stage boundary. -/
noncomputable def twoStageCompressionIdealGame {n : ℕ} {H : Type}
    [DecidableEq H]
    (F : IndiffOracle {m : List (BitString n) // m ≠ []} H) (L : ℕ)
    (A' : TwoStageAdversary {m : List (BitString n) // m ≠ []} H
      (Fin L → BitString n) H (BitString n) H) : Game :=
  F.init.bind fun f₀ =>
    (PMF.uniformOfFintype (Fin L → BitString n)).bind fun xs =>
      (ProbOracleComp.runWith F.answer (A'.stage1 xs) f₀).bind fun (advice, f₁) =>
        (PMF.uniformOfFintype (BitString n)).bind fun z =>
          (ProbOracleComp.runWith F.answer (A'.stage2 advice z) f₁).bind fun (d, f₂) =>
            (F.answer (twoStageCompressionTarget xs z) f₂).map
              fun (expected, _) => decide (d = expected)

private theorem mdIter_isQueryBounded {H B : Type} (iv : H) (bs : List B) :
    (mdIter iv bs).IsQueryBounded bs.length := by
  induction bs generalizing iv with
  | nil => exact .pure iv 0
  | cons b bs ih =>
    refine ((IsCostBounded.query (iv, b)).bind fun h => ih h).mono ?_
    simp [Nat.add_comm]

private theorem stopBitEncode_append_singleton {n : ℕ} (xs : List (BitString n))
    (z : BitString n) :
    stopBitEncode (xs ++ [z]) =
      xs.map (Fin.snoc (α := fun _ => Bool) · false) ++
        [Fin.snoc (α := fun _ => Bool) z true] := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      simp only [List.cons_append, stopBitEncode, List.map_cons]
      exact congrArg (Fin.snoc (α := fun _ => Bool) a false :: ·) ih

/-- Explicit isolated `(L, 1)`-query two-stage adversary breaking prefix-free Merkle–Damgård
(`stopBitEncode`) in the two-stage prefix-compression game: Stage 1 computes the intermediate
chaining value over the `L` non-final blocks `xs` and sends it as `advice : H`; Stage 2 applies
one final compression step with `Fin.snoc z true`. -/
@[expose] def twoStageCompressionMDAdversary {n : ℕ} {H : Type} (iv : H) (L : ℕ) :
    TwoStageAdversary (H × BitString (n + 1)) H
      (Fin L → BitString n) H (BitString n) H where
  stage1 xs :=
    OracleComp.interpret (fun p => ProbOracleComp.query p)
      (mdIter iv ((List.ofFn xs).map (Fin.snoc (α := fun _ => Bool) · false)))
  stage2 advice z :=
    ProbOracleComp.query (spec := fun _ : H × BitString (n + 1) => H)
      (advice, Fin.snoc (α := fun _ => Bool) z true)

/-- `twoStageCompressionMDAdversary iv L` makes `L` compression queries in Stage 1 and `1`
compression query in Stage 2. -/
theorem twoStageCompressionMDAdversary_queryBounded {n : ℕ} {H : Type} (iv : H) (L : ℕ) :
    (twoStageCompressionMDAdversary (n := n) iv L).QueryBounded L 1 where
  stage1_le xs := by
    have h := (mdIter_isQueryBounded iv
      ((List.ofFn xs).map (Fin.snoc (α := fun _ => Bool) · false))).probOracleComp
    simpa [twoStageCompressionMDAdversary] using h
  stage2_le advice z :=
    ProbOracleComp.IsQueryBounded.query (advice, Fin.snoc (α := fun _ => Bool) z true)

/-- Under prefix-free Merkle–Damgård (`stopBitEncode`), `twoStageCompressionMDAdversary iv L`
wins `twoStageCompressionRealGame` with certainty (`PMF.pure true`). -/
theorem twoStageCompressionRealGame_prefixFreeMD_eq_pure_true {n : ℕ} {H : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] (iv : H) (L : ℕ) :
    twoStageCompressionRealGame
      (prefixFreeMDConstruction iv
        (fun m : {m : List (BitString n) // m ≠ []} => stopBitEncode m.val))
      (indiffEagerUniformFunc (H × BitString (n + 1)) H) L
      (twoStageCompressionMDAdversary iv L) = PMF.pure true := by
  unfold twoStageCompressionRealGame indiffEagerUniformFunc indiffEagerOracle
    prefixFreeMDConstruction twoStageCompressionMDAdversary twoStageCompressionTarget
  dsimp only
  have hreadOnly {α : Type} (f : H × BitString (n + 1) → H)
      (prog : ProbOracleComp (fun _ : H × BitString (n + 1) => H) α) :
      ProbOracleComp.runWith
        (fun p (impl : H × BitString (n + 1) → H) => PMF.pure (impl p, impl)) prog f =
        (OracleComp.interpret (sumHandler ProbComp.unifOracle (fun p => PMF.pure (f p))) prog).map
          (·, f) := by
    rw [ProbOracleComp.runWith_eq_run_interpret]
    simpa only [PMF.pure_map] using ProbOracleComp.run_interpret_readOnly
      (fun p (impl : H × BitString (n + 1) → H) => PMF.pure (impl p)) prog f
  have hreadOnlyC (f : H × BitString (n + 1) → H) (bs : List (BitString (n + 1))) :
      (OracleComp.interpret (m := StateT (H × BitString (n + 1) → H) PMF)
        (fun p (impl : H × BitString (n + 1) → H) => PMF.pure (impl p, impl))
        (mdIter iv bs)).run f =
        PMF.pure (mdEval f iv bs, f) := by
    have h := OracleComp.run_interpret_readOnly
      (fun p (impl : H × BitString (n + 1) → H) => PMF.pure (impl p)) (mdIter iv bs) f
    simpa only [PMF.monad_map_eq_map, PMF.pure_map, interpret_mdIter_pure] using h
  have hmdLift (f : H × BitString (n + 1) → H) (bs : List (BitString (n + 1))) :
      OracleComp.interpret (sumHandler ProbComp.unifOracle (fun p => PMF.pure (f p)))
        (OracleComp.interpret (fun p => ProbOracleComp.query p) (mdIter iv bs)) =
        PMF.pure (mdEval f iv bs) := by
    rw [OracleComp.interpret_interpret]
    have hq :
        (fun p => OracleComp.interpret
          (sumHandler ProbComp.unifOracle (fun p => PMF.pure (f p)))
          (ProbOracleComp.query p)) =
        (fun p => PMF.pure (f p)) := funext fun p => by simp [interp_norm]
    rw [hq, interpret_mdIter_pure]
  drop_uniform with f
  drop_uniform with xs
  rw [hreadOnly f, hmdLift f, PMF.pure_map, PMF.pure_bind]
  dsimp only
  drop_uniform with z
  rw [hreadOnly f]
  simp only [interp_norm, PMF.pure_map, PMF.pure_bind, hreadOnlyC,
    stopBitEncode_append_singleton, mdEval_concat, decide_true]

/-- Under prefix-free Merkle–Damgård (`stopBitEncode`), `twoStageCompressionMDAdversary iv L`
wins `twoStageCompressionRealGame` with probability `1`. -/
theorem pr_twoStageCompressionRealGame_prefixFreeMD_eq_one {n : ℕ} {H : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] (iv : H) (L : ℕ) :
    Pr[twoStageCompressionRealGame
        (prefixFreeMDConstruction iv
          (fun m : {m : List (BitString n) // m ≠ []} => stopBitEncode m.val))
        (indiffEagerUniformFunc (H × BitString (n + 1)) H) L
        (twoStageCompressionMDAdversary iv L)] = 1 := by
  rw [twoStageCompressionRealGame_prefixFreeMD_eq_pure_true]
  simp

section TwoStageIdealBound

private def twoStageHit {n L : ℕ} {H : Type}
    (xs : Fin L → BitString n) (z : BitString n)
    (tr : Transcript (fun _ : {m : List (BitString n) // m ≠ []} => H)) : Bool :=
  tr.any fun e => decide (e.1 = twoStageCompressionTarget xs z)

/-- **Ideal-RO security of the two-stage prefix-compression game**: against a lazy random oracle,
every isolated `(q₁, q₂)`-query two-stage adversary wins `twoStageCompressionIdealGame` with
probability at most `q₁ / 2^n + |H| * q₂ / (2^n)^L + 1 / |H|`. -/
theorem succProbability_twoStageCompressionIdealGame_le {n : ℕ} {H : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] (L q₁ q₂ : ℕ)
    (A' : TwoStageAdversary {m : List (BitString n) // m ≠ []} H
      (Fin L → BitString n) H (BitString n) H)
    (hA' : A'.QueryBounded q₁ q₂) :
    Pr[twoStageCompressionIdealGame
        (indiffLazyUniformRO {m : List (BitString n) // m ≠ []} H) L A'] ≤
      (q₁ : ℝ) / Fintype.card (BitString n) +
        (Fintype.card H : ℝ) * (q₂ : ℝ) / (Fintype.card (BitString n) : ℝ) ^ L +
        1 / Fintype.card H := by
  let ans := RandomOracle.answer (fun (_ : {m : List (BitString n) // m ≠ []}) =>
    PMF.uniformOfFintype H)
  let U₁ := PMF.uniformOfFintype (Fin L → BitString n)
  let U₂ := PMF.uniformOfFintype (BitString n)
  let run1 xs := ProbOracleComp.runWith (withTranscript ans) (A'.stage1 xs) (fun _ => none, [])
  let run2 a z c := ProbOracleComp.runWith (withTranscript ans) (A'.stage2 a z) (c, [])
  let p2 (xs : Fin L → BitString n) a c z :=
    (run2 a z c).map fun (_, (_, tr₂)) => twoStageHit xs z tr₂
  have henn :
      twoStageCompressionIdealGame (indiffLazyUniformRO _ H) L A' true ≤
        (q₁ : ℝ≥0∞) * (Fintype.card (BitString n) : ℝ≥0∞)⁻¹ +
          (Fintype.card H : ℝ≥0∞) *
            ((q₂ : ℝ≥0∞) * (Fintype.card (Fin L → BitString n) : ℝ≥0∞)⁻¹) +
          (Fintype.card H : ℝ≥0∞)⁻¹ := by
    unfold twoStageCompressionIdealGame indiffLazyUniformRO
    dsimp only
    rw [PMF.pure_bind]
    simp_rw [← ProbOracleComp.run_interpret_withTranscript
      (RandomOracle.answer (fun (_ : {m : List (BitString n) // m ≠ []}) =>
        PMF.uniformOfFintype H)) (A'.stage1 _) (fun _ => none) [], PMF.bind_map]
    refine (Probability.PMF.bind_apply_le_add_const_on_support U₁
      (g := fun xs => (run1 xs).bind fun (a₁, (c₁, tr₁)) => U₂.bind fun z =>
        if twoStageHit xs z tr₁ then PMF.pure true else p2 xs a₁ c₁ z)
      true fun xs _ =>
        Probability.PMF.bind_apply_le_add_const_on_support (run1 xs) true fun ⟨a₁, c₁, tr₁⟩ hm1 =>
          Probability.PMF.bind_apply_le_add_const_on_support U₂ true fun z _ => by
            dsimp only [Function.comp_def]
            split_ifs with h1
            · exact (PMF.coe_le_one _ _).trans (by simp)
            · exact RandomOracle.runWith_answer_predict_le _ (A'.stage2 a₁ z) id c₁ _ _
                (fun _ => by rw [PMF.uniformOfFintype_apply])
                (RandomOracle.answer_cache_none_of_not_mem_transcript _ (A'.stage1 xs) hm1 _ rfl
                  (by simpa only [twoStageHit, Bool.not_eq_true, List.any_eq_false,
                    decide_eq_true_eq] using h1))).trans (add_le_add ?_ le_rfl)
    refine (Probability.PMF.bind_apply_le_add_on_support U₁
      (g₁ := fun xs => (run1 xs).bind fun (_, (_, tr₁)) => U₂.map fun z => twoStageHit xs z tr₁)
      (g₂ := fun xs => (run1 xs).bind fun (a₁, (c₁, _)) => U₂.bind fun z => p2 xs a₁ c₁ z)
      true fun xs _ =>
        Probability.PMF.bind_apply_le_add_on_support (run1 xs) true fun ⟨a₁, c₁, tr₁⟩ _ =>
          Probability.PMF.bind_apply_le_add_on_support U₂ true fun z _ => by
            split_ifs with h1 <;> simp [h1]).trans (add_le_add ?_ ?_)
    · refine Probability.PMF.bind_apply_le_on_support U₁ fun xs _ =>
        Probability.PMF.bind_apply_le_on_support (run1 xs) fun ⟨_, _, tr₁⟩ hm1 => ?_
      rw [Probability.PMF.map_apply_eq_toOuterMeasure]
      refine Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_filterMap tr₁
        (fun e => some (e.1.val.getLast e.1.property)) (fun _ => 1) _ q₁ (fun z hz => ?_)
        (fun _ _ _ _ => le_rfl) (by simpa using (hA'.stage1_le xs).length_transcript_le _ hm1)
      simp only [Set.mem_ofPred_eq, twoStageHit, List.any_eq_true, decide_eq_true_eq] at hz
      obtain ⟨e, he, hEq⟩ := hz
      exact ⟨e, he, by simp [congrArg Subtype.val hEq, twoStageCompressionTarget]⟩
    · calc _ ≤ ∑ a : H, (U₁.bind fun xs =>
              (run1 xs).bind fun (_, (c₁, _)) => U₂.bind fun z => p2 xs a c₁ z) true := by
            simp only [PMF.bind_apply, ← Finset.mul_sum,
              ← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
            refine tsum_le_tsum fun xs => mul_le_mul_of_nonneg_left
              (tsum_le_tsum fun ⟨a₁, c₁, _⟩ => mul_le_mul_of_nonneg_left
                (tsum_le_tsum fun z => mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (f := fun a : H => p2 xs a c₁ z true)
                    (fun _ _ => zero_le) (Finset.mem_univ a₁)) zero_le) zero_le) zero_le
        _ ≤ ∑ _a : H, (q₂ : ℝ≥0∞) * (Fintype.card (Fin L → BitString n) : ℝ≥0∞)⁻¹ :=
            Finset.sum_le_sum fun a _ => ?_
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hdrop xs z : ((run1 xs).bind fun (_, (c₁, _)) => p2 xs a c₁ z) =
          p2 xs a (fun _ => none) z := by
        have h := congrArg (PMF.map fun (_, tr) => twoStageHit xs z tr)
          (RandomOracle.runWith_answer_discard_prefix_withTranscript
            (fun _ => PMF.uniformOfFintype H) (A'.stage1 xs) (A'.stage2 a z) (fun _ => none) [])
        rw [← ProbOracleComp.run_interpret_withTranscript _ (A'.stage1 xs) (fun _ => none) [],
          PMF.bind_map, PMF.map_bind] at h
        simpa only [run1, run2, p2, ans, PMF.map_comp, Function.comp_def] using h
      simp_rw [PMF.bind_comm (run1 _), hdrop]
      rw [PMF.bind_comm]
      refine Probability.PMF.bind_apply_le_on_support U₂ fun z _ =>
        Probability.PMF.bind_uniformOfFintype_map_true_le (run2 a z (fun _ => none))
          (fun xs (_, (_, tr₂)) => twoStageHit xs z tr₂) _ fun ⟨_, _, tr₂⟩ hm2 => ?_
      refine Probability.PMF.toOuterMeasure_uniformOfFintype_le_of_filterMap tr₂
        (fun e => if h : e.1.val.dropLast.length = L then
          some (fun i => e.1.val.dropLast[i.val]'(by omega)) else none)
        (fun _ => 1) _ q₂ (fun xs hxs => ?_) (fun _ _ _ _ => le_rfl)
        (by simpa using (hA'.stage2_le a z).length_transcript_le _ hm2)
      simp only [Set.mem_ofPred_eq, twoStageHit, List.any_eq_true, decide_eq_true_eq] at hxs
      obtain ⟨e, he, hEq⟩ := hxs
      have hpref : e.1.val.dropLast = List.ofFn xs := by
        simp [congrArg Subtype.val hEq, twoStageCompressionTarget]
      exact ⟨e, he, by simp [hpref]⟩
  have hB : (Fintype.card (BitString n) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hBL : (Fintype.card (Fin L → BitString n) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hH : (Fintype.card H : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ennreal_to_real at henn
  rw [show (Fintype.card (Fin L → BitString n) : ℝ) = (Fintype.card (BitString n) : ℝ) ^ L by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]] at henn
  simpa only [div_eq_mul_inv, one_div, mul_assoc, one_mul] using henn

end TwoStageIdealBound

/-- **Multi-stage separation against indifferentiable prefix-free Merkle–Damgård**:
even though `prefixFreeMDConstruction iv stopBitEncode` is indifferentiable from a random oracle
with simulator `simPrefixFreeMD iv stopBitDecode` (`QueryBounded 1`) and single-stage error
`((qH * maxLen + qF)²) / |H|`:
1. the explicit `(L, 1)`-query isolated two-stage adversary `twoStageCompressionMDAdversary iv L`
   wins `twoStageCompressionRealGame` with probability `1`;
2. every `(q₁, q₂)`-query isolated two-stage ideal adversary wins `twoStageCompressionIdealGame`
   with probability at most `q₁ / 2^n + |H| * q₂ / (2^n)^L + 1 / |H|`.

Whenever `q₁ / 2^n + |H| * q₂ / (2^n)^L + 1 / |H| + Q² / |H| < 1`, no isolated two-stage ideal
adversary with budget `(q₁, q₂)` can emulate the real-world `(L, 1)`-query adversary within the
single-stage indifferentiability error bound `Q² / |H|`. -/
theorem multiStage_composition_separation {n : ℕ} {H : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] (iv : H) (L q₁ q₂ qH maxLen qF : ℕ) :
    ((simPrefixFreeMD iv (stopBitDecode (n := n))).QueryBounded 1 ∧
      ∀ D : IndiffDistinguisher {m : List (BitString n) // m ≠ []} H
        (H × BitString (n + 1)) H,
        D.CostBounded mdIndiffCountH qH →
        ProbOracleComp.QueriesSatisfy (mdIndiffPayloadLenLe maxLen) D →
        D.CostBounded mdIndiffCountP qF →
        indiffAdvantage
          (prefixFreeMDConstruction iv
            (fun m : {m : List (BitString n) // m ≠ []} => stopBitEncode m.val))
          (indiffEagerUniformFunc (H × BitString (n + 1)) H)
          (indiffLazyUniformRO {m : List (BitString n) // m ≠ []} H)
          (simPrefixFreeMD iv stopBitDecode) D ≤
          ((qH * maxLen + qF : ℕ) : ℝ) ^ 2 / Fintype.card H) ∧
    ((twoStageCompressionMDAdversary (n := n) iv L).QueryBounded L 1 ∧
      Pr[twoStageCompressionRealGame
          (prefixFreeMDConstruction iv
            (fun m : {m : List (BitString n) // m ≠ []} => stopBitEncode m.val))
          (indiffEagerUniformFunc (H × BitString (n + 1)) H) L
          (twoStageCompressionMDAdversary iv L)] = 1) ∧
    (∀ A' : TwoStageAdversary {m : List (BitString n) // m ≠ []} H
        (Fin L → BitString n) H (BitString n) H,
      A'.QueryBounded q₁ q₂ →
      Pr[twoStageCompressionIdealGame
          (indiffLazyUniformRO {m : List (BitString n) // m ≠ []} H) L A'] ≤
        (q₁ : ℝ) / Fintype.card (BitString n) +
          (Fintype.card H : ℝ) * (q₂ : ℝ) / (Fintype.card (BitString n) : ℝ) ^ L +
          1 / Fintype.card H) :=
  ⟨⟨simPrefixFreeMD_queryBounded iv stopBitDecode,
    fun D hH hLen hF =>
      indiffAdvantage_prefixFreeMD_stopBitEncode_le iv D qH maxLen qF hH hLen hF⟩,
    ⟨twoStageCompressionMDAdversary_queryBounded iv L,
      pr_twoStageCompressionRealGame_prefixFreeMD_eq_one iv L⟩,
    fun A' hA' => succProbability_twoStageCompressionIdealGame_le L q₁ q₂ A' hA'⟩

/-! ### Concrete numeric separation regime checks -/

/-- Plain Merkle–Damgård secret-prefix MAC separation (`H = B = BitString 8`): real length-extension
forgery probability is `1`, ideal single-query probability is `1 / 256` (universal `1`-RO-query
bound `≤ 1 / 128`), and real-vs-ideal advantage is `255 / 256 ≥ 1 / 2`. -/
private example :
    (secretPrefixMacLenExtAdversary (H := BitString 8)
      (0 : BitString 8) (1 : BitString 8)).QueryBounded 1 1 ∧
    Pr[singleStageRealGame (secretPrefixMacGame (H := BitString 8) (B := BitString 8))
        (mdIter (0 : BitString 8))
        (indiffEagerUniformFunc (BitString 8 × BitString 8) (BitString 8))
        (secretPrefixMacLenExtAdversary (0 : BitString 8) (1 : BitString 8))] = 1 ∧
    Pr[singleStageIdealGame (secretPrefixMacGame (H := BitString 8) (B := BitString 8))
        (indiffLazyUniformRO (List (BitString 8)) (BitString 8))
        (secretPrefixMacSingleQueryAdversary (0 : BitString 8) (1 : BitString 8)
          (0 : BitString 8))] = 1 / 256 ∧
    (∀ A' : SingleStageAdversary (fun _ : List (BitString 8) => BitString 8)
        (List (BitString 8)) (BitString 8) (MacForgery (BitString 8) (BitString 8)),
      IsCostBounded (Sum.elim (fun _ => 0) singleStageCountAux) A'.run 1 →
      Pr[singleStageIdealGame (secretPrefixMacGame (H := BitString 8) (B := BitString 8))
          (indiffLazyUniformRO (List (BitString 8)) (BitString 8)) A'] ≤ 1 / 128) ∧
    (Game.advantage
      (singleStageRealGame (secretPrefixMacGame (H := BitString 8) (B := BitString 8))
        (mdIter (0 : BitString 8))
        (indiffEagerUniformFunc (BitString 8 × BitString 8) (BitString 8))
        (secretPrefixMacLenExtAdversary (0 : BitString 8) (1 : BitString 8)))
      (singleStageIdealGame (secretPrefixMacGame (H := BitString 8) (B := BitString 8))
        (indiffLazyUniformRO (List (BitString 8)) (BitString 8))
        (secretPrefixMacSingleQueryAdversary (0 : BitString 8) (1 : BitString 8)
          (0 : BitString 8))) : ℝ) = 255 / 256 := by
  have hreal := pr_secretPrefixMacGame_mdIter_eq_one (H := BitString 8) (B := BitString 8) 0 0 1
  have hideal :=
    pr_secretPrefixMacGame_ideal_singleQuery (H := BitString 8) (B := BitString 8) 0 1 0
  rw [BitString.card] at hideal
  norm_num at hideal
  refine ⟨secretPrefixMacLenExtAdversary_queryBounded 0 1, hreal, hideal, fun A' hA' => ?_, ?_⟩
  · have h := succProbability_secretPrefixMacGame_ideal_le A' 1 hA'
    rw [BitString.card] at h
    norm_num at h
    linarith
  · rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hreal, hideal]
    norm_num

/-- Multi-stage separation regime (`n = 7`, `H = BitString 8`, `L = 2`, `q₁ = 2`, `q₂ = 1`,
`Q = 6`): indifferentiability error `≤ 9 / 64`, real win `= 1`, universal ideal two-stage bound
`≤ 9 / 256`, with `9 / 256 + 9 / 64 = 45 / 256 < 1`. -/
private example :
    (∀ D : IndiffDistinguisher {m : List (BitString 7) // m ≠ []} (BitString 8)
        (BitString 8 × BitString 8) (BitString 8),
      D.CostBounded mdIndiffCountH 1 →
      ProbOracleComp.QueriesSatisfy (mdIndiffPayloadLenLe 3) D →
      D.CostBounded mdIndiffCountP 3 →
      indiffAdvantage
        (prefixFreeMDConstruction (0 : BitString 8)
          (fun m : {m : List (BitString 7) // m ≠ []} => stopBitEncode m.val))
        (indiffEagerUniformFunc (BitString 8 × BitString 8) (BitString 8))
        (indiffLazyUniformRO {m : List (BitString 7) // m ≠ []} (BitString 8))
        (simPrefixFreeMD (0 : BitString 8) stopBitDecode) D ≤ 9 / 64) ∧
    Pr[twoStageCompressionRealGame
        (prefixFreeMDConstruction (0 : BitString 8)
          (fun m : {m : List (BitString 7) // m ≠ []} => stopBitEncode m.val))
        (indiffEagerUniformFunc (BitString 8 × BitString 8) (BitString 8)) 2
        (twoStageCompressionMDAdversary (0 : BitString 8) 2)] = 1 ∧
    (∀ A' : TwoStageAdversary {m : List (BitString 7) // m ≠ []} (BitString 8)
        (Fin 2 → BitString 7) (BitString 8) (BitString 7) (BitString 8),
      A'.QueryBounded 2 1 →
      Pr[twoStageCompressionIdealGame
          (indiffLazyUniformRO {m : List (BitString 7) // m ≠ []} (BitString 8)) 2 A'] ≤
        9 / 256) ∧
    ((9 : ℝ) / 256 + 9 / 64 < 1) := by
  obtain ⟨⟨_, hind⟩, ⟨_, hreal⟩, hideal⟩ :=
    multiStage_composition_separation (n := 7) (H := BitString 8) 0 2 2 1 1 3 3
  refine ⟨fun D hH hLen hF => ?_, hreal, fun A' hA' => ?_, by norm_num⟩
  · have h := hind D hH hLen hF
    rw [BitString.card] at h
    norm_num at h
    exact h
  · have h := hideal A' hA'
    rw [BitString.card, BitString.card] at h
    norm_num at h
    exact h

end Cslib.Crypto
