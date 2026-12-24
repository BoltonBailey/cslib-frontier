/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.SaltedPrograms
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible

/-!
# Asymptotic ROM EUF-CMA security for salted hash-and-sign trapdoor signatures

Establishes exact `PMF` correspondence between `wordSaltedScheme` games/reductions and
their typed counterparts in `CslibFrontier/Crypto/Protocols/UOV/HashAndSign.lean`,
yielding `wordSaltedScheme_eufCma_of_wordPreimageSimulatable` for strict (oracle-)PPT
word reductions and forgers over a generic `WordTrapdoorPreimageSystem` (no concrete UOV
instance supplied). As in `Basic.lean`, `wordSaltedScheme` itself retains an idealized,
non-PPT `wordInvTable` (`PMF.pi`) in `SignCoins` with no retry on `none`.

## Implementation notes

* `saltedBadHandler` and `saltedAdaptStep` translate raw word-level signing and hash queries
  from `ROMSignature.savedWordReplay` into typed `SaltedTypedOracle` queries over
  `(List Bool × BitString (saltLen n))`, simulating malformed hash queries locally via a
  lazy uniform cache.
* `saltedPSDistinguisherWord` and `saltedInverterWord` directly wrap `saltedPSDistinguisher`
  and `saltedInverter` at `sys.toTyped n`, so `eval_saltedPSDistinguisher_of_oracle` and
  `eval_wordTargetGame_saltedInverterWord_eq` reduce to unclipping `BoundedWord bound`
  preimages on identical salted oracle states.
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- Typed salted output decoder mapping a forged word `(mStar, sigWord)` to
`(mStar, rStar, xOpt)`. -/
private noncomputable def wordSaltedDecodeSig (sLen bound : ℕ)
    (msig : List Bool × List Bool) :
    List Bool × (BitString sLen × Option (BoundedWord bound)) :=
  let d := decodeSaltedSig sLen msig.2
  (msig.1, d.1, clipPreimageWord bound d.2)

/-- Typed-domain adapter mapping a saved-coin word forger `A` against `wordSaltedScheme` to a
probabilistic `ForgerSpec` adversary against `saltedScheme (toBoundedTyped sys n bound)
(BitString (saltLen n))`, routing well-formed hash queries to the external RO and simulating
malformed hash queries locally via lazy sampling. -/
private noncomputable def wordSaltedProbForgerToTyped (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (n bound : ℕ)
    (A : ROMSignature.Forger (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString (sys.targetLen n)))
    (coinSampler : ProbComp A.Coins) :
    List Bool → ProbOracleComp
      (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
        (BitString (saltLen n) × Option (BoundedWord bound)) (BitString (sys.targetLen n)))
      (List Bool × (BitString (saltLen n) × Option (BoundedWord bound))) :=
  fun pk => do
    let coins ← ProbOracleComp.sample coinSampler
    let res ← StateT.run
      (OracleComp.interpret (saltedBadHandler (Option.map Subtype.val) sys saltLen n)
        (A.forge pk coins)) []
    pure (wordSaltedDecodeSig (saltLen n) bound res.1)

private theorem wordSaltedProbForgerToTyped_callBounded (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (n bound : ℕ)
    (A : ROMSignature.Forger (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString (sys.targetLen n)))
    (coinSampler : ProbComp A.Coins) {q_S q_H : ℕ}
    (hA : A.CallBounded q_S q_H) :
    ProbForgerCallBounded (wordSaltedProbForgerToTyped sys saltLen n bound A coinSampler)
      q_S (dyadicSize q_H - 1) := by
  have hle : q_H ≤ dyadicSize q_H - 1 := Nat.le_sub_one_of_lt (lt_dyadicSize q_H)
  intro pk
  have hrun (b : ℕ) (costW : List Bool ⊕ List Bool → ℕ)
      (costS : List Bool ⊕ (List Bool × BitString (saltLen n)) → ℕ)
      (hcb : ∀ coins, OracleComp.IsCostBounded costW (A.forge pk coins) b)
      (hinl : ∀ m, costS (Sum.inl m) ≤ costW (Sum.inl m))
      (hinr : ∀ w mr, parseSaltedQuery? (saltLen n) w = some mr →
        costS (Sum.inr mr) ≤ costW (Sum.inr w)) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) costS)
        (wordSaltedProbForgerToTyped sys saltLen n bound A coinSampler pk) b := by
    dsimp only [wordSaltedProbForgerToTyped]
    simpa only [Nat.zero_add, Nat.add_zero, ProbOracleComp.sample_eq_liftLeft] using
      (OracleComp.IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl) coinSampler).bind
        fun coins =>
          (OracleComp.IsCostBounded.run_interpret (fun q st => by
            cases q with
            | inl m =>
              exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl m))).bind
                fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simpa using hinl m)
            | inr w =>
              dsimp only [saltedBadHandler, StateT.run]
              cases hq : parseSaltedQuery? (saltLen n) w with
              | some mr =>
                exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inr mr))).bind
                  fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simpa using hinr w mr hq)
              | none =>
                cases st.lookup w with
                | some _ => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
                | none =>
                  simpa only [ProbOracleComp.sample_eq_liftLeft] using
                    ((OracleComp.IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl)
                      _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _))
            (hcb coins) []).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  exact ⟨hrun q_S ROMSignature.signingCost ROMSignature.signingCost
      (fun coins => (hA pk coins).1) (fun _ => le_rfl) (fun _ _ _ => le_rfl),
    (hrun q_H ROMSignature.hashCost ROMSignature.hashCost
      (fun coins => (hA pk coins).2) (fun _ => le_rfl) (fun _ _ _ => le_rfl)).mono hle⟩

/-! ### Partitioning word random-oracle caches into well-formed and malformed queries -/

private theorem run_oracle_splitSaltedCache_good (sLen tLen : ℕ)
    (cW : List (List Bool × BitString tLen)) (m : List Bool) (r : BitString sLen) :
    ((ROMSignature.oracle (BitString tLen)
        (encProd encBits encBits (m, encBitString sLen r))).run cW).map
      (fun (y, cW') => (y, splitSaltedCacheWith sLen id cW')) =
    ((ROMSignature.oracle (BitString tLen) (m, r)).run
      (splitSaltedCacheWith sLen id cW).1).map
      (fun (y, cT') => (y, (cT', (splitSaltedCacheWith sLen id cW).2))) := by
  have hlu := lookup_splitSaltedCacheWith_good sLen id cW m r
  simp only [Option.map_id] at hlu
  have hbeqW := List.lookup_beq_congr (@instBEqOfDecidableEq (List Bool) inferInstance)
    inferInstance (encProd encBits encBits (m, encBitString sLen r)) cW
  have hbeqP := List.lookup_beq_congr (@instBEqOfDecidableEq _ instDecidableEqProd)
    instBEqProd (m, r) (splitSaltedCacheWith sLen id cW).1
  cases hq : cW.lookup (encProd encBits encBits (m, encBitString sLen r)) with
  | some y =>
    rw [ROMSignature.run_oracle_of_lookup_eq_some (hbeqW.trans hq),
      ROMSignature.run_oracle_of_lookup_eq_some (hbeqP.trans (hlu.trans hq)),
      PMF.pure_map, PMF.pure_map]
  | none =>
    rw [ROMSignature.run_oracle_of_lookup_eq_none (hbeqW.trans hq),
      ROMSignature.run_oracle_of_lookup_eq_none (hbeqP.trans (hlu.trans hq))]
    simp only [pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
    simp only [splitSaltedCacheWith_cons_some sLen id (parseSaltedQuery?_encProd sLen m r), id_eq]

private theorem run_oracle_splitSaltedCache_bad (sLen tLen : ℕ)
    (cW : List (List Bool × BitString tLen)) {w : List Bool}
    (hw : parseSaltedQuery? sLen w = none) :
    ((ROMSignature.oracle (BitString tLen) w).run cW).map
      (fun (y, cW') => (y, splitSaltedCacheWith sLen id cW')) =
    match (splitSaltedCacheWith sLen id cW).2.lookup w with
    | some y => PMF.pure (y, splitSaltedCacheWith sLen id cW)
    | none => (PMF.uniformOfFintype (BitString tLen)).map fun y =>
        (y, ((splitSaltedCacheWith sLen id cW).1,
          (w, y) :: (splitSaltedCacheWith sLen id cW).2)) := by
  have hlu := lookup_splitSaltedCacheWith_bad sLen id cW hw
  simp only [Option.map_id, id_eq] at hlu
  have hbeqW := List.lookup_beq_congr (@instBEqOfDecidableEq (List Bool) inferInstance)
    inferInstance w cW
  cases hq : cW.lookup w with
  | some y =>
    rw [hlu, hq, ROMSignature.run_oracle_of_lookup_eq_some (hbeqW.trans hq), PMF.pure_map]
  | none =>
    rw [hlu, hq, ROMSignature.run_oracle_of_lookup_eq_none (hbeqW.trans hq)]
    simp only [pmf_norm, ← PMF.bind_pure_comp]
    refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
    simp [splitSaltedCacheWith_cons_none sLen id hw]

/-! ### Adapted salted step and EUF-CMA world-game bridge -/

/-- Typed salted `ForgerSpec` oracle with state `State` over bounded preimages. -/
private abbrev SaltedTypedOracle (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (n bound : ℕ) (State : Type) :=
  (q : List Bool ⊕ (List Bool × BitString (saltLen n))) → StateT State PMF
    (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
      (BitString (saltLen n) × Option (BoundedWord bound)) (BitString (sys.targetLen n)) q)

section AdaptStep

variable (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ) (n bound : ℕ)

private theorem eufCmaGame_wordSaltedScheme_eq_worldGame (hboundInv : sysInvBound sys n ≤ bound)
    (A : ROMSignature.Forger (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString (sys.targetLen n)))
    (coinSampler : ProbComp A.Coins) (hcoins : A.coins = ProbComp.eval coinSampler)
    (hforgeBound : ∀ (keys : List Bool × List Bool) (coins : A.Coins)
      (State : Type)
      (oracle : (q : List Bool ⊕ List Bool) → StateT State PMF
        (ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool)
          (BitString (sys.targetLen n)) q))
      (s s' : State) (res : List Bool × List Bool),
      keys ∈ (ProbComp.eval (sys.keyGen n)).support →
      coins ∈ (ProbComp.eval coinSampler).support →
      (res, s') ∈ (OracleComp.runWith oracle (A.forge keys.1 coins) s).support →
      ∀ x, (decodeSaltedSig (saltLen n) res.2).2 = some x → x.length ≤ bound) :
    ROMSignature.eufCmaGame (wordSaltedScheme sys saltLen n) A =
      ROMSignature.worldGame
        (saltedScheme (toBoundedTyped sys n bound) (BitString (saltLen n)))
        (wordSaltedProbForgerToTyped sys saltLen n bound A coinSampler) eufCmaAccept := by
  -- Peel key generation and rewrite the typed world evaluation via `ProbOracleComp.runWith`.
  unfold ROMSignature.eufCmaGame ROMSignature.worldGame
  change ((ProbComp.eval (sys.keyGen n)).bind _) = ((ProbComp.eval (sys.keyGen n)).bind _)
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  let typedScheme :=
    saltedScheme (M := List Bool) (toBoundedTyped sys n bound) (BitString (saltLen n))
  rw [hcoins, eval_world_eufCmaAccept]
  dsimp only [wordSaltedProbForgerToTyped]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  -- Bisimulate the word and adapted typed handlers across the partitioned RO cache.
  let innerL := ROMSignature.handler (wordSaltedScheme sys saltLen n) sk
  let badHandler :=
    saltedBadHandler (Preimage := BoundedWord bound) (Option.map Subtype.val) sys saltLen n
  let midR : SaltedTypedOracle sys saltLen n bound _ := ROMSignature.handler typedScheme sk
  let innerR (q : List Bool ⊕ List Bool)
      (s : (List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) ×
        List (List Bool)) × List (List Bool × BitString (sys.targetLen n))) :=
    (ProbOracleComp.runWith midR ((badHandler q).run s.2) s.1).map fun ((a, b), c) => (a, c, b)
  let repState (s : List (List Bool × BitString (sys.targetLen n)) × List (List Bool)) :=
    let sp := splitSaltedCacheWith (saltLen n) id s.1
    ((sp.1, s.2), sp.2)
  have hstep :
      ∀ q s, (innerL q s).map (fun (a, s') => (a, repState s')) = innerR q (repState s) := by
    rintro (m | w) ⟨cW, signed⟩
    · dsimp only [innerL, innerR, badHandler, saltedBadHandler, midR, typedScheme, StateT.run]
      simp only [runWith_norm]
      simp only [ROMSignature.handler, wordSaltedScheme, saltedScheme, interp_norm, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
      rw [← wordInvTable_eq_map sys n bound hboundInv hkeys, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun fT _ => ?_
      have hor := congrArg (PMF.map fun (y, sp) =>
          let sigW := encProd encBits (encSilentOption encBits)
            (encBitString (saltLen n) r, (fT y).map Subtype.val)
          (sigW, ((sp.1, m :: signed), sp.2)))
        (run_oracle_splitSaltedCache_good (saltLen n) (sys.targetLen n) cW m r)
      simpa only [PMF.map, pmf_norm, repState] using hor
    · have hinrL :
          innerL (Sum.inr w) (cW, signed) =
            ((ROMSignature.oracle (BitString (sys.targetLen n)) w).run cW).map
              fun (y, cW') => (y, (cW', signed)) := by
        simp only [innerL, ROMSignature.handler, StateT.run, PMF.map, pmf_norm]
      rw [hinrL]
      cases hq : parseSaltedQuery? (saltLen n) w with
      | some mr =>
        have hw := (parseSaltedQuery?_eq_some_iff (saltLen n) w mr.1 mr.2).mp hq
        have hor := congrArg (PMF.map fun (y, sp) => (y, ((sp.1, signed), sp.2)))
          (run_oracle_splitSaltedCache_good (saltLen n) (sys.targetLen n) cW mr.1 mr.2)
        rw [← hw] at hor
        dsimp only [innerR, badHandler, saltedBadHandler, midR, StateT.run, repState]
        simp only [hq, ROMSignature.handler, runWith_norm, pmf_norm]
        simpa only [StateT.run, pmf_norm, ← PMF.bind_pure_comp] using hor
      | none =>
        have hor := congrArg (PMF.map fun (y, sp) => (y, ((sp.1, signed), sp.2)))
          (run_oracle_splitSaltedCache_bad (saltLen n) (sys.targetLen n) cW hq)
        dsimp only [innerR, badHandler, StateT.run] at hor ⊢
        simp only [saltedBadHandler, hq, repState]
        cases hlook : (splitSaltedCacheWith (saltLen n) id cW).2.lookup w with
        | some y => simpa [hlook, runWith_norm, pmf_norm, repState] using hor
        | none =>
          simpa only [hlook, runWith_norm, pmf_norm, ProbComp.eval_uniform, ← PMF.bind_pure_comp,
            repState] using hor
  -- Lift the bisimulation to the full forger run and match final verification via `hforgeBound`.
  have hrun := OracleComp.run_interpret_map_state innerL innerR repState hstep
    (A.forge pk coins) ([], [])
  simp only [← OracleComp.runWith_eq_run_interpret, repState, splitSaltedCacheWith_nil] at hrun
  rw [Function.comp_apply,
    ProbOracleComp.runWith_run_interpret_post_map (mid := midR) (adapt := badHandler),
    ← OracleComp.runWith_eq_run_interpret, ← hrun, PMF.bind_map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨msig, cW, signed⟩ hsup => ?_
  have hclip := clipPreimageWord_map_val_eq bound
    (hforgeBound ⟨pk, sk⟩ coins _ innerL ([], []) (cW, signed) msig hkeys hcoinsSup hsup)
  dsimp only [wordSaltedScheme, typedScheme, saltedScheme, wordSaltedDecodeSig]
  simp only [interp_norm, pmf_norm]
  have hor := congrArg (PMF.map fun (y, _) =>
      sys.wordCheck n pk (encBitString (sys.targetLen n) y)
        (decodeSaltedSig (saltLen n) msig.2).2 &&
      !@List.contains _ (@instBEqOfDecidableEq (List Bool) inferInstance) signed msig.1)
    (run_oracle_splitSaltedCache_good (saltLen n) (sys.targetLen n) cW msig.1
      (decodeSaltedSig (saltLen n) msig.2).1)
  rw [PMF.map_comp, PMF.map_comp] at hor
  simpa only [← PMF.bind_pure_comp, pmf_norm, toBoundedTyped_check_eq, hclip] using hor

end AdaptStep

/-! ### Saved-coin replay bisimulations for salted `PS` and `INV` -/

/-- Every forged salted signature word of the saved-coin replay of `machine`, run against any
stateful oracle on an honest public key and full-length coin tape, decodes to a preimage of length
at most `bound`. -/
private def SaltedForgeBound (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ)
    (n bound keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool) : Prop :=
  ∀ (pk coins : List Bool) (State : Type)
    (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
    (res : List Bool × List Bool),
    (∃ sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support) →
    coins.length = savedCoinBudget c d keyC keyD n →
    (res, s') ∈ (OracleComp.runWith oracle
      (ROMSignature.savedWordReplay machine (fun op w => OracleComp.query (op, w))
        c d keyC keyD (n, pk, coins)) s).support →
    ∀ x, (decodeSaltedSig (saltLen n) res.2).2 = some x → x.length ≤ bound

section SavedCoinReplay

variable (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ) (n bound keyC keyD c d k : ℕ)
  (Control : Type) (machine : Turing.MultiTapePTM k Bool Control Bool)

/-- Peels the forger coins off the typed salted adapter of `savedCoinForger` and runs the raw-call
replay against `saltedAdaptStep`. -/
private theorem runWith_saltedAdapt_savedCoinForger_eq (pk : List Bool) {State : Type}
    (midR : SaltedTypedOracle sys saltLen n bound State) (s : State) :
    ProbOracleComp.runWith midR
      (wordSaltedProbForgerToTyped sys saltLen n bound
        (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n)) c d keyC keyD n)
        (BitString.sampleList (savedCoinBudget c d keyC keyD n)) pk) s =
      (ProbComp.eval (BitString.sampleList (savedCoinBudget c d keyC keyD n))).bind fun coins =>
        (OracleComp.runWith (saltedAdaptStep (Option.map Subtype.val) sys saltLen n midR)
          (ROMSignature.savedWordReplay machine
            (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
            c d keyC keyD (n, pk, coins)) (s, [])).map
          fun (res, st, _) => (wordSaltedDecodeSig (saltLen n) bound res, st) := by
  unfold wordSaltedProbForgerToTyped
  dsimp only [ROMSignature.savedCoinForger]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun coins => ?_)
  rw [Function.comp_apply,
    ROMSignature.savedWordReplay_eq_interpret (query := ROMSignature.wordQuery _),
    OracleComp.interpret_interpret]
  exact ProbOracleComp.runWith_run_interpret_post_map midR _ _
    (wordSaltedDecodeSig (saltLen n) bound) s []

/-- Equate `saltedAdaptStep id` and `saltedAdaptStep (Option.map Subtype.val)` when their signing
and well-formed hash steps agree pointwise (malformed hash queries are identical automatically). -/
private theorem saltedAdaptStep_congr {State : Type}
    (midL : (q : List Bool ⊕ (List Bool × BitString (saltLen n))) → StateT State PMF
      (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
        (BitString (saltLen n) × Option (List Bool)) (BitString (sys.targetLen n)) q))
    (midR : SaltedTypedOracle sys saltLen n bound State)
    (hSign : ∀ w st (badCache : List (List Bool × BitString (sys.targetLen n))),
      (midL (.inl w) st).map (fun (rx, st') =>
        (encProd encBits (encSilentOption encBits) (encBitString (saltLen n) rx.1, rx.2),
          (st', badCache))) =
        (midR (.inl w) st).map (fun (rx, st') =>
          (encProd encBits (encSilentOption encBits)
              (encBitString (saltLen n) rx.1, rx.2.map Subtype.val),
            (st', badCache))))
    (hHash : ∀ mr st (badCache : List (List Bool × BitString (sys.targetLen n))),
      (midL (.inr mr) st).map
          (fun (y, st') => (encBitString (sys.targetLen n) y, (st', badCache))) =
        (midR (.inr mr) st).map
          (fun (y, st') => (encBitString (sys.targetLen n) y, (st', badCache)))) :
    saltedAdaptStep id sys saltLen n midL =
      saltedAdaptStep (Option.map Subtype.val) sys saltLen n midR := by
  funext ⟨b, w⟩ ⟨st, badCache⟩
  cases b with
  | false =>
    rw [saltedAdaptStep_false, saltedAdaptStep_false]
    exact hSign w st badCache
  | true =>
    cases hq : parseSaltedQuery? (saltLen n) w with
    | some mr =>
      rw [saltedAdaptStep_true_some id sys saltLen n midL hq,
        saltedAdaptStep_true_some (Option.map Subtype.val) sys saltLen n midR hq]
      exact hHash mr st badCache
    | none =>
      rw [saltedAdaptStep_true_none id sys saltLen n midL hq,
        saltedAdaptStep_true_none (Option.map Subtype.val) sys saltLen n midR hq]

private theorem eval_saltedPSDistinguisher_of_oracle (psBound : ℕ → ℕ)
    (hforgeBound : SaltedForgeBound sys saltLen n bound keyC keyD c d k Control machine)
    (pk : List Bool) (hpk : ∃ sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support)
    (O_w : ProbComp (List Bool))
    (O_t : Unit → ProbComp (BitString (sys.targetLen n) × Option (BoundedWord bound)))
    (hO_bound : ∀ yxWord ∈ (ProbComp.eval O_w).support, yxWord.length ≤ psBound n)
    (hO_eq : ProbComp.eval O_w =
      (ProbComp.eval (O_t ())).map
        (fun yx => encProd encBits (encSilentOption encBits)
          (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val))) :
    ProbComp.eval
        ((saltedPSDistinguisherWord sys saltLen psBound keyC keyD c d k Control machine n pk).run
          (fun _ => O_w)) =
      ProbComp.eval
        ((saltedPSDistinguisher (toBoundedTyped sys n bound) (BitString (saltLen n))
          (wordSaltedProbForgerToTyped sys saltLen n bound
            (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n))
              c d keyC keyD n)
            (BitString.sampleList (savedCoinBudget c d keyC keyD n))) pk).run O_t) := by
  have hO_dec := eval_map_take_decodeWordPSReply (Option.map Subtype.val) hO_bound hO_eq
  have hbeq := List.lookup_beq_congr (β := BitString (sys.targetLen n))
    (@instBEqOfDecidableEq (List Bool × BitString (saltLen n)) inferInstance) inferInstance
  let O_w' : Unit → ProbComp (BitString (sys.targetLen n) × Option (List Bool)) :=
    fun _ => (fun w => decodeWordPSReply (sys.targetLen n) (List.take (psBound n) w)) <$> O_w
  let midL : (q : List Bool ⊕ (List Bool × BitString (saltLen n))) →
      StateT (List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) ×
        List (List Bool)) PMF
        (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
          (BitString (saltLen n) × Option (List Bool)) (BitString (sys.targetLen n)) q) :=
    fun q st =>
      ProbComp.eval (((saltedPSHandler (M := List Bool) (Salt := BitString (saltLen n))
        (Target := BitString (sys.targetLen n)) (Preimage := List Bool) q).run st).run O_w')
  let midR : SaltedTypedOracle sys saltLen n bound
      (List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) ×
        List (List Bool)) :=
    fun q st =>
      ProbComp.eval (((saltedPSHandler (M := List Bool) (Salt := BitString (saltLen n))
        (Target := BitString (sys.targetLen n)) (Preimage := BoundedWord bound) q).run st).run O_t)
  have hstepEq := saltedAdaptStep_congr sys saltLen n bound midL midR
    (fun _ _ _ => by
      simp only [midL, midR, saltedPSHandler, StateT.run, runWith_norm, pmf_norm, O_w', hO_dec])
    (fun mr st _ => by
      dsimp only [midL, midR, saltedPSHandler, StateT.run]
      simp only [hbeq]
      cases st.1.lookup mr <;> simp only [runWith_norm, pmf_norm])
  dsimp only [saltedPSDistinguisherWord]
  rw [ProbOracleComp.run_simulate]
  simp only [ProbOracleComp.run_map, ProbOracleComp.run_query]
  change ProbComp.eval ((saltedPSDistinguisher (sys.toTyped n) (BitString (saltLen n)) _ pk).run
    O_w') = _
  unfold saltedPSDistinguisher
  simp only [ProbOracleComp.run_bind, ProbComp.eval_bind, ProbOracleComp.eval_run_eq_evalWith,
    ProbOracleComp.evalWith_run_interpret]
  simp_rw [← ProbOracleComp.eval_run_eq_evalWith]
  rw [runWith_wordSaltedTypedReplayForger, runWith_saltedAdapt_savedCoinForger_eq,
    PMF.bind_bind, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  have hcoinsLen :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hcoinsSup)
  rw [PMF.bind_map, PMF.bind_map]
  change (OracleComp.runWith (saltedAdaptStep id sys saltLen n midL) _ _).bind _ =
    (OracleComp.runWith (saltedAdaptStep (Option.map Subtype.val) sys saltLen n midR) _ _).bind _
  rw [hstepEq]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨res, ⟨cache, signed⟩, bad⟩ hsup => ?_
  have hclip := clipPreimageWord_map_val_eq bound
    (hforgeBound pk coins _ _ (([], []), []) ((cache, signed), bad) res hpk hcoinsLen hsup)
  dsimp only [Function.comp_def, wordSaltedDecodeSig]
  simp only [hbeq]
  cases cache.lookup (res.1, (decodeSaltedSig (saltLen n) res.2).1) with
  | some y =>
    simp only [runWith_norm, pmf_norm, sys.toTyped_check_eq, toBoundedTyped_check_eq, hclip]
  | none =>
    simp only [runWith_norm, pmf_norm, ProbComp.eval_uniform]
    refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
    simp only [sys.toTyped_check_eq, toBoundedTyped_check_eq, hclip]

private theorem eval_wordTargetGame_saltedInverterWord_eq
    (hboundSample : ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
      ∀ s ∈ (ProbComp.eval (sys.samplePreimage n keys.1)).support, s.length ≤ bound)
    (hforgeBound : SaltedForgeBound sys saltLen n bound keyC keyD c d k Control machine) :
    ProbComp.eval (wordTargetGame sys
      (saltedInverterWord sys saltLen keyC keyD c d k Control machine) n) =
      ProbComp.eval (Signature.targetExperiment (toBoundedTyped sys n bound).toRawScheme
        (fun _ => ProbComp.uniform (BitString (sys.targetLen n)))
        (saltedInverter (toBoundedTyped sys n bound) (BitString (saltLen n))
          (dyadicSize (savedCoinBudget c d keyC keyD n) - 1)
          (wordSaltedProbForgerToTyped sys saltLen n bound
            (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n))
              c d keyC keyD n)
            (BitString.sampleList (savedCoinBudget c d keyC keyD n))))) := by
  rw [eval_wordTargetGame_eq]
  simp only [Signature.targetExperiment, TrapdoorPreimageSystem.toRawScheme,
    WordPreimageInverter.toTyped, saltedInverterWord, saltedInverter,
    ProbOracleComp.eval_runState, runWith_wordSaltedTypedReplayForger,
    runWith_saltedAdapt_savedCoinForger_eq, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys =>
    PMF.bind_congr_on_support _ _ _ fun yStar _ => ?_
  have hyStar :
      BitString.ofList (sys.targetLen n) (encBitString (sys.targetLen n) yStar) = yStar := by
    rw [encBitString_apply, BitString.ofList_ofFn]
  rw [hyStar]
  refine PMF.bind_congr_on_support _ _ _ fun jStar _ =>
    PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  have hcoinsLen :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hcoinsSup)
  have hsmp := toBoundedTyped_sampleSimPair_map sys n bound (hboundSample (pk, sk) hkeys)
  have hstepEq := saltedAdaptStep_congr sys saltLen n bound
    (fun q st => ProbComp.eval (saltedInvHandler (M := List Bool) (Salt := BitString (saltLen n))
      (sys.toTyped n) pk jStar.val yStar q st))
    (fun q st => ProbComp.eval (saltedInvHandler (M := List Bool) (Salt := BitString (saltLen n))
      (toBoundedTyped sys n bound) pk jStar.val yStar q st))
    (fun _ _ _ => by simp only [saltedInvHandler, pmf_norm, ← hsmp])
    (fun _ _ _ => rfl)
  rw [hstepEq]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨res, st, bad⟩ hsup => ?_
  have hclip := clipPreimageWord_map_val_eq bound
    (hforgeBound pk coins _ _ (([], 0), []) (st, bad) res ⟨sk, hkeys⟩ hcoinsLen hsup)
  simp only [wordSaltedDecodeSig, sys.toTyped_check_eq, toBoundedTyped_check_eq, hclip]

end SavedCoinReplay

/-! ### Asymptotic ROM EUF-CMA security theorem -/

/-- Classical ROM EUF-CMA reduction step for `wordSaltedScheme` over a generic
`WordTrapdoorPreimageSystem` (no concrete UOV instance supplied; idealized, non-PPT
`wordInvTable` (`PMF.pi`) in `SignCoins` with no retry on `none`) under `WordPreimageResistant`,
the novel no-retry `WordPreimageSimulatable` assumption, polynomial-time `saltLen`, and
negligible inverse salt space `2^(-saltLen n)` (specialized from `[KosugeXagawa2022]`, Theorem 1,
classical ROM bound on p. 18 without preimage retry). -/
theorem wordSaltedScheme_eufCma_of_wordPreimageSimulatable (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ)
    (hsaltLen : ComputableInPolyTime saltLen encUnary encUnary)
    (hsaltNeg : Negligible fun n => (2 : ℝ≥0)⁻¹ ^ saltLen n)
    (hInv : WordPreimageResistant sys) (hPS : WordPreimageSimulatable sys) :
    ROMSignature.EUFCMA (fun n => encBitString (sys.targetLen n))
      (wordSaltedScheme sys saltLen) := by
  refine ROMSignature.EUFCMA.of_negligible fun program hprogram => ?_
  -- Extract polynomial key/reply bounds, the saved-coin replay machine, and preimage bounds.
  obtain ⟨_, psBound, -, hpsBoundPoly, -, hpsReal, hpsSim⟩ := sys.exists_bounds
  obtain ⟨keyC, keyD, hkeyGenBound⟩ := invTable_len_of_keyGen (sys := sys)
  obtain ⟨k, Control, hfinite, machine, c, d, _, hsaved⟩ :=
    ROMSignature.exists_eufCmaGame_savedCoinForger hkeyGenBound hprogram
  obtain ⟨bound, hbound_spec⟩ := exists_savedWordReplay_forgePreimage_le sys machine
    (fun n w => (decodeSaltedSig (saltLen n) w).2)
    (fun n w x hx => decodeSaltedSig_snd_length_le (saltLen n) w hx)
  -- Instantiate the PPT word inverter and `PS` distinguisher and record their negligibility.
  let budget := savedCoinBudget c d keyC keyD
  let invW := saltedInverterWord sys saltLen keyC keyD c d k Control machine
  let psW := saltedPSDistinguisherWord sys saltLen psBound keyC keyD c d k Control machine
  have hinvNeg := hInv invW (isPPT_saltedInverterWord sys saltLen hsaltLen keyC keyD c d k Control
    machine)
  have hpsNeg := hPS.negligible psW
    (isOraclePPT_saltedPSDistinguisherWord sys saltLen psBound hsaltLen hpsBoundPoly
      keyC keyD c d k Control machine)
  -- Transfer the finite typed salted EUF-CMA bound at each `n` to the word-level games.
  have hboundAll (n : ℕ) :
      Game.succProbability (ROMSignature.wordEufCmaGame (encBitString (sys.targetLen n))
        (wordSaltedScheme sys saltLen n) (program n)) ≤
      ((dyadicSize (budget n) : ℕ) : ℝ≥0) *
        Game.succProbability (ProbComp.eval (wordTargetGame sys invW n)) +
      Game.advantage (ProbComp.eval (wordPsGameReal sys psW n))
        (ProbComp.eval (wordPsGameSim sys psW n)) +
      ((budget n * (dyadicSize (budget n) - 1) + (budget n).choose 2 : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ saltLen n := by
    obtain ⟨hcb, hgame⟩ :=
      hsaved n (BitString (sys.targetLen n)) (encBitString (sys.targetLen n))
        (wordSaltedScheme sys saltLen n) rfl
    obtain ⟨hboundInv, hboundSample, hforgeOracle, hforgeProb⟩ := hbound_spec n
    rw [hgame, eufCmaGame_wordSaltedScheme_eq_worldGame sys saltLen n (bound n) hboundInv
      (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n)) c d keyC keyD n)
      (BitString.sampleList (budget n)) (BitString.eval_sampleList (budget n)).symm hforgeProb]
    have hle := saltedRomWorldEufCma_succProbability_le (toBoundedTyped sys n (bound n))
      (wordSaltedProbForgerToTyped sys saltLen n (bound n)
        (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n)) c d keyC keyD n)
        (BitString.sampleList (budget n)))
      (wordSaltedProbForgerToTyped_callBounded sys saltLen n (bound n)
        (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n)) c d keyC keyD n)
        (BitString.sampleList (budget n)) hcb)
    have hinvEq := eval_wordTargetGame_saltedInverterWord_eq sys saltLen n (bound n) keyC keyD c d
      k Control machine hboundSample hforgeOracle
    obtain ⟨hpsRealEq, hpsSimEq⟩ := eval_wordPsGame_eq_of_typed sys _ n (bound n) psBound
      (hpsReal n) (hpsSim n) hboundInv hboundSample _ fun pk sk hkeys =>
        eval_saltedPSDistinguisher_of_oracle sys saltLen n (bound n) keyC keyD c d k Control
          machine psBound hforgeOracle pk ⟨sk, hkeys⟩
    dsimp only [budget, Experiment.succProbability, Experiment.advantage] at hle ⊢
    rw [← hinvEq, ← hpsRealEq, ← hpsSimEq] at hle
    have hcard : (Fintype.card (BitString (saltLen n)) : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ ^ saltLen n := by
      simp [Fintype.card_bool, inv_pow]
    have hdyad_sub :
        ((dyadicSize (budget n) - 1 : ℕ) : ℝ≥0) + 1 = (dyadicSize (budget n) : ℝ≥0) := by
      exact_mod_cast Nat.sub_add_cancel (dyadicSize_pos (budget n))
    simpa only [budget, hcard, hdyad_sub] using hle
  negligible using hboundAll

end Cslib.Crypto.UOV.HashAndSign
