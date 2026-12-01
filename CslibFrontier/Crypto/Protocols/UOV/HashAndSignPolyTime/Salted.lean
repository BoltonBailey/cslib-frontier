/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.SaltedPrograms
-- Reads private `HashAndSign.eval_run_run_interpret` while keeping `HashAndSign.lean` unchanged.
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSign
-- Reads internal `Basic.lean` bounded-word, cache-splitting, and inversion-table lemmas.
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Basic
-- Reads private `SaltedPrograms.lean` handlers and typed-forger adapters (`saltedBadHandler`,
-- `wordSaltedDecodeSig`, `wordSaltedProbForgerToTyped`,
-- `wordSaltedProbForgerToTyped_callBounded`).
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.SaltedPrograms
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT

/-!
# Asymptotic ROM EUF-CMA security for salted UOV hash-and-sign

Establishes exact `PMF` correspondence between `wordSaltedScheme` games/reductions and
their typed counterparts in `CslibFrontier/Crypto/Protocols/UOV/HashAndSign.lean`,
yielding `wordSaltedScheme_eufCma_of_wordPreimageSimulatable`.
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols Turing.MultiTapeTM Cslib.Crypto.AnonymousToken
open scoped ENNReal NNReal

private noncomputable def saltedQueryEnc (sLen : ℕ) : List Bool × BitString sLen ↪ List Bool where
  toFun mr := encPair encBits encBits (mr.1, encBitString sLen mr.2)
  inj' a b h := by
    rw [(encPair encBits encBits).injective.eq_iff, Prod.mk.injEq,
      (encBitString sLen).injective.eq_iff] at h
    exact Prod.ext h.1 h.2

private theorem parseSaltedQuery?_iff_saltedQueryEnc (sLen : ℕ) (w : List Bool)
    (mr : List Bool × BitString sLen) :
    parseSaltedQuery? sLen w = some mr ↔ w = saltedQueryEnc sLen mr :=
  parseSaltedQuery?_eq_some_iff sLen w mr.1 mr.2

private theorem map_encBitString_ofList_lookup {k : List Bool} {tLen : ℕ}
    {cW : List (List Bool × List Bool)} (hlen : ∀ e ∈ cW, e.2.length = tLen) :
    ((cW.lookup k).map (BitString.ofList tLen)).map (encBitString tLen) = cW.lookup k := by
  induction cW with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', y⟩
    have hy : y.length = tLen := hlen (k', y) (List.mem_cons_self ..)
    have htl := ih (fun e he => hlen e (List.mem_cons_of_mem _ he))
    dsimp only [List.lookup]
    cases (k == k')
    · exact htl
    · simp [encBitString_apply, BitString.ofFn_ofList hy]

private noncomputable def splitSaltedCache (sLen tLen : ℕ)
    (cW : List (List Bool × BitString tLen)) :
    List ((List Bool × BitString sLen) × BitString tLen) ×
      List (List Bool × BitString tLen) :=
  (filterGoodCache (parseSaltedQuery? sLen) id cW,
   filterBadCache (parseSaltedQuery? sLen) id cW)

private theorem splitSaltedCache_cons_some (sLen tLen : ℕ) {w : List Bool}
    {mr : List Bool × BitString sLen} (hmr : parseSaltedQuery? sLen w = some mr)
    (y : BitString tLen) (cW : List (List Bool × BitString tLen)) :
    splitSaltedCache sLen tLen ((w, y) :: cW) =
      ((mr, y) :: (splitSaltedCache sLen tLen cW).1, (splitSaltedCache sLen tLen cW).2) := by
  simp [splitSaltedCache, filterGoodCache, filterBadCache, hmr]

private theorem splitSaltedCache_cons_none (sLen tLen : ℕ) {w : List Bool}
    (hw : parseSaltedQuery? sLen w = none)
    (y : BitString tLen) (cW : List (List Bool × BitString tLen)) :
    splitSaltedCache sLen tLen ((w, y) :: cW) =
      ((splitSaltedCache sLen tLen cW).1, (w, y) :: (splitSaltedCache sLen tLen cW).2) := by
  simp [splitSaltedCache, filterGoodCache, filterBadCache, hw]

private theorem lookup_splitSaltedCache_good (sLen tLen : ℕ)
    (cW : List (List Bool × BitString tLen)) (m : List Bool) (r : BitString sLen) :
    (splitSaltedCache sLen tLen cW).1.lookup (m, r) =
      cW.lookup (encPair encBits encBits (m, encBitString sLen r)) := by
  rw [splitSaltedCache, ← list_lookup_instBEqOfDecidableEq]
  simpa [saltedQueryEnc, Option.map_id] using
    lookup_filterGoodCache (parseSaltedQuery? sLen) (saltedQueryEnc sLen)
      (parseSaltedQuery?_iff_saltedQueryEnc sLen) id cW (m, r)

private theorem lookup_splitSaltedCache_bad (sLen tLen : ℕ)
    (cW : List (List Bool × BitString tLen)) {w : List Bool}
    (hw : parseSaltedQuery? sLen w = none) :
    (splitSaltedCache sLen tLen cW).2.lookup w = cW.lookup w := by
  simpa [splitSaltedCache, Option.map_id] using
    lookup_filterBadCache (parseSaltedQuery? sLen) id cW hw

private noncomputable def splitSaltedBitCache (sLen tLen : ℕ)
    (cW : List (List Bool × List Bool)) :
    List ((List Bool × BitString sLen) × BitString tLen) ×
      List (List Bool × BitString tLen) :=
  (filterGoodCache (parseSaltedQuery? sLen) (BitString.ofList tLen) cW,
   filterBadCache (parseSaltedQuery? sLen) (BitString.ofList tLen) cW)

private theorem splitSaltedBitCache_cons_some (sLen tLen : ℕ) {w : List Bool}
    {mr : List Bool × BitString sLen} (hmr : parseSaltedQuery? sLen w = some mr)
    (y : List Bool) (cW : List (List Bool × List Bool)) :
    splitSaltedBitCache sLen tLen ((w, y) :: cW) =
      ((mr, BitString.ofList tLen y) :: (splitSaltedBitCache sLen tLen cW).1,
        (splitSaltedBitCache sLen tLen cW).2) := by
  simp [splitSaltedBitCache, filterGoodCache, filterBadCache, hmr]

private theorem splitSaltedBitCache_cons_none (sLen tLen : ℕ) {w : List Bool}
    (hw : parseSaltedQuery? sLen w = none)
    (y : List Bool) (cW : List (List Bool × List Bool)) :
    splitSaltedBitCache sLen tLen ((w, y) :: cW) =
      ((splitSaltedBitCache sLen tLen cW).1,
        (w, BitString.ofList tLen y) :: (splitSaltedBitCache sLen tLen cW).2) := by
  simp [splitSaltedBitCache, filterGoodCache, filterBadCache, hw]

private theorem lookup_splitSaltedBitCache_good (sLen tLen : ℕ)
    (cW : List (List Bool × List Bool))
    (hlen : ∀ e ∈ cW, e.2.length = tLen) (m : List Bool) (r : BitString sLen) :
    ((splitSaltedBitCache sLen tLen cW).1.lookup (m, r)).map (encBitString tLen) =
      cW.lookup (encPair encBits encBits (m, encBitString sLen r)) := by
  dsimp only [splitSaltedBitCache]
  rw [← list_lookup_instBEqOfDecidableEq,
    lookup_filterGoodCache (parseSaltedQuery? sLen) (saltedQueryEnc sLen)
      (parseSaltedQuery?_iff_saltedQueryEnc sLen) (BitString.ofList tLen) cW (m, r)]
  exact map_encBitString_ofList_lookup hlen

private theorem lookup_splitSaltedBitCache_bad (sLen tLen : ℕ)
    (cW : List (List Bool × List Bool))
    (hlen : ∀ e ∈ cW, e.2.length = tLen) {w : List Bool}
    (hw : parseSaltedQuery? sLen w = none) :
    ((splitSaltedBitCache sLen tLen cW).2.lookup w).map (encBitString tLen) =
      cW.lookup w := by
  rw [splitSaltedBitCache,
    lookup_filterBadCache (parseSaltedQuery? sLen) (BitString.ofList tLen) cW hw]
  exact map_encBitString_ofList_lookup hlen

private theorem runWith_saltedBad_savedWordReplay_eq
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ) (n bound : ℕ)
    {State : Type}
    (midR : (q : List Bool ⊕ (List Bool × BitString (saltLen n))) →
      StateT State PMF
        (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
          (BitString (saltLen n) × Option (BoundedWord bound))
          (BitString (sys.targetLen n)) q))
    (progW : OracleComp ROMSignature.RawWordSpec (List Bool × List Bool))
    (s0 : State) :
    let stepR : (q : Bool × List Bool) →
        StateT (State × List (List Bool × BitString (sys.targetLen n))) PMF (List Bool) :=
      fun req st =>
        (ProbOracleComp.runWith midR
          ((OracleComp.interpret (saltedBadHandler sys saltLen n bound)
            (ROMSignature.wordQuery (encBitString (sys.targetLen n)) req.1 req.2)).run st.2)
          st.1).map fun ((a, b), c) => (a, c, b)
    ProbOracleComp.runWith midR
        ((OracleComp.interpret (saltedBadHandler sys saltLen n bound)
          (OracleComp.interpret
            (fun req => ROMSignature.wordQuery (encBitString (sys.targetLen n)) req.1 req.2)
            progW)).run [] >>= fun res => pure (wordSaltedDecodeSig (saltLen n) bound res.1)) s0 =
      (OracleComp.runWith stepR progW (s0, [])).map fun (res, stT, _) =>
        (wordSaltedDecodeSig (saltLen n) bound res, stT) := by
  intro stepR
  rw [ProbOracleComp.runWith_bind]
  have hpost :
      (fun x : ((List Bool × List Bool) × List (List Bool × BitString (sys.targetLen n))) ×
          State =>
        ProbOracleComp.runWith midR (pure (wordSaltedDecodeSig (saltLen n) bound x.1.1)) x.2) =
      fun x => PMF.pure (wordSaltedDecodeSig (saltLen n) bound x.1.1, x.2) := by
    funext x
    rw [ProbOracleComp.runWith_pure]
  rw [hpost, OracleComp.interpret_interpret]
  have hlift_bad :
      OracleComp.interpret
        (fun req : Bool × List Bool =>
          OracleComp.interpret (saltedBadHandler sys saltLen n bound)
            (ROMSignature.wordQuery (encBitString (sys.targetLen n)) req.1 req.2))
        progW =
      OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (fun req : Bool × List Bool =>
            OracleComp.interpret (saltedBadHandler sys saltLen n bound)
              (ROMSignature.wordQuery (encBitString (sys.targetLen n)) req.1 req.2)))
        (OracleComp.interpret (fun q => ProbOracleComp.query (spec := ROMSignature.RawWordSpec) q)
          progW) := by
    rw [OracleComp.interpret_interpret]
    congr 1 with q
    simp only [ProbOracleComp.query, OracleComp.interpret_query]
  rw [hlift_bad, ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_interpret,
    PMF.bind_map]
  let swapState : List (List Bool × BitString (sys.targetLen n)) × State →
      State × List (List Bool × BitString (sys.targetLen n)) :=
    fun (badCache, st) => (st, badCache)
  have hms := oracleRunWith_map_state_of_invariant
    (fun q st =>
      (ProbOracleComp.runWith midR
        ((OracleComp.interpret (saltedBadHandler sys saltLen n bound)
          (ROMSignature.wordQuery (encBitString (sys.targetLen n)) q.1 q.2)).run st.1)
        st.2).map fun ((a, b), c) => (a, b, c))
    stepR swapState (fun _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun q ⟨badCache, st⟩ _ => by
      dsimp only [stepR, swapState]
      rw [PMF.map_comp]
      rfl)
    progW ([], s0) trivial
  have hq_inner :
      (fun q : Bool × List Bool => ProbOracleComp.runWith
        (fun (q : Bool × List Bool) state =>
          (ProbOracleComp.runWith midR
            ((OracleComp.interpret (saltedBadHandler sys saltLen n bound)
              (ROMSignature.wordQuery (encBitString (sys.targetLen n)) q.1 q.2)).run state.1)
            state.2).map fun ((a, b), c) => (a, b, c))
        (ProbOracleComp.query q)) =
      fun (q : Bool × List Bool) state =>
        (ProbOracleComp.runWith midR
          ((OracleComp.interpret (saltedBadHandler sys saltLen n bound)
            (ROMSignature.wordQuery (encBitString (sys.targetLen n)) q.1 q.2)).run state.1)
          state.2).map fun ((a, b), c) => (a, b, c) := by
    funext q st
    exact ProbOracleComp.runWith_query _ _ _
  rw [hq_inner, ← hms, ← PMF.bind_pure_comp, PMF.bind_map]
  rfl

private theorem runWith_saltedBad_wordQuery_true_none
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ) (n bound : ℕ)
    {State : Type}
    (midR : (q : List Bool ⊕ (List Bool × BitString (saltLen n))) →
      StateT State PMF
        (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
          (BitString (saltLen n) × Option (BoundedWord bound))
          (BitString (sys.targetLen n)) q))
    {w : List Bool} (hq : parseSaltedQuery? (saltLen n) w = none)
    (st : State) (badCache : List (List Bool × BitString (sys.targetLen n))) :
    (ProbOracleComp.runWith midR
      ((OracleComp.interpret (saltedBadHandler sys saltLen n bound)
        (ROMSignature.wordQuery (encBitString (sys.targetLen n)) true w)).run badCache)
      st).map (fun ((a, b), c) => (a, c, b)) =
    match badCache.lookup w with
    | some y => PMF.pure (encBitString (sys.targetLen n) y, (st, badCache))
    | none => (PMF.uniformOfFintype (BitString (sys.targetLen n))).map fun y =>
        (encBitString (sys.targetLen n) y, (st, (w, y) :: badCache)) := by
  simp only [ROMSignature.wordQuery, OracleComp.interpret_map, OracleComp.interpret_query,
    StateT.run_map]
  dsimp only [StateT.run]
  simp only [saltedBadHandler, hq]
  cases badCache.lookup w with
  | some y =>
    simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, PMF.pure_map,
      Prod.map, id_eq]
  | none =>
    simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, ProbComp.eval_uniform,
      PMF.map_bind, PMF.pure_map, Prod.map, id_eq]
    rw [PMF.bind_map, ← PMF.bind_pure_comp]
    rfl

private theorem saltedBad_wordQuery_true_none_step
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ) (n bound : ℕ) {Aux : Type}
    (midR : (q : List Bool ⊕ (List Bool × BitString (saltLen n))) →
      StateT (List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) × Aux) PMF
        (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
          (BitString (saltLen n) × Option (BoundedWord bound))
          (BitString (sys.targetLen n)) q))
    (stepL : List (List Bool × List Bool) × Aux →
      PMF (List Bool × (List (List Bool × List Bool) × Aux)))
    (cacheW : List (List Bool × List Bool)) (aux : Aux) (w : List Bool)
    (hinv : ∀ e ∈ cacheW, e.2.length = sys.targetLen n)
    (hq : parseSaltedQuery? (saltLen n) w = none)
    (hL_some : ∀ y, cacheW.lookup w = some (encBitString (sys.targetLen n) y) →
      stepL (cacheW, aux) = PMF.pure (encBitString (sys.targetLen n) y, (cacheW, aux)))
    (hL_none : cacheW.lookup w = none →
      stepL (cacheW, aux) =
        (PMF.uniformOfFintype (BitString (sys.targetLen n))).map fun y =>
          (encBitString (sys.targetLen n) y,
            ((w, encBitString (sys.targetLen n) y) :: cacheW, aux))) :
    let rep : List (List Bool × List Bool) × Aux →
        (List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) × Aux) ×
          List (List Bool × BitString (sys.targetLen n)) :=
      fun st => (((splitSaltedBitCache (saltLen n) (sys.targetLen n) st.1).1, st.2),
        (splitSaltedBitCache (saltLen n) (sys.targetLen n) st.1).2)
    (stepL (cacheW, aux)).map (fun (a, s') => (a, rep s')) =
      (ProbOracleComp.runWith midR
        ((OracleComp.interpret (saltedBadHandler sys saltLen n bound)
          (ROMSignature.wordQuery (encBitString (sys.targetLen n)) true w)).run
            (rep (cacheW, aux)).2)
        (rep (cacheW, aux)).1).map fun ((a, b), c) => (a, c, b) := by
  intro rep
  have hlu := lookup_splitSaltedBitCache_bad (saltLen n) (sys.targetLen n) cacheW hinv hq
  have hstepR := runWith_saltedBad_wordQuery_true_none sys saltLen n bound midR hq
    (rep (cacheW, aux)).1 (rep (cacheW, aux)).2
  rw [hstepR]
  dsimp only [rep]
  cases hlook : (splitSaltedBitCache (saltLen n) (sys.targetLen n) cacheW).2.lookup w with
  | some y =>
    rw [hL_some y (by rw [← hlu, hlook, Option.map_some]), PMF.pure_map]
  | none =>
    rw [hL_none (by rw [← hlu, hlook, Option.map_none]), PMF.map_comp]
    refine PMF.map_congr_on_support _ _ _ fun y _ => ?_
    dsimp only [Function.comp_def]
    rw [splitSaltedBitCache_cons_none _ _ hq]
    simp [encBitString_apply, BitString.ofList_ofFn]


private theorem eufCmaGame_wordSaltedScheme_eq_worldGame (sys : WordTrapdoorPreimageSystem)
    (saltLen : ℕ → ℕ) (n bound : ℕ)
    (hboundInv : sysInvBound sys n ≤ bound)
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
  rw [eufCmaGame_eq_worldGame_liftForger (wordSaltedScheme sys saltLen n) A coinSampler hcoins]
  unfold ROMSignature.worldGame
  change ((ProbComp.eval (sys.keyGen n)).bind _) = ((ProbComp.eval (sys.keyGen n)).bind _)
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  simp only [ROMSignature.eval_world_worldRealize, liftForger,
    wordSaltedProbForgerToTyped, ROMSignature.runLoggedForger, eufCmaAccept,
    PMF.monad_bind_eq_bind]
  rw [ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_run_interpret,
    PMF.bind_map, PMF.bind_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_sample,
    PMF.bind_map, PMF.bind_map, PMF.bind_bind, PMF.bind_bind]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  let innerL : (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool × List Bool) × List (List Bool × BitString (sys.targetLen n)))
        PMF (ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool)
          (BitString (sys.targetLen n)) q) :=
    fun q s =>
      (ProbOracleComp.runWith (ROMSignature.forgerWorldImpl (wordSaltedScheme sys saltLen n) sk)
        ((ROMSignature.logSigning q).run s.1) s.2).map fun ((a, b), c) => (a, b, c)
  let typedScheme :=
    saltedScheme (M := List Bool) (toBoundedTyped sys n bound) (BitString (saltLen n))
  let badHandler := saltedBadHandler sys saltLen n bound
  let midR : (q : List Bool ⊕ (List Bool × BitString (saltLen n))) →
      StateT
        (List (List Bool × (BitString (saltLen n) × Option (BoundedWord bound))) ×
          List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)))
        PMF (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
          (BitString (saltLen n) × Option (BoundedWord bound)) (BitString (sys.targetLen n)) q) :=
    fun q s =>
      (ProbOracleComp.runWith (ROMSignature.forgerWorldImpl typedScheme sk)
        ((ROMSignature.logSigning q).run s.1) s.2).map fun ((a, b), c) => (a, b, c)
  let innerR : (q : List Bool ⊕ List Bool) →
      StateT
        ((List (List Bool × (BitString (saltLen n) × Option (BoundedWord bound))) ×
          List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n))) ×
          List (List Bool × BitString (sys.targetLen n)))
        PMF (ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool)
          (BitString (sys.targetLen n)) q) :=
    fun q s =>
      (ProbOracleComp.runWith midR (badHandler q s.2) s.1).map fun ((a, b), c) => (a, c, b)
  let repState :
      List (List Bool × List Bool) × List (List Bool × BitString (sys.targetLen n)) →
        (List (List Bool × (BitString (saltLen n) × Option (BoundedWord bound))) ×
          List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n))) ×
          List (List Bool × BitString (sys.targetLen n)) :=
    fun (pairsW, cW) =>
      ((pairsW.map (fun (m, sigW) =>
          let d := decodeSaltedSig (saltLen n) sigW
          (m, (d.1, clipPreimageWord bound d.2))),
        (splitSaltedCache (saltLen n) (sys.targetLen n) cW).1),
       (splitSaltedCache (saltLen n) (sys.targetLen n) cW).2)
  have hL_eq :
      (ProbOracleComp.runWith
          (fun q s =>
            (ProbOracleComp.runWith
              (ROMSignature.forgerWorldImpl (wordSaltedScheme sys saltLen n) sk)
              ((ROMSignature.logSigning q).run s.1) s.2).map fun ((a, b), c) => (a, b, c))
          (ROMSignature.liftOracleForger (A.forge pk coins)) ([], [])) =
      OracleComp.runWith innerL (A.forge pk coins) ([], []) := by
    rw [oracleRunWith_liftOracleForger]
  have hbad_lift :
      OracleComp.interpret badHandler (A.forge pk coins) =
      OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) badHandler)
        (ROMSignature.liftOracleForger (A.forge pk coins)) := by
    rw [ROMSignature.liftOracleForger, OracleComp.interpret_interpret]
    congr 1 with q
    simp only [ProbOracleComp.query, OracleComp.interpret_query]
  have hR_eq :
      (ProbOracleComp.runWith
          (fun q s =>
            (ProbOracleComp.runWith (ROMSignature.forgerWorldImpl typedScheme sk)
              ((ROMSignature.logSigning q).run s.1) s.2).map fun ((a, b), c) => (a, b, c))
          ((OracleComp.interpret badHandler (A.forge pk coins)).run [] >>= fun res =>
            pure (wordSaltedDecodeSig (saltLen n) bound res.1))
          ([], [])) =
      (OracleComp.runWith innerR (A.forge pk coins) (([], []), [])).map
        fun (msig, (pairsT, cT), _) =>
          (wordSaltedDecodeSig (saltLen n) bound msig, (pairsT, cT)) := by
    rw [ProbOracleComp.runWith_bind]
    have hpost :
        (fun x : ((List Bool × List Bool) × List (List Bool × BitString (sys.targetLen n))) ×
            (List (List Bool × (BitString (saltLen n) × Option (BoundedWord bound))) ×
              List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n))) =>
          ProbOracleComp.runWith midR
            (pure (wordSaltedDecodeSig (saltLen n) bound x.1.1)) x.2) =
        fun x => PMF.pure (wordSaltedDecodeSig (saltLen n) bound x.1.1, x.2) := by
      funext x
      rw [ProbOracleComp.runWith_pure]
    rw [hpost, hbad_lift]
    have hrun2 := ProbOracleComp.runWith_run_interpret
      (inner := badHandler) (oracle := midR)
      (program := ROMSignature.liftOracleForger (A.forge pk coins))
      (hidden := ([] : List (List Bool × BitString (sys.targetLen n))))
      (external := ((([] : List (List Bool × (BitString (saltLen n) × Option (BoundedWord bound)))),
        ([] : List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n))))))
    rw [hrun2, PMF.bind_map]
    let swapState :
        (List (List Bool × BitString (sys.targetLen n)) ×
          (List (List Bool × (BitString (saltLen n) × Option (BoundedWord bound))) ×
            List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)))) →
        (List (List Bool × (BitString (saltLen n) × Option (BoundedWord bound))) ×
          List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n))) ×
          List (List Bool × BitString (sys.targetLen n)) :=
      fun (badCache, st) => (st, badCache)
    have hms := ProbOracleComp.runWith_map_state
      (fun q st =>
        (ProbOracleComp.runWith midR ((badHandler q).run st.1) st.2).map fun ((a, b), c) =>
          (a, b, c))
      innerR swapState (fun q ⟨badCache, st⟩ => by
        dsimp only [innerR, swapState]
        rw [PMF.map_comp]
        rfl)
      (ROMSignature.liftOracleForger (A.forge pk coins)) ([], ([], []))
    simp only [oracleRunWith_liftOracleForger] at hms
    rw [oracleRunWith_liftOracleForger, ← hms, ← PMF.bind_pure_comp, PMF.bind_map]
    rfl
  have hstep :
      ∀ q s, (innerL q s).map (fun (a, s') => (a, repState s')) = innerR q (repState s) := by
    intro q ⟨pairsW, cW⟩
    cases q with
    | inl m =>
      have hinlL :
          innerL (Sum.inl m) (pairsW, cW) =
            (PMF.uniformOfFintype (BitString (saltLen n))).bind fun r =>
              (wordInvTable sys n sk).bind fun f =>
                ((ROMSignature.oracle (BitString (sys.targetLen n))
                    (encPair encBits encBits (m, encBitString (saltLen n) r))).run cW).map
                  fun (y, cW') =>
                    let sigW := encPair encBits (encOption encBits)
                      (encBitString (saltLen n) r, f y)
                    (sigW, ((m, sigW) :: pairsW, cW')) := by
        have hlog :
            ((ROMSignature.logSigning (M := List Bool) (Query := List Bool) (Sig := List Bool)
                (Digest := BitString (sys.targetLen n)) (Sum.inl m)).run pairsW) = do
              let sig ← ProbOracleComp.query (.inl m)
              return (sig, (m, sig) :: pairsW) := rfl
        dsimp only [innerL]
        rw [hlog]
        simp only [ROMSignature.forgerWorldImpl, wordSaltedScheme,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
          OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
          StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
        rfl
      have hinlR :
          innerR (Sum.inl m) (repState (pairsW, cW)) =
            (PMF.uniformOfFintype (BitString (saltLen n))).bind fun r =>
              (PMF.pi fun y : BitString (sys.targetLen n) =>
                  ProbComp.eval ((toBoundedTyped sys n bound).invert sk y)).bind fun fT =>
                ((ROMSignature.oracle (BitString (sys.targetLen n)) (m, r)).run
                    (splitSaltedCache (saltLen n) (sys.targetLen n) cW).1).map
                  fun (y, cT') =>
                    let sigW := encPair encBits (encOption encBits)
                      (encBitString (saltLen n) r, (fT y).map Subtype.val)
                    (sigW,
                      (((m, (r, fT y)) :: (repState (pairsW, cW)).1.1, cT'),
                        (repState (pairsW, cW)).2)) := by
        have hlog :
            ((ROMSignature.logSigning (M := List Bool)
                (Query := List Bool × BitString (saltLen n))
                (Sig := BitString (saltLen n) × Option (BoundedWord bound))
                (Digest := BitString (sys.targetLen n)) (Sum.inl m)).run
                (repState (pairsW, cW)).1.1) = do
              let sig ← ProbOracleComp.query (.inl m)
              return (sig, (m, sig) :: (repState (pairsW, cW)).1.1) := rfl
        dsimp only [innerR, badHandler, saltedBadHandler, midR, typedScheme, saltedScheme]
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
        rw [hlog]
        simp only [ROMSignature.forgerWorldImpl,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
          OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
          StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
        rfl
      rw [hinlL, hinlR, PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
      rw [PMF.map_bind, ← wordInvTable_eq_map sys n bound hboundInv hkeys, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun fT _ => ?_
      dsimp only [Function.comp_def]
      rw [PMF.map_comp]
      have hlu := lookup_splitSaltedCache_good (saltLen n) (sys.targetLen n) cW m r
      cases hq : cW.lookup (encPair encBits encBits (m, encBitString (saltLen n) r)) with
      | some y =>
        have hqW : @List.lookup (List Bool) (BitString (sys.targetLen n))
            (@instBEqOfDecidableEq (List Bool) inferInstance)
            (encPair encBits encBits (m, encBitString (saltLen n) r)) cW = some y := by
          rw [list_lookup_instBEq_eq_dec]
          exact hq
        have hq' : @List.lookup (List Bool × BitString (saltLen n)) (BitString (sys.targetLen n))
            (@instBEqOfDecidableEq (List Bool × BitString (saltLen n)) instDecidableEqProd)
            (m, r) (splitSaltedCache (saltLen n) (sys.targetLen n) cW).1 = some y := by
          rw [list_lookup_instBEqOfDecidableEq]
          exact hlu.trans hq
        rw [ROMSignature.run_oracle_of_lookup_eq_some hqW,
          ROMSignature.run_oracle_of_lookup_eq_some hq']
        simp only [PMF.pure_map, Function.comp_def, repState, List.map_cons,
          decodeSaltedSig_encPair, clipPreimageWord_map_val_self]
      | none =>
        have hqW : @List.lookup (List Bool) (BitString (sys.targetLen n))
            (@instBEqOfDecidableEq (List Bool) inferInstance)
            (encPair encBits encBits (m, encBitString (saltLen n) r)) cW = none := by
          rw [list_lookup_instBEq_eq_dec]
          exact hq
        have hq' : @List.lookup (List Bool × BitString (saltLen n)) (BitString (sys.targetLen n))
            (@instBEqOfDecidableEq (List Bool × BitString (saltLen n)) instDecidableEqProd)
            (m, r) (splitSaltedCache (saltLen n) (sys.targetLen n) cW).1 = none := by
          rw [list_lookup_instBEqOfDecidableEq]
          exact hlu.trans hq
        rw [ROMSignature.run_oracle_of_lookup_eq_none hqW,
          ROMSignature.run_oracle_of_lookup_eq_none hq']
        simp only [PMF.map_bind, PMF.pure_map, Function.comp_def]
        refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
        simp only [repState, List.map_cons, decodeSaltedSig_encPair, clipPreimageWord_map_val_self,
          splitSaltedCache_cons_some _ _ (parseSaltedQuery?_encPair (saltLen n) m r)]
    | inr w =>
      have hinrL :
          innerL (Sum.inr w) (pairsW, cW) =
            ((ROMSignature.oracle (BitString (sys.targetLen n)) w).run cW).map
              fun (y, cW') => (y, (pairsW, cW')) := by
        simp only [innerL, ROMSignature.forgerWorldImpl, ROMSignature.logSigning,
          StateT.run, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_pure, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.pure_map]
        rfl
      rw [hinrL, PMF.map_comp]
      cases hq : parseSaltedQuery? (saltLen n) w with
      | some mr =>
        have hinrR :
            innerR (Sum.inr w) (repState (pairsW, cW)) =
              ((ROMSignature.oracle (BitString (sys.targetLen n)) mr).run
                  (splitSaltedCache (saltLen n) (sys.targetLen n) cW).1).map
                fun (y, cT') => (y, ((repState (pairsW, cW)).1.1, cT'),
                  (repState (pairsW, cW)).2) := by
          simp only [innerR, badHandler, saltedBadHandler, midR, ROMSignature.forgerWorldImpl,
            ROMSignature.logSigning, hq, OracleComp.sumHandler, StateT.run,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
            ProbOracleComp.runWith_pure, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_bind,
            PMF.pure_bind, PMF.pure_map]
          rw [← PMF.bind_pure_comp]
          rfl
        rw [hinrR]
        have hw := (parseSaltedQuery?_eq_some_iff (saltLen n) w mr.1 mr.2).mp hq
        have hlu := lookup_splitSaltedCache_good (saltLen n) (sys.targetLen n) cW mr.1 mr.2
        rw [← hw] at hlu
        cases hlook : cW.lookup w with
        | some y =>
          have hlookW : @List.lookup (List Bool) (BitString (sys.targetLen n))
              (@instBEqOfDecidableEq (List Bool) inferInstance) w cW = some y := by
            rw [list_lookup_instBEq_eq_dec]
            exact hlook
          have hlook' :
              @List.lookup (List Bool × BitString (saltLen n)) (BitString (sys.targetLen n))
                (@instBEqOfDecidableEq (List Bool × BitString (saltLen n)) instDecidableEqProd)
                mr (splitSaltedCache (saltLen n) (sys.targetLen n) cW).1 = some y := by
            rw [list_lookup_instBEqOfDecidableEq]
            exact hlu.trans hlook
          rw [ROMSignature.run_oracle_of_lookup_eq_some hlookW,
            ROMSignature.run_oracle_of_lookup_eq_some hlook']
          simp only [PMF.pure_map, Function.comp_def, repState]
        | none =>
          have hlookW : @List.lookup (List Bool) (BitString (sys.targetLen n))
              (@instBEqOfDecidableEq (List Bool) inferInstance) w cW = none := by
            rw [list_lookup_instBEq_eq_dec]
            exact hlook
          have hlook' :
              @List.lookup (List Bool × BitString (saltLen n)) (BitString (sys.targetLen n))
                (@instBEqOfDecidableEq (List Bool × BitString (saltLen n)) instDecidableEqProd)
                mr (splitSaltedCache (saltLen n) (sys.targetLen n) cW).1 = none := by
            rw [list_lookup_instBEqOfDecidableEq]
            exact hlu.trans hlook
          rw [ROMSignature.run_oracle_of_lookup_eq_none hlookW,
            ROMSignature.run_oracle_of_lookup_eq_none hlook']
          simp only [PMF.map_bind, PMF.pure_map, Function.comp_def]
          refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
          simp only [repState, splitSaltedCache_cons_some _ _ hq]
      | none =>
        have hlu := lookup_splitSaltedCache_bad (saltLen n) (sys.targetLen n) cW hq
        cases hlook : cW.lookup w with
        | some y =>
          have hlookW : @List.lookup (List Bool) (BitString (sys.targetLen n))
              (@instBEqOfDecidableEq (List Bool) inferInstance) w cW = some y := by
            rw [list_lookup_instBEq_eq_dec]
            exact hlook
          have hlook' : (splitSaltedCache (saltLen n) (sys.targetLen n) cW).2.lookup w =
              some y := hlu.trans hlook
          have hinrR :
              innerR (Sum.inr w) (repState (pairsW, cW)) =
                PMF.pure (y, repState (pairsW, cW)) := by
            simp only [innerR, badHandler, saltedBadHandler, hq, repState, hlook',
              ProbOracleComp.runWith_pure, PMF.pure_map]
          rw [ROMSignature.run_oracle_of_lookup_eq_some hlookW]
          simp only [PMF.pure_map, Function.comp_def, hinrR, repState]
        | none =>
          have hlookW : @List.lookup (List Bool) (BitString (sys.targetLen n))
              (@instBEqOfDecidableEq (List Bool) inferInstance) w cW = none := by
            rw [list_lookup_instBEq_eq_dec]
            exact hlook
          have hlook' : (splitSaltedCache (saltLen n) (sys.targetLen n) cW).2.lookup w = none :=
            hlu.trans hlook
          have hinrR :
              innerR (Sum.inr w) (repState (pairsW, cW)) =
                (PMF.uniformOfFintype (BitString (sys.targetLen n))).map fun y =>
                  (y, ((repState (pairsW, cW)).1.1,
                    (repState (pairsW, cW)).1.2), (w, y) :: (repState (pairsW, cW)).2) := by
            simp only [innerR, badHandler, saltedBadHandler, hq, repState, hlook',
              ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_uniform,
              ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
            rw [PMF.bind_map, ← PMF.bind_pure_comp]
            congr 1
          rw [ROMSignature.run_oracle_of_lookup_eq_none hlookW, hinrR]
          simp only [PMF.map_bind, PMF.pure_map, Function.comp_def]
          rw [← PMF.bind_pure_comp]
          dsimp only [Function.comp_def]
          refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
          simp only [repState, splitSaltedCache_cons_none _ _ hq]
  have hrun := oracleRunWith_map_state_of_invariant innerL innerR repState (fun _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun q s _ => hstep q s) (A.forge pk coins) ([], []) trivial
  have hrep0 : repState ([], []) = (([], []), []) := rfl
  rw [hL_eq, hR_eq, ← hrep0, ← hrun, PMF.bind_map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨msig, pairsW, cW⟩ hsup => ?_
  have hmsig_bound :
      ∀ x, (decodeSaltedSig (saltLen n) msig.2).2 = some x → x.length ≤ bound :=
    hforgeBound ⟨pk, sk⟩ coins _ innerL ([], []) (pairsW, cW) msig hkeys hcoinsSup hsup
  have hclip := clipPreimageWord_map_val_eq bound hmsig_bound
  have hpairs :
      ((repState (pairsW, cW)).1.1.map Prod.fst) = pairsW.map Prod.fst := by
    simp [repState, List.map_map, Function.comp_def]
  simp only [wordSaltedScheme, saltedScheme, wordSaltedDecodeSig,
    OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
    StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind,
    Function.comp_def, repState, hpairs]
  have hlu := lookup_splitSaltedCache_good (saltLen n) (sys.targetLen n) cW msig.1
    (decodeSaltedSig (saltLen n) msig.2).1
  cases hlook : cW.lookup
      (encPair encBits encBits (msig.1, encBitString (saltLen n)
        (decodeSaltedSig (saltLen n) msig.2).1)) with
  | some y =>
    rw [ROMSignature.run_oracle_of_lookup_eq_some (by rw [list_lookup_instBEq_eq_dec]; exact hlook),
      ROMSignature.run_oracle_of_lookup_eq_some
        (by rw [list_lookup_instBEqOfDecidableEq]; exact hlu.trans hlook)]
    simp only [PMF.monad_pure_eq_pure, PMF.pure_bind, toBoundedTyped_check_eq, hclip]
  | none =>
    rw [ROMSignature.run_oracle_of_lookup_eq_none (by rw [list_lookup_instBEq_eq_dec]; exact hlook),
      ROMSignature.run_oracle_of_lookup_eq_none
        (by rw [list_lookup_instBEqOfDecidableEq]; exact hlu.trans hlook)]
    simp only [PMF.bind_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
    simp only [toBoundedTyped_check_eq, hclip]

private theorem eval_saltedPSDistinguisher_of_oracle
    (sys : WordTrapdoorPreimageSystem) (saltLen psBound : ℕ → ℕ) (n bound : ℕ)
    (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (hforgeBound : ∀ (pk coins : List Bool) (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (res : List Bool × List Bool),
      (∃ sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support) →
      coins.length = savedCoinBudget c d keyC keyD n →
      (res, s') ∈ (OracleComp.runWith oracle
        (ROMSignature.savedWordReplay machine (fun op w => OracleComp.query (op, w))
          c d keyC keyD (n, pk, coins)) s).support →
      ∀ x, (decodeSaltedSig (saltLen n) res.2).2 = some x → x.length ≤ bound)
    (pk : List Bool) (hpk : ∃ sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support)
    (O_w : ProbComp (List Bool))
    (O_t : Unit → ProbComp (BitString (sys.targetLen n) × Option (BoundedWord bound)))
    (hO_bound : ∀ yxWord ∈ (ProbComp.eval O_w).support, yxWord.length ≤ psBound n)
    (hO_eq : ProbComp.eval O_w =
      (ProbComp.eval (O_t ())).map
        (fun yx => encPair encBits (encOption encBits)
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
  let progW := fun coins =>
    ROMSignature.savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      c d keyC keyD (n, pk, coins)
  have hreplayW (coins : List Bool) :
      ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
        c d keyC keyD (n, pk, coins) =
      OracleComp.interpret (fun q => ProbOracleComp.query q) (progW coins) :=
    ROMSignature.savedWordReplay_eq_interpret machine _ c d keyC keyD (n, pk, coins)
  unfold saltedPSDistinguisherWord saltedPSDistinguisher
  rw [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind]
  rw [ProbOracleComp.run_bind, ProbComp.eval_bind, eval_run_run_interpret]
  unfold wordSaltedProbForgerToTyped
  dsimp only [ROMSignature.savedCoinForger]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.bind_bind]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  have hcoinsLen : coins.length = savedCoinBudget c d keyC keyD n :=
    support_sampleList_length hcoinsSup
  let stepL : (q : Bool × List Bool) →
      StateT (List (List Bool × List Bool) × List (List Bool)) PMF (List Bool) :=
    fun q st =>
      ProbComp.eval
        ((wordSaltedPSHandler sys.targetLen saltLen psBound (n, pk) q st).run (fun _ => O_w))
  let badHandler := saltedBadHandler sys saltLen n bound
  let psHandlerT := saltedPSHandler (M := List Bool) (Salt := BitString (saltLen n))
    (Target := BitString (sys.targetLen n)) (Preimage := BoundedWord bound)
  let midR : (q : List Bool ⊕ (List Bool × BitString (saltLen n))) →
      StateT (List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) ×
          List (List Bool))
        PMF (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
          (BitString (saltLen n) × Option (BoundedWord bound)) (BitString (sys.targetLen n)) q) :=
    fun q st => ProbComp.eval ((psHandlerT q st).run O_t)
  let stepR : (q : Bool × List Bool) →
      StateT ((List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) ×
          List (List Bool)) × List (List Bool × BitString (sys.targetLen n))) PMF (List Bool) :=
    fun req st =>
      (ProbOracleComp.runWith midR
        ((OracleComp.interpret badHandler
          (ROMSignature.wordQuery (encBitString (sys.targetLen n)) req.1 req.2)).run st.2)
        st.1).map fun ((a, b), c) => (a, c, b)
  let InvPS : List (List Bool × List Bool) × List (List Bool) → Prop :=
    fun (cacheW, _) => ∀ e ∈ cacheW, e.2.length = sys.targetLen n
  let repPS : List (List Bool × List Bool) × List (List Bool) →
      (List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) ×
        List (List Bool)) × List (List Bool × BitString (sys.targetLen n)) :=
    fun (cacheW, signedW) =>
      let sp := splitSaltedBitCache (saltLen n) (sys.targetLen n) cacheW
      ((sp.1, signedW), sp.2)
  have hL_prog :
      ProbComp.eval (((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (fun req st => wordSaltedPSHandler sys.targetLen saltLen psBound (n, pk) req st))
        (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
          c d keyC keyD (n, pk, coins))).run ([], [])).run (fun _ => O_w)) =
      OracleComp.runWith stepL (progW coins) ([], []) := by
    rw [hreplayW, eval_run_run_interpret, ProbOracleComp.runWith_interpret]
    congr 1 with q st : 2
    rw [ProbOracleComp.runWith_query]
  have hR_prog :
      ProbOracleComp.runWith midR
        ((OracleComp.interpret (saltedBadHandler sys saltLen n bound)
          (ROMSignature.savedWordReplay machine
            (ROMSignature.wordQuery (encBitString (sys.targetLen n)))
            c d keyC keyD (n, pk, coins))).run [] >>= fun res =>
            pure (wordSaltedDecodeSig (saltLen n) bound res.1))
        ([], []) =
      (OracleComp.runWith stepR (progW coins) (([], []), [])).map
        fun (res, (cacheT, signedT), _) =>
          (wordSaltedDecodeSig (saltLen n) bound res, (cacheT, signedT)) := by
    rw [ROMSignature.savedWordReplay_eq_interpret machine _ c d keyC keyD (n, pk, coins)]
    exact runWith_saltedBad_savedWordReplay_eq sys saltLen n bound midR (progW coins) ([], [])
  have hinvL :
      ∀ q s, InvPS s → ∀ a s', (a, s') ∈ (stepL q s).support → InvPS s' := by
    intro q ⟨cacheW, signedW⟩ hinv a ⟨cacheW', signedW'⟩ ha
    cases hop : q.1 with
    | true =>
      simp only [stepL, wordSaltedPSHandler, hop, ↓reduceIte] at ha
      cases hlu : cacheW.lookup q.2 with
      | some y =>
        simp only [hlu, Option.isSome_some, ↓reduceIte, Option.getD_some,
          ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at ha
        obtain ⟨rfl, hst⟩ := Prod.mk.inj ha
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst
        exact hinv
      | none =>
        simp only [hlu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at ha
        obtain ⟨yBits, hy, hst⟩ := ha
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj hst).2
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact support_sampleList_length hy
        · exact hinv e he
    | false =>
      simp only [stepL, wordSaltedPSHandler, hop, Bool.false_eq_true, ↓reduceIte] at ha
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_map,
        ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbComp.eval_bind,
        ProbComp.eval_map, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at ha
      obtain ⟨rBits, _, yxWord, ⟨yxRaw, hyxSup, rfl⟩, hst⟩ := ha
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj hst).2
      have hlen := hO_bound yxRaw hyxSup
      rw [hO_eq, PMF.mem_support_map_iff] at hyxSup
      obtain ⟨yx, _, rfl⟩ := hyxSup
      have hdec :
          decodeWordPSReplyList (sys.targetLen n)
            (List.take (psBound n) (encPair encBits (encOption encBits)
              (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val))) =
            (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val) := by
        rw [List.take_of_length_le hlen,
          decodeWordPSReplyList_encPair _ (by simp [encBitString_apply])]
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rw [hdec]
        simp [encBitString_apply]
      · exact hinv e he
  have hstep :
      ∀ q s, InvPS s → (stepL q s).map (fun (a, s') => (a, repPS s')) = stepR q (repPS s) := by
    intro q ⟨cacheW, signedW⟩ hinv
    cases hop : q.1 with
    | false =>
      have hL :
          stepL q (cacheW, signedW) =
            (PMF.uniformOfFintype (BitString (saltLen n))).bind fun r =>
              (ProbComp.eval (O_t ())).map fun yx =>
                (encPair encBits (encOption encBits)
                  (encBitString (saltLen n) r, yx.2.map Subtype.val),
                  ((encPair encBits encBits (q.2, encBitString (saltLen n) r),
                    encBitString (sys.targetLen n) yx.1) :: cacheW, q.2 :: signedW)) := by
        simp only [stepL, wordSaltedPSHandler, hop, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_map,
          ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbComp.eval_bind,
          ProbComp.eval_map, ProbComp.eval_pure]
        refine bind_sampleList_congr _ _ fun r => ?_
        rw [hO_eq, PMF.map_comp, PMF.bind_map, ← PMF.bind_pure_comp]
        dsimp only [Function.comp_def]
        refine PMF.bind_congr_on_support _ _ _ fun yx hyx => ?_
        have hyxW : encPair encBits (encOption encBits)
            (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val) ∈
            (ProbComp.eval O_w).support := by
          rw [hO_eq, PMF.mem_support_map_iff]
          exact ⟨yx, hyx, rfl⟩
        have hlen := hO_bound _ hyxW
        rw [List.take_of_length_le hlen,
          decodeWordPSReplyList_encPair _ (by simp [encBitString_apply])]
        rfl
      have hR :
          stepR q (repPS (cacheW, signedW)) =
            (PMF.uniformOfFintype (BitString (saltLen n))).bind fun r =>
              (ProbComp.eval (O_t ())).map fun yx =>
                (encPair encBits (encOption encBits)
                  (encBitString (saltLen n) r, yx.2.map Subtype.val),
                  (((q.2, r), yx.1) :: (splitSaltedBitCache (saltLen n) (sys.targetLen n)
                    cacheW).1, q.2 :: signedW),
                  (splitSaltedBitCache (saltLen n) (sys.targetLen n) cacheW).2) := by
        simp only [stepR, ROMSignature.wordQuery, hop, badHandler, saltedBadHandler, midR,
          psHandlerT, saltedPSHandler, repPS, StateT.run, OracleComp.interpret_query,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
          ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
          ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
          PMF.map_bind, PMF.pure_map]
        rw [PMF.bind_bind]
        refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
        rw [PMF.bind_bind]
        simp only [PMF.pure_bind]
        rfl
      rw [hL, hR, PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
      rw [PMF.map_comp]
      refine PMF.map_congr_on_support _ _ _ fun yx _ => ?_
      dsimp only [repPS, Function.comp_def]
      rw [splitSaltedBitCache_cons_some _ _ (parseSaltedQuery?_encPair (saltLen n) q.2 r)]
      simp [encBitString_apply, BitString.ofList_ofFn]
    | true =>
      have hStepL_some : ∀ y, cacheW.lookup q.2 = some (encBitString (sys.targetLen n) y) →
          stepL q (cacheW, signedW) =
            PMF.pure (encBitString (sys.targetLen n) y, (cacheW, signedW)) := by
        intro y hlookW
        simp only [stepL, wordSaltedPSHandler, hop, ↓reduceIte, hlookW, Option.isSome_some,
          Option.getD_some, ProbOracleComp.run_pure, ProbComp.eval_pure]
      have hStepL_none : cacheW.lookup q.2 = none →
          stepL q (cacheW, signedW) =
            (PMF.uniformOfFintype (BitString (sys.targetLen n))).map fun y =>
              (encBitString (sys.targetLen n) y,
                ((q.2, encBitString (sys.targetLen n) y) :: cacheW, signedW)) := by
        intro hlookW
        simp only [stepL, wordSaltedPSHandler, hop, ↓reduceIte, hlookW, Option.isSome_none,
          Bool.false_eq_true, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
          ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure]
        rw [BitString.eval_sampleList, BitString.uniformList, PMF.bind_map]
        rfl
      cases hq : parseSaltedQuery? (saltLen n) q.2 with
      | some mr =>
        have hw := (parseSaltedQuery?_eq_some_iff (saltLen n) q.2 mr.1 mr.2).mp hq
        have hlu := lookup_splitSaltedBitCache_good (saltLen n) (sys.targetLen n) cacheW hinv
          mr.1 mr.2
        rw [← hw] at hlu
        cases hlook :
            (splitSaltedBitCache (saltLen n) (sys.targetLen n) cacheW).1.lookup mr with
        | some y =>
          have hL := hStepL_some y (by rw [← hlu, hlook, Option.map_some])
          have hR :
              stepR q (repPS (cacheW, signedW)) =
                PMF.pure (encBitString (sys.targetLen n) y, repPS (cacheW, signedW)) := by
            simp only [stepR, ROMSignature.wordQuery, hop, repPS, OracleComp.interpret_map,
              OracleComp.interpret_query, StateT.run_map]
            dsimp only [StateT.run]
            simp only [badHandler, saltedBadHandler, hq, midR, psHandlerT, saltedPSHandler,
              list_lookup_instBEqOfDecidableEq, hlook, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
              ProbOracleComp.runWith_pure, ProbOracleComp.run_pure, ProbComp.eval_pure,
              PMF.pure_bind, PMF.pure_map, Prod.map, id_eq]
          rw [hL, hR, PMF.pure_map]
        | none =>
          have hL := hStepL_none (by rw [← hlu, hlook, Option.map_none])
          have hR :
              stepR q (repPS (cacheW, signedW)) =
                (PMF.uniformOfFintype (BitString (sys.targetLen n))).map fun y =>
                  (encBitString (sys.targetLen n) y,
                    (((mr, y) :: (splitSaltedBitCache (saltLen n) (sys.targetLen n) cacheW).1,
                      signedW), (splitSaltedBitCache (saltLen n) (sys.targetLen n) cacheW).2)) := by
            simp only [stepR, ROMSignature.wordQuery, hop, repPS, OracleComp.interpret_map,
              OracleComp.interpret_query, StateT.run_map]
            dsimp only [StateT.run]
            simp only [badHandler, saltedBadHandler, hq, midR, psHandlerT, saltedPSHandler,
              list_lookup_instBEqOfDecidableEq, hlook, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_bind,
              ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, ProbOracleComp.run_bind,
              ProbOracleComp.run_sample, ProbOracleComp.run_pure, ProbComp.eval_bind,
              ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind,
              PMF.map_bind, PMF.pure_map, Prod.map, id_eq]
            rw [← PMF.bind_pure_comp]
            rfl
          rw [hL, hR, PMF.map_comp]
          refine PMF.map_congr_on_support _ _ _ fun y _ => ?_
          dsimp only [repPS, Function.comp_def]
          rw [splitSaltedBitCache_cons_some _ _ hq]
          simp [encBitString_apply, BitString.ofList_ofFn]
      | none =>
        have hres := saltedBad_wordQuery_true_none_step sys saltLen n bound midR
          (stepL q) cacheW signedW q.2 hinv hq hStepL_some hStepL_none
        simpa only [stepR, repPS, hop] using hres
  have hrun := oracleRunWith_map_state_of_invariant stepL stepR repPS InvPS hinvL hstep
    (progW coins) ([], []) (by simp [InvPS])
  have hrep0 : repPS ([], []) = (([], []), []) := rfl
  rw [ProbOracleComp.run_bind, ProbComp.eval_bind, hL_prog, hR_prog, ← hrep0, ← hrun,
    PMF.map_comp, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨res, cacheW, signedW⟩ hsup => ?_
  have hinv' : InvPS (cacheW, signedW) :=
    oracleRunWith_invariant stepL InvPS hinvL (progW coins) ([], []) (by simp [InvPS])
      res (cacheW, signedW) hsup
  have hmsig_bound :
      ∀ x, (decodeSaltedSig (saltLen n) res.2).2 = some x → x.length ≤ bound :=
    hforgeBound pk coins _ stepL ([], []) (cacheW, signedW) res hpk hcoinsLen hsup
  have hclip := clipPreimageWord_map_val_eq bound hmsig_bound
  have hr_enc :
      encBitString (saltLen n) (decodeSaltedSig (saltLen n) res.2).1 =
        (parseSaltedSigWord (saltLen n) res.2).1 := by
    rw [decodeSaltedSig_eq_parse, encBitString_apply,
      BitString.ofFn_ofList (parseSaltedSigWord_length (saltLen n) res.2)]
  have hlu := lookup_splitSaltedBitCache_good (saltLen n) (sys.targetLen n) cacheW hinv'
    res.1 (decodeSaltedSig (saltLen n) res.2).1
  rw [hr_enc] at hlu
  dsimp only [repPS, wordSaltedDecodeSig, SaltedPSReplayOut.msg, SaltedPSReplayOut.sig,
    SaltedPSReplayOut.cache, SaltedPSReplayOut.signed]
  cases hlook : (splitSaltedBitCache (saltLen n) (sys.targetLen n) cacheW).1.lookup
      (res.1, (decodeSaltedSig (saltLen n) res.2).1) with
  | some y =>
    have hlookW :
        cacheW.lookup (encPair encBits encBits (res.1, (parseSaltedSigWord (saltLen n) res.2).1)) =
          some (encBitString (sys.targetLen n) y) := by
      rw [← hlu, hlook, Option.map_some]
    simp only [list_lookup_instBEqOfDecidableEq, list_contains_instBEq_eq_dec, hlook, hlookW,
      Option.isSome_some, ↓reduceIte, Option.getD_some, ProbOracleComp.run_bind,
      ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      toBoundedTyped_check_eq, parseSaltedSigWord_snd_eq_decode, hclip]
  | none =>
    have hlookW :
        cacheW.lookup (encPair encBits encBits (res.1, (parseSaltedSigWord (saltLen n) res.2).1)) =
          none := by
      rw [← hlu, hlook, Option.map_none]
    simp only [list_lookup_instBEqOfDecidableEq, hlook, hlookW, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
    refine bind_sampleList_congr _ _ fun y => ?_
    simp only [list_contains_instBEq_eq_dec, toBoundedTyped_check_eq,
      parseSaltedSigWord_snd_eq_decode, hclip, ← encBitString_apply]

private theorem eval_wordPsGame_saltedPSDistinguisherWord_eq
    (sys : WordTrapdoorPreimageSystem) (saltLen psBound : ℕ → ℕ) (n bound : ℕ)
    (hpsReal : ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
      ∀ p ∈ (ProbComp.eval (sys.wordSampleRealPair n keys.2)).support,
        (encPair encBits (encOption encBits) p).length ≤ psBound n)
    (hpsSim : ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
      ∀ p ∈ (ProbComp.eval (sys.wordSampleSimPair n keys.1)).support,
        (encPair encBits (encOption encBits) p).length ≤ psBound n)
    (hboundInv : sysInvBound sys n ≤ bound)
    (hboundSample : ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
      ∀ s ∈ (ProbComp.eval (sys.samplePreimage n keys.1)).support, s.length ≤ bound)
    (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (hforgeBound : ∀ (pk coins : List Bool) (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (res : List Bool × List Bool),
      (∃ sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support) →
      coins.length = savedCoinBudget c d keyC keyD n →
      (res, s') ∈ (OracleComp.runWith oracle
        (ROMSignature.savedWordReplay machine (fun op w => OracleComp.query (op, w))
          c d keyC keyD (n, pk, coins)) s).support →
      ∀ x, (decodeSaltedSig (saltLen n) res.2).2 = some x → x.length ≤ bound) :
    ∀ b : Bool,
      (if b then
        ProbComp.eval (wordPsGameSim sys
          (saltedPSDistinguisherWord sys saltLen psBound keyC keyD c d k Control machine) n)
       else
        ProbComp.eval (wordPsGameReal sys
          (saltedPSDistinguisherWord sys saltLen psBound keyC keyD c d k Control machine) n)) =
      (if b then
        ProbComp.eval (psExperimentSim (toBoundedTyped sys n bound)
          (saltedPSDistinguisher (toBoundedTyped sys n bound) (BitString (saltLen n))
            (wordSaltedProbForgerToTyped sys saltLen n bound
              (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n))
                c d keyC keyD n)
              (BitString.sampleList (savedCoinBudget c d keyC keyD n)))))
       else
        ProbComp.eval (psExperimentReal (toBoundedTyped sys n bound)
          (saltedPSDistinguisher (toBoundedTyped sys n bound) (BitString (saltLen n))
            (wordSaltedProbForgerToTyped sys saltLen n bound
              (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n))
                c d keyC keyD n)
              (BitString.sampleList (savedCoinBudget c d keyC keyD n)))))) :=
  eval_wordPsGame_eq_of_typed sys
    (saltedPSDistinguisherWord sys saltLen psBound keyC keyD c d k Control machine)
    n bound psBound hpsReal hpsSim hboundInv hboundSample
    (saltedPSDistinguisher (toBoundedTyped sys n bound) (BitString (saltLen n))
      (wordSaltedProbForgerToTyped sys saltLen n bound
        (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n)) c d keyC keyD n)
        (BitString.sampleList (savedCoinBudget c d keyC keyD n))))
    (fun pk sk hkeys =>
      eval_saltedPSDistinguisher_of_oracle sys saltLen psBound n bound keyC keyD c d k
        Control machine hforgeBound pk ⟨sk, hkeys⟩)

private theorem eval_wordTargetGame_saltedInverterWord_eq
    (sys : WordTrapdoorPreimageSystem) (saltLen : ℕ → ℕ) (n bound : ℕ)
    (hboundSample : ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
      ∀ s ∈ (ProbComp.eval (sys.samplePreimage n keys.1)).support, s.length ≤ bound)
    (keyC keyD c d k : ℕ) (Control : Type)
    (machine : Turing.MultiTapePTM k Bool Control Bool)
    (hforgeBound : ∀ (pk coins : List Bool) (State : Type)
      (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (res : List Bool × List Bool),
      (∃ sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support) →
      coins.length = savedCoinBudget c d keyC keyD n →
      (res, s') ∈ (OracleComp.runWith oracle
        (ROMSignature.savedWordReplay machine (fun op w => OracleComp.query (op, w))
          c d keyC keyD (n, pk, coins)) s).support →
      ∀ x, (decodeSaltedSig (saltLen n) res.2).2 = some x → x.length ≤ bound) :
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
  let progW := fun pk coins =>
    ROMSignature.savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      c d keyC keyD (n, pk, coins)
  have hreplayW (pk coins : List Bool) :
      ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
        c d keyC keyD (n, pk, coins) =
      OracleComp.interpret (fun q => ProbOracleComp.query q) (progW pk coins) :=
    ROMSignature.savedWordReplay_eq_interpret machine _ c d keyC keyD (n, pk, coins)
  simp only [wordTargetGame, Signature.targetExperiment, TrapdoorPreimageSystem.toRawScheme,
    saltedInverterWord, saltedInverter, ProbComp.eval_bind, ProbComp.eval_pure]
  change ((ProbComp.eval (sys.keyGen n)).bind _) = ((ProbComp.eval (sys.keyGen n)).bind _)
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  simp only [ProbComp.eval_uniform, PMF.bind_bind]
  refine bind_sampleList_congr _ _ fun yStar => ?_
  simp only [← encBitString_apply]
  rw [bind_sampleDyadicIndex_eq]
  refine PMF.bind_congr_on_support _ _ _ fun jStar _ => ?_
  rw [ProbOracleComp.eval_runState]
  unfold wordSaltedProbForgerToTyped
  dsimp only [ROMSignature.savedCoinForger]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.bind_bind]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  have hcoinsLen : coins.length = savedCoinBudget c d keyC keyD n :=
    support_sampleList_length hcoinsSup
  let stepL : (q : Bool × List Bool) →
      StateT (List (List Bool × List Bool) × ℕ) PMF (List Bool) :=
    fun q st =>
      ProbComp.eval
        (wordSaltedInvHandler sys saltLen ((n, pk), encBitString (sys.targetLen n) yStar, jStar.val)
          q st)
  let badHandler := saltedBadHandler sys saltLen n bound
  let invHandlerT := saltedInvHandler (M := List Bool) (Salt := BitString (saltLen n))
    (toBoundedTyped sys n bound) pk jStar.val yStar
  let midR : (q : List Bool ⊕ (List Bool × BitString (saltLen n))) →
      StateT (List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) × ℕ)
        PMF (ROMSignature.ForgerSpec (List Bool) (List Bool × BitString (saltLen n))
          (BitString (saltLen n) × Option (BoundedWord bound)) (BitString (sys.targetLen n)) q) :=
    fun q st => ProbComp.eval (invHandlerT q st)
  let stepR : (q : Bool × List Bool) →
      StateT ((List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) × ℕ) ×
          List (List Bool × BitString (sys.targetLen n))) PMF (List Bool) :=
    fun req st =>
      (ProbOracleComp.runWith midR
        ((OracleComp.interpret badHandler
          (ROMSignature.wordQuery (encBitString (sys.targetLen n)) req.1 req.2)).run st.2)
        st.1).map fun ((a, b), c) => (a, c, b)
  let InvInv : List (List Bool × List Bool) × ℕ → Prop :=
    fun (cacheW, _) => ∀ e ∈ cacheW, e.2.length = sys.targetLen n
  let repInv : List (List Bool × List Bool) × ℕ →
      (List ((List Bool × BitString (saltLen n)) × BitString (sys.targetLen n)) × ℕ) ×
        List (List Bool × BitString (sys.targetLen n)) :=
    fun (cacheW, hCount) =>
      let sp := splitSaltedBitCache (saltLen n) (sys.targetLen n) cacheW
      ((sp.1, hCount), sp.2)
  have hL_prog :
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req st =>
            wordSaltedInvHandler sys saltLen
              ((n, pk), encBitString (sys.targetLen n) yStar, jStar.val) req st))
        (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
          c d keyC keyD (n, pk, coins))).run ([], 0)) =
      OracleComp.runWith stepL (progW pk coins) ([], 0) := by
    rw [ProbOracleComp.eval_run_interpret_eq_runWith, hreplayW,
      ProbOracleComp.runWith_interpret]
    congr 1 with q st : 2
    rw [ProbOracleComp.runWith_query]
  have hR_prog :
      ProbOracleComp.runWith midR
        ((OracleComp.interpret (saltedBadHandler sys saltLen n bound)
          (ROMSignature.savedWordReplay machine
            (ROMSignature.wordQuery (encBitString (sys.targetLen n)))
            c d keyC keyD (n, pk, coins))).run [] >>= fun res =>
            pure (wordSaltedDecodeSig (saltLen n) bound res.1))
        ([], 0) =
      (OracleComp.runWith stepR (progW pk coins) (([], 0), [])).map
        fun (res, (cacheT, hT), _) =>
          (wordSaltedDecodeSig (saltLen n) bound res, (cacheT, hT)) := by
    rw [ROMSignature.savedWordReplay_eq_interpret machine _ c d keyC keyD (n, pk, coins)]
    exact runWith_saltedBad_savedWordReplay_eq sys saltLen n bound midR (progW pk coins) ([], 0)
  have hinvL :
      ∀ q s, InvInv s → ∀ a s', (a, s') ∈ (stepL q s).support → InvInv s' := by
    intro q ⟨cacheW, hCount⟩ hinv a ⟨cacheW', hCount'⟩ ha
    cases hop : q.1 with
    | false =>
      simp only [stepL, wordSaltedInvHandler, hop, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at ha
      obtain ⟨rBits, _, yx, hyx, hst⟩ := ha
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj hst).2
      simp only [WordTrapdoorPreimageSystem.wordSampleSimPair, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hyx
      obtain ⟨s, _, rfl⟩ := hyx
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact sys.eval_length n pk s
      · exact hinv e he
    | true =>
      simp only [stepL, wordSaltedInvHandler, hop, ↓reduceIte] at ha
      cases hlu : cacheW.lookup q.2 with
      | some y =>
        simp only [hlu, Option.isSome_some, ↓reduceIte, Option.getD_some,
          ProbComp.eval_pure, PMF.mem_support_pure_iff] at ha
        obtain ⟨rfl, hst⟩ := Prod.mk.inj ha
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst
        exact hinv
      | none =>
        simp only [hlu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ha
        by_cases hv : isValidSaltedQuery (saltLen n) q.2 = true
        · simp only [hv, ↓reduceIte] at ha
          by_cases hj : hCount = jStar.val
          · simp only [hj, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at ha
            obtain ⟨rfl, hst⟩ := Prod.mk.inj ha
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst
            intro e he
            rcases List.mem_cons.mp he with rfl | he
            · simp [encBitString_apply]
            · exact hinv e he
          · simp only [hj, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ha
            obtain ⟨yBits, hy, hst⟩ := ha
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj hst).2
            intro e he
            rcases List.mem_cons.mp he with rfl | he
            · exact support_sampleList_length hy
            · exact hinv e he
        · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ha
          obtain ⟨yBits, hy, hst⟩ := ha
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj hst).2
          intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact support_sampleList_length hy
          · exact hinv e he
  have hstep :
      ∀ q s, InvInv s → (stepL q s).map (fun (a, s') => (a, repInv s')) = stepR q (repInv s) := by
    intro q ⟨cacheW, hCount⟩ hinv
    cases hop : q.1 with
    | false =>
      have hL :
          stepL q (cacheW, hCount) =
            (PMF.uniformOfFintype (BitString (saltLen n))).bind fun r =>
              (ProbComp.eval ((toBoundedTyped sys n bound).sampleSimPair pk)).map fun yx =>
                (encPair encBits (encOption encBits)
                  (encBitString (saltLen n) r, yx.2.map Subtype.val),
                  ((encPair encBits encBits (q.2, encBitString (saltLen n) r),
                    encBitString (sys.targetLen n) yx.1) :: cacheW, hCount)) := by
        simp only [stepL, wordSaltedInvHandler, hop, Bool.false_eq_true, ↓reduceIte,
          ProbComp.eval_bind, ProbComp.eval_pure]
        refine bind_sampleList_congr _ _ fun r => ?_
        rw [wordSampleSimPair_eq_map sys n bound (fun s hs => hboundSample (pk, sk) hkeys s hs),
          PMF.bind_map]
        rfl
      have hR :
          stepR q (repInv (cacheW, hCount)) =
            (PMF.uniformOfFintype (BitString (saltLen n))).bind fun r =>
              (ProbComp.eval ((toBoundedTyped sys n bound).sampleSimPair pk)).map fun yx =>
                (encPair encBits (encOption encBits)
                  (encBitString (saltLen n) r, yx.2.map Subtype.val),
                  (((q.2, r), yx.1) :: (splitSaltedBitCache (saltLen n) (sys.targetLen n)
                    cacheW).1, hCount),
                  (splitSaltedBitCache (saltLen n) (sys.targetLen n) cacheW).2) := by
        simp only [stepR, ROMSignature.wordQuery, hop, badHandler, saltedBadHandler, midR,
          invHandlerT, saltedInvHandler, repInv, StateT.run, OracleComp.interpret_query,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
          ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
          PMF.map_bind, PMF.pure_map]
        rw [PMF.bind_bind]
        refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
        rw [PMF.bind_bind]
        simp only [PMF.pure_bind]
        rfl
      rw [hL, hR, PMF.map_bind]
      refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
      rw [PMF.map_comp]
      refine PMF.map_congr_on_support _ _ _ fun yx _ => ?_
      dsimp only [repInv, Function.comp_def]
      rw [splitSaltedBitCache_cons_some _ _ (parseSaltedQuery?_encPair (saltLen n) q.2 r)]
      simp [encBitString_apply, BitString.ofList_ofFn]
    | true =>
      have hStepL_some : ∀ y, cacheW.lookup q.2 = some (encBitString (sys.targetLen n) y) →
          stepL q (cacheW, hCount) =
            PMF.pure (encBitString (sys.targetLen n) y, (cacheW, hCount)) := by
        intro y hlookW
        simp only [stepL, wordSaltedInvHandler, hop, ↓reduceIte, hlookW, Option.isSome_some,
          Option.getD_some, ProbComp.eval_pure]
      cases hq : parseSaltedQuery? (saltLen n) q.2 with
      | some mr =>
        have hw := (parseSaltedQuery?_eq_some_iff (saltLen n) q.2 mr.1 mr.2).mp hq
        have hv : isValidSaltedQuery (saltLen n) q.2 = true := by
          rw [← parseSaltedQuery?_isSome_eq, hq, Option.isSome_some]
        have hlu := lookup_splitSaltedBitCache_good (saltLen n) (sys.targetLen n) cacheW hinv
          mr.1 mr.2
        rw [← hw] at hlu
        cases hlook :
            (splitSaltedBitCache (saltLen n) (sys.targetLen n) cacheW).1.lookup mr with
        | some y =>
          have hL := hStepL_some y (by rw [← hlu, hlook, Option.map_some])
          have hR :
              stepR q (repInv (cacheW, hCount)) =
                PMF.pure (encBitString (sys.targetLen n) y, repInv (cacheW, hCount)) := by
            simp only [stepR, ROMSignature.wordQuery, hop, repInv, OracleComp.interpret_map,
              OracleComp.interpret_query, StateT.run_map]
            dsimp only [StateT.run]
            simp only [badHandler, saltedBadHandler, hq, midR, invHandlerT, saltedInvHandler,
              list_lookup_instBEqOfDecidableEq, hlook, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
              ProbOracleComp.runWith_pure, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map,
              Prod.map, id_eq]
          rw [hL, hR, PMF.pure_map]
        | none =>
          have hlookW : cacheW.lookup q.2 = none := by
            rw [← hlu, hlook, Option.map_none]
          by_cases hj : hCount = jStar.val
          · have hL :
                stepL q (cacheW, hCount) =
                  PMF.pure (encBitString (sys.targetLen n) yStar,
                    ((q.2, encBitString (sys.targetLen n) yStar) :: cacheW, hCount + 1)) := by
              simp only [stepL, wordSaltedInvHandler, hop, ↓reduceIte, hlookW, Option.isSome_none,
                Bool.false_eq_true, hv, hj, ProbComp.eval_pure]
            have hR :
                stepR q (repInv (cacheW, hCount)) =
                  PMF.pure (encBitString (sys.targetLen n) yStar,
                    (((mr, yStar) :: (splitSaltedBitCache (saltLen n) (sys.targetLen n) cacheW).1,
                      hCount + 1),
                      (splitSaltedBitCache (saltLen n) (sys.targetLen n) cacheW).2)) := by
              simp only [stepR, ROMSignature.wordQuery, hop, repInv, OracleComp.interpret_map,
                OracleComp.interpret_query, StateT.run_map]
              dsimp only [StateT.run]
              simp only [badHandler, saltedBadHandler, hq, midR, invHandlerT, saltedInvHandler,
                list_lookup_instBEqOfDecidableEq, hlook, hj, ↓reduceIte,
                ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
                ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, ProbComp.eval_bind,
                ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, Prod.map, id_eq]
            rw [hL, hR, PMF.pure_map]
            congr 1
            dsimp only [repInv]
            rw [splitSaltedBitCache_cons_some _ _ hq]
            simp [encBitString_apply, BitString.ofList_ofFn]
          · have hL :
                stepL q (cacheW, hCount) =
                  (PMF.uniformOfFintype (BitString (sys.targetLen n))).map fun y =>
                    (encBitString (sys.targetLen n) y,
                      ((q.2, encBitString (sys.targetLen n) y) :: cacheW, hCount + 1)) := by
              simp only [stepL, wordSaltedInvHandler, hop, ↓reduceIte, hlookW, Option.isSome_none,
                Bool.false_eq_true, hv, hj, ProbComp.eval_bind, ProbComp.eval_pure]
              rw [BitString.eval_sampleList, BitString.uniformList, PMF.bind_map]
              rfl
            have hR :
                stepR q (repInv (cacheW, hCount)) =
                  (PMF.uniformOfFintype (BitString (sys.targetLen n))).map fun y =>
                    (encBitString (sys.targetLen n) y,
                      (((mr, y) :: (splitSaltedBitCache (saltLen n) (sys.targetLen n) cacheW).1,
                        hCount + 1),
                        (splitSaltedBitCache (saltLen n) (sys.targetLen n) cacheW).2)) := by
              simp only [stepR, ROMSignature.wordQuery, hop, repInv, OracleComp.interpret_map,
                OracleComp.interpret_query, StateT.run_map]
              dsimp only [StateT.run]
              simp only [badHandler, saltedBadHandler, hq, midR, invHandlerT, saltedInvHandler,
                list_lookup_instBEqOfDecidableEq, hlook, hj, ↓reduceIte,
                ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
                ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, ProbComp.eval_bind,
                ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind,
                PMF.map_bind, PMF.pure_map, Prod.map, id_eq]
              rw [← PMF.bind_pure_comp]
              rfl
            rw [hL, hR, PMF.map_comp]
            refine PMF.map_congr_on_support _ _ _ fun y _ => ?_
            dsimp only [repInv, Function.comp_def]
            rw [splitSaltedBitCache_cons_some _ _ hq]
            simp [encBitString_apply, BitString.ofList_ofFn]
      | none =>
        have hv : isValidSaltedQuery (saltLen n) q.2 = false := by
          rw [← parseSaltedQuery?_isSome_eq, hq, Option.isSome_none]
        have hL_none : cacheW.lookup q.2 = none →
            stepL q (cacheW, hCount) =
              (PMF.uniformOfFintype (BitString (sys.targetLen n))).map fun y =>
                (encBitString (sys.targetLen n) y,
                  ((q.2, encBitString (sys.targetLen n) y) :: cacheW, hCount)) := by
          intro hlookW
          simp only [stepL, wordSaltedInvHandler, hop, ↓reduceIte, hlookW, Option.isSome_none,
            Bool.false_eq_true, hv, ProbComp.eval_bind, ProbComp.eval_pure]
          rw [BitString.eval_sampleList, BitString.uniformList, PMF.bind_map]
          rfl
        have hres := saltedBad_wordQuery_true_none_step sys saltLen n bound midR
          (stepL q) cacheW hCount q.2 hinv hq hStepL_some hL_none
        simpa only [stepR, repInv, hop] using hres
  have hrun := oracleRunWith_map_state_of_invariant stepL stepR repInv InvInv hinvL hstep
    (progW pk coins) ([], 0) (by simp [InvInv])
  have hrep0 : repInv ([], 0) = (([], 0), []) := rfl
  rw [hL_prog, hR_prog, ← hrep0, ← hrun, PMF.map_comp, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨res, st⟩ hsup => ?_
  have hmsig_bound :
      ∀ x, (decodeSaltedSig (saltLen n) res.2).2 = some x → x.length ≤ bound :=
    hforgeBound pk coins _ stepL ([], 0) st res ⟨sk, hkeys⟩ hcoinsLen hsup
  have hclip := clipPreimageWord_map_val_eq bound hmsig_bound
  simp only [wordSaltedDecodeSig, PMF.pure_bind, toBoundedTyped_check_eq,
    parseSaltedSigWord_snd_eq_decode, hclip]

/-- Classical ROM EUF-CMA reduction step for `wordSaltedScheme` under `WordPreimageResistant`,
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
  obtain ⟨keyBound, psBound, -, hpsBoundPoly, -, hpsReal, hpsSim⟩ := sys.exists_bounds
  obtain ⟨keyC, keyD, hkeyGenBound⟩ := invTable_len_of_keyGen (sys := sys)
  obtain ⟨k, Control, hfinite, machine, c, d, hreplay, hsaved⟩ :=
    ROMSignature.exists_eufCmaGame_savedCoinForger hkeyGenBound hprogram
  obtain ⟨bound, hbound_spec⟩ := exists_savedWordReplay_forgePreimage_le sys machine hreplay
    (fun n w => (decodeSaltedSig (saltLen n) w).2)
    (fun n w x hx => decodeSaltedSig_snd_length_le (saltLen n) w hx)
  let budget : ℕ → ℕ := savedCoinBudget c d keyC keyD
  let invW : WordPreimageInverter :=
    saltedInverterWord sys saltLen keyC keyD c d k Control machine
  let psW : WordPSDistinguisher :=
    saltedPSDistinguisherWord sys saltLen psBound keyC keyD c d k Control machine
  have hinvW_ppt : invW.IsPPT :=
    isPPT_saltedInverterWord sys saltLen hsaltLen keyC keyD c d k Control machine
  have hpsW_ppt : IsOraclePPT encBool psW :=
    isOraclePPT_saltedPSDistinguisherWord sys saltLen psBound hsaltLen hpsBoundPoly
      keyC keyD c d k Control machine
  have hinvNeg :
      Negligible fun n => Game.succProbability (ProbComp.eval (wordTargetGame sys invW n)) :=
    hInv invW hinvW_ppt
  have hpsNeg : Negligible fun n =>
      Game.advantage (ProbComp.eval (wordPsGameReal sys psW n))
        (ProbComp.eval (wordPsGameSim sys psW n)) :=
    hPS.negligible psW hpsW_ppt
  have hbudgetPoly : ComputableInPolyTime budget encUnary encUnary := by
    unfold budget savedCoinBudget
    fun_prop
  have hdyadPoly : ComputableInPolyTime (fun n => dyadicSize (budget n)) encUnary encUnary :=
    ComputableInPolyTime.unary_dyadicSize.comp hbudgetPoly
  have hslackPoly :
      ComputableInPolyTime
        (fun n => budget n * (dyadicSize (budget n) - 1) + budget n * budget n)
        encUnary encUnary := by
    fun_prop
  have htermInv :
      Negligible fun n =>
        ((dyadicSize (budget n) : ℕ) : ℝ≥0) *
          Game.succProbability (ProbComp.eval (wordTargetGame sys invW n)) := by
    negligible using fun n =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_refl _)) bot_le
  have htermSalt :
      Negligible fun n =>
        ((budget n * (dyadicSize (budget n) - 1) + (budget n).choose 2 : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ saltLen n := by
    have hchoose : ∀ m : ℕ, m.choose 2 ≤ m * m := fun m => by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left m (Nat.sub_le m 1))
    negligible using fun n =>
      mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.add_le_add_left (hchoose (budget n)) _)) bot_le
  have hboundAll :
      ∀ n,
        Game.succProbability (ROMSignature.wordEufCmaGame (encBitString (sys.targetLen n))
          (wordSaltedScheme sys saltLen n) (program n)) ≤
        ((dyadicSize (budget n) : ℕ) : ℝ≥0) *
          Game.succProbability (ProbComp.eval (wordTargetGame sys invW n)) +
        Game.advantage (ProbComp.eval (wordPsGameReal sys psW n))
          (ProbComp.eval (wordPsGameSim sys psW n)) +
        ((budget n * (dyadicSize (budget n) - 1) + (budget n).choose 2 : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ saltLen n := by
    intro n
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
    have hinvEq := eval_wordTargetGame_saltedInverterWord_eq sys saltLen n (bound n) hboundSample
      keyC keyD c d k Control machine hforgeOracle
    have hpsRealEq := eval_wordPsGame_saltedPSDistinguisherWord_eq sys saltLen psBound n (bound n)
      (hpsReal n) (hpsSim n) hboundInv hboundSample keyC keyD c d k Control machine hforgeOracle
      false
    have hpsSimEq := eval_wordPsGame_saltedPSDistinguisherWord_eq sys saltLen psBound n (bound n)
      (hpsReal n) (hpsSim n) hboundInv hboundSample keyC keyD c d k Control machine hforgeOracle
      true
    simp only [Bool.false_eq_true, ↓reduceIte] at hpsRealEq hpsSimEq
    dsimp only [budget]
    dsimp only [Experiment.succProbability, Experiment.advantage] at hle
    rw [← hinvEq, ← hpsRealEq, ← hpsSimEq] at hle
    have hcard : (Fintype.card (BitString (saltLen n)) : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ ^ saltLen n := by
      simp [Fintype.card_bool, inv_pow]
    rw [hcard] at hle
    have hdyad_sub :
        ((dyadicSize (budget n) - 1 : ℕ) : ℝ≥0) + 1 = (dyadicSize (budget n) : ℝ≥0) := by
      have hpos := dyadicSize_pos (budget n)
      exact_mod_cast Nat.sub_add_cancel hpos
    simpa only [budget, hdyad_sub] using hle
  negligible using hboundAll

end Cslib.Crypto.UOV.HashAndSign
