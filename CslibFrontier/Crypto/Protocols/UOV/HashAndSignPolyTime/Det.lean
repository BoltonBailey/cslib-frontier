/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.DetPrograms
-- Reads private `HashAndSign.eval_run_run_interpret` while keeping `HashAndSign.lean` unchanged.
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSign
-- Reads internal `Basic.lean` bounded-word, inversion-table, and oracle-simulation helpers.
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.Basic
-- Reads private `DetPrograms.lean` handlers and typed-forger adapters (`detAdaptHandler`,
-- `wordDetDecodeSig`, `wordDetProbForgerToTyped`, `wordDetProbForgerToTyped_callBounded`).
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.DetPrograms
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
# Asymptotic ROM EUF-CMA security for deterministic unsalted UOV hash-and-sign

Establishes exact `PMF` correspondence between `wordDetScheme` games/reductions and
their typed counterparts in `CslibFrontier/Crypto/Protocols/UOV/HashAndSign.lean`,
yielding `wordDetScheme_eufCma_of_wordPreimageSimulatable`.
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols Turing.MultiTapeTM Cslib.Crypto.AnonymousToken
open scoped ENNReal NNReal

private theorem runWith_detAdapt_savedWordReplay_eq
    (sys : WordTrapdoorPreimageSystem) (n bound : ℕ) {State : Type}
    (midR : (q : List Bool ⊕ List Bool) →
      StateT State PMF
        (ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (BoundedWord bound))
          (BitString (sys.targetLen n)) q))
    (progW : OracleComp ROMSignature.RawWordSpec (List Bool × List Bool))
    (s0 : State) :
    let stepR : (q : Bool × List Bool) → StateT State PMF (List Bool) :=
      fun req st =>
        ProbOracleComp.runWith midR
          (OracleComp.interpret (detAdaptHandler sys n bound)
            (ROMSignature.wordQuery (encBitString (sys.targetLen n)) req.1 req.2)) st
    ProbOracleComp.runWith midR
        ((OracleComp.interpret (detAdaptHandler sys n bound)
          (OracleComp.interpret
            (fun req => ROMSignature.wordQuery (encBitString (sys.targetLen n)) req.1 req.2)
            progW)) >>= fun res => pure (wordDetDecodeSig bound res)) s0 =
      (OracleComp.runWith stepR progW s0).map fun (res, st) =>
        (wordDetDecodeSig bound res, st) := by
  intro stepR
  rw [ProbOracleComp.runWith_bind]
  have hpost :
      (fun x : (List Bool × List Bool) × State =>
        ProbOracleComp.runWith midR (pure (wordDetDecodeSig bound x.1)) x.2) =
      fun x => PMF.pure (wordDetDecodeSig bound x.1, x.2) := by
    funext x
    rw [ProbOracleComp.runWith_pure]
  rw [hpost, OracleComp.interpret_interpret, ProbOracleComp.runWith_interpret,
    ← PMF.bind_pure_comp]
  rfl

private theorem eufCmaGame_wordDetScheme_eq_worldGame (sys : WordTrapdoorPreimageSystem)
    (n bound : ℕ) (hboundInv : sysInvBound sys n ≤ bound)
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
      ∀ x, decodePreimageWord res.2 = some x → x.length ≤ bound) :
    ROMSignature.eufCmaGame (wordDetScheme sys n) A =
      ROMSignature.worldGame
        (detScheme (toBoundedTyped sys n bound))
        (wordDetProbForgerToTyped sys n bound A coinSampler) eufCmaAccept := by
  rw [eufCmaGame_eq_worldGame_liftForger (wordDetScheme sys n) A coinSampler hcoins]
  unfold ROMSignature.worldGame
  have hkg :
      (wordDetScheme sys n).keyGen =
        (ProbComp.eval (sys.keyGen n)).bind fun keys =>
          (wordInvTable sys n keys.2).map fun inv =>
            (keys.1, (keys.2, fun w => inv (BitString.ofList (sys.targetLen n) w))) := rfl
  have hkgT :
      (detScheme (M := List Bool) (toBoundedTyped sys n bound)).keyGen =
        (ProbComp.eval (toBoundedTyped sys n bound).keyGen).bind fun keys =>
          (PMF.pi fun y => ProbComp.eval ((toBoundedTyped sys n bound).invert keys.2 y)).bind
            fun invTable => PMF.pure (keys.1, keys.2, invTable) := rfl
  simp only [hkg, hkgT, PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  rw [← wordInvTable_eq_map sys n bound hboundInv hkeys, PMF.bind_map, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun tblT _ => ?_
  simp only [ROMSignature.eval_world_worldRealize, liftForger, wordDetProbForgerToTyped,
    ROMSignature.runLoggedForger, eufCmaAccept, PMF.monad_bind_eq_bind]
  rw [ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_run_interpret,
    PMF.bind_map, PMF.bind_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_sample,
    PMF.bind_map, PMF.bind_map, PMF.bind_bind, PMF.bind_bind]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  let skW : WordDetSK :=
    (sk, fun w => (tblT (BitString.ofList (sys.targetLen n) w)).map Subtype.val)
  let typedScheme := detScheme (M := List Bool) (toBoundedTyped sys n bound)
  let innerL : (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool × List Bool) × List (List Bool × BitString (sys.targetLen n)))
        PMF (ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool)
          (BitString (sys.targetLen n)) q) :=
    fun q s =>
      (ProbOracleComp.runWith (ROMSignature.forgerWorldImpl (wordDetScheme sys n) skW)
        ((ROMSignature.logSigning q).run s.1) s.2).map fun ((a, b), c) => (a, b, c)
  let adaptHandler := detAdaptHandler sys n bound
  let midR : (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool × Option (BoundedWord bound)) ×
          List (List Bool × BitString (sys.targetLen n)))
        PMF (ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (BoundedWord bound))
          (BitString (sys.targetLen n)) q) :=
    fun q s =>
      (ProbOracleComp.runWith (ROMSignature.forgerWorldImpl typedScheme (sk, tblT))
        ((ROMSignature.logSigning q).run s.1) s.2).map fun ((a, b), c) => (a, b, c)
  let innerR : (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool × Option (BoundedWord bound)) ×
          List (List Bool × BitString (sys.targetLen n)))
        PMF (ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool)
          (BitString (sys.targetLen n)) q) :=
    fun q s => ProbOracleComp.runWith midR (adaptHandler q) s
  let repState :
      List (List Bool × List Bool) × List (List Bool × BitString (sys.targetLen n)) →
        List (List Bool × Option (BoundedWord bound)) ×
          List (List Bool × BitString (sys.targetLen n)) :=
    fun (pairsW, cW) =>
      (pairsW.map fun (m, sigW) => (m, clipPreimageWord bound (decodePreimageWord sigW)), cW)
  have hL_eq :
      (ProbOracleComp.runWith
          (fun q s =>
            (ProbOracleComp.runWith (ROMSignature.forgerWorldImpl (wordDetScheme sys n) skW)
              ((ROMSignature.logSigning q).run s.1) s.2).map fun ((a, b), c) => (a, b, c))
          (ROMSignature.liftOracleForger (A.forge pk coins)) ([], [])) =
      OracleComp.runWith innerL (A.forge pk coins) ([], []) := by
    rw [oracleRunWith_liftOracleForger]
  have hR_eq :
      (ProbOracleComp.runWith
          (fun q s =>
            (ProbOracleComp.runWith (ROMSignature.forgerWorldImpl typedScheme (sk, tblT))
              ((ROMSignature.logSigning q).run s.1) s.2).map fun ((a, b), c) => (a, b, c))
          ((OracleComp.interpret adaptHandler (A.forge pk coins)) >>= fun res =>
              pure (wordDetDecodeSig bound res))
          ([], [])) =
      (OracleComp.runWith innerR (A.forge pk coins) ([], [])).map
        fun (msig, pairsT, cT) => (wordDetDecodeSig bound msig, (pairsT, cT)) := by
    rw [ProbOracleComp.runWith_bind]
    have hpost :
        (fun x : (List Bool × List Bool) ×
            (List (List Bool × Option (BoundedWord bound)) ×
              List (List Bool × BitString (sys.targetLen n))) =>
          ProbOracleComp.runWith midR (pure (wordDetDecodeSig bound x.1)) x.2) =
        fun x => PMF.pure (wordDetDecodeSig bound x.1, x.2) := by
      funext x
      rw [ProbOracleComp.runWith_pure]
    rw [hpost, ProbOracleComp.runWith_interpret, ← PMF.bind_pure_comp]
    rfl
  have hstep :
      ∀ q s, (innerL q s).map (fun (a, s') => (a, repState s')) = innerR q (repState s) := by
    intro q ⟨pairsW, cW⟩
    cases q with
    | inl m =>
      have hlogL :
          (ROMSignature.logSigning (M := List Bool) (Sig := List Bool) (Query := List Bool)
            (Digest := BitString (sys.targetLen n)) (Sum.inl m)).run pairsW =
            (do
              let x ← ProbOracleComp.query
                (spec := ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool)
                  (BitString (sys.targetLen n))) (Sum.inl m)
              pure (x, (m, x) :: pairsW)) := rfl
      have hlogR :
          (ROMSignature.logSigning (M := List Bool) (Sig := Option (BoundedWord bound))
            (Query := List Bool) (Digest := BitString (sys.targetLen n)) (Sum.inl m)).run
            (repState (pairsW, cW)).1 =
            (do
              let x ← ProbOracleComp.query
                (spec := ROMSignature.ForgerSpec (List Bool) (List Bool)
                  (Option (BoundedWord bound)) (BitString (sys.targetLen n))) (Sum.inl m)
              pure (x, (m, x) :: (repState (pairsW, cW)).1)) := rfl
      have hinlL :
          innerL (Sum.inl m) (pairsW, cW) =
            ((ROMSignature.oracle (BitString (sys.targetLen n)) m).run cW).map
              fun (y, cW') =>
                let sigW := encOption encBits ((tblT y).map Subtype.val)
                (sigW, ((m, sigW) :: pairsW, cW')) := by
        dsimp only [innerL]
        rw [hlogL]
        simp only [ROMSignature.forgerWorldImpl, wordDetScheme, skW,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
          OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
          StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
        rw [← PMF.bind_pure_comp]
        refine PMF.bind_congr_on_support _ _ _ fun (y, cW') _ => ?_
        simp only [Function.comp_def, encBitString_apply, BitString.ofList_ofFn]
      have hinlR :
          innerR (Sum.inl m) (repState (pairsW, cW)) =
            ((ROMSignature.oracle (BitString (sys.targetLen n)) m).run cW).map
              fun (y, cW') =>
                let sigW := encOption encBits ((tblT y).map Subtype.val)
                (sigW, ((m, tblT y) :: (repState (pairsW, cW)).1, cW')) := by
        dsimp only [innerR, adaptHandler, detAdaptHandler, midR, typedScheme, detScheme]
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
        rw [hlogR]
        simp only [ROMSignature.forgerWorldImpl,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
          OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
          StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
        rw [← PMF.bind_pure_comp]
        rfl
      rw [hinlL, hinlR, PMF.map_comp]
      refine PMF.bind_congr_on_support _ _ _ fun (y, cW') _ => ?_
      simp only [Function.comp_def, repState, List.map_cons, decodePreimageWord_encOption,
        clipPreimageWord_map_val_self]
    | inr w =>
      have hinrL :
          innerL (Sum.inr w) (pairsW, cW) =
            ((ROMSignature.oracle (BitString (sys.targetLen n)) w).run cW).map
              fun (y, cW') => (y, (pairsW, cW')) := by
        simp only [innerL, ROMSignature.forgerWorldImpl, ROMSignature.logSigning,
          StateT.run, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          ProbOracleComp.runWith_pure, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.pure_map]
        rfl
      have hinrR :
          innerR (Sum.inr w) (repState (pairsW, cW)) =
            ((ROMSignature.oracle (BitString (sys.targetLen n)) w).run cW).map
              fun (y, cW') => (y, (repState (pairsW, cW)).1, cW') := by
        simp only [innerR, adaptHandler, detAdaptHandler, midR, ROMSignature.forgerWorldImpl,
          ROMSignature.logSigning, StateT.run, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.monad_bind_eq_bind,
          PMF.map_bind, PMF.pure_map]
        rfl
      rw [hinrL, hinrR, PMF.map_comp]
      rfl
  have hrun := oracleRunWith_map_state_of_invariant innerL innerR repState (fun _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun q s _ => hstep q s) (A.forge pk coins) ([], []) trivial
  have hrep0 : repState ([], []) = ([], []) := rfl
  rw [hL_eq, hR_eq, ← hrep0, ← hrun, PMF.bind_map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨msig, pairsW, cW⟩ hsup => ?_
  have hmsig_bound :
      ∀ x, decodePreimageWord msig.2 = some x → x.length ≤ bound :=
    hforgeBound (pk, sk) coins _ innerL ([], []) (pairsW, cW) msig hkeys hcoinsSup hsup
  have hclip := clipPreimageWord_map_val_eq bound hmsig_bound
  have hmap_fst :
      (List.map (fun x : List Bool × List Bool =>
        (x.1, clipPreimageWord bound (decodePreimageWord x.2))) pairsW).map Prod.fst =
        pairsW.map Prod.fst := by
    simp [List.map_map, Function.comp_def]
  simp only [wordDetScheme, detScheme, wordDetDecodeSig,
    OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
    StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.bind_bind, PMF.pure_bind]
  dsimp only [Function.comp_def, repState]
  refine PMF.bind_congr_on_support _ _ _ fun (y, cW') _ => ?_
  simp only [toBoundedTyped_check_eq, hclip, hmap_fst, list_contains_instBEq_eq_dec]

private theorem eval_detPSDistinguisher_of_oracle
    (sys : WordTrapdoorPreimageSystem) (psBound : ℕ → ℕ) (n bound : ℕ)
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
      ∀ x, decodePreimageWord res.2 = some x → x.length ≤ bound)
    (pk : List Bool) (hpk : ∃ sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support)
    (O_w : ProbComp (List Bool))
    (O_t : Unit → ProbComp (BitString (sys.targetLen n) × Option (BoundedWord bound)))
    (hO_bound : ∀ yxWord ∈ (ProbComp.eval O_w).support, yxWord.length ≤ psBound n)
    (hO_eq : ProbComp.eval O_w =
      (ProbComp.eval (O_t ())).map
        (fun yx => encPair encBits (encOption encBits)
          (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val))) :
    ProbComp.eval
        ((detPSDistinguisherWord sys psBound keyC keyD c d k Control machine n pk).run
          (fun _ => O_w)) =
      ProbComp.eval
        ((detPSDistinguisher (toBoundedTyped sys n bound)
          (wordDetProbForgerToTyped sys n bound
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
  unfold detPSDistinguisherWord detPSDistinguisher
  rw [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind]
  rw [ProbOracleComp.run_bind, ProbComp.eval_bind, eval_run_run_interpret]
  unfold wordDetProbForgerToTyped
  dsimp only [ROMSignature.savedCoinForger]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.bind_bind]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  have hcoinsLen : coins.length = savedCoinBudget c d keyC keyD n :=
    support_sampleList_length hcoinsSup
  let stepL : (q : Bool × List Bool) →
      StateT (List (List Bool × DetPSCacheEntry) × List (List Bool)) PMF (List Bool) :=
    fun q st =>
      ProbComp.eval
        ((wordDetPSHandler sys.targetLen psBound (n, pk) q st).run (fun _ => O_w))
  let adaptHandler := detAdaptHandler sys n bound
  let psHandlerT := detPSHandler (M := List Bool)
    (Target := BitString (sys.targetLen n)) (Preimage := BoundedWord bound)
  let midR : (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool × (BitString (sys.targetLen n) × Option (BoundedWord bound))) ×
          List (List Bool))
        PMF (ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (BoundedWord bound))
          (BitString (sys.targetLen n)) q) :=
    fun q st => ProbComp.eval ((psHandlerT q st).run O_t)
  let stepR : (q : Bool × List Bool) →
      StateT (List (List Bool × (BitString (sys.targetLen n) × Option (BoundedWord bound))) ×
          List (List Bool)) PMF (List Bool) :=
    fun req st =>
      ProbOracleComp.runWith midR
        (OracleComp.interpret adaptHandler
          (ROMSignature.wordQuery (encBitString (sys.targetLen n)) req.1 req.2)) st
  let InvPS : List (List Bool × DetPSCacheEntry) × List (List Bool) → Prop :=
    fun (cacheW, _) => ∀ e ∈ cacheW,
      e.2.1.length = sys.targetLen n ∧ ∀ x, e.2.2 = some x → x.length ≤ bound
  let repEntry : DetPSCacheEntry → BitString (sys.targetLen n) × Option (BoundedWord bound) :=
    fun (yBits, xOpt) => (BitString.ofList (sys.targetLen n) yBits, clipPreimageWord bound xOpt)
  let repPS : List (List Bool × DetPSCacheEntry) × List (List Bool) →
      List (List Bool × (BitString (sys.targetLen n) × Option (BoundedWord bound))) ×
        List (List Bool) :=
    fun (cacheW, signedW) => (cacheW.map fun (m, v) => (m, repEntry v), signedW)
  have hL_prog :
      ProbComp.eval (((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (fun req st => wordDetPSHandler sys.targetLen psBound (n, pk) req st))
        (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
          c d keyC keyD (n, pk, coins))).run ([], [])).run (fun _ => O_w)) =
      OracleComp.runWith stepL (progW coins) ([], []) := by
    rw [hreplayW, eval_run_run_interpret, ProbOracleComp.runWith_interpret]
    congr 1 with q st : 2
    rw [ProbOracleComp.runWith_query]
  have hR_prog :
      ProbOracleComp.runWith midR
        ((OracleComp.interpret adaptHandler
          (ROMSignature.savedWordReplay machine
            (ROMSignature.wordQuery (encBitString (sys.targetLen n)))
            c d keyC keyD (n, pk, coins))) >>= fun res => pure (wordDetDecodeSig bound res))
        ([], []) =
      (OracleComp.runWith stepR (progW coins) ([], [])).map
        fun (res, (cacheT, signedT)) =>
          (wordDetDecodeSig bound res, (cacheT, signedT)) := by
    rw [ROMSignature.savedWordReplay_eq_interpret machine _ c d keyC keyD (n, pk, coins)]
    exact runWith_detAdapt_savedWordReplay_eq sys n bound midR (progW coins) ([], [])
  have hO_bound_yx :
      ∀ yx : BitString (sys.targetLen n) × Option (BoundedWord bound),
        yx ∈ (ProbComp.eval (O_t ())).support →
        (encPair encBits (encOption encBits)
          (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val)).length ≤ psBound n := by
    intro yx hyx
    have hyxW : encPair encBits (encOption encBits)
        (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val) ∈
        (ProbComp.eval O_w).support := by
      rw [hO_eq, PMF.mem_support_map_iff]
      exact ⟨yx, hyx, rfl⟩
    exact hO_bound _ hyxW
  have hinvL :
      ∀ q s, InvPS s → ∀ a s', (a, s') ∈ (stepL q s).support → InvPS s' := by
    intro q ⟨cacheW, signedW⟩ hinv a ⟨cacheW', signedW'⟩ ha
    have hmiss :
        ∀ (outFn : DetPSCacheEntry → List Bool) (signed' : List (List Bool)),
        cacheW.lookup q.2 = none →
        (a, (cacheW', signedW')) ∈
          (ProbComp.eval ((do
            let yxWord ← List.take (psBound n) <$>
              ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), [])
            let yx := decodeWordPSReplyList (sys.targetLen n) yxWord
            return (outFn yx, ((q.2, yx) :: cacheW, signed'))).run fun _ => O_w)).support →
        InvPS (cacheW', signedW') := by
      intro outFn signed' _ hm
      simp only [ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
        ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hm
      obtain ⟨yxWord, ⟨raw, hrawSup, rfl⟩, hst⟩ := hm
      have hlen := hO_bound raw hrawSup
      rw [hO_eq, PMF.mem_support_map_iff] at hrawSup
      obtain ⟨yx, _, rfl⟩ := hrawSup
      have hdec :
          decodeWordPSReplyList (sys.targetLen n)
            (List.take (psBound n) (encPair encBits (encOption encBits)
              (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val))) =
            (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val) := by
        rw [List.take_of_length_le hlen,
          decodeWordPSReplyList_encPair _ (by simp [encBitString_apply])]
      have hst2 := congrArg Prod.snd hst
      dsimp only at hst2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst2
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · rw [hdec]
        refine ⟨by simp [encBitString_apply], fun x hx => ?_⟩
        rw [Option.map_eq_some_iff] at hx
        obtain ⟨xb, _, rfl⟩ := hx
        exact xb.property
      · exact hinv e he
    cases hop : q.1 with
    | true =>
      simp only [stepL, wordDetPSHandler, hop, ↓reduceIte] at ha
      cases hlu : cacheW.lookup q.2 with
      | some yx =>
        simp only [hlu, Option.isSome_some, ↓reduceIte,
          ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at ha
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj ha).2
        exact hinv
      | none =>
        simp only [hlu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ha
        exact hmiss Prod.fst signedW hlu ha
    | false =>
      simp only [stepL, wordDetPSHandler, hop, Bool.false_eq_true, ↓reduceIte] at ha
      cases hlu : cacheW.lookup q.2 with
      | some yx =>
        simp only [hlu, Option.isSome_some, ↓reduceIte,
          ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at ha
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj ha).2
        exact hinv
      | none =>
        simp only [hlu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ha
        exact hmiss (fun yx => encOption encBits yx.2) (q.2 :: signedW) hlu ha
  have hstep :
      ∀ q s, InvPS s → (stepL q s).map (fun (a, s') => (a, repPS s')) = stepR q (repPS s) := by
    intro q ⟨cacheW, signedW⟩ hinv
    have hlu_rep :
        @List.lookup (List Bool) (BitString (sys.targetLen n) × Option (BoundedWord bound))
          (@instBEqOfDecidableEq (List Bool) inferInstance) q.2 (repPS (cacheW, signedW)).1 =
          (cacheW.lookup q.2).map repEntry := by
      rw [list_lookup_instBEq_eq_dec]
      exact list_lookup_map_snd_inst inferInstance repEntry cacheW q.2
    cases hop : q.1 with
    | true =>
      cases hlook : cacheW.lookup q.2 with
      | some entry =>
        have hmem := list_mem_of_lookup_eq_some hlook
        have hinv_e := hinv (q.2, entry) hmem
        have hy_enc : encBitString (sys.targetLen n) (BitString.ofList (sys.targetLen n) entry.1) =
            entry.1 := by
          simp [encBitString_apply, BitString.ofFn_ofList hinv_e.1]
        rw [hlook, Option.map_some] at hlu_rep
        have hL :
            stepL q (cacheW, signedW) = PMF.pure (entry.1, (cacheW, signedW)) := by
          simp only [stepL, wordDetPSHandler, hop, ↓reduceIte, hlook, Option.isSome_some,
            Option.getD_some, ProbOracleComp.run_pure, ProbComp.eval_pure]
        have hR :
            stepR q (repPS (cacheW, signedW)) =
              PMF.pure (entry.1, repPS (cacheW, signedW)) := by
          simp only [stepR, ROMSignature.wordQuery, hop, adaptHandler, detAdaptHandler, midR,
            psHandlerT, detPSHandler, hlu_rep, OracleComp.interpret_map,
            OracleComp.interpret_query, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query, ProbOracleComp.run_pure,
            ProbComp.eval_pure, PMF.pure_map]
          simp [repEntry, hy_enc]
        rw [hL, hR, PMF.pure_map]
      | none =>
        rw [hlook, Option.map_none] at hlu_rep
        have hL :
            stepL q (cacheW, signedW) =
              (ProbComp.eval (O_t ())).map fun yx =>
                (encBitString (sys.targetLen n) yx.1,
                  ((q.2, (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val)) :: cacheW,
                    signedW)) := by
          simp only [stepL, wordDetPSHandler, hop, ↓reduceIte, hlook, Option.isSome_none,
            Bool.false_eq_true, ProbOracleComp.run_bind, ProbOracleComp.run_map,
            ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbComp.eval_bind,
            ProbComp.eval_map, ProbComp.eval_pure, hO_eq, PMF.map_comp, PMF.bind_map]
          dsimp only [Function.comp_def]
          rw [← PMF.bind_pure_comp]
          refine PMF.bind_congr_on_support _ _ _ fun yx hyx => ?_
          have hlen := hO_bound_yx yx hyx
          rw [List.take_of_length_le hlen,
            decodeWordPSReplyList_encPair _ (by simp [encBitString_apply])]
          rfl
        have hR :
            stepR q (repPS (cacheW, signedW)) =
              (ProbComp.eval (O_t ())).map fun yx =>
                (encBitString (sys.targetLen n) yx.1,
                  ((q.2, yx) :: (repPS (cacheW, signedW)).1, signedW)) := by
          simp only [stepR, ROMSignature.wordQuery, hop, adaptHandler, detAdaptHandler, midR,
            psHandlerT, detPSHandler, hlu_rep, OracleComp.interpret_map,
            OracleComp.interpret_query, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query, ProbOracleComp.run_bind,
            ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbComp.eval_bind,
            ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
          rw [← PMF.bind_pure_comp]
          congr 1
        rw [hL, hR, PMF.map_comp]
        refine PMF.map_congr_on_support _ _ _ fun yx _ => ?_
        dsimp only [repPS, repEntry, Function.comp_def]
        simp only [List.map_cons, encBitString_apply, BitString.ofList_ofFn,
          clipPreimageWord_map_val_self]
    | false =>
      cases hlook : cacheW.lookup q.2 with
      | some entry =>
        have hmem := list_mem_of_lookup_eq_some hlook
        have hinv_e := hinv (q.2, entry) hmem
        have hclip := clipPreimageWord_map_val_eq bound hinv_e.2
        rw [hlook, Option.map_some] at hlu_rep
        have hL :
            stepL q (cacheW, signedW) =
              PMF.pure (encOption encBits entry.2, (cacheW, q.2 :: signedW)) := by
          simp only [stepL, wordDetPSHandler, hop, Bool.false_eq_true, ↓reduceIte, hlook,
            Option.isSome_some, Option.getD_some, ProbOracleComp.run_pure, ProbComp.eval_pure]
        have hR :
            stepR q (repPS (cacheW, signedW)) =
              PMF.pure (encOption encBits entry.2,
                ((repPS (cacheW, signedW)).1, q.2 :: signedW)) := by
          simp only [stepR, ROMSignature.wordQuery, hop,
            adaptHandler, detAdaptHandler, midR, psHandlerT, detPSHandler, hlu_rep,
            OracleComp.interpret_query, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, ProbOracleComp.run_pure,
            ProbComp.eval_pure, PMF.pure_bind]
          rw [hclip]
        rw [hL, hR, PMF.pure_map]
      | none =>
        rw [hlook, Option.map_none] at hlu_rep
        have hL :
            stepL q (cacheW, signedW) =
              (ProbComp.eval (O_t ())).map fun yx =>
                (encOption encBits (yx.2.map Subtype.val),
                  ((q.2, (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val)) :: cacheW,
                    q.2 :: signedW)) := by
          simp only [stepL, wordDetPSHandler, hop, Bool.false_eq_true, ↓reduceIte, hlook,
            Option.isSome_none, Bool.false_eq_true, ProbOracleComp.run_bind, ProbOracleComp.run_map,
            ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbComp.eval_bind,
            ProbComp.eval_map, ProbComp.eval_pure, hO_eq, PMF.map_comp, PMF.bind_map]
          dsimp only [Function.comp_def]
          rw [← PMF.bind_pure_comp]
          refine PMF.bind_congr_on_support _ _ _ fun yx hyx => ?_
          have hlen := hO_bound_yx yx hyx
          rw [List.take_of_length_le hlen,
            decodeWordPSReplyList_encPair _ (by simp [encBitString_apply])]
          rfl
        have hR :
            stepR q (repPS (cacheW, signedW)) =
              (ProbComp.eval (O_t ())).map fun yx =>
                (encOption encBits (yx.2.map Subtype.val),
                  ((q.2, yx) :: (repPS (cacheW, signedW)).1, q.2 :: signedW)) := by
          simp only [stepR, ROMSignature.wordQuery, hop,
            adaptHandler, detAdaptHandler, midR, psHandlerT, detPSHandler, hlu_rep,
            OracleComp.interpret_query, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, ProbOracleComp.run_bind,
            ProbOracleComp.run_query, ProbOracleComp.run_pure, ProbComp.eval_bind,
            ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
          rw [← PMF.bind_pure_comp]
          rfl
        rw [hL, hR, PMF.map_comp]
        refine PMF.map_congr_on_support _ _ _ fun yx _ => ?_
        dsimp only [repPS, repEntry, Function.comp_def]
        simp only [List.map_cons, encBitString_apply, BitString.ofList_ofFn,
          clipPreimageWord_map_val_self]
  have hrun := oracleRunWith_map_state_of_invariant stepL stepR repPS InvPS hinvL hstep
    (progW coins) ([], []) (by simp [InvPS])
  have hrep0 : repPS ([], []) = ([], []) := rfl
  rw [ProbOracleComp.run_bind, ProbComp.eval_bind, hL_prog, hR_prog, ← hrep0, ← hrun,
    PMF.map_comp, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨res, cacheW, signedW⟩ hsup => ?_
  have hinv' : InvPS (cacheW, signedW) :=
    oracleRunWith_invariant stepL InvPS hinvL (progW coins) ([], []) (by simp [InvPS])
      res (cacheW, signedW) hsup
  have hmsig_bound :
      ∀ x, decodePreimageWord res.2 = some x → x.length ≤ bound :=
    hforgeBound pk coins _ stepL ([], []) (cacheW, signedW) res hpk hcoinsLen hsup
  have hclip := clipPreimageWord_map_val_eq bound hmsig_bound
  have hlu :
      @List.lookup (List Bool) (BitString (sys.targetLen n) × Option (BoundedWord bound))
        (@instBEqOfDecidableEq (List Bool) inferInstance) res.1 (repPS (cacheW, signedW)).1 =
        (cacheW.lookup res.1).map repEntry := by
    rw [list_lookup_instBEq_eq_dec]
    exact list_lookup_map_snd_inst inferInstance repEntry cacheW res.1
  dsimp only [repPS, wordDetDecodeSig, DetPSReplayOut.msg, DetPSReplayOut.sig,
    DetPSReplayOut.cache, DetPSReplayOut.signed] at hlu ⊢
  cases hlook : cacheW.lookup res.1 with
  | some entry =>
    have hinv_e := hinv' (res.1, entry) (list_mem_of_lookup_eq_some hlook)
    have hy_enc : encBitString (sys.targetLen n) (BitString.ofList (sys.targetLen n) entry.1) =
        entry.1 := by
      simp [encBitString_apply, BitString.ofFn_ofList hinv_e.1]
    rw [hlook, Option.map_some] at hlu
    simp only [list_contains_instBEq_eq_dec, hlu, Option.isSome_some, ↓reduceIte,
      Option.getD_some, ProbOracleComp.run_bind, ProbOracleComp.run_pure, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, toBoundedTyped_check_eq, repEntry, hy_enc, hclip]
  | none =>
    rw [hlook, Option.map_none] at hlu
    simp only [hlu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
    refine bind_sampleList_congr _ _ fun y => ?_
    simp only [list_contains_instBEq_eq_dec, toBoundedTyped_check_eq, hclip, ← encBitString_apply]

private theorem eval_wordPsGame_detPSDistinguisherWord_eq
    (sys : WordTrapdoorPreimageSystem) (psBound : ℕ → ℕ) (n bound : ℕ)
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
      ∀ x, decodePreimageWord res.2 = some x → x.length ≤ bound) :
    ∀ b : Bool,
      (if b then
        ProbComp.eval (wordPsGameSim sys
          (detPSDistinguisherWord sys psBound keyC keyD c d k Control machine) n)
       else
        ProbComp.eval (wordPsGameReal sys
          (detPSDistinguisherWord sys psBound keyC keyD c d k Control machine) n)) =
      (if b then
        ProbComp.eval (psExperimentSim (toBoundedTyped sys n bound)
          (detPSDistinguisher (toBoundedTyped sys n bound)
            (wordDetProbForgerToTyped sys n bound
              (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n))
                c d keyC keyD n)
              (BitString.sampleList (savedCoinBudget c d keyC keyD n)))))
       else
        ProbComp.eval (psExperimentReal (toBoundedTyped sys n bound)
          (detPSDistinguisher (toBoundedTyped sys n bound)
            (wordDetProbForgerToTyped sys n bound
              (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n))
                c d keyC keyD n)
              (BitString.sampleList (savedCoinBudget c d keyC keyD n)))))) :=
  eval_wordPsGame_eq_of_typed sys
    (detPSDistinguisherWord sys psBound keyC keyD c d k Control machine)
    n bound psBound hpsReal hpsSim hboundInv hboundSample
    (detPSDistinguisher (toBoundedTyped sys n bound)
      (wordDetProbForgerToTyped sys n bound
        (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n)) c d keyC keyD n)
        (BitString.sampleList (savedCoinBudget c d keyC keyD n))))
    (fun pk sk hkeys =>
      eval_detPSDistinguisher_of_oracle sys psBound n bound keyC keyD c d k Control machine
        hforgeBound pk ⟨sk, hkeys⟩)

private theorem eval_detPSOneDistinguisher_of_oracle
    (sys : WordTrapdoorPreimageSystem) (psBound : ℕ → ℕ) (n bound : ℕ)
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
      ∀ x, decodePreimageWord res.2 = some x → x.length ≤ bound)
    (pk : List Bool) (sk : List Bool) (hkeys : (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support)
    (O_w : ProbComp (List Bool))
    (O_t : Unit → ProbComp (BitString (sys.targetLen n) × Option (BoundedWord bound)))
    (hO_bound : ∀ yxWord ∈ (ProbComp.eval O_w).support, yxWord.length ≤ psBound n)
    (hO_eq : ProbComp.eval O_w =
      (ProbComp.eval (O_t ())).map
        (fun yx => encPair encBits (encOption encBits)
          (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val))) :
    ProbComp.eval
        ((detPSOneDistinguisherWord sys psBound keyC keyD c d k Control machine n pk).run
          (fun _ => O_w)) =
      ProbComp.eval
        ((detPSOneDistinguisher (toBoundedTyped sys n bound)
          (dyadicSize (savedCoinBudget c d keyC keyD n) - 1)
          (wordDetProbForgerToTyped sys n bound
            (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n))
              c d keyC keyD n)
            (BitString.sampleList (savedCoinBudget c d keyC keyD n))) pk).run O_t) := by
  let budget := savedCoinBudget c d keyC keyD n
  let q_H := dyadicSize budget - 1
  have hdyad_sub : q_H + 1 = dyadicSize budget := by
    have hpos := dyadicSize_pos budget
    dsimp only [q_H]
    omega
  have hbudget_lt : budget < dyadicSize budget := lt_dyadicSize budget
  let progW := fun coins =>
    ROMSignature.savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      c d keyC keyD (n, pk, coins)
  have hreplayW (coins : List Bool) :
      ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
        c d keyC keyD (n, pk, coins) =
      OracleComp.interpret (fun q => ProbOracleComp.query q) (progW coins) :=
    ROMSignature.savedWordReplay_eq_interpret machine _ c d keyC keyD (n, pk, coins)
  unfold detPSOneDistinguisherWord detPSOneDistinguisher
  rw [ProbOracleComp.run_bind, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    ProbOracleComp.run_query, ProbOracleComp.run_query, ProbComp.eval_bind, ProbComp.eval_bind,
    ProbComp.eval_map, hO_eq, PMF.map_comp, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun yxStar hyxStar => ?_
  have hyxW_len := hO_bound _ (by
    rw [hO_eq, PMF.mem_support_map_iff]
    exact ⟨yxStar, hyxStar, rfl⟩)
  have hyStarBits_eq :
      (decodeWordPSReplyList (sys.targetLen n)
        (List.take (psBound n) (encPair encBits (encOption encBits)
          (encBitString (sys.targetLen n) yxStar.1, yxStar.2.map Subtype.val)))).1 =
        encBitString (sys.targetLen n) yxStar.1 := by
    rw [List.take_of_length_le hyxW_len,
      decodeWordPSReplyList_encPair _ (by simp [encBitString_apply])]
  rw [hyStarBits_eq, ProbOracleComp.run_bind, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_bind]
  change (ProbComp.eval (ProbComp.sampleDyadicIndex budget)).bind _ =
    (ProbComp.eval (ProbComp.uniform (Fin (q_H + 1)))).bind _
  rw [bind_sampleDyadicIndex_eq, ProbComp.eval_uniform]
  refine PMF.bind_congr_on_support _ _ _ fun jStar _ => ?_
  have hjStar_lt : jStar.val < dyadicSize budget := jStar.isLt.trans_eq hdyad_sub
  rw [ProbOracleComp.run_bind, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_bind, ProbOracleComp.eval_runState]
  unfold wordDetProbForgerToTyped
  dsimp only [ROMSignature.savedCoinForger]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.bind_bind]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  rw [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind]
  have hcoinsLen : coins.length = budget := support_sampleList_length hcoinsSup
  have hcost_progW :
      OracleComp.IsCostBounded (fun q : Bool × List Bool => if q.1 then 1 else 0)
        (progW coins) budget := by
    have hqb := ROMSignature.isQueryBounded_savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      (fun _ _ => OracleComp.IsCostBounded.query _) c d keyC keyD n pk coins
    exact hqb.of_le fun q => by cases q.1 <;> simp
  let stepL : (q : Bool × List Bool) → StateT DetPSOneState PMF (List Bool) :=
    fun q st =>
      ProbComp.eval (wordDetPSOneSimHandler sys
        ((n, pk), (encBitString (sys.targetLen n) yxStar.1, jStar.val)) q st)
  let TypedCacheEntry :=
    BitString (sys.targetLen n) × Option (Option (BoundedWord bound)) × Option ℕ
  let TypedState := List (List Bool × TypedCacheEntry) × List (List Bool) × ℕ
  let midR : (q : List Bool ⊕ List Bool) →
      StateT TypedState PMF
        (ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (BoundedWord bound))
          (BitString (sys.targetLen n)) q) :=
    fun q st =>
      ProbComp.eval (detPSOneSimHandler (toBoundedTyped sys n bound) pk jStar.val yxStar.1 q st)
  let adaptHandler := detAdaptHandler sys n bound
  let stepR : (q : Bool × List Bool) → StateT TypedState PMF (List Bool) :=
    fun req st =>
      ProbOracleComp.runWith midR
        (OracleComp.interpret adaptHandler
          (ROMSignature.wordQuery (encBitString (sys.targetLen n)) req.1 req.2)) st
  let repEntry : TypedCacheEntry → DetPSOneEntry :=
    fun (y, optX, idxOpt) =>
      (encBitString (sys.targetLen n) y,
        match optX with
        | none =>
          (false, (none, idxOpt.map fun idx => decide (Fin.ofNat (q_H + 1) idx = jStar)))
        | some x =>
          (true, (x.map Subtype.val,
            idxOpt.map fun idx => decide (Fin.ofNat (q_H + 1) idx = jStar))))
  let repR : TypedState → DetPSOneState :=
    fun (cacheT, signedT, hCount) =>
      (cacheT.map fun (m, v) => (m, repEntry v), (signedT, hCount))
  let InvR : ℕ → TypedState → Prop :=
    fun rem st => st.2.2 + rem ≤ budget
  have hInvR_mono : ∀ r₁ r₂ st, r₁ ≤ r₂ → InvR r₂ st → InvR r₁ st := by
    intro r₁ r₂ st hr hinv
    dsimp only [InvR] at hinv ⊢
    omega
  have hL_prog :
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req st => wordDetPSOneSimHandler sys
            ((n, pk), (encBitString (sys.targetLen n) yxStar.1, jStar.val)) req st))
        (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
          c d keyC keyD (n, pk, coins))).run ([], ([], 0))) =
      OracleComp.runWith stepL (progW coins) ([], ([], 0)) := by
    rw [ProbOracleComp.eval_run_interpret_eq_runWith, hreplayW, ProbOracleComp.runWith_interpret]
    congr 1 with q st : 2
    rw [ProbOracleComp.runWith_query]
  have hR_prog :
      ProbOracleComp.runWith midR
        ((OracleComp.interpret adaptHandler
          (ROMSignature.savedWordReplay machine
            (ROMSignature.wordQuery (encBitString (sys.targetLen n)))
            c d keyC keyD (n, pk, coins))) >>= fun res => pure (wordDetDecodeSig bound res))
        ([], [], 0) =
      (OracleComp.runWith stepR (progW coins) ([], [], 0)).map
        fun (res, stR) => (wordDetDecodeSig bound res, stR) := by
    rw [ROMSignature.savedWordReplay_eq_interpret machine _ c d keyC keyD (n, pk, coins)]
    exact runWith_detAdapt_savedWordReplay_eq sys n bound midR (progW coins) ([], [], 0)
  have hpreserve :
      ∀ rem q st, InvR rem st → (if q.1 then 1 else 0) ≤ rem →
        ∀ a st', (a, st') ∈ (stepR q st).support →
          InvR (rem - (if q.1 then 1 else 0)) st' := by
    intro rem q ⟨cacheT, signedT, hCount⟩ hinv hle a ⟨cacheT', signedT', hCount'⟩ ha
    cases hop : q.1 with
    | true =>
      simp only [hop, ↓reduceIte] at hle ⊢
      simp only [stepR, ROMSignature.wordQuery, hop, adaptHandler, detAdaptHandler, midR,
        detPSOneSimHandler, OracleComp.interpret_map, OracleComp.interpret_query,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        PMF.mem_support_map_iff] at ha
      obtain ⟨⟨_, _⟩, hmid, hst⟩ := ha
      obtain ⟨_, rfl⟩ := Prod.mk.inj hst
      cases hlu : @List.lookup (List Bool) TypedCacheEntry
          (@instBEqOfDecidableEq (List Bool) inferInstance) q.2 cacheT with
      | some entry =>
        rcases entry with ⟨y, optX, idxOpt⟩
        simp only [hlu, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmid
        obtain ⟨_, rfl, rfl, rfl⟩ := hmid
        dsimp only [InvR] at hinv ⊢
        omega
      | none =>
        simp only [hlu] at hmid
        by_cases hj : hCount = jStar.val
        · simp only [hj, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff,
            Prod.mk.injEq] at hmid
          obtain ⟨_, rfl, rfl, rfl⟩ := hmid
          dsimp only [InvR] at hinv ⊢
          omega
        · simp only [hj, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmid
          obtain ⟨_, _, _, rfl, rfl, rfl⟩ := hmid
          dsimp only [InvR] at hinv ⊢
          omega
    | false =>
      simp only [hop, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hle ⊢
      simp only [stepR, ROMSignature.wordQuery, hop, adaptHandler, detAdaptHandler, midR,
        detPSOneSimHandler, OracleComp.interpret_query, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at ha
      obtain ⟨⟨_, _⟩, hmid, hst⟩ := ha
      obtain ⟨_, rfl⟩ := Prod.mk.inj hst
      cases hlu : @List.lookup (List Bool) TypedCacheEntry
          (@instBEqOfDecidableEq (List Bool) inferInstance) q.2 cacheT with
      | some entry =>
        rcases entry with ⟨y, optX, idxOpt⟩
        cases optX with
        | some x =>
          simp only [hlu, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmid
          obtain ⟨_, rfl, rfl, rfl⟩ := hmid
          exact hinv
        | none =>
          simp only [hlu, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmid
          obtain ⟨_, rfl, rfl, rfl⟩ := hmid
          exact hinv
      | none =>
        simp only [hlu, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmid
        obtain ⟨_, _, _, rfl, rfl, rfl⟩ := hmid
        exact hinv
  have hstep :
      ∀ rem q st, InvR rem st → (if q.1 then 1 else 0) ≤ rem →
        (stepR q st).map (fun (a, st') => (a, repR st')) = stepL q (repR st) := by
    intro rem q ⟨cacheT, signedT, hCount⟩ hinv hle
    have hlu_rep :
        (repR (cacheT, signedT, hCount)).cache.lookup q.2 =
          (cacheT.lookup q.2).map repEntry := by
      dsimp only [repR, DetPSOneState.cache]
      exact list_lookup_map_snd_inst inferInstance repEntry cacheT q.2
    have hrep_snd : (repR (cacheT, signedT, hCount)).2 = (signedT, hCount) := rfl
    have hEntryLookup : ∀ entry, cacheT.lookup q.2 = some entry →
        (repR (cacheT, signedT, hCount)).cache.lookup q.2 = some (repEntry entry) ∧
        @List.lookup (List Bool) TypedCacheEntry
          (@instBEqOfDecidableEq (List Bool) inferInstance) q.2 cacheT = some entry := by
      intro entry hl
      exact ⟨by rw [hlu_rep, hl, Option.map_some], by rw [list_lookup_instBEq_eq_dec]; exact hl⟩
    cases hop : q.1 with
    | true =>
      simp only [hop, ↓reduceIte] at hle
      have hCount_lt : hCount < dyadicSize budget := by
        dsimp only [InvR] at hinv
        omega
      have hdec_j : decide (Fin.ofNat (q_H + 1) hCount = jStar) = decide (hCount = jStar.val) := by
        congr 1
        simp only [Fin.ext_iff, Fin.val_ofNat, hdyad_sub, Nat.mod_eq_of_lt hCount_lt]
      cases hlook : cacheT.lookup q.2 with
      | some entry =>
        rcases entry with ⟨y, optX, idxOpt⟩
        obtain ⟨hlookW, hlookT⟩ := hEntryLookup (y, optX, idxOpt) hlook
        have hR :
            stepR q (cacheT, signedT, hCount) =
              PMF.pure (encBitString (sys.targetLen n) y, (cacheT, signedT, hCount)) := by
          simp only [stepR, ROMSignature.wordQuery, hop, adaptHandler, detAdaptHandler, midR,
            detPSOneSimHandler, hlookT, OracleComp.interpret_map, OracleComp.interpret_query,
            ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
            ProbComp.eval_pure, PMF.pure_map, Prod.map_apply, id_eq]
        have hL :
            stepL q (repR (cacheT, signedT, hCount)) =
              PMF.pure
                (encBitString (sys.targetLen n) y, repR (cacheT, signedT, hCount)) := by
          simp only [stepL, wordDetPSOneSimHandler, DetPSOneState.cache, hop, ↓reduceIte,
            hlookW, Option.isSome_some, Option.getD_some, ProbComp.eval_pure,
            repEntry, DetPSOneEntry.yBits]
        rw [hR, hL, PMF.pure_map]
      | none =>
        have hlookW : (repR (cacheT, signedT, hCount)).cache.lookup q.2 = none := by
          rw [hlu_rep, hlook, Option.map_none]
        have hlookT :
            @List.lookup (List Bool) TypedCacheEntry
              (@instBEqOfDecidableEq (List Bool) inferInstance) q.2 cacheT = none := by
          rw [list_lookup_instBEq_eq_dec]
          exact hlook
        by_cases hj : hCount = jStar.val
        · have hR :
              stepR q (cacheT, signedT, hCount) =
                PMF.pure (encBitString (sys.targetLen n) yxStar.1,
                  ((q.2, (yxStar.1, none, some hCount)) :: cacheT, signedT, hCount + 1)) := by
            simp only [stepR, ROMSignature.wordQuery, hop, adaptHandler, detAdaptHandler, midR,
              detPSOneSimHandler, hlookT, hj, ↓reduceIte, OracleComp.interpret_map,
              OracleComp.interpret_query, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_query, ProbComp.eval_pure, PMF.pure_map,
              Prod.map_apply, id_eq]
          have hL :
              stepL q (repR (cacheT, signedT, hCount)) =
                PMF.pure (encBitString (sys.targetLen n) yxStar.1,
                  ((q.2, (encBitString (sys.targetLen n) yxStar.1,
                    (false, (none, some true)))) :: (repR (cacheT, signedT, hCount)).1,
                    (signedT, hCount + 1))) := by
            simp only [stepL, wordDetPSOneSimHandler, DetPSOneState.cache, DetPSOneState.signed,
              DetPSOneState.hCount, DetTargetCaller.yStarWord, DetTargetCaller.jVal,
              hop, ↓reduceIte, hlookW, Option.isSome_none, Bool.false_eq_true, hrep_snd]
            simp only [hj, ↓reduceIte, ProbComp.eval_pure]
          rw [hR, hL, PMF.pure_map]
          congr 1
          dsimp only [repR, repEntry]
          rw [List.map_cons]
          dsimp only
          rw [Option.map_some, hdec_j]
          simp [hj]
        · have hR :
              stepR q (cacheT, signedT, hCount) =
                (ProbComp.eval ((toBoundedTyped sys n bound).sampleSimPair pk)).map fun yx =>
                  (encBitString (sys.targetLen n) yx.1,
                    ((q.2, (yx.1, some yx.2, some hCount)) :: cacheT, signedT, hCount + 1)) := by
            simp only [stepR, ROMSignature.wordQuery, hop, adaptHandler, detAdaptHandler, midR,
              detPSOneSimHandler, hlookT, hj, ↓reduceIte, OracleComp.interpret_map,
              OracleComp.interpret_query, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_query, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp]
            rfl
          have hL :
              stepL q (repR (cacheT, signedT, hCount)) =
                (ProbComp.eval ((toBoundedTyped sys n bound).sampleSimPair pk)).map fun yx =>
                  (encBitString (sys.targetLen n) yx.1,
                    ((q.2, (encBitString (sys.targetLen n) yx.1,
                      (true, (yx.2.map Subtype.val, some false)))) ::
                      (repR (cacheT, signedT, hCount)).1, (signedT, hCount + 1))) := by
            simp only [stepL, wordDetPSOneSimHandler, DetPSOneState.cache, DetPSOneState.signed,
              DetPSOneState.hCount, DetTargetCaller.n, DetTargetCaller.pk, DetTargetCaller.jVal,
              hop, ↓reduceIte, hlookW, Option.isSome_none, Bool.false_eq_true, hrep_snd]
            simp only [hj, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]
            rw [wordSampleSimPair_eq_map sys n bound
              (fun s hs => hboundSample (pk, sk) hkeys s hs), PMF.bind_map, ← PMF.bind_pure_comp]
            rfl
          rw [hR, hL, PMF.map_comp]
          refine PMF.map_congr_on_support _ _ _ fun yx _ => ?_
          dsimp only [repR, repEntry, Function.comp_def]
          rw [List.map_cons]
          dsimp only
          rw [Option.map_some, hdec_j]
          simp [hj]
    | false =>
      cases hlook : cacheT.lookup q.2 with
      | some entry =>
        rcases entry with ⟨y, optX, idxOpt⟩
        obtain ⟨hlookW, hlookT⟩ := hEntryLookup (y, optX, idxOpt) hlook
        cases optX with
        | some x =>
          have hR :
              stepR q (cacheT, signedT, hCount) =
                PMF.pure (encOption encBits (x.map Subtype.val),
                  (cacheT, q.2 :: signedT, hCount)) := by
            simp only [stepR, ROMSignature.wordQuery, hop, adaptHandler, detAdaptHandler, midR,
              detPSOneSimHandler, hlookT, OracleComp.interpret_query, ProbOracleComp.runWith_bind,
              ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, ProbComp.eval_pure,
              PMF.pure_bind]
          have hL :
              stepL q (repR (cacheT, signedT, hCount)) =
                PMF.pure (encOption encBits (x.map Subtype.val),
                  ((repR (cacheT, signedT, hCount)).1, (q.2 :: signedT, hCount))) := by
            simp only [stepL, wordDetPSOneSimHandler, DetPSOneState.cache, DetPSOneState.signed,
              DetPSOneState.hCount, hop, Bool.false_eq_true, ↓reduceIte, hlookW,
              Option.isSome_some, Option.getD_some, hrep_snd, ProbComp.eval_pure,
              repEntry, DetPSOneEntry.xOpt]
          rw [hR, hL, PMF.pure_map]
        | none =>
          have hR :
              stepR q (cacheT, signedT, hCount) =
                PMF.pure (encOption encBits none, (cacheT, q.2 :: signedT, hCount)) := by
            simp only [stepR, ROMSignature.wordQuery, hop, adaptHandler, detAdaptHandler, midR,
              detPSOneSimHandler, hlookT, OracleComp.interpret_query, ProbOracleComp.runWith_bind,
              ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, ProbComp.eval_pure,
              PMF.pure_bind, Option.map_none]
          have hL :
              stepL q (repR (cacheT, signedT, hCount)) =
                PMF.pure (encOption encBits none,
                  ((repR (cacheT, signedT, hCount)).1, (q.2 :: signedT, hCount))) := by
            simp only [stepL, wordDetPSOneSimHandler, DetPSOneState.cache, DetPSOneState.signed,
              DetPSOneState.hCount, hop, Bool.false_eq_true, ↓reduceIte, hlookW,
              Option.isSome_some, Option.getD_some, hrep_snd, ProbComp.eval_pure,
              repEntry, DetPSOneEntry.xOpt]
          rw [hR, hL, PMF.pure_map]
      | none =>
        have hlookW : (repR (cacheT, signedT, hCount)).cache.lookup q.2 = none := by
          rw [hlu_rep, hlook, Option.map_none]
        have hlookT :
            @List.lookup (List Bool) TypedCacheEntry
              (@instBEqOfDecidableEq (List Bool) inferInstance) q.2 cacheT = none := by
          rw [list_lookup_instBEq_eq_dec]
          exact hlook
        have hR :
            stepR q (cacheT, signedT, hCount) =
              (ProbComp.eval ((toBoundedTyped sys n bound).sampleSimPair pk)).map fun yx =>
                (encOption encBits (yx.2.map Subtype.val),
                  ((q.2, (yx.1, some yx.2, none)) :: cacheT, q.2 :: signedT, hCount)) := by
          simp only [stepR, ROMSignature.wordQuery, hop, adaptHandler, detAdaptHandler, midR,
            detPSOneSimHandler, hlookT, OracleComp.interpret_query, ProbOracleComp.runWith_bind,
            ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, ProbComp.eval_bind,
            ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp]
          rfl
        have hL :
            stepL q (repR (cacheT, signedT, hCount)) =
              (ProbComp.eval ((toBoundedTyped sys n bound).sampleSimPair pk)).map fun yx =>
                (encOption encBits (yx.2.map Subtype.val),
                  ((q.2, (encBitString (sys.targetLen n) yx.1,
                    (true, (yx.2.map Subtype.val, none)))) :: (repR (cacheT, signedT, hCount)).1,
                    (q.2 :: signedT, hCount))) := by
          simp only [stepL, wordDetPSOneSimHandler, DetPSOneState.cache, DetPSOneState.signed,
            DetPSOneState.hCount, DetTargetCaller.n, DetTargetCaller.pk, hop, Bool.false_eq_true,
            ↓reduceIte, hlookW, Option.isSome_none, Bool.false_eq_true, hrep_snd,
            ProbComp.eval_bind, ProbComp.eval_pure]
          rw [wordSampleSimPair_eq_map sys n bound
            (fun s hs => hboundSample (pk, sk) hkeys s hs), PMF.bind_map, ← PMF.bind_pure_comp]
          rfl
        rw [hR, hL, PMF.map_comp]
        rfl
  have hrun := oracleRunWith_map_state_of_costBounded
    (fun q : Bool × List Bool => if q.1 then 1 else 0) stepR stepL repR InvR
    hpreserve hstep (progW coins) budget ([], [], 0) hcost_progW (by simp [InvR])
  have hrep0 : repR ([], [], 0) = ([], ([], 0)) := rfl
  rw [hL_prog, hR_prog, ← hrep0, ← hrun, PMF.bind_map, PMF.bind_map]
  dsimp only [Function.comp_def]
  have hinv_end :
      ∀ (prog : OracleComp ROMSignature.RawWordSpec (List Bool × List Bool)) (rem : ℕ)
        (st : TypedState),
        OracleComp.IsCostBounded (fun q : Bool × List Bool => if q.1 then 1 else 0) prog rem →
        InvR rem st →
        ∀ res st', (res, st') ∈ (OracleComp.runWith stepR prog st).support → InvR 0 st' := by
    intro prog
    induction prog with
    | pure a =>
      intro rem st _ hinv res st' hsup
      change (res, st') ∈ (PMF.pure (a, st)).support at hsup
      rw [PMF.mem_support_pure_iff] at hsup
      obtain ⟨_, hst⟩ := Prod.mk.inj hsup
      rw [hst]
      exact hInvR_mono 0 rem st (Nat.zero_le rem) hinv
    | liftBind q k ih =>
      intro rem st hcost hinv res st' hsup
      rw [OracleComp.IsCostBounded.liftBind_iff] at hcost
      rcases hcost with ⟨hq, hk⟩
      rw [oracleRunWith_liftBind, PMF.mem_support_bind_iff] at hsup
      obtain ⟨⟨a, st₁⟩, ha, hsup'⟩ := hsup
      exact ih a (rem - (if q.1 then 1 else 0)) st₁ (hk a)
        (hpreserve rem q st hinv hq a st₁ ha) res st' hsup'
  refine PMF.bind_congr_on_support _ _ _ fun ⟨res, cacheT, signedT, hCount⟩ hsup => ?_
  have hCount_lt : hCount < dyadicSize budget := by
    have hinv0 := hinv_end (progW coins) budget ([], [], 0) hcost_progW (by simp [InvR])
      res (cacheT, signedT, hCount) hsup
    dsimp only [InvR] at hinv0
    omega
  have hdec_j : decide (Fin.ofNat (q_H + 1) hCount = jStar) = decide (hCount = jStar.val) := by
    congr 1
    simp only [Fin.ext_iff, Fin.val_ofNat, hdyad_sub, Nat.mod_eq_of_lt hCount_lt]
  have hmsig_bound : ∀ x, decodePreimageWord res.2 = some x → x.length ≤ bound :=
    hforgeBound pk coins _ stepR ([], [], 0) (cacheT, signedT, hCount) res
      ⟨sk, hkeys⟩ hcoinsLen hsup
  have hclip := clipPreimageWord_map_val_eq bound hmsig_bound
  have hlu :
      (repR (cacheT, signedT, hCount)).cache.lookup res.1 =
        (cacheT.lookup res.1).map repEntry := by
    dsimp only [repR, DetPSOneState.cache]
    exact list_lookup_map_snd_inst inferInstance repEntry cacheT res.1
  dsimp only [repR, wordDetDecodeSig, DetPSOneReplayOut.msg, DetPSOneReplayOut.sig,
    DetPSOneReplayOut.state, DetPSOneState.cache, DetPSOneState.signed,
    DetPSOneState.hCount] at hlu ⊢
  cases hlook : cacheT.lookup res.1 with
  | some entry =>
    rcases entry with ⟨y, optX, idxOpt⟩
    have hlookT :
        @List.lookup (List Bool) TypedCacheEntry
          (@instBEqOfDecidableEq (List Bool) inferInstance) res.1 cacheT =
            some (y, optX, idxOpt) := by
      rw [list_lookup_instBEq_eq_dec]
      exact hlook
    rw [hlook, Option.map_some] at hlu
    simp only [hlookT, hlu, Option.isSome_some, ↓reduceIte, Option.getD_some,
      ProbOracleComp.run_pure, ProbComp.eval_pure, list_contains_instBEq_eq_dec,
      toBoundedTyped_check_eq, hclip, repEntry, DetPSOneEntry.yBits, DetPSOneEntry.matchedJ]
    cases optX <;> cases idxOpt
    · simp only [Option.map_none, Option.getD_none]
      have hbeq :
          (hCount == jStar.val) =
            decide (Fin.ofNat (dyadicSize (savedCoinBudget c d keyC keyD n) - 1 + 1) hCount =
              jStar) := by
        change (hCount == jStar.val) = decide (Fin.ofNat (q_H + 1) hCount = jStar)
        rw [hdec_j]
        cases Decidable.em (hCount = jStar.val) with
        | inl h => simp [h]
        | inr h => simp [h]
      rw [hbeq]
    · simp only [Option.map_some, Option.getD_some]
      rfl
    · simp only [Option.map_none, Option.getD_none]
      have hbeq :
          (hCount == jStar.val) =
            decide (Fin.ofNat (dyadicSize (savedCoinBudget c d keyC keyD n) - 1 + 1) hCount =
              jStar) := by
        change (hCount == jStar.val) = decide (Fin.ofNat (q_H + 1) hCount = jStar)
        rw [hdec_j]
        cases Decidable.em (hCount = jStar.val) with
        | inl h => simp [h]
        | inr h => simp [h]
      rw [hbeq]
    · simp only [Option.map_some, Option.getD_some]
      rfl
  | none =>
    have hlookT :
        @List.lookup (List Bool) TypedCacheEntry
          (@instBEqOfDecidableEq (List Bool) inferInstance) res.1 cacheT = none := by
      rw [list_lookup_instBEq_eq_dec]
      exact hlook
    rw [hlook, Option.map_none] at hlu
    simp only [hlookT, hlu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_pure,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
    refine bind_sampleList_congr _ _ fun y => ?_
    have hbeq :
        (hCount == jStar.val) =
          decide (Fin.ofNat (dyadicSize (savedCoinBudget c d keyC keyD n) - 1 + 1) hCount =
            jStar) := by
      change (hCount == jStar.val) = decide (Fin.ofNat (q_H + 1) hCount = jStar)
      rw [hdec_j]
      cases Decidable.em (hCount = jStar.val) with
      | inl h => simp [h]
      | inr h => simp [h]
    simp only [list_contains_instBEq_eq_dec, toBoundedTyped_check_eq, hclip,
      ← encBitString_apply, hbeq]

private theorem eval_wordPsGame_detPSOneDistinguisherWord_eq
    (sys : WordTrapdoorPreimageSystem) (psBound : ℕ → ℕ) (n bound : ℕ)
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
      ∀ x, decodePreimageWord res.2 = some x → x.length ≤ bound) :
    ∀ b : Bool,
      (if b then
        ProbComp.eval (wordPsGameSim sys
          (detPSOneDistinguisherWord sys psBound keyC keyD c d k Control machine) n)
       else
        ProbComp.eval (wordPsGameReal sys
          (detPSOneDistinguisherWord sys psBound keyC keyD c d k Control machine) n)) =
      (if b then
        ProbComp.eval (psExperimentSim (toBoundedTyped sys n bound)
          (detPSOneDistinguisher (toBoundedTyped sys n bound)
            (dyadicSize (savedCoinBudget c d keyC keyD n) - 1)
            (wordDetProbForgerToTyped sys n bound
              (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n))
                c d keyC keyD n)
              (BitString.sampleList (savedCoinBudget c d keyC keyD n)))))
       else
        ProbComp.eval (psExperimentReal (toBoundedTyped sys n bound)
          (detPSOneDistinguisher (toBoundedTyped sys n bound)
            (dyadicSize (savedCoinBudget c d keyC keyD n) - 1)
            (wordDetProbForgerToTyped sys n bound
              (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n))
                c d keyC keyD n)
              (BitString.sampleList (savedCoinBudget c d keyC keyD n)))))) :=
  eval_wordPsGame_eq_of_typed sys
    (detPSOneDistinguisherWord sys psBound keyC keyD c d k Control machine)
    n bound psBound hpsReal hpsSim hboundInv hboundSample
    (detPSOneDistinguisher (toBoundedTyped sys n bound)
      (dyadicSize (savedCoinBudget c d keyC keyD n) - 1)
      (wordDetProbForgerToTyped sys n bound
        (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n)) c d keyC keyD n)
        (BitString.sampleList (savedCoinBudget c d keyC keyD n))))
    (fun pk sk hkeys => eval_detPSOneDistinguisher_of_oracle sys psBound n bound hboundSample
      keyC keyD c d k Control machine hforgeBound pk sk hkeys)

private theorem eval_wordTargetGame_detInverterWord_eq
    (sys : WordTrapdoorPreimageSystem) (n bound : ℕ)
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
      ∀ x, decodePreimageWord res.2 = some x → x.length ≤ bound) :
    ProbComp.eval (wordTargetGame sys
      (detInverterWord sys keyC keyD c d k Control machine) n) =
      ProbComp.eval (Signature.targetExperiment (toBoundedTyped sys n bound).toRawScheme
        (fun _ => ProbComp.uniform (BitString (sys.targetLen n)))
        (detInverter (toBoundedTyped sys n bound)
          (dyadicSize (savedCoinBudget c d keyC keyD n) - 1)
          (wordDetProbForgerToTyped sys n bound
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
    detInverterWord, detInverter, ProbComp.eval_bind, ProbComp.eval_pure]
  change ((ProbComp.eval (sys.keyGen n)).bind _) = ((ProbComp.eval (sys.keyGen n)).bind _)
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  simp only [ProbComp.eval_uniform, PMF.bind_bind]
  refine bind_sampleList_congr _ _ fun yStar => ?_
  simp only [← encBitString_apply]
  rw [bind_sampleDyadicIndex_eq]
  refine PMF.bind_congr_on_support _ _ _ fun jStar _ => ?_
  rw [ProbOracleComp.eval_runState]
  unfold wordDetProbForgerToTyped
  dsimp only [ROMSignature.savedCoinForger]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.bind_bind]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  have hcoinsLen : coins.length = savedCoinBudget c d keyC keyD n :=
    support_sampleList_length hcoinsSup
  let stepL : (q : Bool × List Bool) → StateT DetInvState PMF (List Bool) :=
    fun q st =>
      ProbComp.eval
        (wordDetInvHandler sys ((n, pk), (encBitString (sys.targetLen n) yStar, jStar.val)) q st)
  let adaptHandler := detAdaptHandler sys n bound
  let invHandlerT := detInvHandler (M := List Bool) (toBoundedTyped sys n bound) pk jStar.val yStar
  let midR : (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool × (BitString (sys.targetLen n) ×
          Option (Option (BoundedWord bound)))) × ℕ)
        PMF (ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (BoundedWord bound))
          (BitString (sys.targetLen n)) q) :=
    fun q st => ProbComp.eval (invHandlerT q st)
  let stepR : (q : Bool × List Bool) →
      StateT (List (List Bool × (BitString (sys.targetLen n) ×
          Option (Option (BoundedWord bound)))) × ℕ)
        PMF (List Bool) :=
    fun req st =>
      ProbOracleComp.runWith midR
        (OracleComp.interpret adaptHandler
          (ROMSignature.wordQuery (encBitString (sys.targetLen n)) req.1 req.2)) st
  let InvInv : DetInvState → Prop :=
    fun st => ∀ e ∈ st.cache,
      e.2.yBits.length = sys.targetLen n ∧
      (e.2.isKnown = false → e.2.xOpt = none) ∧
      ∀ x, e.2.xOpt = some x → x.length ≤ bound
  let repEntry : DetInvEntry → BitString (sys.targetLen n) × Option (Option (BoundedWord bound)) :=
    fun entry =>
      (BitString.ofList (sys.targetLen n) entry.yBits,
        if entry.isKnown then some (clipPreimageWord bound entry.xOpt) else none)
  let repInv : DetInvState →
      List (List Bool × (BitString (sys.targetLen n) × Option (Option (BoundedWord bound)))) × ℕ :=
    fun (cacheW, hCount) => (cacheW.map fun (m, v) => (m, repEntry v), hCount)
  have hL_prog :
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun req st => wordDetInvHandler sys
            ((n, pk), (encBitString (sys.targetLen n) yStar, jStar.val)) req st))
        (ROMSignature.savedWordReplay machine (fun op w => ProbOracleComp.query (op, w))
          c d keyC keyD (n, pk, coins))).run ([], 0)) =
      OracleComp.runWith stepL (progW pk coins) ([], 0) := by
    rw [ProbOracleComp.eval_run_interpret_eq_runWith, hreplayW, ProbOracleComp.runWith_interpret]
    congr 1 with q st : 2
    rw [ProbOracleComp.runWith_query]
  have hR_prog :
      ProbOracleComp.runWith midR
        ((OracleComp.interpret adaptHandler
          (ROMSignature.savedWordReplay machine
            (ROMSignature.wordQuery (encBitString (sys.targetLen n)))
            c d keyC keyD (n, pk, coins))) >>= fun res => pure (wordDetDecodeSig bound res))
        ([], 0) =
      (OracleComp.runWith stepR (progW pk coins) ([], 0)).map
        fun (res, stT) => (wordDetDecodeSig bound res, stT) := by
    rw [ROMSignature.savedWordReplay_eq_interpret machine _ c d keyC keyD (n, pk, coins)]
    exact runWith_detAdapt_savedWordReplay_eq sys n bound midR (progW pk coins) ([], 0)
  have hinvL :
      ∀ q s, InvInv s → ∀ a s', (a, s') ∈ (stepL q s).support → InvInv s' := by
    intro q ⟨cacheW, hCount⟩ hinv a ⟨cacheW', hCount'⟩ ha
    have hinv_smp : ∀ {resOut : List Bool × Option (List Bool) → List Bool × DetInvState},
        (a, (cacheW', hCount')) ∈
          (ProbComp.eval (do
            let yx ← sys.wordSampleSimPair n pk
            return resOut yx)).support →
        (∀ yx, (resOut yx).2 = ((q.2, (yx.1, (true, yx.2))) :: cacheW, (resOut yx).2.2)) →
        InvInv (cacheW', hCount') := by
      intro resOut hm hres
      simp only [ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hm
      obtain ⟨yx, hyx, hst⟩ := hm
      simp only [WordTrapdoorPreimageSystem.wordSampleSimPair, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hyx
      obtain ⟨s, hs, rfl⟩ := hyx
      have hst2 := congrArg Prod.snd hst
      dsimp only at hst2
      rw [hres _] at hst2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst2
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · simp only [DetInvEntry.yBits, DetInvEntry.isKnown, DetInvEntry.xOpt]
        refine ⟨sys.eval_length n pk s, (fun hf => by cases hf), fun x hx => ?_⟩
        cases hx
        exact hboundSample (pk, sk) hkeys s hs
      · exact hinv e he
    cases hop : q.1 with
    | true =>
      simp only [stepL, wordDetInvHandler, DetInvState.cache, DetInvState.hCount, hop,
        ↓reduceIte] at ha
      cases hlu : cacheW.lookup q.2 with
      | some entry =>
        simp only [hlu, Option.isSome_some, ↓reduceIte,
          ProbComp.eval_pure, PMF.mem_support_pure_iff] at ha
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj ha).2
        exact hinv
      | none =>
        simp only [hlu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ha
        by_cases hj : hCount = jStar.val
        · simp only [hj, ↓reduceIte, ProbComp.eval_pure, PMF.mem_support_pure_iff] at ha
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj ha).2
          intro e he
          rcases List.mem_cons.mp he with rfl | he
          · simp [DetTargetCaller.yStarWord, DetInvEntry.yBits, DetInvEntry.isKnown,
              DetInvEntry.xOpt, encBitString_apply]
          · exact hinv e he
        · simp only [hj, ↓reduceIte] at ha
          exact hinv_smp ha (fun _ => rfl)
    | false =>
      simp only [stepL, wordDetInvHandler, DetInvState.cache, DetInvState.hCount, hop,
        Bool.false_eq_true, ↓reduceIte] at ha
      cases hlu : cacheW.lookup q.2 with
      | some entry =>
        simp only [hlu, Option.isSome_some, ↓reduceIte,
          ProbComp.eval_pure, PMF.mem_support_pure_iff] at ha
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj ha).2
        exact hinv
      | none =>
        simp only [hlu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ha
        exact hinv_smp ha (fun _ => rfl)
  have hstep :
      ∀ q s, InvInv s → (stepL q s).map (fun (a, s') => (a, repInv s')) = stepR q (repInv s) := by
    intro q ⟨cacheW, hCount⟩ hinv
    have hlu_rep :
        @List.lookup (List Bool)
            (BitString (sys.targetLen n) × Option (Option (BoundedWord bound)))
            (@instBEqOfDecidableEq (List Bool) inferInstance) q.2 (repInv (cacheW, hCount)).1 =
          (cacheW.lookup q.2).map repEntry := by
      rw [list_lookup_instBEq_eq_dec]
      exact list_lookup_map_snd_inst inferInstance repEntry cacheW q.2
    cases hop : q.1 with
    | true =>
      cases hlook : cacheW.lookup q.2 with
      | some entry =>
        have hinv_e := hinv (q.2, entry) (list_mem_of_lookup_eq_some hlook)
        have hy_enc : encBitString (sys.targetLen n)
            (BitString.ofList (sys.targetLen n) entry.yBits) = entry.yBits := by
          simp [encBitString_apply, BitString.ofFn_ofList hinv_e.1]
        rw [hlook, Option.map_some] at hlu_rep
        have hL :
            stepL q (cacheW, hCount) = PMF.pure (entry.yBits, (cacheW, hCount)) := by
          simp only [stepL, wordDetInvHandler, DetInvState.cache, hop, ↓reduceIte, hlook,
            Option.isSome_some, Option.getD_some, ProbComp.eval_pure]
        have hR :
            stepR q (repInv (cacheW, hCount)) =
              PMF.pure (entry.yBits, repInv (cacheW, hCount)) := by
          simp only [stepR, ROMSignature.wordQuery, hop, adaptHandler, detAdaptHandler, midR,
            invHandlerT, detInvHandler, hlu_rep, OracleComp.interpret_map,
            OracleComp.interpret_query, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query, ProbComp.eval_pure, PMF.pure_map]
          simp [repEntry, hy_enc]
        rw [hL, hR, PMF.pure_map]
      | none =>
        rw [hlook, Option.map_none] at hlu_rep
        by_cases hj : hCount = jStar.val
        · subst hj
          have hL :
              stepL q (cacheW, jStar.val) =
                PMF.pure (encBitString (sys.targetLen n) yStar,
                  ((q.2, (encBitString (sys.targetLen n) yStar, (false, none))) :: cacheW,
                    jStar.val + 1)) := by
            simp only [stepL, wordDetInvHandler, DetInvState.cache, DetInvState.hCount,
              DetTargetCaller.yStarWord, DetTargetCaller.jVal, hop, ↓reduceIte, hlook,
              Option.isSome_none, Bool.false_eq_true, ProbComp.eval_pure]
          have hR :
              stepR q (repInv (cacheW, jStar.val)) =
                PMF.pure (encBitString (sys.targetLen n) yStar,
                  ((q.2, (yStar, none)) :: (repInv (cacheW, jStar.val)).1, jStar.val + 1)) := by
            dsimp only [stepR, ROMSignature.wordQuery, adaptHandler, midR,
              invHandlerT, detInvHandler]
            rw [hop]
            simp only [detAdaptHandler, OracleComp.interpret_map, OracleComp.interpret_query,
              ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
            rw [hlu_rep]
            simp only [repInv, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map, Prod.map_apply,
              id_eq]
          rw [hL, hR, PMF.pure_map]
          congr 1
          dsimp only [repInv, repEntry, DetInvEntry.yBits, DetInvEntry.isKnown, DetInvEntry.xOpt]
          simp [encBitString_apply, BitString.ofList_ofFn]
        · have hL :
              stepL q (cacheW, hCount) =
                (ProbComp.eval ((toBoundedTyped sys n bound).sampleSimPair pk)).map fun yx =>
                  (encBitString (sys.targetLen n) yx.1,
                    ((q.2, (encBitString (sys.targetLen n) yx.1,
                      (true, yx.2.map Subtype.val))) :: cacheW, hCount + 1)) := by
            simp only [stepL, wordDetInvHandler, DetInvState.cache, DetInvState.hCount,
              DetTargetCaller.n, DetTargetCaller.pk, DetTargetCaller.jVal, hop, ↓reduceIte, hlook,
              Option.isSome_none, Bool.false_eq_true, hj, ProbComp.eval_bind, ProbComp.eval_pure]
            rw [wordSampleSimPair_eq_map sys n bound
              (fun s hs => hboundSample (pk, sk) hkeys s hs), PMF.bind_map, ← PMF.bind_pure_comp]
            rfl
          have hR :
              stepR q (repInv (cacheW, hCount)) =
                (ProbComp.eval ((toBoundedTyped sys n bound).sampleSimPair pk)).map fun yx =>
                  (encBitString (sys.targetLen n) yx.1,
                    ((q.2, (yx.1, some yx.2)) :: (repInv (cacheW, hCount)).1, hCount + 1)) := by
            dsimp only [stepR, ROMSignature.wordQuery, adaptHandler, midR,
              invHandlerT, detInvHandler]
            rw [hop]
            simp only [detAdaptHandler, OracleComp.interpret_map, OracleComp.interpret_query,
              ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
            rw [hlu_rep]
            simp only [repInv, hj, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq]
            rw [← PMF.bind_pure_comp]
            rfl
          rw [hL, hR, PMF.map_comp]
          refine PMF.map_congr_on_support _ _ _ fun yx _ => ?_
          dsimp only [repInv, repEntry, DetInvEntry.yBits, DetInvEntry.isKnown, DetInvEntry.xOpt,
            Function.comp_def]
          simp only [List.map_cons, ↓reduceIte, encBitString_apply, BitString.ofList_ofFn,
            clipPreimageWord_map_val_self]
    | false =>
      cases hlook : cacheW.lookup q.2 with
      | some entry =>
        have hinv_e := hinv (q.2, entry) (list_mem_of_lookup_eq_some hlook)
        rw [hlook, Option.map_some] at hlu_rep
        cases hk : entry.isKnown with
        | true =>
          have hclip := clipPreimageWord_map_val_eq bound hinv_e.2.2
          have hL :
              stepL q (cacheW, hCount) =
                PMF.pure (encOption encBits entry.xOpt, (cacheW, hCount)) := by
            simp only [stepL, wordDetInvHandler, DetInvState.cache, hop, Bool.false_eq_true,
              ↓reduceIte, hlook, Option.isSome_some, Option.getD_some, ProbComp.eval_pure]
          have hR :
              stepR q (repInv (cacheW, hCount)) =
                PMF.pure (encOption encBits entry.xOpt, repInv (cacheW, hCount)) := by
            simp only [stepR, ROMSignature.wordQuery, hop,
              adaptHandler, detAdaptHandler, midR, invHandlerT, detInvHandler, hlu_rep,
              OracleComp.interpret_query, ProbOracleComp.runWith_bind,
              ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
              repEntry, hk, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind]
            rw [hclip]
          rw [hL, hR, PMF.pure_map]
        | false =>
          have hxnone : entry.xOpt = none := hinv_e.2.1 hk
          have hL :
              stepL q (cacheW, hCount) =
                PMF.pure (encOption encBits none, (cacheW, hCount)) := by
            simp only [stepL, wordDetInvHandler, DetInvState.cache, hop, Bool.false_eq_true,
              ↓reduceIte, hlook, Option.isSome_some, Option.getD_some, ProbComp.eval_pure]
            simp [hxnone]
          have hR :
              stepR q (repInv (cacheW, hCount)) =
                PMF.pure (encOption encBits none, repInv (cacheW, hCount)) := by
            simp only [stepR, ROMSignature.wordQuery, hop,
              adaptHandler, detAdaptHandler, midR, invHandlerT, detInvHandler, hlu_rep,
              OracleComp.interpret_query, ProbOracleComp.runWith_bind,
              ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
            simp [repEntry, hk]
          rw [hL, hR, PMF.pure_map]
      | none =>
        rw [hlook, Option.map_none] at hlu_rep
        have hL :
            stepL q (cacheW, hCount) =
              (ProbComp.eval ((toBoundedTyped sys n bound).sampleSimPair pk)).map fun yx =>
                (encOption encBits (yx.2.map Subtype.val),
                  ((q.2, (encBitString (sys.targetLen n) yx.1,
                    (true, yx.2.map Subtype.val))) :: cacheW, hCount)) := by
          simp only [stepL, wordDetInvHandler, DetInvState.cache, DetTargetCaller.n,
            DetTargetCaller.pk, hop, Bool.false_eq_true, ↓reduceIte, hlook, Option.isSome_none,
            Bool.false_eq_true, ProbComp.eval_bind, ProbComp.eval_pure]
          rw [wordSampleSimPair_eq_map sys n bound
            (fun s hs => hboundSample (pk, sk) hkeys s hs), PMF.bind_map, ← PMF.bind_pure_comp]
          rfl
        have hR :
            stepR q (repInv (cacheW, hCount)) =
              (ProbComp.eval ((toBoundedTyped sys n bound).sampleSimPair pk)).map fun yx =>
                (encOption encBits (yx.2.map Subtype.val),
                  ((q.2, (yx.1, some yx.2)) :: (repInv (cacheW, hCount)).1, hCount)) := by
          dsimp only [stepR, ROMSignature.wordQuery, adaptHandler, midR,
            invHandlerT, detInvHandler]
          rw [hop]
          simp only [detAdaptHandler, OracleComp.interpret_query,
            ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
          rw [hlu_rep]
          simp only [repInv, ProbComp.eval_bind, ProbComp.eval_pure,
            PMF.bind_bind, PMF.pure_bind, ← PMF.bind_pure_comp]
          rfl
        rw [hL, hR, PMF.map_comp]
        refine PMF.map_congr_on_support _ _ _ fun yx _ => ?_
        dsimp only [repInv, repEntry, DetInvEntry.yBits, DetInvEntry.isKnown, DetInvEntry.xOpt,
          Function.comp_def]
        simp only [List.map_cons, ↓reduceIte, encBitString_apply, BitString.ofList_ofFn,
          clipPreimageWord_map_val_self]
  have hrun := oracleRunWith_map_state_of_invariant stepL stepR repInv InvInv hinvL hstep
    (progW pk coins) ([], 0) (by simp [InvInv, DetInvState.cache])
  have hrep0 : repInv ([], 0) = ([], 0) := rfl
  rw [hL_prog, hR_prog, ← hrep0, ← hrun, PMF.map_comp, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨res, st⟩ hsup => ?_
  have hmsig_bound : ∀ x, decodePreimageWord res.2 = some x → x.length ≤ bound :=
    hforgeBound pk coins _ stepL ([], 0) st res ⟨sk, hkeys⟩ hcoinsLen hsup
  have hclip := clipPreimageWord_map_val_eq bound hmsig_bound
  simp only [wordDetDecodeSig, PMF.pure_bind, toBoundedTyped_check_eq, hclip]

/-- Classical ROM EUF-CMA reduction step for `wordDetScheme` under `WordPreimageResistant` and
the novel no-retry `WordPreimageSimulatable` assumption (original to this library, adapting the
`(q_H + 1)` programming argument after `[KosugeXagawa2022]` Theorem 1 with no retry and a random
inversion table instead of a PRF; uniform classical oracle-PPT forgers). -/
theorem wordDetScheme_eufCma_of_wordPreimageSimulatable (sys : WordTrapdoorPreimageSystem)
    (hInv : WordPreimageResistant sys) (hPS : WordPreimageSimulatable sys) :
    ROMSignature.EUFCMA (fun n => encBitString (sys.targetLen n)) (wordDetScheme sys) := by
  refine ROMSignature.EUFCMA.of_negligible fun program hprogram => ?_
  obtain ⟨keyBound, psBound, -, hpsBoundPoly, -, hpsReal, hpsSim⟩ := sys.exists_bounds
  obtain ⟨keyC, keyD, hkeyGenBound⟩ := invTable_len_of_keyGen (sys := sys)
  obtain ⟨k, Control, hfinite, machine, c, d, hreplay, hsaved⟩ :=
    ROMSignature.exists_savedCoinForger hkeyGenBound hprogram
  obtain ⟨bound, hbound_spec⟩ := exists_savedWordReplay_forgePreimage_le sys machine hreplay
    (fun _ => decodePreimageWord) (fun _ w x hx => decodePreimageWord_length_le w hx)
  let budget : ℕ → ℕ := savedCoinBudget c d keyC keyD
  let invW : WordPreimageInverter :=
    detInverterWord sys keyC keyD c d k Control machine
  let psW : WordPSDistinguisher :=
    detPSDistinguisherWord sys psBound keyC keyD c d k Control machine
  let psOneW : WordPSDistinguisher :=
    detPSOneDistinguisherWord sys psBound keyC keyD c d k Control machine
  have hinvW_ppt : invW.IsPPT :=
    isPPT_detInverterWord sys keyC keyD c d k Control machine
  have hpsW_ppt : IsOraclePPT encBool psW :=
    isOraclePPT_detPSDistinguisherWord sys psBound hpsBoundPoly keyC keyD c d k Control machine
  have hpsOneW_ppt : IsOraclePPT encBool psOneW :=
    isOraclePPT_detPSOneDistinguisherWord sys psBound hpsBoundPoly keyC keyD c d k Control machine
  have hinvNeg :
      Negligible fun n => Game.succProbability (ProbComp.eval (wordTargetGame sys invW n)) :=
    hInv invW hinvW_ppt
  have hpsNeg : Negligible fun n =>
      Game.advantage (ProbComp.eval (wordPsGameReal sys psW n))
        (ProbComp.eval (wordPsGameSim sys psW n)) :=
    hPS.negligible psW hpsW_ppt
  have hpsOneNeg : Negligible fun n =>
      Game.advantage (ProbComp.eval (wordPsGameReal sys psOneW n))
        (ProbComp.eval (wordPsGameSim sys psOneW n)) :=
    hPS.negligible psOneW hpsOneW_ppt
  have htargNeg : Negligible fun n => (2 : ℝ≥0)⁻¹ ^ sys.targetLen n :=
    negligible_inv_two_pow_targetLen_of_wordPreimageResistant sys hInv
  have hbudgetPoly : ComputableInPolyTime budget encUnary encUnary := by
    unfold budget savedCoinBudget
    fun_prop
  have hdyadPoly : ComputableInPolyTime (fun n => dyadicSize (budget n)) encUnary encUnary :=
    ComputableInPolyTime.unary_dyadicSize.comp hbudgetPoly
  have hbirthPoly :
      ComputableInPolyTime (fun n => (budget n + dyadicSize (budget n)) *
        (budget n + dyadicSize (budget n))) encUnary encUnary := by
    fun_prop
  have htermMul :
      Negligible fun n =>
        ((dyadicSize (budget n) : ℕ) : ℝ≥0) *
          (Game.succProbability (ProbComp.eval (wordTargetGame sys invW n)) +
          Game.advantage (ProbComp.eval (wordPsGameReal sys psOneW n))
            (ProbComp.eval (wordPsGameSim sys psOneW n))) := by
    negligible using fun n =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_refl _)) bot_le
  have htermBirth :
      Negligible fun n =>
        (((budget n + (dyadicSize (budget n) - 1)).choose 2 : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ sys.targetLen n := by
    have hchoose : ∀ n, (budget n + (dyadicSize (budget n) - 1)).choose 2 ≤
        (budget n + dyadicSize (budget n)) * (budget n + dyadicSize (budget n)) := fun n => by
      have hm : budget n + (dyadicSize (budget n) - 1) ≤ budget n + dyadicSize (budget n) :=
        Nat.add_le_add_left (Nat.sub_le _ _) _
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans
        (Nat.mul_le_mul hm ((Nat.sub_le _ _).trans hm))
    negligible using fun n =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hchoose n)) bot_le
  have hboundAll :
      ∀ n,
        Game.succProbability (ROMSignature.wordEufCmaGame (encBitString (sys.targetLen n))
          (wordDetScheme sys n) (program n)) ≤
        ((dyadicSize (budget n) : ℕ) : ℝ≥0) *
          (Game.succProbability (ProbComp.eval (wordTargetGame sys invW n)) +
          Game.advantage (ProbComp.eval (wordPsGameReal sys psOneW n))
            (ProbComp.eval (wordPsGameSim sys psOneW n))) +
        Game.advantage (ProbComp.eval (wordPsGameReal sys psW n))
          (ProbComp.eval (wordPsGameSim sys psW n)) +
        (((budget n + (dyadicSize (budget n) - 1)).choose 2 : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ sys.targetLen n := by
    intro n
    let encT := encBitString (sys.targetLen n)
    let forger := ROMSignature.savedCoinForger machine encT c d keyC keyD n
    have hcb := ROMSignature.callBounded_savedCoinForger machine encT c d keyC keyD n
    have hgame :
        ROMSignature.wordEufCmaGame encT (wordDetScheme sys n) (program n) =
          ROMSignature.eufCmaGame (wordDetScheme sys n) forger := by
      rw [ROMSignature.eufCmaGame_eq_worldGame]
      unfold ROMSignature.wordEufCmaGame ROMSignature.worldGame
      have hkg :
          (wordDetScheme sys n).keyGen =
            (ProbComp.eval (sys.keyGen n)).bind fun keys =>
              (wordInvTable sys n keys.2).map fun inv =>
                (keys.1, (keys.2, fun w => inv (BitString.ofList (sys.targetLen n) w))) := rfl
      simp only [hkg, PMF.monad_bind_eq_bind]
      rw [PMF.bind_bind, PMF.bind_bind]
      refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
      rw [PMF.bind_map, PMF.bind_map]
      refine PMF.bind_congr_on_support _ _ _ fun invTable _ => ?_
      have hcontains (pairs : List (List Bool × List Bool)) (msg : List Bool) :
          @List.contains (List Bool) instBEqOfDecidableEq (pairs.map Prod.fst) msg =
            (pairs.map Prod.fst).contains msg :=
        Bool.eq_iff_iff.mpr (by simp)
      simpa only [PMF.monad_bind_eq_bind, hcontains, Function.comp_def] using
        ROMSignature.eval_worldRealize_eq_bind (wordDetScheme sys n) keys.1
          (keys.2, fun w => invTable (BitString.ofList (sys.targetLen n) w)) _ _ _
          (hsaved n keys hkeys (BitString (sys.targetLen n)) encT)
          (fun verified ⟨msg, _⟩ pairs => verified && !(pairs.map Prod.fst).contains msg)
    obtain ⟨hboundInv, hboundSample, hforgeOracle, hforgeProb⟩ := hbound_spec n
    rw [hgame, eufCmaGame_wordDetScheme_eq_worldGame sys n (bound n) hboundInv
      forger (BitString.sampleList (budget n)) (BitString.eval_sampleList (budget n)).symm
      hforgeProb]
    have hle := detRomWorldEufCma_succProbability_le (toBoundedTyped sys n (bound n))
      (wordDetProbForgerToTyped sys n (bound n) forger (BitString.sampleList (budget n)))
      (wordDetProbForgerToTyped_callBounded sys n (bound n) forger
        (BitString.sampleList (budget n)) hcb)
    have hinvEq := eval_wordTargetGame_detInverterWord_eq sys n (bound n) hboundSample
      keyC keyD c d k Control machine hforgeOracle
    have hpsRealEq := eval_wordPsGame_detPSDistinguisherWord_eq sys psBound n (bound n)
      (hpsReal n) (hpsSim n) hboundInv hboundSample keyC keyD c d k Control machine hforgeOracle
      false
    have hpsSimEq := eval_wordPsGame_detPSDistinguisherWord_eq sys psBound n (bound n)
      (hpsReal n) (hpsSim n) hboundInv hboundSample keyC keyD c d k Control machine hforgeOracle
      true
    have hpsOneRealEq := eval_wordPsGame_detPSOneDistinguisherWord_eq sys psBound n (bound n)
      (hpsReal n) (hpsSim n) hboundInv hboundSample keyC keyD c d k Control machine hforgeOracle
      false
    have hpsOneSimEq := eval_wordPsGame_detPSOneDistinguisherWord_eq sys psBound n (bound n)
      (hpsReal n) (hpsSim n) hboundInv hboundSample keyC keyD c d k Control machine hforgeOracle
      true
    simp only [Bool.false_eq_true, ↓reduceIte] at hpsRealEq hpsSimEq hpsOneRealEq hpsOneSimEq
    dsimp only [budget]
    dsimp only [Experiment.succProbability, Experiment.advantage] at hle
    rw [← hinvEq, ← hpsRealEq, ← hpsSimEq, ← hpsOneRealEq, ← hpsOneSimEq] at hle
    have hcard : (Fintype.card (BitString (sys.targetLen n)) : ℝ≥0)⁻¹ =
        (2 : ℝ≥0)⁻¹ ^ sys.targetLen n := by
      simp [Fintype.card_bool, inv_pow]
    rw [hcard] at hle
    have hdyad_sub :
        ((dyadicSize (budget n) - 1 : ℕ) : ℝ≥0) + 1 = (dyadicSize (budget n) : ℝ≥0) := by
      have hpos := dyadicSize_pos (budget n)
      exact_mod_cast Nat.sub_add_cancel hpos
    simpa only [budget, hdyad_sub] using hle
  negligible using hboundAll

end Cslib.Crypto.UOV.HashAndSign
