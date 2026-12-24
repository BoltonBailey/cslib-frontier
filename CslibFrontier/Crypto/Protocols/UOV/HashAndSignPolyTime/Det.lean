/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.DetPrograms
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible

/-!
# Asymptotic ROM EUF-CMA security for deterministic unsalted hash-and-sign trapdoor signatures

Establishes exact `PMF` correspondence between `wordDetScheme` games/reductions and
their typed counterparts in `CslibFrontier/Crypto/Protocols/UOV/HashAndSign.lean`,
yielding `wordDetScheme_eufCma_of_wordPreimageSimulatable`. This promotes the finite
typed classical no-retry ROM reduction to strict (oracle-)PPT word reductions and
forgers over a generic `WordTrapdoorPreimageSystem` (no concrete UOV instance supplied)
under novel `WordPreimageSimulatable` (`PS`) and `WordPreimageResistant` (cf.
`[KosugeXagawa2022]`, Figs. 3-4, Defs. 4 & 7, Thm. 1). The word-level scheme
`wordDetScheme` itself remains an idealized, non-PPT `wordInvTable` (`PMF.pi`) scheme
with no PRF derandomization (matching `Basic.lean`), and the typed query-bounded
theorems and idealized inversion-table `detScheme` in `HashAndSign.lean` retain their
original scope.

## Implementation notes

* `detAdaptHandler` and `detAdaptStep` translate raw word-level signing and random-oracle
  queries from `ROMSignature.savedWordReplay` into typed `DetTypedOracle` calls over
  `BoundedWord bound`. Local simp lemmas `detAdaptStep_true` and `detAdaptStep_false`
  normalize each branch so handler bisimulations work directly at the `PMF` level.
* For `detPSDistinguisherWord`, `detPSOneDistinguisherWord`, and `detInverterWord`, each
  reduction directly wraps its canonical typed counterpart at `sys.toTyped n`; the bridge lemmas
  only unclip `BoundedWord bound` preimages to `List Bool` via `Subtype.val`.
-/

public section

namespace Cslib.Crypto.UOV.HashAndSign

open Probability OracleComp Protocols Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- Typed-domain query adapter mapping deterministic word `ForgerSpec` queries to typed
`ForgerSpec` queries. -/
private noncomputable def detAdaptHandler (sys : WordTrapdoorPreimageSystem) (n bound : ℕ) :
    (q : List Bool ⊕ List Bool) →
      ProbOracleComp (ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (BoundedWord bound))
        (BitString (sys.targetLen n)))
        (ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool)
          (BitString (sys.targetLen n)) q)
  | Sum.inl m => do
    let x ← ProbOracleComp.query
      (spec := ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (BoundedWord bound))
        (BitString (sys.targetLen n))) (Sum.inl m)
    pure (encSilentOption encBits (x.map Subtype.val))
  | Sum.inr w =>
    ProbOracleComp.query
      (spec := ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (BoundedWord bound))
        (BitString (sys.targetLen n))) (Sum.inr w)

/-- Typed deterministic output decoder mapping a forged word `(mStar, sigWord)` to
`(mStar, xOpt)`. -/
private noncomputable def wordDetDecodeSig (bound : ℕ) (msig : List Bool × List Bool) :
    List Bool × Option (BoundedWord bound) :=
  (msig.1, clipPreimageWord bound (decodePreimageWord msig.2))

/-- Typed-domain adapter mapping a saved-coin word forger `A` against `wordDetScheme` to a
probabilistic `ForgerSpec` adversary against `detScheme (toBoundedTyped sys n bound)`. -/
private noncomputable def wordDetProbForgerToTyped (sys : WordTrapdoorPreimageSystem)
    (n bound : ℕ)
    (A : ROMSignature.Forger (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString (sys.targetLen n)))
    (coinSampler : ProbComp A.Coins) :
    List Bool → ProbOracleComp
      (ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (BoundedWord bound))
        (BitString (sys.targetLen n)))
      (List Bool × Option (BoundedWord bound)) :=
  fun pk => do
    let coins ← ProbOracleComp.sample coinSampler
    let res ← OracleComp.interpret (detAdaptHandler sys n bound) (A.forge pk coins)
    pure (wordDetDecodeSig bound res)

/-- Typed `ForgerSpec` oracle with state `State` over bounded preimages. -/
private abbrev DetTypedOracle (sys : WordTrapdoorPreimageSystem) (n bound : ℕ) (State : Type) :=
  (q : List Bool ⊕ List Bool) → StateT State PMF
    (ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (BoundedWord bound))
      (BitString (sys.targetLen n)) q)

/-- Raw word request `req` answered by routing it through `detAdaptHandler` into `midR`. -/
private noncomputable def detAdaptStep (sys : WordTrapdoorPreimageSystem) (n bound : ℕ)
    {State : Type} (midR : DetTypedOracle sys n bound State) (req : Bool × List Bool) :
    StateT State PMF (List Bool) :=
  ProbOracleComp.runWith midR
    (OracleComp.interpret (detAdaptHandler sys n bound)
      (ROMSignature.wordQuery (encBitString (sys.targetLen n)) req.1 req.2))

/-! ### Typed-domain adapter lemmas and EUF-CMA world-game bridge -/

section TypedAdapter

variable (sys : WordTrapdoorPreimageSystem) (n bound : ℕ)

private theorem wordDetProbForgerToTyped_callBounded
    (A : ROMSignature.Forger (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString (sys.targetLen n)))
    (coinSampler : ProbComp A.Coins) {q_S q_H : ℕ}
    (hA : A.CallBounded q_S q_H) :
    ProbForgerCallBounded (wordDetProbForgerToTyped sys n bound A coinSampler)
      q_S (dyadicSize q_H - 1) := by
  have hle : q_H ≤ dyadicSize q_H - 1 := Nat.le_sub_one_of_lt (lt_dyadicSize q_H)
  intro pk
  have hrun (b : ℕ) (cost : List Bool ⊕ List Bool → ℕ)
      (hcb : ∀ coins, OracleComp.IsCostBounded cost (A.forge pk coins) b) :
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost)
        (wordDetProbForgerToTyped sys n bound A coinSampler pk) b := by
    dsimp only [wordDetProbForgerToTyped]
    simpa only [Nat.zero_add, Nat.add_zero, ProbOracleComp.sample_eq_liftLeft] using
      (OracleComp.IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl) coinSampler).bind
        fun coins =>
          (OracleComp.IsCostBounded.interpret (fun q => by
            cases q with
            | inl m =>
              exact ((OracleComp.IsCostBounded.query (Sum.inr (Sum.inl m))).bind
                fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simp)
            | inr w =>
              exact (OracleComp.IsCostBounded.query (Sum.inr (Sum.inr w))).mono (by simp))
            (hcb coins)).bind fun _ => OracleComp.IsCostBounded.pure _ 0
  exact ⟨hrun q_S ROMSignature.signingCost fun coins => (hA pk coins).1,
    (hrun q_H ROMSignature.hashCost fun coins => (hA pk coins).2).mono hle⟩

@[local simp]
private theorem detAdaptStep_true {State : Type} (midR : DetTypedOracle sys n bound State)
    (w : List Bool) (st : State) :
    detAdaptStep sys n bound midR (true, w) st =
      (midR (.inr w) st).map fun (y, st') => (encBitString (sys.targetLen n) y, st') := by
  simp only [detAdaptStep, ROMSignature.wordQuery, detAdaptHandler, interp_norm, runWith_norm]
  rfl

@[local simp]
private theorem detAdaptStep_false {State : Type} (midR : DetTypedOracle sys n bound State)
    (m : List Bool) (st : State) :
    detAdaptStep sys n bound midR (false, m) st =
      (midR (.inl m) st).map fun (x, st') =>
        (encSilentOption encBits (x.map Subtype.val), st') := by
  simp only [detAdaptStep, ROMSignature.wordQuery, detAdaptHandler, interp_norm, runWith_norm]
  rw [← PMF.bind_pure_comp]
  rfl

private theorem eufCmaGame_wordDetScheme_eq_worldGame (hboundInv : sysInvBound sys n ≤ bound)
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
  unfold ROMSignature.eufCmaGame ROMSignature.worldGame
  have hkg :
      (wordDetScheme sys n).keyGen =
        (ProbComp.eval (sys.keyGen n)).bind fun keys =>
          (wordInvTable sys n keys.2).map fun inv =>
            (keys.1, (keys.2, fun w => inv (BitString.ofList (sys.targetLen n) w))) := rfl
  conv_rhs =>
    arg 1
    dsimp only [detScheme]
  simp only [hkg, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  rw [← wordInvTable_eq_map sys n bound hboundInv hkeys, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun tblT _ => ?_
  let skW : WordDetSK :=
    (sk, fun w => (tblT (BitString.ofList (sys.targetLen n) w)).map Subtype.val)
  let typedScheme := detScheme (M := List Bool) (toBoundedTyped sys n bound)
  dsimp only [Function.comp_def]
  rw [hcoins, eval_world_eufCmaAccept]
  dsimp only [wordDetProbForgerToTyped]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  let innerL := ROMSignature.handler (wordDetScheme sys n) skW
  let midR : DetTypedOracle sys n bound _ := ROMSignature.handler typedScheme (sk, tblT)
  let innerR : (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool × BitString (sys.targetLen n)) × List (List Bool)) PMF
        (ROMSignature.ForgerSpec (List Bool) (List Bool) (List Bool)
          (BitString (sys.targetLen n)) q) :=
    fun q => ProbOracleComp.runWith midR (detAdaptHandler sys n bound q)
  have hstep : innerL = innerR := by
    funext q ⟨cW, signed⟩
    cases q with
    | inl m =>
      dsimp only [innerL, innerR, detAdaptHandler, midR, typedScheme]
      simp only [runWith_norm, ROMSignature.handler, wordDetScheme, detScheme, skW, interp_norm,
        pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun (y, cW') _ => ?_
      simp [encBitString_apply]
    | inr w =>
      simp [innerL, innerR, midR, detAdaptHandler, ROMSignature.handler, runWith_norm, pmf_norm]
  rw [Function.comp_apply, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_interpret,
    ← OracleComp.runWith_eq_run_interpret, PMF.bind_bind]
  change (OracleComp.runWith innerL _ _).bind _ =
    (OracleComp.runWith innerR (A.forge pk coins) ([], [])).bind _
  rw [← hstep]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨msig, cW, signed⟩ hsup => ?_
  have hclip := clipPreimageWord_map_val_eq bound
    (hforgeBound (pk, sk) coins _ innerL ([], []) (cW, signed) msig hkeys hcoinsSup hsup)
  dsimp only [wordDetScheme, typedScheme, detScheme, wordDetDecodeSig]
  simp only [runWith_norm, interp_norm, PMF.map, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun (y, cW') _ => ?_
  simp [hclip]

end TypedAdapter

/-! ### Saved-coin replay bisimulations for `PS`, 1-query `PS`, and `INV` -/

/-- Every forged signature word of the saved-coin replay of `machine`, run against any stateful
oracle on an honest public key and a full-length coin tape, decodes to a preimage of length at most
`bound`. -/
private def DetForgeBound (sys : WordTrapdoorPreimageSystem) (n bound keyC keyD c d k : ℕ)
    (Control : Type) (machine : Turing.MultiTapePTM k Bool Control Bool) : Prop :=
  ∀ (pk coins : List Bool) (State : Type)
    (oracle : Bool × List Bool → StateT State PMF (List Bool)) (s s' : State)
    (res : List Bool × List Bool),
    (∃ sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support) →
    coins.length = savedCoinBudget c d keyC keyD n →
    (res, s') ∈ (OracleComp.runWith oracle
      (ROMSignature.savedWordReplay machine (fun op w => OracleComp.query (op, w))
        c d keyC keyD (n, pk, coins)) s).support →
    ∀ x, decodePreimageWord res.2 = some x → x.length ≤ bound

section SavedCoinReplay

variable (sys : WordTrapdoorPreimageSystem) (n bound keyC keyD c d k : ℕ)
  (Control : Type) (machine : Turing.MultiTapePTM k Bool Control Bool)

/-- Peels the forger coins off the typed adapter of `savedCoinForger` and runs the raw-call replay
against `detAdaptStep`. -/
private theorem runWith_detAdapt_savedCoinForger_eq (pk : List Bool) {State : Type}
    (midR : DetTypedOracle sys n bound State) (s : State) :
    ProbOracleComp.runWith midR
      (wordDetProbForgerToTyped sys n bound
        (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n)) c d keyC keyD n)
        (BitString.sampleList (savedCoinBudget c d keyC keyD n)) pk) s =
      (ProbComp.eval (BitString.sampleList (savedCoinBudget c d keyC keyD n))).bind fun coins =>
        (OracleComp.runWith (detAdaptStep sys n bound midR)
          (ROMSignature.savedWordReplay machine
            (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
            c d keyC keyD (n, pk, coins)) s).map
          fun (res, st) => (wordDetDecodeSig bound res, st) := by
  unfold wordDetProbForgerToTyped
  dsimp only [ROMSignature.savedCoinForger]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun coins => ?_)
  rw [Function.comp_apply, ProbOracleComp.runWith_bind,
    ROMSignature.savedWordReplay_eq_interpret (query := ROMSignature.wordQuery _),
    OracleComp.interpret_interpret, ProbOracleComp.runWith_interpret]
  simp only [ProbOracleComp.runWith_pure]
  rfl

/-- State-bisimulation bridge equating `wordDetTypedReplayForger` against `midL` with
`wordDetProbForgerToTyped` of `savedCoinForger` against `midR` under `DetForgeBound`. -/
private theorem runWith_wordDetTypedReplayForger_eq_detAdapt
    (pk : List Bool) (hpk : ∃ sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support)
    (hforgeBound : DetForgeBound sys n bound keyC keyD c d k Control machine)
    {S₁ S₂ : Type}
    (midL : (q : List Bool ⊕ List Bool) → StateT S₁ PMF
      (ROMSignature.ForgerSpec (List Bool) (List Bool) (Option (List Bool))
        (BitString (sys.targetLen n)) q))
    (midR : DetTypedOracle sys n bound S₂)
    (rep : S₂ → S₁)
    (hstep : ∀ q st,
      (detAdaptStep sys n bound midR q st).map (fun (a, st') => (a, rep st')) =
        detRoutedStep (sys.targetLen n) midL q (rep st))
    (s₂ : S₂) :
    ProbOracleComp.runWith midL
      (wordDetTypedReplayForger sys keyC keyD c d k Control machine n pk) (rep s₂) =
    (ProbOracleComp.runWith midR
      (wordDetProbForgerToTyped sys n bound
        (ROMSignature.savedCoinForger machine (encBitString (sys.targetLen n)) c d keyC keyD n)
        (BitString.sampleList (savedCoinBudget c d keyC keyD n)) pk) s₂).map
      fun ((m, xOpt), st) => ((m, xOpt.map Subtype.val), rep st) := by
  rw [runWith_wordDetTypedReplayForger, runWith_detAdapt_savedCoinForger_eq, PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  have hcoinsLen :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hcoinsSup)
  have hrun := OracleComp.run_interpret_map_state (detAdaptStep sys n bound midR)
    (detRoutedStep (sys.targetLen n) midL) rep hstep
    (ROMSignature.savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      c d keyC keyD (n, pk, coins)) s₂
  simp only [← OracleComp.runWith_eq_run_interpret] at hrun
  rw [← hrun, PMF.map_comp, PMF.map_comp]
  refine PMF.map_congr_on_support _ _ _ fun ⟨res, st⟩ hsup => ?_
  have hclip := clipPreimageWord_map_val_eq bound
    (hforgeBound pk coins _ _ s₂ st res hpk hcoinsLen hsup)
  simp only [Function.comp_def, wordDetDecodeSig, hclip]

private theorem eval_detPSDistinguisher_of_oracle (psBound : ℕ → ℕ)
    (hforgeBound : DetForgeBound sys n bound keyC keyD c d k Control machine)
    (pk : List Bool) (hpk : ∃ sk, (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support)
    (O_w : ProbComp (List Bool))
    (O_t : Unit → ProbComp (BitString (sys.targetLen n) × Option (BoundedWord bound)))
    (hO_bound : ∀ yxWord ∈ (ProbComp.eval O_w).support, yxWord.length ≤ psBound n)
    (hO_eq : ProbComp.eval O_w =
      (ProbComp.eval (O_t ())).map
        (fun yx => encProd encBits (encSilentOption encBits)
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
  have hO_dec := eval_map_take_decodeWordPSReply (Option.map Subtype.val) hO_bound hO_eq
  have hbeqB := List.lookup_beq_congr
    (β := BitString (sys.targetLen n) × Option (BoundedWord bound))
    (@instBEqOfDecidableEq (List Bool) inferInstance) inferInstance
  have hbeqU := List.lookup_beq_congr
    (β := BitString (sys.targetLen n) × Option (List Bool))
    (@instBEqOfDecidableEq (List Bool) inferInstance) inferInstance
  let O_w' : Unit → ProbComp (BitString (sys.targetLen n) × Option (List Bool)) :=
    fun _ => (fun w => decodeWordPSReply (sys.targetLen n) (List.take (psBound n) w)) <$> O_w
  let repEntry (yx : BitString (sys.targetLen n) × Option (BoundedWord bound)) :=
    (yx.1, yx.2.map Subtype.val)
  let repPS (st : List (List Bool × (BitString (sys.targetLen n) × Option (BoundedWord bound))) ×
      List (List Bool)) :=
    (st.1.map fun e => (e.1, repEntry e.2), st.2)
  dsimp only [detPSDistinguisherWord]
  rw [ProbOracleComp.run_simulate]
  simp only [ProbOracleComp.run_map, ProbOracleComp.run_query]
  change ProbComp.eval ((detPSDistinguisher (sys.toTyped n) _ pk).run O_w') = _
  unfold detPSDistinguisher
  simp only [ProbOracleComp.run_bind, ProbComp.eval_bind, ProbOracleComp.eval_run_eq_evalWith,
    ProbOracleComp.evalWith_run_interpret]
  simp_rw [← ProbOracleComp.eval_run_eq_evalWith]
  let midL := fun q st => ProbComp.eval (((detPSHandler (M := List Bool) q).run st).run O_w')
  let midR : DetTypedOracle sys n bound _ :=
    fun q st => ProbComp.eval (((detPSHandler (M := List Bool) q).run st).run O_t)
  rw [show ([], []) = repPS ([], []) from rfl,
    runWith_wordDetTypedReplayForger_eq_detAdapt sys n bound keyC keyD c d k Control machine pk hpk
      hforgeBound midL midR repPS (fun ⟨b, w⟩ ⟨cacheT, signed⟩ => by
        have hluW := List.lookup_map_snd cacheT repEntry w
        cases hlook : cacheT.lookup w <;> cases b <;>
        · simp only [detAdaptStep_false, detAdaptStep_true, detRoutedStep, midL, midR,
            detPSHandler, StateT.run, hbeqB, hbeqU, hluW, hlook, Option.map_some, Option.map_none,
            runWith_norm, pmf_norm, O_w', hO_dec, repPS]
          rfl) ([], []),
    PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨m, xOpt⟩, cacheT, signed⟩ _ => ?_
  have hluW := List.lookup_map_snd cacheT repEntry m
  dsimp only [Function.comp_def, repPS] at hluW ⊢
  cases hlook : cacheT.lookup m with
  | some entry =>
    simp only [hbeqB, hbeqU, hluW, hlook, Option.map_some, repEntry, runWith_norm, pmf_norm,
      sys.toTyped_check_eq, toBoundedTyped_check_eq]
  | none =>
    simp only [hbeqB, hbeqU, hluW, hlook, Option.map_none, runWith_norm, pmf_norm,
      ProbComp.eval_uniform]
    refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
    simp only [sys.toTyped_check_eq, toBoundedTyped_check_eq]

private theorem eval_detPSOneDistinguisher_of_oracle (psBound : ℕ → ℕ)
    (hboundSample : ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
      ∀ s ∈ (ProbComp.eval (sys.samplePreimage n keys.1)).support, s.length ≤ bound)
    (hforgeBound : DetForgeBound sys n bound keyC keyD c d k Control machine)
    (pk : List Bool) (sk : List Bool) (hkeys : (pk, sk) ∈ (ProbComp.eval (sys.keyGen n)).support)
    (O_w : ProbComp (List Bool))
    (O_t : Unit → ProbComp (BitString (sys.targetLen n) × Option (BoundedWord bound)))
    (hO_bound : ∀ yxWord ∈ (ProbComp.eval O_w).support, yxWord.length ≤ psBound n)
    (hO_eq : ProbComp.eval O_w =
      (ProbComp.eval (O_t ())).map
        (fun yx => encProd encBits (encSilentOption encBits)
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
  have hO_dec := eval_map_take_decodeWordPSReply (Option.map Subtype.val) hO_bound hO_eq
  have hbeqB := List.lookup_beq_congr
    (β := BitString (sys.targetLen n) × Option (Option (BoundedWord bound)) × Option ℕ)
    (@instBEqOfDecidableEq (List Bool) inferInstance) inferInstance
  have hbeqU := List.lookup_beq_congr
    (β := BitString (sys.targetLen n) × Option (Option (List Bool)) × Option ℕ)
    (@instBEqOfDecidableEq (List Bool) inferInstance) inferInstance
  let repEntry (v : BitString (sys.targetLen n) × Option (Option (BoundedWord bound)) × Option ℕ) :=
    (v.1, v.2.1.map (Option.map Subtype.val), v.2.2)
  let repR (st : List (List Bool × (BitString (sys.targetLen n) ×
        Option (Option (BoundedWord bound)) × Option ℕ)) × List (List Bool) × ℕ) :=
    (st.1.map fun e => (e.1, repEntry e.2), st.2.1, st.2.2)
  have hsmp := toBoundedTyped_sampleSimPair_map sys n bound (hboundSample (pk, sk) hkeys)
  dsimp only [detPSOneDistinguisherWord]
  rw [ProbOracleComp.run_simulate]
  simp only [detPSOneDistinguisher, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    ProbOracleComp.run_query, ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_map,
    hO_dec, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun yxStar _ =>
    PMF.bind_congr_on_support _ _ _ fun jStar _ => ?_
  let midL := fun q st =>
    ProbComp.eval (detPSOneSimHandler (M := List Bool) (sys.toTyped n) pk jStar.val yxStar.1 q st)
  let midR : DetTypedOracle sys n bound _ := fun q st =>
    ProbComp.eval
      (detPSOneSimHandler (M := List Bool) (toBoundedTyped sys n bound) pk jStar.val yxStar.1 q st)
  rw [ProbOracleComp.eval_runState, ProbOracleComp.eval_runState,
    show ([], [], 0) = repR ([], [], 0) from rfl,
    runWith_wordDetTypedReplayForger_eq_detAdapt sys n bound keyC keyD c d k Control machine pk
      ⟨sk, hkeys⟩ hforgeBound midL midR repR (fun ⟨b, w⟩ ⟨cacheT, signedT, hCount⟩ => by
        have hluW := List.lookup_map_snd cacheT repEntry w
        rcases hlook : cacheT.lookup w with _ | ⟨y, optX, idxOpt⟩
        · cases b
          · simp only [detAdaptStep_false, detRoutedStep, midL, midR, detPSOneSimHandler, hbeqB,
              hbeqU, hluW, hlook, Option.map_none, repR, pmf_norm, ← hsmp]
            rfl
          · by_cases hj : hCount = jStar.val <;>
            · simp only [detAdaptStep_true, detRoutedStep, midL, midR, detPSOneSimHandler, hbeqB,
                hbeqU, hluW, hlook, Option.map_none, hj, ↓reduceIte, repR, repEntry, pmf_norm,
                ← hsmp]
              rfl
        · cases b <;> cases optX <;>
          · simp only [detAdaptStep_false, detAdaptStep_true, detRoutedStep, midL, midR,
              detPSOneSimHandler, hbeqB, hbeqU, hluW, hlook, Option.map_some, Option.map_none, repR,
              repEntry, pmf_norm]) ([], [], 0),
    PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨m, xOpt⟩, cacheT, signedT, hCount⟩ _ => ?_
  have hluW := List.lookup_map_snd cacheT repEntry m
  dsimp only [Function.comp_def, repR] at hluW ⊢
  cases hlook : cacheT.lookup m with
  | some entry =>
    simp only [hbeqB, hbeqU, hluW, hlook, Option.map_some, repEntry, runWith_norm, pmf_norm,
      sys.toTyped_check_eq, toBoundedTyped_check_eq]
  | none =>
    simp only [hbeqB, hbeqU, hluW, hlook, Option.map_none, runWith_norm, pmf_norm,
      ProbComp.eval_uniform]
    refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
    simp only [sys.toTyped_check_eq, toBoundedTyped_check_eq]

private theorem eval_wordTargetGame_detInverterWord_eq
    (hboundSample : ∀ keys ∈ (ProbComp.eval (sys.keyGen n)).support,
      ∀ s ∈ (ProbComp.eval (sys.samplePreimage n keys.1)).support, s.length ≤ bound)
    (hforgeBound : DetForgeBound sys n bound keyC keyD c d k Control machine) :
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
  have hbeqB := List.lookup_beq_congr
    (β := BitString (sys.targetLen n) × Option (Option (BoundedWord bound)))
    (@instBEqOfDecidableEq (List Bool) inferInstance) inferInstance
  have hbeqU := List.lookup_beq_congr
    (β := BitString (sys.targetLen n) × Option (Option (List Bool)))
    (@instBEqOfDecidableEq (List Bool) inferInstance) inferInstance
  let repEntry (v : BitString (sys.targetLen n) × Option (Option (BoundedWord bound))) :=
    (v.1, v.2.map (Option.map Subtype.val))
  let repInv (st : List (List Bool × (BitString (sys.targetLen n) ×
        Option (Option (BoundedWord bound)))) × ℕ) :=
    (st.1.map fun e => (e.1, repEntry e.2), st.2)
  rw [eval_wordTargetGame_eq]
  simp only [Signature.targetExperiment, TrapdoorPreimageSystem.toRawScheme,
    WordPreimageInverter.toTyped, detInverterWord, detInverter, ProbOracleComp.eval_runState,
    pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys =>
    PMF.bind_congr_on_support _ _ _ fun yStar _ => ?_
  have hsmp := toBoundedTyped_sampleSimPair_map sys n bound (hboundSample (pk, sk) hkeys)
  rw [encBitString_apply, BitString.ofList_ofFn]
  refine PMF.bind_congr_on_support _ _ _ fun jStar _ => ?_
  rw [show ([], 0) = repInv ([], 0) from rfl,
    runWith_wordDetTypedReplayForger_eq_detAdapt sys n bound keyC keyD c d k Control machine pk
      ⟨sk, hkeys⟩ hforgeBound
      (fun q st =>
        ProbComp.eval (detInvHandler (M := List Bool) (sys.toTyped n) pk jStar.val yStar q st))
      (fun q st =>
        ProbComp.eval
          (detInvHandler (M := List Bool) (toBoundedTyped sys n bound) pk jStar.val yStar q st))
      repInv (fun ⟨b, w⟩ ⟨cacheT, hCount⟩ => by
        have hluW := List.lookup_map_snd cacheT repEntry w
        rcases hlook : cacheT.lookup w with _ | ⟨y, optX⟩
        · cases b
          · simp only [detAdaptStep_false, detRoutedStep, detInvHandler, hbeqB, hbeqU,
              hluW, hlook, Option.map_none, repInv, pmf_norm, ← hsmp]
            rfl
          · by_cases hj : hCount = jStar.val <;>
            · simp only [detAdaptStep_true, detRoutedStep, detInvHandler, hbeqB, hbeqU,
                hluW, hlook, Option.map_none, hj, ↓reduceIte, repInv, repEntry, pmf_norm, ← hsmp]
              rfl
        · cases b <;> cases optX <;>
          · simp only [detAdaptStep_false, detAdaptStep_true, detRoutedStep,
              detInvHandler, hbeqB, hbeqU, hluW, hlook, Option.map_some, Option.map_none, repInv,
              repEntry, pmf_norm]) ([], 0),
    PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨_, _⟩, _⟩ _ => ?_
  simp only [Function.comp_def, sys.toTyped_check_eq, toBoundedTyped_check_eq]

end SavedCoinReplay

/-! ### Asymptotic ROM EUF-CMA security theorem -/

/-- Classical ROM EUF-CMA reduction step for `wordDetScheme` over a generic
`WordTrapdoorPreimageSystem` (no concrete UOV instance supplied) under `WordPreimageResistant` and
the novel no-retry `WordPreimageSimulatable` assumption (original to this library, adapting the
`(q_H + 1)` programming argument after `[KosugeXagawa2022]` Theorem 1 with no retry and an
idealized, non-PPT `wordInvTable` (`PMF.pi`) instead of a PRF; uniform classical oracle-PPT
forgers and strict (oracle-)PPT reductions). -/
theorem wordDetScheme_eufCma_of_wordPreimageSimulatable (sys : WordTrapdoorPreimageSystem)
    (hInv : WordPreimageResistant sys) (hPS : WordPreimageSimulatable sys) :
    ROMSignature.EUFCMA (fun n => encBitString (sys.targetLen n)) (wordDetScheme sys) := by
  refine ROMSignature.EUFCMA.of_negligible fun program hprogram => ?_
  -- Extract polynomial key/reply bounds, the saved-coin replay machine, and preimage bounds.
  obtain ⟨_, psBound, -, hpsBoundPoly, -, hpsReal, hpsSim⟩ := sys.exists_bounds
  obtain ⟨keyC, keyD, hkeyGenBound⟩ := invTable_len_of_keyGen (sys := sys)
  obtain ⟨k, Control, hfinite, machine, c, d, _, hsaved⟩ :=
    ROMSignature.exists_savedCoinForger hkeyGenBound hprogram
  obtain ⟨bound, hbound_spec⟩ := exists_savedWordReplay_forgePreimage_le sys machine
    (fun _ => decodePreimageWord) (fun _ w x hx => decodePreimageWord_length_le w hx)
  -- Instantiate the three PPT word reductions and record their negligible advantages.
  let budget := savedCoinBudget c d keyC keyD
  let invW := detInverterWord sys keyC keyD c d k Control machine
  let psW := detPSDistinguisherWord sys psBound keyC keyD c d k Control machine
  let psOneW := detPSOneDistinguisherWord sys psBound keyC keyD c d k Control machine
  have hinvNeg := hInv invW (isPPT_detInverterWord sys keyC keyD c d k Control machine)
  have hpsNeg := hPS.negligible psW
    (isOraclePPT_detPSDistinguisherWord sys psBound hpsBoundPoly keyC keyD c d k Control machine)
  have hpsOneNeg := hPS.negligible psOneW
    (isOraclePPT_detPSOneDistinguisherWord sys psBound hpsBoundPoly keyC keyD c d k Control machine)
  have htargNeg := negligible_inv_two_pow_targetLen_of_wordPreimageResistant sys hInv
  -- Transfer the finite typed EUF-CMA bound at each `n` to the word-level games.
  have hboundAll (n : ℕ) :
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
      simp only [hkg, pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun keys hkeys =>
        PMF.bind_congr_on_support _ _ _ fun invTable _ => ?_
      have hmem := List.contains_beq_congr (@instBEqOfDecidableEq (List Bool) inferInstance)
        inferInstance
      simpa only [PMF.monad_bind_eq_bind, hmem, Function.comp_def] using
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
    have hinvEq := eval_wordTargetGame_detInverterWord_eq sys n (bound n) keyC keyD c d k Control
      machine hboundSample hforgeOracle
    obtain ⟨hpsRealEq, hpsSimEq⟩ := eval_wordPsGame_eq_of_typed sys _ n (bound n) psBound
      (hpsReal n) (hpsSim n) hboundInv hboundSample _ fun pk sk hkeys =>
        eval_detPSDistinguisher_of_oracle sys n (bound n) keyC keyD c d k Control machine psBound
          hforgeOracle pk ⟨sk, hkeys⟩
    obtain ⟨hpsOneRealEq, hpsOneSimEq⟩ := eval_wordPsGame_eq_of_typed sys _ n (bound n) psBound
      (hpsReal n) (hpsSim n) hboundInv hboundSample _ fun pk sk hkeys =>
        eval_detPSOneDistinguisher_of_oracle sys n (bound n) keyC keyD c d k Control machine
          psBound hboundSample hforgeOracle pk sk hkeys
    dsimp only [budget, Experiment.succProbability, Experiment.advantage] at hle ⊢
    rw [← hinvEq, ← hpsRealEq, ← hpsSimEq, ← hpsOneRealEq, ← hpsOneSimEq] at hle
    have hcard : (Fintype.card (BitString (sys.targetLen n)) : ℝ≥0)⁻¹ =
        (2 : ℝ≥0)⁻¹ ^ sys.targetLen n := by simp [Fintype.card_bool, inv_pow]
    have hdyad_sub :
        ((dyadicSize (budget n) - 1 : ℕ) : ℝ≥0) + 1 = (dyadicSize (budget n) : ℝ≥0) := by
      exact_mod_cast Nat.sub_add_cancel (dyadicSize_pos (budget n))
    simpa only [budget, hcard, hdyad_sub] using hle
  negligible using hboundAll

end Cslib.Crypto.UOV.HashAndSign
