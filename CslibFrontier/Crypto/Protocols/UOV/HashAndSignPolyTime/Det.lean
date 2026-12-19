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
import CslibFrontier.Tactic.SuppCases

/-!
# Asymptotic ROM EUF-CMA security for deterministic unsalted UOV hash-and-sign

Establishes exact `PMF` correspondence between `wordDetScheme` games/reductions and
their typed counterparts in `CslibFrontier/Crypto/Protocols/UOV/HashAndSign.lean`,
yielding `wordDetScheme_eufCma_of_wordPreimageSimulatable`. This promotes the finite
typed classical no-retry ROM reduction to the strict PPT word instance `wordDetScheme`
under novel `WordPreimageSimulatable` (`PS`) and `WordPreimageResistant` (cf.
`[KosugeXagawa2022]`, Figs. 3–4, Defs. 4 & 7, Thm. 1), while the typed query-bounded
theorems and idealized inversion-table `detScheme` in `HashAndSign.lean` retain their
original scope.

## Implementation notes

* `detAdaptHandler` and `detAdaptStep` translate raw word-level signing and random-oracle
  queries from `ROMSignature.savedWordReplay` into typed `DetTypedOracle` calls over
  `BoundedWord bound`. Local simp lemmas `detAdaptStep_true` and `detAdaptStep_false`
  normalize each branch so handler bisimulations work directly at the `PMF` level.
* For the 1-query `PS` distinguisher, `oracleRunWith_map_state_and_invariant_of_costBounded`
  couples state simulation with the query-counter invariant `hCount + rem ≤ budget`,
  keeping `hCount < dyadicSize budget = q_H + 1` so `ℕ`-indexed and `Fin (q_H + 1)`-indexed
  target guesses coincide.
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

/-- Combined cost-bounded state simulation and final-state invariant for `OracleComp.runWith`. -/
private theorem oracleRunWith_map_state_and_invariant_of_costBounded
    {Query : Type} {spec : OracleSpec Query} {α S₁ S₂ : Type}
    (cost : Query → ℕ)
    (stepL : (q : Query) → StateT S₁ PMF (spec q))
    (stepR : (q : Query) → StateT S₂ PMF (spec q))
    (rep : S₁ → S₂)
    (Inv : ℕ → S₁ → Prop)
    (hmono : ∀ r₁ r₂ s, r₁ ≤ r₂ → Inv r₂ s → Inv r₁ s)
    (hstep : ∀ rem q s, Inv rem s → cost q ≤ rem →
      (stepL q s).map (fun (a, s') => (a, rep s')) = stepR q (rep s) ∧
      ∀ a s', (a, s') ∈ (stepL q s).support → Inv (rem - cost q) s') :
    ∀ (program : OracleComp spec α) (rem : ℕ) (s : S₁),
      OracleComp.IsCostBounded cost program rem → Inv rem s →
        (OracleComp.runWith stepL program s).map (fun (a, s') => (a, rep s')) =
          OracleComp.runWith stepR program (rep s) ∧
        ∀ res s', (res, s') ∈ (OracleComp.runWith stepL program s).support → Inv 0 s' := by
  intro program
  induction program with
  | pure a =>
    intro rem s _ hinv
    refine ⟨by simp [OracleComp.runWith_pure, PMF.pure_map], fun res s' hsup => ?_⟩
    change (res, s') ∈ (PMF.pure (a, s)).support at hsup
    supp_cases hsup with ⟨rfl, rfl⟩
    exact hmono 0 rem s' (Nat.zero_le rem) hinv
  | liftBind q k ih =>
    intro rem s hcost hinv
    rcases OracleComp.IsCostBounded.liftBind_iff.mp hcost with ⟨hq, hk⟩
    obtain ⟨hmap, hpres⟩ := hstep rem q s hinv hq
    have hbind : ∀ {S : Type} (step : (q : Query) → StateT S PMF (spec q)) (st : S),
        OracleComp.runWith step (PFunctor.FreeM.liftBind q k) st =
          (step q st).bind fun res => OracleComp.runWith step (k res.1) res.2 := fun _ _ => rfl
    refine ⟨?_, ?_⟩
    · rw [hbind, hbind, ← hmap, PMF.bind_map, PMF.map_bind]
      exact PMF.bind_congr_on_support _ _ _ fun ⟨a, s'⟩ ha =>
        (ih a (rem - cost q) s' (hk a) (hpres a s' ha)).1
    · intro res s' hsup
      supp_cases hsup [hbind] with ⟨⟨a, s₁⟩, ha, hsup'⟩
      exact (ih a (rem - cost q) s₁ (hk a) (hpres a s₁ ha)).2 res s' hsup'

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
  have hbeqL := List.lookup_beq_congr
    (β := BitString (sys.targetLen n) × Option (BoundedWord bound))
    (@instBEqOfDecidableEq (List Bool) inferInstance) inferInstance
  have hbeqMem :=
    List.contains_beq_congr (@instBEqOfDecidableEq (List Bool) inferInstance) inferInstance
  let midR : DetTypedOracle sys n bound _ := fun q st =>
    ProbComp.eval (((detPSHandler (M := List Bool) (Target := BitString (sys.targetLen n))
      (Preimage := BoundedWord bound) q).run st).run O_t)
  let stepL (q : Bool × List Bool) st :=
    ProbComp.eval ((wordDetPSHandler sys.targetLen psBound (n, pk) q st).run (fun _ => O_w))
  let repEntry (yx : BitString (sys.targetLen n) × Option (BoundedWord bound)) : DetPSCacheEntry :=
    (encBitString (sys.targetLen n) yx.1, yx.2.map Subtype.val)
  let repPS (st : List (List Bool × (BitString (sys.targetLen n) × Option (BoundedWord bound))) ×
      List (List Bool)) : List (List Bool × DetPSCacheEntry) × List (List Bool) :=
    (st.1.map fun e => (e.1, repEntry e.2), st.2)
  -- Establish one-step handler simulation between `detPSHandler` and `wordDetPSHandler`.
  have hstep : ∀ q st, (detAdaptStep sys n bound midR q st).map
      (fun (a, st') => (a, repPS st')) = stepL q (repPS st) := by
    intro ⟨b, w⟩ ⟨cacheT, signed⟩
    have hluW := List.lookup_map_snd cacheT repEntry w
    cases hlook : cacheT.lookup w with
    | some entry =>
      cases b <;>
        dsimp only [midR, stepL, repPS, StateT.run] <;>
        simp only [detAdaptStep_false, detAdaptStep_true, detPSHandler, wordDetPSHandler,
          hbeqL, hluW, hlook] <;>
        simp [repEntry, pmf_norm]
    | none =>
      dsimp only [midR, stepL, repPS, StateT.run]
      cases b
      · simp only [detAdaptStep_false, detPSHandler, wordDetPSHandler, hbeqL, hluW]
        simp only [hlook, Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        simp only [runWith_norm, pmf_norm]
        exact (eval_bind_take_decodeWordPSReplyList hO_bound hO_eq (k := fun yx =>
          PMF.pure (encSilentOption encBits yx.2,
            (w, yx) :: cacheT.map fun x => (x.1, repEntry x.2), w :: signed))).symm
      · simp only [detAdaptStep_true, detPSHandler, wordDetPSHandler, hbeqL, hluW]
        simp only [hlook, Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        simp only [runWith_norm, pmf_norm]
        exact (eval_bind_take_decodeWordPSReplyList hO_bound hO_eq (k := fun yx =>
          PMF.pure (yx.1, (w, yx) :: cacheT.map fun x => (x.1, repEntry x.2), signed))).symm
  -- Peel forger coins and lift `hstep` across the full saved-coin replay.
  unfold detPSDistinguisherWord detPSDistinguisher
  rw [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
    ProbOracleComp.run_bind, ProbComp.eval_bind, ProbOracleComp.eval_run_eq_evalWith,
    ProbOracleComp.evalWith_run_interpret]
  simp_rw [← ProbOracleComp.eval_run_eq_evalWith]
  rw [runWith_detAdapt_savedCoinForger_eq, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  have hrun := OracleComp.run_interpret_map_state (detAdaptStep sys n bound midR) stepL repPS hstep
    (ROMSignature.savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      c d keyC keyD (n, pk, coins)) ([], [])
  simp only [← OracleComp.runWith_eq_run_interpret, repPS, List.map_nil] at hrun
  rw [ProbOracleComp.run_bind, ProbComp.eval_bind, ProbOracleComp.eval_run_eq_evalWith,
    ProbOracleComp.evalWith_run_interpret, ROMSignature.runWith_savedWordReplay]
  simp only [← ProbOracleComp.eval_run_eq_evalWith, StateT.run]
  rw [← hrun, PMF.bind_map, PMF.bind_map]
  -- Match the final verification check on cached vs. freshly sampled target words.
  refine PMF.bind_congr_on_support _ _ _ fun ⟨res, cacheT, signed⟩ hsup => ?_
  have hcoinsLen :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hcoinsSup)
  have hclip := clipPreimageWord_map_val_eq bound
    (hforgeBound pk coins _ _ ([], []) (cacheT, signed) res hpk hcoinsLen hsup)
  have hluW := List.lookup_map_snd cacheT repEntry res.1
  dsimp only [Function.comp_apply, repPS, wordDetDecodeSig, DetPSReplayOut.msg,
    DetPSReplayOut.sig, DetPSReplayOut.cache, DetPSReplayOut.signed] at hluW ⊢
  cases hlook : cacheT.lookup res.1 with
  | some entry =>
    simp only [hbeqL, hluW, hlook, hbeqMem, Option.map_some]
    simp [toBoundedTyped_check_eq, hclip, repEntry, pmf_norm]
  | none =>
    simp only [hbeqL, hluW, hlook, hbeqMem, Option.map_none]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
    simp only [ProbComp.eval_uniform, BitString.eval_sampleList, BitString.uniformList,
      PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
    simp [toBoundedTyped_check_eq, hclip]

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
  let budget := savedCoinBudget c d keyC keyD n
  let q_H := dyadicSize budget - 1
  have hqH_eq : dyadicSize budget = q_H + 1 := (Nat.sub_add_cancel (dyadicSize_pos budget)).symm
  have hbudget_lt : budget < q_H + 1 := hqH_eq ▸ lt_dyadicSize budget
  let progW := fun coins =>
    ROMSignature.savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      c d keyC keyD (n, pk, coins)
  -- Peel the single `PS` oracle query, dyadic target-index guess `jStar`, and forger coins.
  unfold detPSOneDistinguisherWord detPSOneDistinguisher
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
    pmf_norm, hO_eq, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun yxStar hyxStar => ?_
  have hyxW_len :=
    hO_bound _ (hO_eq ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨yxStar, hyxStar, rfl⟩)
  rw [List.take_of_length_le hyxW_len,
    decodeWordPSReplyList_encProd _ (by simp [encBitString_apply])]
  simp only [ProbOracleComp.run_sample, ProbComp.eval_uniform, pmf_norm]
  change (ProbComp.eval (ProbComp.sampleDyadicIndex budget)).bind _ = _
  rw [eval_sampleDyadicIndex_eq_map_val budget, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun jStar _ => ?_
  simp only [Function.comp_def, ProbOracleComp.eval_runState, pmf_norm,
    runWith_detAdapt_savedCoinForger_eq]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  -- Set up the cost-bounded simulation invariant `hCount + rem ≤ budget` and one-step handlers.
  have hcost_progW :
      OracleComp.IsCostBounded (fun q : Bool × List Bool => if q.1 then 1 else 0)
        (progW coins) budget :=
    (ROMSignature.isQueryBounded_savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      (fun _ _ => OracleComp.IsCostBounded.query _) c d keyC keyD n pk coins).of_le
      fun q => by cases q.1 <;> simp
  let stepL : (q : Bool × List Bool) → StateT DetPSOneState PMF (List Bool) :=
    fun q st =>
      ProbComp.eval (wordDetPSOneSimHandler sys
        ⟨n, pk, encBitString (sys.targetLen n) yxStar.1, jStar.val⟩ q st)
  let TypedCacheEntry :=
    BitString (sys.targetLen n) × Option (Option (BoundedWord bound)) × Option ℕ
  let TypedState := List (List Bool × TypedCacheEntry) × List (List Bool) × ℕ
  have hbeqL := List.lookup_beq_congr (α := List Bool) (β := TypedCacheEntry)
    (@instBEqOfDecidableEq (List Bool) inferInstance) inferInstance
  have hbeqMem := List.contains_beq_congr (@instBEqOfDecidableEq (List Bool) inferInstance)
    inferInstance
  let midR : DetTypedOracle sys n bound TypedState :=
    fun q st =>
      ProbComp.eval (detPSOneSimHandler (toBoundedTyped sys n bound) pk jStar.val yxStar.1 q st)
  let repEntry : TypedCacheEntry → DetPSOneEntry
    | (y, optX, idxOpt) =>
      ⟨encBitString (sys.targetLen n) y, optX.isSome, optX.join.map Subtype.val,
        idxOpt.map fun idx => decide (Fin.ofNat (q_H + 1) idx = jStar)⟩
  let repR : TypedState → DetPSOneState :=
    fun (cacheT, signedT, hCount) =>
      ⟨cacheT.map fun (m, v) => (m, repEntry v), signedT, hCount⟩
  let InvR : ℕ → TypedState → Prop := fun rem (_, _, hCount) => hCount + rem ≤ budget
  -- Establish combined one-step handler simulation and invariant preservation under `repR`/`InvR`.
  have hstep :
      ∀ rem q st, InvR rem st → (if q.1 then 1 else 0) ≤ rem →
        (detAdaptStep sys n bound midR q st).map (fun (a, st') => (a, repR st')) =
          stepL q (repR st) ∧
        ∀ a st', (a, st') ∈ (detAdaptStep sys n bound midR q st).support →
          InvR (rem - (if q.1 then 1 else 0)) st' := by
    intro rem ⟨b, w⟩ ⟨cacheT, signedT, hCount⟩ hinv hle
    have hluW : (repR (cacheT, signedT, hCount)).cache.lookup w = (cacheT.lookup w).map repEntry :=
      by simpa [repR] using List.lookup_map_snd cacheT repEntry w
    have hsmp := wordSampleSimPair_eq_map sys n bound (fun s hs => hboundSample (pk, sk) hkeys s hs)
    have hpreserve : ∀ a st',
        (a, st') ∈ (detAdaptStep sys n bound midR (b, w) (cacheT, signedT, hCount)).support →
          InvR (rem - (if b then 1 else 0)) st' := by
      rintro a ⟨_, _, _⟩ ha
      dsimp only [InvR] at hinv ⊢
      rcases b with _ | _ <;> simp only [Bool.false_eq_true, ↓reduceIte] at hle ⊢ <;>
        cases hl : cacheT.lookup w with
        | some entry =>
          rcases entry with ⟨_, _ | _, _⟩ <;>
          · supp_cases ha [detAdaptStep_false, detAdaptStep_true, midR, detPSOneSimHandler,
              hbeqL, hl]
            omega
        | none =>
          by_cases hj : hCount = jStar.val <;>
          · supp_cases ha [detAdaptStep_false, detAdaptStep_true, midR, detPSOneSimHandler,
              hbeqL, hl, hj]
            omega
    refine ⟨?_, hpreserve⟩
    dsimp only [stepL, midR, InvR] at hinv ⊢
    cases hlook : cacheT.lookup w with
    | some entry =>
      rcases entry with ⟨y, optX, idxOpt⟩
      rw [hlook, Option.map_some] at hluW
      cases b <;> cases optX <;>
      · simp only [detAdaptStep_false, detAdaptStep_true, detPSOneSimHandler,
          wordDetPSOneSimHandler, hbeqL, hlook, hluW]
        simp [repR, repEntry, pmf_norm]
    | none =>
      rw [hlook, Option.map_none] at hluW
      cases b
      · simp only [detAdaptStep_false, detPSOneSimHandler, wordDetPSOneSimHandler, hbeqL, hlook,
          hluW]
        simp [repR, repEntry, pmf_norm, hsmp]
      · simp only [↓reduceIte] at hle ⊢
        have hCount_lt : hCount < q_H + 1 :=
          Nat.lt_of_le_of_lt ((Nat.le_add_right hCount rem).trans hinv) hbudget_lt
        by_cases hj : hCount = jStar.val
        · simp only [detAdaptStep_true, detPSOneSimHandler, wordDetPSOneSimHandler, hbeqL, hlook,
            hluW]
          simp [hj, repR, repEntry, pmf_norm]
        · simp only [detAdaptStep_true, detPSOneSimHandler, wordDetPSOneSimHandler, hbeqL, hlook,
            hluW, hj, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, repR, pmf_norm, hsmp]
          refine PMF.bind_congr_on_support _ _ _ fun yx _ => ?_
          simp [repEntry, Fin.ext_iff, Nat.mod_eq_of_lt hCount_lt, hj]
  -- Lift the cost-bounded simulation across `progW coins` and match final verification.
  obtain ⟨hrun, hinv0⟩ := oracleRunWith_map_state_and_invariant_of_costBounded
    (fun q : Bool × List Bool => if q.1 then 1 else 0) (detAdaptStep sys n bound midR) stepL repR
    InvR (fun _ _ ⟨_, _, _⟩ hr hi => Nat.le_trans (Nat.add_le_add_left hr _) hi) hstep
    (progW coins) budget ([], [], 0) hcost_progW (by simp [InvR])
  simp only [repR, List.map_nil] at hrun
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ROMSignature.runWith_savedWordReplay,
    ← hrun, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨res, cacheT, signedT, hCount⟩ hsup => ?_
  have hCount_lt : hCount < q_H + 1 :=
    Nat.lt_of_le_of_lt (hinv0 res (cacheT, signedT, hCount) hsup) hbudget_lt
  have hbeq : (hCount == jStar.val) = decide (Fin.ofNat (q_H + 1) hCount = jStar) := by
    by_cases h : hCount = jStar.val <;> simp [h, Fin.ext_iff, Nat.mod_eq_of_lt hCount_lt]
  have hcoinsLen :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hcoinsSup)
  have hclip := clipPreimageWord_map_val_eq bound
    (hforgeBound pk coins _ _ ([], [], 0) (cacheT, signedT, hCount) res ⟨sk, hkeys⟩ hcoinsLen hsup)
  have hlu : (repR (cacheT, signedT, hCount)).cache.lookup res.1 =
      (cacheT.lookup res.1).map repEntry := by
    simpa [repR] using List.lookup_map_snd cacheT repEntry res.1
  dsimp only [Function.comp_apply, repR, wordDetDecodeSig, DetPSOneReplayOut.msg,
    DetPSOneReplayOut.sig, DetPSOneReplayOut.state] at hlu ⊢
  cases hlook : cacheT.lookup res.1 with
  | some entry =>
    rcases entry with ⟨y, optX, idxOpt⟩
    rw [hlook, Option.map_some] at hlu
    simp only [hbeqL, hlook, hlu, hbeqMem]
    cases optX <;> cases idxOpt <;>
      simp [hclip, repEntry, hbeq]
  | none =>
    rw [hlook, Option.map_none] at hlu
    simp only [hbeqL, hlook, hlu, hbeqMem, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      runWith_norm, pmf_norm, ProbComp.eval_uniform, BitString.eval_sampleList,
      BitString.uniformList]
    refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
    simp [hclip, hbeq]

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
  refine eval_wordTargetGame_eq_toBoundedTyped_of_dyadic sys n bound
    (savedCoinBudget c d keyC keyD n) _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl)
    fun pk sk hkeys yStar jStar => ?_
  simp only [pmf_norm, ProbOracleComp.eval_runState, runWith_detAdapt_savedCoinForger_eq]
  refine PMF.bind_congr_on_support _ _ _ fun coins hcoinsSup => ?_
  let stepL : (q : Bool × List Bool) → StateT DetInvState PMF (List Bool) :=
    fun q st =>
      ProbComp.eval
        (wordDetInvHandler sys ⟨n, pk, encBitString (sys.targetLen n) yStar, jStar.val⟩ q st)
  let TypedCacheEntry := BitString (sys.targetLen n) × Option (Option (BoundedWord bound))
  have hbeqL := List.lookup_beq_congr (α := List Bool) (β := TypedCacheEntry)
    (@instBEqOfDecidableEq (List Bool) inferInstance) inferInstance
  let midR : DetTypedOracle sys n bound (List (List Bool × TypedCacheEntry) × ℕ) :=
    fun q st =>
      ProbComp.eval (detInvHandler (M := List Bool) (toBoundedTyped sys n bound) pk jStar.val
        yStar q st)
  let repEntry : TypedCacheEntry → DetInvEntry
    | (y, none) => ⟨encBitString (sys.targetLen n) y, false, none⟩
    | (y, some x) => ⟨encBitString (sys.targetLen n) y, true, x.map Subtype.val⟩
  let repInv : List (List Bool × TypedCacheEntry) × ℕ → DetInvState :=
    fun (cacheT, hCount) => ⟨cacheT.map fun (m, v) => (m, repEntry v), hCount⟩
  -- Establish one-step handler simulation between `detInvHandler` and `wordDetInvHandler`.
  have hstep : ∀ q st, (detAdaptStep sys n bound midR q st).map
      (fun (a, st') => (a, repInv st')) = stepL q (repInv st) := by
    intro ⟨b, w⟩ ⟨cacheT, hCount⟩
    have hluW : (repInv (cacheT, hCount)).cache.lookup w = (cacheT.lookup w).map repEntry := by
      simpa [repInv] using List.lookup_map_snd cacheT repEntry w
    have hsmp := wordSampleSimPair_eq_map sys n bound (fun s hs => hboundSample (pk, sk) hkeys s hs)
    dsimp only [stepL, midR]
    cases hlook : cacheT.lookup w with
    | some entry =>
      rcases entry with ⟨y, optX⟩
      rw [hlook, Option.map_some] at hluW
      cases b <;> cases optX <;>
        simp only [detAdaptStep_false, detAdaptStep_true, detInvHandler, wordDetInvHandler,
          hbeqL, hlook, hluW] <;>
        simp [repInv, repEntry, pmf_norm]
    | none =>
      rw [hlook, Option.map_none] at hluW
      cases b
      · simp only [detAdaptStep_false, detInvHandler, wordDetInvHandler, hbeqL, hlook, hluW]
        simp [repInv, repEntry, pmf_norm, hsmp]
      · by_cases hj : hCount = jStar.val
        · simp only [detAdaptStep_true, detInvHandler, wordDetInvHandler, hbeqL, hlook, hluW]
          simp [hj, repInv, repEntry, pmf_norm]
        · simp only [detAdaptStep_true, detInvHandler, wordDetInvHandler, hbeqL, hlook, hluW]
          simp [hj, repInv, repEntry, pmf_norm, hsmp]
  -- Lift `hstep` across the saved-coin replay and match target verification via `hforgeBound`.
  have hrun := OracleComp.run_interpret_map_state (detAdaptStep sys n bound midR) stepL repInv hstep
    (ROMSignature.savedWordReplay machine
      (fun op w => OracleComp.query (spec := ROMSignature.RawWordSpec) (op, w))
      c d keyC keyD (n, pk, coins)) ([], 0)
  simp only [← OracleComp.runWith_eq_run_interpret, repInv, List.map_nil] at hrun
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ROMSignature.runWith_savedWordReplay,
    ← hrun, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨res, st⟩ hsup => ?_
  have hcoinsLen :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hcoinsSup)
  have hclip := clipPreimageWord_map_val_eq bound
    (hforgeBound pk coins _ _ ([], 0) st res ⟨sk, hkeys⟩ hcoinsLen hsup)
  simp [wordDetDecodeSig, toBoundedTyped_check_eq, hclip]

end SavedCoinReplay

/-! ### Asymptotic ROM EUF-CMA security theorem -/

/-- Classical ROM EUF-CMA reduction step for `wordDetScheme` under `WordPreimageResistant` and
the novel no-retry `WordPreimageSimulatable` assumption (original to this library, adapting the
`(q_H + 1)` programming argument after `[KosugeXagawa2022]` Theorem 1 with no retry and a random
inversion table instead of a PRF; uniform classical oracle-PPT forgers). -/
theorem wordDetScheme_eufCma_of_wordPreimageSimulatable (sys : WordTrapdoorPreimageSystem)
    (hInv : WordPreimageResistant sys) (hPS : WordPreimageSimulatable sys) :
    ROMSignature.EUFCMA (fun n => encBitString (sys.targetLen n)) (wordDetScheme sys) := by
  refine ROMSignature.EUFCMA.of_negligible fun program hprogram => ?_
  -- Extract polynomial key/reply bounds, the saved-coin replay machine, and preimage bounds.
  obtain ⟨_, psBound, -, hpsBoundPoly, -, hpsReal, hpsSim⟩ := sys.exists_bounds
  obtain ⟨keyC, keyD, hkeyGenBound⟩ := invTable_len_of_keyGen (sys := sys)
  obtain ⟨k, Control, hfinite, machine, c, d, hreplay, hsaved⟩ :=
    ROMSignature.exists_savedCoinForger hkeyGenBound hprogram
  obtain ⟨bound, hbound_spec⟩ := exists_savedWordReplay_forgePreimage_le sys machine hreplay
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
