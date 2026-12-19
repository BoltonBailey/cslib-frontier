/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinkableRingSig.Unforgeability.Defs
import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Foundations.Data.List.LookupUpdate
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap

/-!
# Functional Random-Oracle Caches and Signing Loop for Word-Level LSAG

This module defines the functional random-oracle cache representation (`LSAGFuncState`,
`IsBoundedCache`), coin-sampling
closeness (`closeTo_lsagSignSampleCoins`), and the functional/deterministic signing loops
(`lsagSignWithCoinsFunc`, `lsagSignDetLoop`, `rotateChal`) shared by the ideal-signing closeness
proofs in `IdealSignSim` and `IdealSign`.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.LSAGFuncState`, `lsagStateToFunc`,
  `IsBoundedCache`, `lsagInsertFunc`, `lsagHashStepFunc`: functional cache view of
  `LSAGOracleState` and lazy RO updates.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.LSAGSignCtx`, `LSAGSimCoins`, `lsagSimCoinsPMF`,
  `lsagSignFuncLoop`, `lsagSignWithCoinsFunc`, `lsagSignDetLoop`,
  `rotateChal`: functional and pre-sampled signing loops.

## Main results

* `closeTo_lsagSignSampleCoins`, `lsagSignWord_toFunc`, `lsagSignFuncLoop_eq_iid`,
  `bind_rotateChal_eq_iid`: real coin-sampling closeness and functional-loop reductions.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM OracleComp
open scoped ENNReal NNReal Cslib.Probability.PMF

namespace DecodablePrimeOrderGroupFamily

/-- Function-table representation of `LSAGOracleState` identifying permutation-equivalent
random-oracle tables. -/
@[ext]
structure LSAGFuncState where
  /-- Functional view `x ↦ table.lookup x` of the random oracle. -/
  cache : List Bool → Option (List Bool)
  /-- Signed `(ring, msg)` pairs recorded during adversary execution. -/
  signedPairs : List (List (List Bool) × List Bool)
  /-- Honest public keys queried via `Sign`. -/
  signedHonestKeys : List (List Bool)

/-- Map `LSAGOracleState` to `LSAGFuncState`. -/
@[expose] def lsagStateToFunc (st : LSAGOracleState) : LSAGFuncState :=
  ⟨fun x => st.table.lookup x, st.signedPairs, st.signedHonestKeys⟩

/-! ### Bounded functional caches and lookup-table projection helpers -/

/-- Bounded functional random-oracle cache predicate: supported keys lie in a list of length
at most `bound`. -/
@[expose] def IsBoundedCache (bound : ℕ) (cache : List Bool → Option (List Bool)) : Prop :=
  ∃ keys : List (List Bool), keys.length ≤ bound ∧ ∀ x, x ∉ keys → cache x = none

/-- Monotonicity of `IsBoundedCache` in the support-size bound. -/
theorem isBoundedCache_mono {b₁ b₂ : ℕ} {c : List Bool → Option (List Bool)}
    (hb : b₁ ≤ b₂) (hc : IsBoundedCache b₁ c) : IsBoundedCache b₂ c :=
  let ⟨keys, hlen, hmiss⟩ := hc
  ⟨keys, hlen.trans hb, hmiss⟩

/-- Updating a bounded functional cache at one key increases the bound by `1`. -/
theorem isBoundedCache_update {b : ℕ} {c : List Bool → Option (List Bool)}
    (hc : IsBoundedCache b c) (x v : List Bool) :
    IsBoundedCache (b + 1) (Function.update c x (some v)) := by
  rcases hc with ⟨keys, hlen, hmiss⟩
  refine ⟨x :: keys, by simp [hlen], fun y hy => ?_⟩
  simp only [List.mem_cons, not_or] at hy
  simpa only [Function.update_of_ne hy.1] using hmiss y hy.2

/-- Any lookup table induces a functional cache bounded by `table.length`. -/
theorem isBoundedCache_of_table_length_le (table : List (List Bool × List Bool)) :
    IsBoundedCache table.length (fun y => table.lookup y) :=
  ⟨table.map Prod.fst, by simp, fun _ hx => List.lookup_eq_none_iff.mpr fun p hp =>
    bne_iff_ne.mpr fun h => hx (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)⟩

/-- Insert entries into a functional cache whenever absent. -/
@[expose] def lsagInsertFunc :
    List (List Bool × List Bool) → (List Bool → Option (List Bool)) →
      (List Bool → Option (List Bool))
  | [], cache => cache
  | kv :: rest, cache =>
    let cache' := match cache kv.1 with
      | some _ => cache
      | none => Function.update cache kv.1 (some kv.2)
    lsagInsertFunc rest cache'

/-- Looking up a key after `lsagInsertFreshTable` agrees with `lsagInsertFunc`. -/
theorem lookup_lsagInsertFreshTable (entries table : List (List Bool × List Bool))
    (x : List Bool) :
    (lsagInsertFreshTable entries table).lookup x =
      lsagInsertFunc entries (fun y => table.lookup y) x := by
  induction entries generalizing table with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    dsimp only [lsagInsertFreshTable, lsagInsertFunc]
    cases table.lookup k with
    | some _ => exact ih table
    | none =>
      simpa only [Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate] using ih ((k, v) :: table)

/-! #### Ideal signing statistical closeness (`lsagSignWord` vs `lsagSignIdeal`) -/

/-- Functional random-oracle hash step mirroring `lsagHashStep` on `cache : List Bool → Option _`.
-/
@[expose] noncomputable def lsagHashStepFunc (m : ℕ) (x : List Bool)
    (cache : List Bool → Option (List Bool)) :
    PMF (List Bool × (List Bool → Option (List Bool))) :=
  match cache x with
  | some ans => PMF.pure (ans, cache)
  | none =>
    (PMF.uniformOfFintype (BitString m)).map fun c =>
      let ans := List.ofFn c
      (ans, Function.update cache x (some ans))

/-- Mapping `lsagHashStep` to its lookup function yields `lsagHashStepFunc`. -/
theorem lsagHashStep_toFunc (m : ℕ) (x : List Bool)
    (table : List (List Bool × List Bool)) :
    (lsagHashStep m x table).map (Prod.map id fun tbl y => tbl.lookup y) =
      lsagHashStepFunc m x (fun y => table.lookup y) := by
  dsimp only [lsagHashStep, lsagHashStepFunc]
  cases table.lookup x with
  | some ans => simp [PMF.pure_map]
  | none =>
    rw [PMF.map_comp]
    refine congrArg (PMF.map · (PMF.uniformOfFintype (BitString m))) (funext fun c => ?_)
    simp only [Function.comp_apply, Prod.map, id_eq]
    congr 1
    exact Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate x (List.ofFn c) table

private theorem closeTo_lsagSignSampleCoins_u (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).map ZMod.val)
      ((ProbComp.eval (F.sampleExp n d)).map (· % F.order d))
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have h := (F.closeTo_uniform_sampleExp n d).map ZMod.val
  rw [PMF.map_comp] at h
  have hrhs : (ProbComp.eval (F.sampleExp n d)).map
        (ZMod.val ∘ (Nat.cast : ℕ → ZMod (F.order d))) =
      (ProbComp.eval (F.sampleExp n d)).map (· % F.order d) := by
    congr 1 with s
    simp only [Function.comp_apply, ZMod.val_natCast]
  rwa [hrhs] at h

/-- Replacing `lsagSignSampleCoins n d k` by exact uniform `(u, sVec)` modulo `F.order d` incurs
statistical distance at most `(k + 1) / 2 ^ n`. -/
theorem closeTo_lsagSignSampleCoins (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (k : ℕ) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) k).map fun sVec =>
          (u.val, List.ofFn fun i => (sVec i).val.bits))
      (ProbComp.eval (F.lsagSignSampleCoins n d k))
      (((k + 1 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) := by
  have hu := F.closeTo_lsagSignSampleCoins_u n d
  have hsItem : CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).map fun s => s.val.bits)
      (ProbComp.eval ((fun x => (x % F.order d).bits) <$> F.sampleExp n d))
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    simpa only [PMF.map_comp, ProbComp.eval_map, Function.comp_def] using hu.map Nat.bits
  have hs : CloseTo
      ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) k).map
        fun sVec => List.ofFn fun i => (sVec i).val.bits)
      (ProbComp.eval (OracleComp.replicate k
        ((fun x => (x % F.order d).bits) <$> F.sampleExp n d)))
      (((k : ℕ) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    have h := CloseTo.iid_replicate hsItem k
    rw [PMF.iid_map, PMF.map_comp] at h
    simpa only [ENNReal.coe_mul, ENNReal.coe_natCast, Function.comp_def] using h
  have hcomb := hu.bind (fun u _ => hs.map (u, ·))
  rw [lsagSignSampleCoins, ProbComp.eval_bind]
  have hlhsEval :
      ((PMF.uniformOfFintype (ZMod (F.order d))).map ZMod.val).bind (fun u =>
        ((PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) k).map fun sVec =>
          List.ofFn fun i => (sVec i).val.bits).map (u, ·)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) k).map fun sVec =>
          (u.val, List.ofFn fun i => (sVec i).val.bits) := by
    simp only [pmf_norm, Function.comp_def]
  have hrhsEval :
      ((ProbComp.eval (F.sampleExp n d)).map (· % F.order d)).bind (fun u =>
        (ProbComp.eval (OracleComp.replicate k
          ((fun x => (x % F.order d).bits) <$> F.sampleExp n d))).map (u, ·)) =
      (ProbComp.eval (F.sampleExp n d)).bind fun u =>
        ProbComp.eval ((fun sWords => (u % F.order d, sWords)) <$>
          OracleComp.replicate k ((fun x => (x % F.order d).bits) <$> F.sampleExp n d)) := by
    simp only [pmf_norm, ProbComp.eval_map, Function.comp_def]
  rw [hlhsEval, hrhsEval] at hcomb
  refine hcomb.mono (le_of_eq ?_)
  rw [← ENNReal.coe_add]
  congr 1
  rw [Nat.cast_add, Nat.cast_one, add_div]
  ring

/-- Shared signing-query context for ideal signing simulation proofs. -/
structure LSAGSignCtx (F : DecodablePrimeOrderGroupFamily) where
  /-- Group family description `d`. -/
  d : F.Desc
  /-- Challenge bit-length `m`. -/
  m : ℕ
  /-- Encoded fixed tag base `h`. -/
  hWord : List Bool
  /-- Encoded key image `I`. -/
  keyImage : List Bool
  /-- Ring of encoded public keys. -/
  ring : List (List Bool)
  /-- Signed message word. -/
  msg : List Bool

/-- Ideal random coins `(u, sVec, cIdeal)` for a ring of length `k` and `m`-bit challenges. -/
abbrev LSAGSimCoins (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (k m : ℕ) : Type :=
  ZMod (F.order d) × (Fin k → ZMod (F.order d)) × (Fin k → BitString m)

/-- Uniform product distribution on `(u, sVec, cIdeal)`. -/
@[expose] noncomputable def lsagSimCoinsPMF (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (k m : ℕ) : PMF (LSAGSimCoins F d k m) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun u =>
    (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) k).bind fun sVec =>
      (PMF.iid (PMF.uniformOfFintype (BitString m)) k).map fun cIdeal => (u, sVec, cIdeal)

/-- Functional-cache execution of a deterministic signing loop step. -/
private noncomputable def lsagSignFuncStep {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F)
    (signerIdx : ℕ) (sWords : List (List Bool)) (state : ℕ × List Bool × List Bool) :
    StateT (List Bool → Option (List Bool)) PMF (ℕ × List Bool × List Bool) :=
  fun cache =>
    let (t, c, c0) := state
    let pos := (signerIdx + 1 + t) % ctx.ring.length
    let c0Next := if pos == 0 then c else c0
    let commit := F.lsagStepCommitWord ctx.d ctx.hWord ctx.keyImage
      (ctx.ring.getD pos []) (sWords.getD pos []) c
    let x := lsagHashPointWord ctx.ring ctx.keyImage ctx.msg commit.1 commit.2
    (lsagHashStepFunc ctx.m x cache).map fun (ans, cache') =>
      ((t + 1, ans.take ctx.m, c0Next), cache')

/-- Recursive functional-cache execution of `lsagSignLoop` matching `OracleComp.iterate`. -/
noncomputable def lsagSignFuncLoop {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) (signerIdx : ℕ) (sWords : List (List Bool)) :
    ℕ → ℕ × List Bool × List Bool → (List Bool → Option (List Bool)) →
      PMF ((ℕ × List Bool × List Bool) × (List Bool → Option (List Bool)))
  | 0, st, cache => PMF.pure (st, cache)
  | steps + 1, st, cache =>
    (lsagSignFuncStep ctx signerIdx sWords st cache).bind fun (st', cache') =>
      lsagSignFuncLoop ctx signerIdx sWords steps st' cache'

private theorem lsagSignFuncLoop_eq_runWith {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) (signerIdx : ℕ) (sWords : List (List Bool)) :
    ∀ (steps : ℕ) (init : ℕ × List Bool × List Bool) (table : List (List Bool × List Bool)),
      (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep ctx.m q.2 s)
        (OracleComp.iterate steps
          (F.lsagSignStep ctx.d ctx.m ctx.hWord ctx.keyImage ctx.ring ctx.msg signerIdx sWords)
          init) table).map (Prod.map id fun tbl y => tbl.lookup y) =
      lsagSignFuncLoop ctx signerIdx sWords steps init (fun y => table.lookup y)
  | 0, init, table => by simp [lsagSignFuncLoop, OracleComp.iterate]
  | steps + 1, init, table => by
    rw [OracleComp.iterate_succ_bind, ProbOracleComp.runWith_bind, PMF.map_bind]
    have hstep :
        (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep ctx.m q.2 s)
          (F.lsagSignStep ctx.d ctx.m ctx.hWord ctx.keyImage ctx.ring ctx.msg signerIdx sWords
            init) table).map (Prod.map id fun tbl y => tbl.lookup y) =
        lsagSignFuncStep ctx signerIdx sWords init (fun y => table.lookup y) := by
      dsimp only [lsagSignStep, lsagSignFuncStep]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
      rw [PMF.map_bind, ← lsagHashStep_toFunc, PMF.bind_map, PMF.map_comp]
      change (lsagHashStep _ _ _).bind _ = (lsagHashStep _ _ _).bind _
      congr 1 with a
      simp [Function.comp_def, Prod.map]
    simp_rw [lsagSignFuncLoop_eq_runWith ctx signerIdx sWords steps]
    rw [show (fun a : (ℕ × List Bool × List Bool) × List (List Bool × List Bool) =>
        lsagSignFuncLoop ctx signerIdx sWords steps a.1 (fun y => a.2.lookup y)) =
        (fun a => lsagSignFuncLoop ctx signerIdx sWords steps a.1 a.2) ∘
          Prod.map id (fun tbl y => tbl.lookup y) from funext fun ⟨_, _⟩ => rfl,
      ← PMF.bind_map, hstep]
    rfl

/-- Functional-cache execution of `lsagSignWord` given `(u, sWords)` after `lsagSignPrecheck`. -/
@[expose] noncomputable def lsagSignWithCoinsFunc {F : DecodablePrimeOrderGroupFamily}
    (ctx : LSAGSignCtx F) (signerIdx : ℕ) (skWord : List Bool) (u : ℕ)
    (sWords : List (List Bool)) (cache : List Bool → Option (List Bool)) :
    PMF (WordLSAGSig × (List Bool → Option (List Bool))) :=
  let lhs0 := F.smul (ctx.d, u, F.encode ctx.d (F.generator ctx.d))
  let rhs0 := F.smul (ctx.d, u, ctx.hWord)
  let x0 := lsagHashPointWord ctx.ring ctx.keyImage ctx.msg lhs0 rhs0
  (lsagHashStepFunc ctx.m x0 cache).bind fun (ans0, cache1) =>
    let cStart := ans0.take ctx.m
    let c0Init := if signerIdx + 1 == ctx.ring.length then cStart else []
    (lsagSignFuncLoop ctx signerIdx sWords (ctx.ring.length - 1)
      (0, cStart, c0Init) cache1).map fun ((_, cPi, c0Rest), cache') =>
      let c0 := if signerIdx == 0 then cPi else c0Rest
      let sPi := ((u + F.order ctx.d -
        (ofBits cPi * ofBits skWord) % F.order ctx.d) % F.order ctx.d).bits
      (⟨ctx.keyImage, c0, sWords.take signerIdx ++ sPi :: sWords.drop (signerIdx + 1)⟩, cache')

/-- Mapping `lsagSignWord` to its lookup function factors through `lsagSignWithCoinsFunc`. -/
theorem lsagSignWord_toFunc {F : DecodablePrimeOrderGroupFamily} {n : ℕ}
    (ctx : LSAGSignCtx F) (signerIdx : ℕ) (skWord : List Bool)
    (hki : ctx.keyImage = F.lsagKeyImage ctx.d ctx.hWord skWord)
    (hpre : F.lsagSignPrecheck ctx.d ctx.hWord ctx.ring signerIdx = true)
    (table : List (List Bool × List Bool)) :
    (ProbOracleComp.runWith (fun (q : Bool × List Bool) s => lsagHashStep ctx.m q.2 s)
      (F.lsagSignWord n ctx.d ctx.m ctx.hWord ctx.ring ctx.msg signerIdx skWord) table).map
        (Prod.map id fun tbl y => tbl.lookup y) =
      (ProbComp.eval (F.lsagSignSampleCoins n ctx.d ctx.ring.length)).bind fun (u, sWords) =>
        lsagSignWithCoinsFunc ctx signerIdx skWord u sWords (fun y => table.lookup y) := by
  rw [lsagSignWord, ite_eq_left hpre]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, pmf_norm, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun coins => ?_)
  dsimp only [lsagSignWithCoinsFunc]
  rw [hki, ← lsagHashStep_toFunc, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  simp only [Function.comp_def, Prod.map, id_eq, lsagSignLoop]
  rw [← hki, ← lsagSignFuncLoop_eq_runWith, PMF.map_comp]
  congr 1 with ⟨⟨_, _, _⟩, _⟩

/-- Deterministic functional-cache loop consuming pre-sampled `BitString ctx.m` values `cSeq`. -/
@[expose] def lsagSignDetLoop {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    (signerIdx : ℕ) (sWords : List (List Bool)) :
    (steps : ℕ) → (Fin steps → BitString ctx.m) → ℕ × List Bool × List Bool →
      (List Bool → Option (List Bool)) →
      (ℕ × List Bool × List Bool) × (List Bool → Option (List Bool))
  | 0, _, st, cache => (st, cache)
  | steps + 1, cSeq, (t, c, c0), cache =>
    let pos := (signerIdx + 1 + t) % ctx.ring.length
    let c0Next := if pos == 0 then c else c0
    let commit := F.lsagStepCommitWord ctx.d ctx.hWord ctx.keyImage
      (ctx.ring.getD pos []) (sWords.getD pos []) c
    let x := lsagHashPointWord ctx.ring ctx.keyImage ctx.msg commit.1 commit.2
    let (ans, cache') := match cache x with
      | some a => (a, cache)
      | none =>
        let a := List.ofFn (cSeq 0)
        (a, Function.update cache x (some a))
    lsagSignDetLoop ctx signerIdx sWords steps (Fin.tail cSeq)
      (t + 1, ans.take ctx.m, c0Next) cache'

/-- Pre-sampling i.i.d. fresh challenges turns `lsagSignFuncLoop` into `lsagSignDetLoop`. -/
theorem lsagSignFuncLoop_eq_iid {F : DecodablePrimeOrderGroupFamily} (ctx : LSAGSignCtx F)
    (signerIdx : ℕ) (sWords : List (List Bool)) : ∀ (steps : ℕ)
      (st : ℕ × List Bool × List Bool) (cache : List Bool → Option (List Bool)),
      lsagSignFuncLoop ctx signerIdx sWords steps st cache =
        (PMF.iid (PMF.uniformOfFintype (BitString ctx.m)) steps).map fun cSeq =>
          lsagSignDetLoop ctx signerIdx sWords steps cSeq st cache
  | 0, st, cache => by simp [lsagSignFuncLoop, lsagSignDetLoop, PMF.iid, PMF.pure_map]
  | steps + 1, (t, c, c0), cache => by
    dsimp only [lsagSignFuncLoop, lsagSignFuncStep, lsagSignDetLoop]
    rw [PMF.iid]
    change _ = PMF.map _ ((PMF.uniformOfFintype (BitString ctx.m)).bind fun a =>
      PMF.map (Fin.cons (α := fun _ => BitString ctx.m) a)
        (PMF.iid (PMF.uniformOfFintype (BitString ctx.m)) steps))
    rw [PMF.map_bind]
    cases hlu : cache (lsagHashPointWord ctx.ring ctx.keyImage ctx.msg
        (F.lsagStepCommitWord ctx.d ctx.hWord ctx.keyImage
          (ctx.ring.getD ((signerIdx + 1 + t) % ctx.ring.length) [])
          (sWords.getD ((signerIdx + 1 + t) % ctx.ring.length) []) c).1
        (F.lsagStepCommitWord ctx.d ctx.hWord ctx.keyImage
          (ctx.ring.getD ((signerIdx + 1 + t) % ctx.ring.length) [])
          (sWords.getD ((signerIdx + 1 + t) % ctx.ring.length) []) c).2) with
    | some a =>
      simp only [lsagHashStepFunc, hlu, PMF.pure_map, PMF.pure_bind,
        lsagSignFuncLoop_eq_iid ctx signerIdx sWords steps _ cache,
        PMF.map_comp, Function.comp_def, Fin.tail_cons, PMF.bind_const]
    | none =>
      simp only [lsagHashStepFunc, hlu, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun cNew => ?_)
      rw [PMF.map_comp]
      simp only [Function.comp_def, Fin.cons_zero, Fin.tail_cons]
      exact lsagSignFuncLoop_eq_iid ctx signerIdx sWords steps _ _

/-- Rotate `(c0, cSeq)` into a `Fin k`-indexed challenge vector anchored at `π + 1`. -/
@[expose] def rotateChal {m k : ℕ} [NeZero k] (π : Fin k) (c0 : BitString m)
    (cSeq : Fin (k - 1) → BitString m) : Fin k → BitString m := fun i =>
  let r := (i - (π + 1)).val
  if hr : r = 0 then c0 else cSeq ⟨r - 1, by have := (i - (π + 1)).isLt; omega⟩

/-- Rotating uniform `(c0, cSeq)` via `rotateChal` has the same law as `PMF.iid`. -/
theorem bind_rotateChal_eq_iid {α : Type} (m : ℕ) {k : ℕ} (hk : 0 < k) (π : Fin k)
    (f : (Fin k → BitString m) → PMF α) :
    ((PMF.uniformOfFintype (BitString m)).bind fun c0 =>
      (PMF.iid (PMF.uniformOfFintype (BitString m)) (k - 1)).bind fun cSeq =>
        f (@rotateChal m k ⟨hk.ne'⟩ π c0 cSeq)) =
      (PMF.iid (PMF.uniformOfFintype (BitString m)) k).bind f := by
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hcons : ∀ c0 (cSeq : Fin ((k' + 1) - 1) → BitString m),
      rotateChal π c0 cSeq = fun i =>
        Fin.cons (α := fun _ => BitString m) c0 (fun j : Fin k' => cSeq j) (i - (π + 1)) := by
    intro c0 cSeq
    funext i
    dsimp only [rotateChal]
    split_ifs with hr
    · have h0 : i - (π + 1) = 0 := Fin.ext hr
      rw [h0, Fin.cons_zero]
    · let j : Fin k' := ⟨(i - (π + 1)).val - 1, by have := (i - (π + 1)).isLt; omega⟩
      have hj : i - (π + 1) = j.succ := Fin.ext (by simp [j]; omega)
      simp only [hj, Fin.cons_succ]
      rfl
  have hL :
      ((PMF.uniformOfFintype (BitString m)).bind fun c0 =>
        (PMF.iid (PMF.uniformOfFintype (BitString m)) ((k' + 1) - 1)).bind fun cSeq =>
          f (rotateChal π c0 cSeq)) =
        ((PMF.iid (PMF.uniformOfFintype (BitString m)) (k' + 1)).map
          (fun c i => c (Equiv.subRight (π + 1) i))).bind f := by
    rw [PMF.iid]
    simp only [pmf_norm, Function.comp_def, hcons]
    rfl
  rw [hL, PMF.bind_map, PMF.iid_uniformOfFintype]
  exact (PMF.uniformOfFintype_bind_equiv
    ((Equiv.subRight (π + 1)).symm.arrowCongr (Equiv.refl (BitString m))) f).trans
    (by rw [← PMF.iid_uniformOfFintype])

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
