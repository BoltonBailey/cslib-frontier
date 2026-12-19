/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.HMAC.Spec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Bellare (2006 / 2015) Single-Key `NMAC → HMAC` PRF Security Reduction

This module formalizes the single-key `NMAC → HMAC` pseudorandom-function reduction of Bellare
(CRYPTO 2006 / Journal of Cryptology 2015, locator not verified), connecting single-key word HMAC
(`Cslib.Crypto.PRF.hmacWord`) directly to merged two-key word NMAC
(`Cslib.Crypto.PRF.advantage_nmac_le` and
`Cslib.Crypto.PseudorandomFunctionOver.nmac_indistinguishable` in `NMAC.lean`).

## Security Model and Reduction

At security parameter `n`:
* `hmacWordRealGame` samples a single uniform `n`-bit key `key ← {0,1}ⁿ` and answers every valid
  message `msg` (satisfying `PRF.boundedBlockWordValid width ℓ n msg`) with
  `hmacWord width iv ipad opad F n key msg` (and invalid words with `[]`).
* `hmacDualRKRealGame` models the two-pad related-key dual-PRF experiment on the compression
  function `F`: a single uniform `n`-bit key `key` is sampled, and on a query `b :: x` with
  `x.length = n`, the oracle returns `F x (K0 ⊕ ipad)` if `b = false` and `F x (K0 ⊕ opad)` if
  `b = true` (and `[]` on malformed queries). Its ideal counterpart is
  `prfIdealGameOn hmacDualRKValid id`.
* `hmacToDualRK` is the explicit **2-query** uniform strict oracle-PPT reduction
  (`isQueryBounded_hmacToDualRK`, `isOraclePPT_hmacToDualRK`): it queries `((), false :: iv n)` and
  `((), true :: iv n)` to obtain `(kIn, kOut)` and locally simulates the NMAC oracle
  `F kOut (PRF.nmacDigest width F n kIn msg)` for the HMAC distinguisher `A`.
  - Against `hmacDualRKRealGame`, `hmacToDualRK` reproduces `hmacWordRealGame` identically
    (`eval_hmacDualRKRealGame_hmacToDualRK`).
  - Against `prfIdealGameOn hmacDualRKValid id`, `hmacToDualRK` reproduces merged `NMAC.lean`'s
    two-key real game `PRF.hashThenPRFWordRealGame` identically
    (`eval_hmacDualRKIdealGame_hmacToDualRK`).

Chaining this hop with merged `PRF.advantage_nmac_le` and
`PseudorandomFunctionOver.nmac_indistinguishable` gives both the concrete uniform advantage bound
(`advantage_hmac_le`) and full uniform strict oracle-PPT PRF security
(`PseudorandomFunctionOver.hmac_indistinguishable`) under `PseudorandomFunctionOver width id F` and
the related-key dual-PRF indistinguishability assumption stated via `Game.Indistinguishable`.

## Defensive Counterexample (Equal-Pad Failure)

When the RFC 2104 pad-distinctness requirement (`ipad ≠ opad`) is omitted (`ipad n = opad n`),
the two derived NMAC keys collapse (`hmacInnerKey = hmacOuterKey`), and the explicit 2-query
uniform strict oracle-PPT distinguisher `hmacEqualPadDistinguisher` achieves exact distinguishing
advantage `1 - 1 / 2 ^ n` (`advantage_hmacEqualPadDistinguisher_eq`), refuting related-key
dual-PRF indistinguishability (`not_hmacDualRK_indistinguishable_of_eq_pads`).

## Main definitions

* `Cslib.Crypto.PRF.hmacWordRealGame`: single-key HMAC real PRF game on bounded-block words.
* `Cslib.Crypto.PRF.hmacDualRKValid`, `hmacDualRKOracle`, `hmacDualRKRealGame`: related-key
  dual-PRF game for the compression function `F` under pads `(ipad, opad)`.
* `Cslib.Crypto.PRF.hmacToDualRK`: explicit 2-query uniform reduction from HMAC to the related-key
  dual-PRF game.
* `Cslib.Crypto.PRF.hmacEqualPadDistinguisher`: explicit 2-query uniform PPT distinguisher
  witnessing the equal-pad (`ipad = opad`) failure.

## Main results

* `Cslib.Crypto.PRF.isQueryBounded_hmacToDualRK`: `hmacToDualRK` makes at most 2 oracle queries.
* `Cslib.Crypto.PRF.isOraclePPT_hmacToDualRK`: `hmacToDualRK` is uniform strict oracle-PPT.
* `Cslib.Crypto.PRF.advantage_hmac_le_rk_add_nmac`: exact single-key `NMAC → HMAC` triangle hop.
* `Cslib.Crypto.PRF.advantage_hmac_le`: full concrete uniform HMAC PRF advantage bound combining
  the 2-query RK hop with merged `PRF.advantage_nmac_le`.
* `Cslib.Crypto.PseudorandomFunctionOver.hmac_indistinguishable`: full asymptotic uniform strict
  oracle-PPT PRF security of single-key HMAC.
* `Cslib.Crypto.PRF.advantage_hmacEqualPadDistinguisher_eq`,
  `Cslib.Crypto.PRF.not_hmacDualRK_indistinguishable_of_eq_pads`: defensive counterexample proving
  that `ipad = opad` breaks related-key dual-PRF security with advantage `1 - 2⁻ⁿ`.
-/

public section

namespace Cslib.Crypto.PRF

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Single-Key HMAC Real Game and Related-Key Dual-PRF Game -/

/-- Single-key HMAC real PRF experiment on bounded-block words: sample one uniform `n`-bit key
`key` and answer valid queries with `hmacWord width iv ipad opad F n key` (and invalid queries with
`[]`). -/
@[expose] noncomputable def hmacWordRealGame (width ℓ : ℕ → ℕ)
    (iv ipad opad : ℕ → List Bool) (F : List Bool → List Bool → List Bool)
    (A : OracleDistinguisher) (n : ℕ) : ProbComp Bool := do
  let key ← BitString.sampleList n
  (A n []).run fun req =>
    pure (if PRF.boundedBlockWordValid width ℓ n req.2 then
      hmacWord width iv ipad opad F n key req.2 else [])

/-- Query domain predicate for the two-pad related-key dual-PRF game on `F`: a valid query is
`b :: x` where `b : Bool` selects the pad (`false` for `ipad`, `true` for `opad`) and `x` is an
`n`-bit chaining state, so total bit length is `n + 1`. -/
@[expose] def hmacDualRKValid (n : ℕ) (query : List Bool) : Bool :=
  query.length == n + 1

/-- Related-key dual-PRF oracle for the compression function `F` under pads `(ipad, opad)` and
single key `key`: on `false :: x` with `x.length = n` return `F x (K0 ⊕ ipad)`, on `true :: x`
with `x.length = n` return `F x (K0 ⊕ opad)`, and on malformed words return `[]`. -/
@[expose] def hmacDualRKOracle (width : ℕ → ℕ) (ipad opad : ℕ → List Bool)
    (F : List Bool → List Bool → List Bool) (n : ℕ) (key query : List Bool) : List Bool :=
  match query with
  | b :: x =>
    if x.length == n then
      F x (if b then hmacOuterBlock width opad n key else hmacInnerBlock width ipad n key)
    else []
  | [] => []

/-- Real experiment for the two-pad related-key dual-PRF assumption on `F`: sample one uniform
`n`-bit key and answer queries via `hmacDualRKOracle`. -/
@[expose] noncomputable def hmacDualRKRealGame (width : ℕ → ℕ)
    (ipad opad : ℕ → List Bool) (F : List Bool → List Bool → List Bool)
    (B : OracleDistinguisher) (n : ℕ) : ProbComp Bool := do
  let key ← BitString.sampleList n
  (B n []).run fun req => pure (hmacDualRKOracle width ipad opad F n key req.2)

/-- Simplification of `hmacDualRKOracle` on `(false :: iv n)`. -/
@[simp, scoped grind =] theorem hmacDualRKOracle_false {width : ℕ → ℕ}
    {ipad opad : ℕ → List Bool} {F : List Bool → List Bool → List Bool} {n : ℕ}
    {key x : List Bool} (hx : x.length = n) :
    hmacDualRKOracle width ipad opad F n key (false :: x) =
      F x (hmacInnerBlock width ipad n key) := by
  simp [hmacDualRKOracle, hx]

/-- Simplification of `hmacDualRKOracle` on `(true :: iv n)`. -/
@[simp, scoped grind =] theorem hmacDualRKOracle_true {width : ℕ → ℕ}
    {ipad opad : ℕ → List Bool} {F : List Bool → List Bool → List Bool} {n : ℕ}
    {key x : List Bool} (hx : x.length = n) :
    hmacDualRKOracle width ipad opad F n key (true :: x) =
      F x (hmacOuterBlock width opad n key) := by
  simp [hmacDualRKOracle, hx]

/-! ### 2. Explicit 2-Query Certified Uniform Reduction `hmacToDualRK` -/

/-- Uniform 2-query reduction `hmacToDualRK` mapping any HMAC distinguisher `A` to a 2-query
related-key dual-PRF distinguisher: query `((), false :: iv n)` and `((), true :: iv n)` (reading
at most `n` bits of each reply) to obtain `(kIn, kOut)`, then run `A` locally against two-key NMAC
with `(kIn, kOut)`. -/
@[expose] noncomputable def hmacToDualRK (width ℓ : ℕ → ℕ) (iv : ℕ → List Bool)
    (F : List Bool → List Bool → List Bool) (A : OracleDistinguisher) : OracleDistinguisher :=
  fun n aux => do
    let kIn ← List.take n <$> ProbOracleComp.query ((), false :: iv n)
    let kOut ← List.take n <$> ProbOracleComp.query ((), true :: iv n)
    ProbOracleComp.simulate (fun req =>
      pure (if PRF.boundedBlockWordValid width ℓ n req.2 then
        F kOut (PRF.nmacDigest width F n kIn req.2) else [])) (A n aux)

/-- `hmacToDualRK` makes at most **2** oracle queries, regardless of how many queries `A` makes. -/
theorem isQueryBounded_hmacToDualRK (width ℓ : ℕ → ℕ) (iv : ℕ → List Bool)
    (F : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ) (aux : List Bool) :
    (hmacToDualRK width ℓ iv F A n aux).IsQueryBounded 2 := by
  have hsim : ∀ kIn kOut,
      (ProbOracleComp.simulate (fun req : Unit × List Bool =>
        (pure (if PRF.boundedBlockWordValid width ℓ n req.2 then
          F kOut (PRF.nmacDigest width F n kIn req.2) else []) :
          FunctionOracleComp Unit (List Bool))) (A n aux)).IsQueryBounded 0 := by
    intro kIn kOut
    induction (A n aux) with
    | pure a => exact OracleComp.IsCostBounded.pure a 0
    | liftBind q cont ih =>
      cases q with
      | inl m =>
        change OracleComp.IsCostBounded _ _ (0 + 0)
        exact (ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin m)).bind fun u => ih u
      | inr req =>
        change OracleComp.IsCostBounded _ _ (0 + 0)
        exact (OracleComp.IsCostBounded.pure _ 0).bind fun _ => ih _
  change OracleComp.IsCostBounded _ _ (1 + (1 + 0))
  refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)).bind
    fun kIn => ?_
  refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)).bind
    fun kOut => hsim kIn kOut

/-- **Uniform Strict Oracle-PPT Certificate for `hmacToDualRK`**: whenever `width`, `ℓ`, `iv`, and
`F` are polynomial-time computable, `F` preserves state length on `width`-bit blocks, and `A` is
uniform strict oracle-PPT, the 2-query reduction `hmacToDualRK width ℓ iv F A` is uniform strict
oracle-PPT. -/
theorem isOraclePPT_hmacToDualRK {width ℓ : ℕ → ℕ} {iv : ℕ → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hIV : ComputableInPolyTime iv encUnary encBits)
    (hLen : ∀ state block,
      block.length = width state.length → (F state block).length = state.length)
    (hF : ComputableInPolyTime (fun p : List Bool × List Bool => F p.1 p.2)
      (encProd encBits encBits) encBits)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (hmacToDualRK width ℓ iv F A) := by
  have _ := PRF.computableInPolyTime_boundedBlockWordValid hWidth hℓ
  have _ := PRF.computableInPolyTime_nmacDigest hWidth hLen hF
  have hsim : IsOraclePPTOn (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBool
      (fun x : ((ℕ × List Bool) × List Bool) × List Bool =>
        ProbOracleComp.simulate (fun req : Unit × List Bool =>
          (pure (if PRF.boundedBlockWordValid width ℓ x.1.1.1 req.2 then
            F x.2 (PRF.nmacDigest width F x.1.1.1 x.1.2 req.2) else []) :
            FunctionOracleComp Unit (List Bool))) (A x.1.1.1 x.1.1.2)) :=
    hA.isOraclePPTOn_simulate
      (input := encProd (encProd (encProd encUnary encBits) encBits) encBits)
      (operationEncoding := encFinEnum Unit)
      (prepare := fun x : ((ℕ × List Bool) × List Bool) × List Bool => x.1.1)
      (handler := fun x req =>
        pure (if PRF.boundedBlockWordValid width ℓ x.1.1.1 req.2 then
          F x.2 (PRF.nmacDigest width F x.1.1.1 x.1.2 req.2) else []))
      (by realize_ppt) (by realize_ppt)
  have hq1 : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun x : ℕ × List Bool => List.take x.1 <$> ProbOracleComp.query ((), false :: iv x.1)) :=
    IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  have hq2 : IsOraclePPTOn (encProd (encProd encUnary encBits) encBits) encBits
      (fun x : (ℕ × List Bool) × List Bool =>
        List.take x.1.1 <$> ProbOracleComp.query ((), true :: iv x.1.1)) :=
    IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  exact (hq1.bind_with (hq2.bind_with hsim)).isOraclePPT

/-! ### 3. Exact Real- and Ideal-Game Identities for `hmacToDualRK` -/

private lemma eval_run_simulate_pure {α : Type} (f : Unit × List Bool → List Bool)
    (oracle : Unit × List Bool → ProbComp (List Bool)) (prog : FunctionOracleComp Unit α) :
    ProbComp.eval ((ProbOracleComp.simulate (fun req => pure (f req)) prog).run oracle) =
      ProbComp.eval (prog.run fun req => pure (f req)) := by
  simp only [ProbOracleComp.run_simulate, ProbOracleComp.run_pure]

/-- Against `hmacDualRKRealGame`, the 2-query reduction `hmacToDualRK` has the exact same output
distribution as `hmacWordRealGame`. -/
theorem eval_hmacDualRKRealGame_hmacToDualRK {width ℓ : ℕ → ℕ} {iv ipad opad : ℕ → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ state block,
      block.length = width state.length → (F state block).length = state.length)
    (A : OracleDistinguisher) {n : ℕ} (hPos : 0 < width n) (hFits : n ≤ width n)
    (hiv : (iv n).length = n) (hipad : (ipad n).length = width n)
    (hopad : (opad n).length = width n) :
    ProbComp.eval (hmacDualRKRealGame width ipad opad F (hmacToDualRK width ℓ iv F A) n) =
      ProbComp.eval (hmacWordRealGame width ℓ iv ipad opad F A n) := by
  simp only [hmacDualRKRealGame, hmacWordRealGame, hmacToDualRK,
    ProbComp.eval_bind, BitString.eval_sampleList]
  refine PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
  have hkLen : key.length = n := BitString.length_of_mem_support_uniformList hkey
  have hkFits : key.length ≤ width n := hkLen.trans_le hFits
  have hInLen : (F (iv n) (hmacInnerBlock width ipad n key)).length = n :=
    length_hmacInnerKey hLen hiv hkFits hipad
  have hOutLen : (F (iv n) (hmacOuterBlock width opad n key)).length = n :=
    length_hmacOuterKey hLen hiv hkFits hopad
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
    hmacDualRKOracle_false hiv, hmacDualRKOracle_true hiv, map_pure, pure_bind,
    List.take_of_length_le hInLen.le, List.take_of_length_le hOutLen.le]
  rw [eval_run_simulate_pure]
  congr 2
  funext req
  by_cases hv : PRF.boundedBlockWordValid width ℓ n req.2 = true
  · simp only [hv, ↓reduceIte,
      hmacWord_eq_nmac hLen hPos hFits hiv hkFits hipad hopad req.2, hmacInnerKey, hmacOuterKey]
  · simp [hv]

private lemma run_interpret_simulate_pure {α : Type} (f : Unit × List Bool → List Bool)
    (handler : (req : Unit × List Bool) →
      StateT (List (List Bool × List Bool)) ProbComp (List Bool))
    (prog : FunctionOracleComp Unit α) (cache : List (List Bool × List Bool)) :
    (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) handler)
        (ProbOracleComp.simulate (fun req => pure (f req)) prog)).run cache)).map Prod.fst =
      ProbComp.eval (prog.run fun req => pure (f req)) := by
  let H := OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) handler
  induction prog generalizing cache with
  | pure a =>
    simp [ProbOracleComp.simulate, OracleComp.interpret_pure, ProbOracleComp.run_pure,
      ProbComp.eval_pure, PMF.pure_map]
  | liftBind q cont ih =>
    cases q with
    | inl m =>
      change (ProbComp.eval ((OracleComp.interpret H
          (OracleComp.query (Sum.inl m) >>= fun u =>
            ProbOracleComp.simulate (fun req => pure (f req)) (cont u))).run cache)).map
            Prod.fst =
        ProbComp.eval (ProbOracleComp.run
          (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont) fun req => pure (f req))
      dsimp only [H]
      rw [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
        StateT.run_bind]
      simp only [StateT.lift, StateT.run, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind]
      exact congrArg (PMF.bind _) (funext fun u => ih u cache)
    | inr req =>
      change (ProbComp.eval ((OracleComp.interpret H
          ((pure (f req) : FunctionOracleComp Unit (List Bool)) >>= fun u =>
            ProbOracleComp.simulate (fun req => pure (f req)) (cont u))).run cache)).map
            Prod.fst =
        ProbComp.eval (ProbOracleComp.run (ProbOracleComp.query req >>= cont)
          fun req => pure (f req))
      rw [pure_bind, ProbOracleComp.run_bind, ProbOracleComp.run_query, pure_bind]
      exact ih (f req) cache

private lemma eval_prfIdealGameOn_twoPadQueries {α : Type} (iv : ℕ → List Bool) {n : ℕ}
    (hiv : (iv n).length = n) (cont : List Bool → List Bool → FunctionOracleComp Unit α) :
    (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (fun req => cachedRandomFunctionOracle (hmacDualRKValid n) n req.2))
        (do
          let kIn ← List.take n <$> ProbOracleComp.query ((), false :: iv n)
          let kOut ← List.take n <$> ProbOracleComp.query ((), true :: iv n)
          cont kIn kOut)).run [])).map Prod.fst =
      (BitString.uniformList n).bind fun kIn =>
        (BitString.uniformList n).bind fun kOut =>
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
              (fun req => cachedRandomFunctionOracle (hmacDualRKValid n) n req.2))
            (cont kIn kOut)).run [(true :: iv n, kOut), (false :: iv n, kIn)])).map Prod.fst := by
  have hvalF : hmacDualRKValid n (false :: iv n) = true := by simp [hmacDualRKValid, hiv]
  have hvalT : hmacDualRKValid n (true :: iv n) = true := by simp [hmacDualRKValid, hiv]
  have hneq : (true :: iv n) ≠ (false :: iv n) := by simp
  simp only [OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
    StateT.run_bind, StateT.run_map, ProbComp.eval_bind, ProbComp.eval_map, PMF.map_bind,
    PMF.bind_map]
  simp only [cachedRandomFunctionOracle, StateT.run, eval_cachedSamplerOracle, cachedDistOracle,
    hvalF, ↓reduceIte, memoize_of_none _ _ [] rfl, BitString.eval_sampleList,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun kIn hkIn => ?_
  have hkInLen : kIn.length = n := BitString.length_of_mem_support_uniformList hkIn
  have hlk : ([(false :: iv n, kIn)].lookup (true :: iv n)) = none := by
    simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hneq]
  simp only [hvalT, ↓reduceIte, memoize_of_none _ _ _ hlk, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, List.take_of_length_le hkInLen.le,
    Function.comp_apply, PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun kOut hkOut => ?_
  rw [List.take_of_length_le (BitString.length_of_mem_support_uniformList hkOut).le]

/-- Against `prfIdealGameOn hmacDualRKValid id`, the 2-query reduction `hmacToDualRK` samples two
independent uniform `n`-bit keys `(kIn, kOut)` and runs `A` against `NMAC.lean`'s exact two-key
real game `PRF.hashThenPRFWordRealGame`. -/
theorem eval_hmacDualRKIdealGame_hmacToDualRK (width ℓ : ℕ → ℕ) (iv : ℕ → List Bool)
    (F : List Bool → List Bool → List Bool) (A : OracleDistinguisher) {n : ℕ}
    (hiv : (iv n).length = n) :
    ProbComp.eval (prfIdealGameOn hmacDualRKValid id (hmacToDualRK width ℓ iv F A) n) =
      ProbComp.eval (PRF.hashThenPRFWordRealGame id (PRF.boundedBlockWordValid width ℓ)
        (PRF.nmacDigest width F) F A n) := by
  simp only [prfIdealGameOn, hmacToDualRK, ProbComp.eval_map, id_eq]
  rw [eval_prfIdealGameOn_twoPadQueries iv hiv]
  simp only [PRF.hashThenPRFWordRealGame, id_eq, ProbComp.eval_bind, BitString.eval_sampleList]
  refine congrArg (PMF.bind _) (funext fun kIn => congrArg (PMF.bind _) (funext fun kOut => ?_))
  exact run_interpret_simulate_pure
    (fun req => if PRF.boundedBlockWordValid width ℓ n req.2 then
      F kOut (PRF.nmacDigest width F n kIn req.2) else [])
    (fun req => cachedRandomFunctionOracle (hmacDualRKValid n) n req.2)
    (A n []) [(true :: iv n, kOut), (false :: iv n, kIn)]

/-! ### 4. Concrete and Asymptotic Bellare `NMAC → HMAC` PRF Security Theorems -/

/-- **Single-Key `NMAC → HMAC` Triangle Hop**: the PRF advantage of `hmacWord` against any
distinguisher `A` is bounded by the 2-query related-key dual-PRF advantage of `hmacToDualRK A`
plus the two-key NMAC PRF advantage of `A`. -/
theorem advantage_hmac_le_rk_add_nmac {width ℓ : ℕ → ℕ} {iv ipad opad : ℕ → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ state block,
      block.length = width state.length → (F state block).length = state.length)
    (A : OracleDistinguisher) {n : ℕ} (hPos : 0 < width n) (hFits : n ≤ width n)
    (hiv : (iv n).length = n) (hipad : (ipad n).length = width n)
    (hopad : (opad n).length = width n) :
    let valid := PRF.boundedBlockWordValid width ℓ
    let B := hmacToDualRK width ℓ iv F A
    Game.advantage (ProbComp.eval (hmacWordRealGame width ℓ iv ipad opad F A n))
        ((ProbComp.eval (PRF.hashThenPRFWordIdealRun id valid A (n, []))).map Prod.fst) ≤
      Game.advantage (ProbComp.eval (hmacDualRKRealGame width ipad opad F B n))
          (ProbComp.eval (prfIdealGameOn hmacDualRKValid id B n)) +
        Game.advantage
          (ProbComp.eval (PRF.hashThenPRFWordRealGame id valid (PRF.nmacDigest width F) F A n))
          ((ProbComp.eval (PRF.hashThenPRFWordIdealRun id valid A (n, []))).map Prod.fst) := by
  intro valid B
  rw [eval_hmacDualRKRealGame_hmacToDualRK hLen A hPos hFits hiv hipad hopad,
    eval_hmacDualRKIdealGame_hmacToDualRK width ℓ iv F A hiv]
  exact Game.advantage_triangle _ _ _

/-- **Concrete Uniform Single-Key HMAC PRF Bound (Bellare 2006 / 2015, locator not verified)**:
combining the certified 2-query reduction `hmacToDualRK` with merged `PRF.advantage_nmac_le` bounds
the PRF distinguishing advantage of single-key `hmacWord` by the 2-query related-key dual-PRF
advantage plus the outer PRF advantage, the inner cascade-collision PRF advantage, and the exact
birthday term `(Q n).choose 2 / 2 ^ n`. -/
theorem advantage_hmac_le {width ℓ Q : ℕ → ℕ} {iv ipad opad : ℕ → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hLen : ∀ state block,
      block.length = width state.length → (F state block).length = state.length)
    (A : OracleDistinguisher) {n : ℕ} (hQ : (A n []).IsQueryBounded (Q n))
    (hPos : 0 < width n) (hFits : n ≤ width n) (hiv : (iv n).length = n)
    (hipad : (ipad n).length = width n) (hopad : (opad n).length = width n) :
    let valid := PRF.boundedBlockWordValid width ℓ
    let rkAdv := hmacToDualRK width ℓ iv F A
    let outer := PRF.hashThenPRFWordReduction id id valid (PRF.nmacDigest width F) A
    let inner := UHF.cascadeMultiQueryReduction width ℓ Q valid F
      (fun p => PRF.hashThenPRFWordIdealQueries id valid A (p.1, []))
    Game.advantage (ProbComp.eval (hmacWordRealGame width ℓ iv ipad opad F A n))
        ((ProbComp.eval (PRF.hashThenPRFWordIdealRun id valid A (n, []))).map Prod.fst) ≤
      Game.advantage (ProbComp.eval (hmacDualRKRealGame width ipad opad F rkAdv n))
          (ProbComp.eval (prfIdealGameOn hmacDualRKValid id rkAdv n)) +
        (Game.advantage (ProbComp.eval (prfRealGame width F outer n))
            (ProbComp.eval (prfIdealGame width id outer n)) +
          ((dyadicSize (ℓ n + 1) * dyadicSize (Q n) : ℕ) *
              Game.advantage (ProbComp.eval (prfRealGame width F inner n))
                (ProbComp.eval (prfIdealGame width id inner n)) +
            (Q n).choose 2 / (2 : ℝ≥0) ^ n)) := by
  intro valid rkAdv outer inner
  refine (advantage_hmac_le_rk_add_nmac hLen A hPos hFits hiv hipad hopad).trans ?_
  exact add_le_add le_rfl (PRF.advantage_nmac_le hLen A n hQ hFits)

end Cslib.Crypto.PRF

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

/-- **Asymptotic Uniform Strict Oracle-PPT Security of Single-Key HMAC** (Bellare 2006 / 2015,
locator not verified): if the compression function `F` is a `PseudorandomFunctionOver width id` and
its keyed two-pad related-key dual-PRF oracle `(F(·, K0 ⊕ ipad), F(·, K0 ⊕ opad))` is
indistinguishable from a lazy random function against uniform strict oracle-PPT distinguishers,
then single-key `PRF.hmacWord` is indistinguishable from a lazy random function on bounded-block
words against every uniform strict oracle-PPT distinguisher. -/
theorem PseudorandomFunctionOver.hmac_indistinguishable
    {width ℓ : ℕ → ℕ} {iv ipad opad : ℕ → List Bool} {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOver width id F)
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hIV : ComputableInPolyTime iv encUnary encBits)
    (hPos : ∀ n, 0 < width n) (hFits : ∀ n, n ≤ width n)
    (hiv : ∀ n, (iv n).length = n) (hipad : ∀ n, (ipad n).length = width n)
    (hopad : ∀ n, (opad n).length = width n)
    (hRK : Game.Indistinguishable
      (fun B n => ProbComp.eval (PRF.hmacDualRKRealGame width ipad opad F B n))
      (fun B n => ProbComp.eval (prfIdealGameOn PRF.hmacDualRKValid id B n))
      (IsOraclePPT encBool)) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (PRF.hmacWordRealGame width ℓ iv ipad opad F A n))
      (fun A n => (ProbComp.eval (PRF.hashThenPRFWordIdealRun id
        (PRF.boundedBlockWordValid width ℓ) A (n, []))).map Prod.fst) (IsOraclePPT encBool) := by
  intro A hA
  have hNMAC := hF.nmac_indistinguishable hWidth hℓ hFits A hA
  have hDual := hRK (PRF.hmacToDualRK width ℓ iv F A)
    (PRF.isOraclePPT_hmacToDualRK hWidth hℓ hIV hF.length_eq hF.polyTime hA)
  negligible using fun n =>
    PRF.advantage_hmac_le_rk_add_nmac hF.length_eq A (hPos n) (hFits n) (hiv n) (hipad n) (hopad n)

end Cslib.Crypto

namespace Cslib.Crypto.PRF

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 5. Defensive Counterexample: Omitting `ipad ≠ opad` Breaks Related-Key Dual-PRF Security -/

/-- Explicit 2-query distinguisher against the related-key dual-PRF game: queries
`((), false :: iv n)` and `((), true :: iv n)` (reading at most `n` bits of each reply) and outputs
`true` iff the two derived chaining keys coincide. -/
@[expose] def hmacEqualPadDistinguisher (iv : ℕ → List Bool) : OracleDistinguisher :=
  fun n _ => do
    let kIn ← List.take n <$> ProbOracleComp.query ((), false :: iv n)
    let kOut ← List.take n <$> ProbOracleComp.query ((), true :: iv n)
    return kIn == kOut

/-- `hmacEqualPadDistinguisher` makes at most 2 oracle queries. -/
theorem isQueryBounded_hmacEqualPadDistinguisher (iv : ℕ → List Bool) (n : ℕ) (aux : List Bool) :
    (hmacEqualPadDistinguisher iv n aux).IsQueryBounded 2 := by
  change OracleComp.IsCostBounded _ _ (1 + (1 + 0))
  exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)).bind
    fun _ => ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _)).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `hmacEqualPadDistinguisher` is uniform strict oracle-PPT whenever `iv` is polynomial-time
computable. -/
theorem isOraclePPT_hmacEqualPadDistinguisher {iv : ℕ → List Bool}
    (hIV : ComputableInPolyTime iv encUnary encBits) :
    IsOraclePPT encBool (hmacEqualPadDistinguisher iv) := by
  have hq1 : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun x : ℕ × List Bool => List.take x.1 <$> ProbOracleComp.query ((), false :: iv x.1)) :=
    IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  have hq2 : IsOraclePPTOn (encProd (encProd encUnary encBits) encBits) encBits
      (fun x : (ℕ × List Bool) × List Bool =>
        List.take x.1.1 <$> ProbOracleComp.query ((), true :: iv x.1.1)) :=
    IsOraclePPTOn.query_take () (by realize_ppt) (by realize_ppt)
  have hcmp : IsOraclePPTOn (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBool
      (fun x : ((ℕ × List Bool) × List Bool) × List Bool =>
        (pure (decide (x.1.2 = x.2)) : FunctionOracleComp Unit Bool)) := by
    realize_ppt
  let prog : OracleDistinguisher := fun n _ => do
    let kIn ← List.take n <$> ProbOracleComp.query ((), false :: iv n)
    let kOut ← List.take n <$> ProbOracleComp.query ((), true :: iv n)
    pure (decide (kIn = kOut))
  have htot : IsOraclePPTOn (encProd encUnary encBits) encBool (fun p => prog p.1 p.2) :=
    hq1.bind_with (hq2.bind_with hcmp)
  refine htot.isOraclePPT.congr fun n aux State oracle state => ?_
  refine congrArg (fun c => ProbOracleComp.runWith oracle c state) ?_
  simp only [prog, hmacEqualPadDistinguisher]
  congr 1
  funext kIn
  congr 1
  funext kOut
  congr 1
  rw [Bool.eq_iff_iff]
  simp

/-- When `ipad n = opad n`, `hmacEqualPadDistinguisher` outputs `true` with probability `1` in
`hmacDualRKRealGame`. -/
theorem eval_hmacDualRKRealGame_equalPadDistinguisher {width : ℕ → ℕ}
    {iv ipad opad : ℕ → List Bool} {F : List Bool → List Bool → List Bool} {n : ℕ}
    (hiv : (iv n).length = n) (hpad : ipad n = opad n) :
    ProbComp.eval (hmacDualRKRealGame width ipad opad F (hmacEqualPadDistinguisher iv) n) =
      PMF.pure true := by
  simp only [hmacDualRKRealGame, hmacEqualPadDistinguisher, ProbComp.eval_bind,
    ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
    ProbOracleComp.run_pure, hmacDualRKOracle_false hiv, hmacDualRKOracle_true hiv,
    hmacInnerBlock, hmacOuterBlock, hpad, map_pure, pure_bind, beq_self_eq_true,
    ProbComp.eval_pure, PMF.bind_const]

/-- Against `prfIdealGameOn hmacDualRKValid id`, `hmacEqualPadDistinguisher` outputs `true` with
probability `(2 ^ n)⁻¹` (collision probability of two independent uniform `n`-bit keys). -/
private theorem eval_hmacDualRKIdealGame_equalPadDistinguisher_true (iv : ℕ → List Bool) {n : ℕ}
    (hiv : (iv n).length = n) :
    ProbComp.eval (prfIdealGameOn hmacDualRKValid id (hmacEqualPadDistinguisher iv) n) true =
      ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  have heq : ProbComp.eval (prfIdealGameOn hmacDualRKValid id (hmacEqualPadDistinguisher iv) n) =
      (BitString.uniformList n).bind fun kIn =>
        (BitString.uniformList n).bind fun kOut => PMF.pure (kIn == kOut) := by
    simp only [prfIdealGameOn, hmacEqualPadDistinguisher, ProbComp.eval_map, id_eq]
    rw [eval_prfIdealGameOn_twoPadQueries iv hiv]
    simp [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_map]
  rw [heq, PMF.bind_apply]
  calc ∑' kIn, BitString.uniformList n kIn *
        ((BitString.uniformList n).bind fun kOut => PMF.pure (kIn == kOut)) true
      = ∑' kIn, BitString.uniformList n kIn * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
        refine tsum_congr fun kIn => ?_
        by_cases hkIn : kIn ∈ (BitString.uniformList n).support
        · rw [PMF.bind_apply, tsum_eq_single kIn (fun b hb => by
            simp [beq_eq_false_iff_ne.mpr (Ne.symm hb)])]
          simp [BitString.uniformList_apply, BitString.length_of_mem_support_uniformList hkIn]
        · simp [(PMF.apply_eq_zero_iff _ _).mpr hkIn]
    _ = (∑' kIn, BitString.uniformList n kIn) * ((2 : ℝ≥0∞) ^ n)⁻¹ := ENNReal.tsum_mul_right
    _ = ((2 : ℝ≥0∞) ^ n)⁻¹ := by rw [PMF.tsum_coe, one_mul]

/-- **Defensive Counterexample (Exact Advantage under `ipad = opad`)**: when `ipad n = opad n`,
the 2-query PPT distinguisher `hmacEqualPadDistinguisher` distinguishes `hmacDualRKRealGame` from
`prfIdealGameOn hmacDualRKValid id` with exact advantage `1 - 1 / 2 ^ n`. -/
theorem advantage_hmacEqualPadDistinguisher_eq {width : ℕ → ℕ}
    {iv ipad opad : ℕ → List Bool} {F : List Bool → List Bool → List Bool} {n : ℕ}
    (hiv : (iv n).length = n) (hpad : ipad n = opad n) :
    Game.advantage
        (ProbComp.eval (hmacDualRKRealGame width ipad opad F (hmacEqualPadDistinguisher iv) n))
        (ProbComp.eval (prfIdealGameOn hmacDualRKValid id (hmacEqualPadDistinguisher iv) n)) =
      1 - ((2 : ℝ≥0) ^ n)⁻¹ := by
  rw [eval_hmacDualRKRealGame_equalPadDistinguisher hiv hpad]
  have hreal : Game.succProbability (PMF.pure true) = 1 := by
    apply NNReal.coe_injective
    simp [Game.coe_succProbability]
  have hideal : Game.succProbability
      (ProbComp.eval (prfIdealGameOn hmacDualRKValid id (hmacEqualPadDistinguisher iv) n)) =
      ((2 : ℝ≥0) ^ n)⁻¹ := by
    apply NNReal.coe_injective
    rw [Game.coe_succProbability, eval_hmacDualRKIdealGame_equalPadDistinguisher_true iv hiv]
    simp [ENNReal.toReal_inv, ENNReal.toReal_pow]
  have hle : Game.succProbability
      (ProbComp.eval (prfIdealGameOn hmacDualRKValid id (hmacEqualPadDistinguisher iv) n)) ≤
      Game.succProbability (PMF.pure true) := by
    rw [hreal, hideal]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  rw [Game.advantage_eq_tsub_of_le hle, hreal, hideal]

/-- **Defensive Counterexample (Refutation of Equal-Pad Dual-PRF Indistinguishability)**: if
`ipad = opad` everywhere, the two-pad related-key dual-PRF assumption is strictly **false** for
every compression function `F` and every polynomial-time `iv` with `(iv n).length = n`. -/
theorem not_hmacDualRK_indistinguishable_of_eq_pads {width : ℕ → ℕ}
    {iv ipad opad : ℕ → List Bool} {F : List Bool → List Bool → List Bool}
    (hIV : ComputableInPolyTime iv encUnary encBits)
    (hiv : ∀ n, (iv n).length = n) (hpad : ∀ n, ipad n = opad n) :
    ¬ Game.Indistinguishable
        (fun B n => ProbComp.eval (hmacDualRKRealGame width ipad opad F B n))
        (fun B n => ProbComp.eval (prfIdealGameOn hmacDualRKValid id B n))
        (IsOraclePPT encBool) := by
  intro hInd
  have hneg := hInd (hmacEqualPadDistinguisher iv) (isOraclePPT_hmacEqualPadDistinguisher hIV)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hneg 0) (1 / 4) (by norm_num)
  let n := max N 1
  have hnN : N ≤ n := le_max_left _ _
  have hn1 : 1 ≤ n := le_max_right _ _
  have hlt := hN n hnN
  simp only [pow_zero, one_mul, advantage_hmacEqualPadDistinguisher_eq (hiv n) (hpad n)] at hlt
  rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at hlt
  have hinv_le : ((2 : ℝ≥0) ^ n)⁻¹ ≤ (2 : ℝ≥0)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hn1
  have hhalf : ((2 : ℝ≥0)⁻¹ : ℝ) ≤ (1 - ((2 : ℝ≥0) ^ n)⁻¹ : ℝ≥0) := by
    have h1 : (1 : ℝ≥0) - (2 : ℝ≥0)⁻¹ = (2 : ℝ≥0)⁻¹ := by
      apply NNReal.coe_injective
      norm_num
    have hnn : (2 : ℝ≥0)⁻¹ ≤ (1 : ℝ≥0) - ((2 : ℝ≥0) ^ n)⁻¹ := by
      rw [← h1]
      exact tsub_le_tsub_left hinv_le 1
    exact_mod_cast hnn
  have hquarter : (1 / 4 : ℝ) < ((2 : ℝ≥0)⁻¹ : ℝ) := by norm_num
  linarith

-- Checked negative witness for `hmacWordRealGame`: with the constant-`false` (non-PRF) compression
-- function `F _ _ := [false]`, a 1-query distinguisher checking whether the single-block MAC tag
-- equals `[false]` succeeds with probability `1` in `hmacWordRealGame`.
private example :
    let B : OracleDistinguisher := fun _ _ => do
      let tag ← List.take 1 <$> ProbOracleComp.query ((), [false])
      return (tag == [false])
    ProbComp.eval (hmacWordRealGame (fun _ => 1) (fun _ => 1) (fun _ => [false])
      (fun _ => [false]) (fun _ => [true]) (fun _ _ => [false]) B 1) = PMF.pure true := by
  intro B
  have hval : PRF.boundedBlockWordValid (fun _ => 1) (fun _ => 1) 1 [false] = true := by
    simp [PRF.boundedBlockWordValid]
  have htag : ∀ a : List Bool, a.length = 1 →
      hmacWord (fun _ => 1) (fun _ => [false]) (fun _ => [false]) (fun _ => [true])
        (fun _ _ => [false]) 1 a [false] = [false] := by
    intro a ha
    rcases List.length_eq_one_iff.mp ha with ⟨b, rfl⟩
    cases b <;> decide
  simp only [hmacWordRealGame, B, hval, ↓reduceIte, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
    ProbOracleComp.run_pure, map_pure, pure_bind, ProbComp.eval_pure]
  trans ((BitString.uniformList 1).bind fun _ => PMF.pure true)
  · refine PMF.bind_congr_on_support _ _ _ fun a ha => ?_
    rw [htag a (BitString.length_of_mem_support_uniformList ha)]
    rfl
  · exact PMF.bind_const _ _

end Cslib.Crypto.PRF
