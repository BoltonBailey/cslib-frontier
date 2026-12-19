/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.WeakPRF
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PPT

/-!
# Concrete security and separations for weak PRFs and zero-patched PRFs

Packages the PRF-to-weak-PRF reduction and the `zeroPatch` construction from
`CslibFrontier/Crypto/Computational/WeakPRF.lean` into concrete
`Game.IndistinguishableWithin` and `Game.SuccWithin` statements:

* Zero-loss conditional concrete transfer
  (`weakPrf_indistinguishableWithin_of_prf_of_reduction_within`) and pure query-bounded
  specialization (`weakPrf_indistinguishableWithin_withinQueries_of_prf`) using
  `Cslib.Crypto.isQueryBounded_weakToPrfDistinguisher` (in `WeakPRF.lean`), keeping asymptotic
  `IsOraclePPT` preservation separate in `Cslib.Crypto.isOraclePPT_weakToPrfDistinguisher`
  (`#4088`, `#5285`).
* Exact `Q / 2 ^ n` concrete bound for `zeroPatch family` relative to `family`
  (`weakPrfRealGame_zeroPatch_indistinguishableWithin`) and combined weak-PRF security
  (`weakPrf_zeroPatch_indistinguishableWithin`), giving the concrete `Game.IndistinguishableWithin`
  counterpart to `WeakPseudorandomFunction.zeroPatch`.
* Certified `0`-query uniform strict oracle-PPT MAC forgery break on `prfMAC (zeroPatch family)`
  over arbitrary `{Within}` predicates (`not_eufCma_prfMAC_zeroPatch_succWithin`), and a `1`-query
  uniform strict oracle-PPT adaptive PRF distinguisher `zeroPatchPrfDistinguisher` achieving exact
  advantage `1 - (1 : ℝ≥0) / 2 ^ n` (`advantage_prf_zeroPatch_eq`,
  `not_prf_zeroPatch_indistinguishableWithin`), contrasting `1 - 2⁻ⁿ` adaptive vs `Q / 2ⁿ` weak
  distinguishing gaps.

## Main definitions

* `Cslib.Crypto.zeroPatchPrfDistinguisher`: `1`-query uniform strict oracle-PPT distinguisher
  querying `List.replicate n false` against adaptive PRF games.

## Main results

* `Cslib.Crypto.weakPrf_indistinguishableWithin_of_prf_of_reduction_within`: conditional zero-loss
  PRF-to-weak-PRF transfer taking caller-supplied resource preservation (`#4088`, `#5285`).
* `Cslib.Crypto.weakPrf_indistinguishableWithin_withinQueries_of_prf`: pure `Game.WithinQueries`
  zero-loss PRF-to-weak-PRF transfer.
* `Cslib.Crypto.weakPrfRealGame_zeroPatch_indistinguishableWithin`,
  `Cslib.Crypto.weakPrf_zeroPatch_indistinguishableWithin`: concrete `Q / 2 ^ n` weak-PRF bounds
  for `zeroPatch family`.
* `Cslib.Crypto.not_eufCma_prfMAC_zeroPatch_succWithin`: `0`-query MAC break refuting any
  admissible `{Within}` below `1`.
* `Cslib.Crypto.advantage_prf_zeroPatch_eq`,
  `Cslib.Crypto.not_prf_zeroPatch_indistinguishableWithin`: exact `1 - 2⁻ⁿ` adaptive PRF break
  refuting any admissible `{Within}` below `1 - 2⁻ⁿ`.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Zero-loss PRF-to-weak-PRF concrete transfer -/

/-- Intermediate conditional algebraic reduction step—not a standalone computational security
theorem—for zero-loss PRF-to-weak-PRF concrete transfer (`#4088`, `#5285`).

The caller supplies the resource-preservation proof `hwithin` showing that `weakToPrfDistinguisher`
maps `WithinWeak n r` adversaries to `WithinPRF n (mapResource n r)` adversaries. Asymptotic
`IsOraclePPT` preservation is kept separate in `Cslib.Crypto.isOraclePPT_weakToPrfDistinguisher`
rather than bundled into a pointwise `Game.IndistinguishableWithin` predicate; meaningful
computational bounds require `WithinPRF` to charge adversary descriptions and runtime budgets
rather than transitions alone (`#5285`). -/
theorem weakPrf_indistinguishableWithin_of_prf_of_reduction_within
    {ResourcePRF ResourceWeak : Type*}
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {WithinPRF : ℕ → ResourcePRF → OracleDistinguisher → Prop}
    {WithinWeak : ℕ → ResourceWeak → OracleDistinguisher → Prop}
    {εPRF : ℕ → ResourcePRF → ℝ≥0}
    {mapResource : ℕ → ResourceWeak → ResourcePRF}
    (hwithin : ∀ n r adversary, WithinWeak n r adversary →
      WithinPRF n (mapResource n r) (weakToPrfDistinguisher adversary))
    (hprf : Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (prfRealGame id family adversary k))
      (fun adversary k => ProbComp.eval (prfIdealGame id id adversary k)) WithinPRF εPRF) :
    Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (weakPrfRealGame family adversary k))
      (fun adversary k => ProbComp.eval (weakPrfIdealGame adversary k))
      WithinWeak (fun n r => εPRF n (mapResource n r)) := by
  refine (Game.IndistinguishableWithin.of_reduction hprf weakToPrfDistinguisher mapResource
    (fun _ _ => 1) (fun _ _ => 0) hwithin fun _ _ adversary _ => ?_).mono fun _ _ => by simp
  rw [← eval_prfRealGame_weakToPrfDistinguisher family hlen,
    ← eval_prfIdealGame_weakToPrfDistinguisher]
  simp

/-- Pure query-bounded specialization of
`weakPrf_indistinguishableWithin_of_prf_of_reduction_within` with `0` query inflation.

Quantifies over pointwise `Game.WithinQueries` adversaries only, keeping asymptotic `IsOraclePPT`
preservation separate in `Cslib.Crypto.isOraclePPT_weakToPrfDistinguisher`. Because
`prfRealGame id` fixes key, input, and output width to `n` while `Game.WithinQueries` leaves
runtime and encoded description size unbounded (`#5285`), every length-preserving `n`-bit-key
family suffers distinguishing advantage at least `1 - 2⁻ⁿ` at `Q ≥ 2` queries (`n ≥ 1`), so the
non-trivial regime of this transfer is strictly `Q ≤ 1` (for example, a `1`-wise independent /
one-time-pad family). -/
theorem weakPrf_indistinguishableWithin_withinQueries_of_prf
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (prfRealGame id family adversary k))
      (fun adversary k => ProbComp.eval (prfIdealGame id id adversary k))
      Game.WithinQueries ε) :
    Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (weakPrfRealGame family adversary k))
      (fun adversary k => ProbComp.eval (weakPrfIdealGame adversary k))
      Game.WithinQueries ε :=
  weakPrf_indistinguishableWithin_of_prf_of_reduction_within hlen (mapResource := fun _ Q => Q)
    (fun _ _ _ hq => isQueryBounded_weakToPrfDistinguisher hq) hprf

/-! ### Concrete `Q / 2 ^ n` weak-PRF bounds for zero-patched families -/

/-- Any query-bounded adversary class distinguishes `weakPrfRealGame (zeroPatch family)` from
`weakPrfRealGame family` by at most `(Q n r : ℝ≥0) / 2 ^ n`. -/
theorem weakPrfRealGame_zeroPatch_indistinguishableWithin {Resource : Type*}
    (family : List Bool → List Bool → List Bool)
    (Within : ℕ → Resource → OracleDistinguisher → Prop) (Q : ℕ → Resource → ℕ)
    (hq : ∀ n r adversary, Within n r adversary → (adversary n []).IsQueryBounded (Q n r)) :
    Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (weakPrfRealGame (zeroPatch family) adversary k))
      (fun adversary k => ProbComp.eval (weakPrfRealGame family adversary k))
      Within (fun n r => (Q n r : ℝ≥0) / 2 ^ n) := by
  intro n r adversary hW
  rw [← NNReal.coe_le_coe]
  push_cast
  exact advantage_weakPrfRealGame_zeroPatch_le family adversary n (Q n r) (hq n r adversary hW)

/-- Concrete weak-PRF bound for `zeroPatch family`: combining concrete weak security `ε` of
`family` with query bound `Q n r` yields total distinguishing bound
`(Q n r : ℝ≥0) / 2 ^ n + ε n r`. -/
theorem weakPrf_zeroPatch_indistinguishableWithin {Resource : Type*}
    {family : List Bool → List Bool → List Bool}
    {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {Q : ℕ → Resource → ℕ} {ε : ℕ → Resource → ℝ≥0}
    (hq : ∀ n r adversary, Within n r adversary → (adversary n []).IsQueryBounded (Q n r))
    (hweak : Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (weakPrfRealGame family adversary k))
      (fun adversary k => ProbComp.eval (weakPrfIdealGame adversary k)) Within ε) :
    Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (weakPrfRealGame (zeroPatch family) adversary k))
      (fun adversary k => ProbComp.eval (weakPrfIdealGame adversary k))
      Within (fun n r => (Q n r : ℝ≥0) / 2 ^ n + ε n r) :=
  (weakPrfRealGame_zeroPatch_indistinguishableWithin family Within Q hq).trans hweak

/-! ### Certified PPT MAC and adaptive PRF breaks -/

/-- `zeroForger` issues `0` signing queries. -/
theorem isQueryBounded_zeroForger (n : ℕ) (input : List Bool) :
    (zeroForger n input).IsQueryBounded 0 := by
  simpa [zeroForger] using OracleComp.IsCostBounded.pure _ 0

/-- Any concrete MAC adversary class `Within` admitting `zeroForger` at `(n, r)` cannot achieve
`Game.SuccWithin` below `1` on `prfMAC (zeroPatch family)`. -/
theorem not_eufCma_prfMAC_zeroPatch_succWithin {Resource : Type*}
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime
      (fun pair : List Bool × List Bool => zeroPatch family pair.1 pair.2)
      (encProd encBits encBits) encBits)
    {Within : ℕ → Resource → Forger → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hW : Within n r zeroForger) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (fun adversary k =>
      ProbComp.eval ((prfMAC (zeroPatch family) hpoly).eufCmaGame adversary k)) Within ε :=
  Game.SuccWithin.not_of_lt n r zeroForger hW (by
    simpa [Game.succProbability, eval_eufCmaGame_prfMAC_zeroPatch_zeroForger hpoly n] using hε)

/-- Adaptive `1`-query uniform strict oracle-PPT PRF distinguisher against `zeroPatch family`: it
queries the all-zero `n`-bit point `List.replicate n false`, truncating the reply to `n` bits, and
checks whether the reply is also all-zero. -/
noncomputable def zeroPatchPrfDistinguisher : OracleDistinguisher :=
  fun n _ => do
    let answer ← List.take n <$> ProbOracleComp.query ((), List.replicate n false)
    return decide (answer = List.replicate n false)

/-- `zeroPatchPrfDistinguisher` issues at most `1` oracle query. -/
theorem isQueryBounded_zeroPatchPrfDistinguisher (n : ℕ) (input : List Bool) :
    (zeroPatchPrfDistinguisher n input).IsQueryBounded 1 := by
  simp only [zeroPatchPrfDistinguisher, bind_pure_comp]
  exact (ProbOracleComp.IsQueryBounded.query ((), List.replicate n false)).bind
    fun _ => OracleComp.IsCostBounded.pure _ 0

/-- `zeroPatchPrfDistinguisher` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_zeroPatchPrfDistinguisher :
    IsOraclePPT encBool zeroPatchPrfDistinguisher := by
  ppt [zeroPatchPrfDistinguisher]

/-- In `prfRealGame id (zeroPatch family)`, `zeroPatchPrfDistinguisher` returns `true` with exact
probability `1`. -/
theorem eval_prfRealGame_zeroPatch_distinguisher (family : List Bool → List Bool → List Bool)
    (n : ℕ) :
    ProbComp.eval (prfRealGame id (zeroPatch family) zeroPatchPrfDistinguisher n) =
      PMF.pure true := by
  simp only [prfRealGame, id_eq, zeroPatchPrfDistinguisher, interp_norm, pmf_norm]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun key hkey => ?_).trans
    (PMF.bind_const _ _)
  rw [BitString.eval_sampleList] at hkey
  have hkeyLen : key.length = n := BitString.length_of_mem_support_uniformList hkey
  simp [prfOracle, zeroPatch_replicate_false]

/-- In `prfIdealGame id id`, `zeroPatchPrfDistinguisher` returns `true` with exact probability
`2⁻ⁿ`. -/
theorem eval_prfIdealGame_zeroPatch_distinguisher_true (n : ℕ) :
    ProbComp.eval (prfIdealGame id id zeroPatchPrfDistinguisher n) true =
      ((1 : ℝ≥0) / 2 ^ n : ℝ≥0∞) := by
  rw [prfIdealGame_eq_lazy]
  have hrw :
      (ProbOracleComp.runWith
        (fun request => lazyRandomFunctionOracle (id n) (id n) request.2)
        (zeroPatchPrfDistinguisher n []) (fun _ => none)).map Prod.fst =
        (PMF.uniformOfFintype (BitString n)).map
          (fun w => decide (List.ofFn w = List.replicate n false)) := by
    simp only [id_eq, zeroPatchPrfDistinguisher, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      lazyRandomFunctionOracle, randomFunctionQuery, List.length_replicate, ↓reduceIte,
      List.take_of_length_le (List.length_ofFn.le), PMF.bind_map, PMF.map_bind, PMF.pure_map,
      PMF.map_comp, Function.comp_def, Prod.map]
    rw [RandomOracle.answer_of_none _ _ _ rfl, PMF.bind_map]
    rfl
  rw [hrw, PMF.map_apply, tsum_eq_single (fun (_ : Fin n) => false) fun w hw => ?_]
  · simp only [List.ofFn_const, decide_true, ↓reduceIte, PMF.uniformOfFintype_apply,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      ENNReal.coe_one, one_div]
  · have hne : List.ofFn w ≠ List.replicate n false := fun heq => hw <|
      List.ofFn_injective (heq.trans (List.ofFn_const n false).symm)
    simp [hne]

/-- Exact distinguishing advantage `1 - (1 : ℝ≥0) / 2 ^ n` of `zeroPatchPrfDistinguisher` against
`prfRealGame id (zeroPatch family)` vs `prfIdealGame id id`. -/
theorem advantage_prf_zeroPatch_eq (family : List Bool → List Bool → List Bool) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (prfRealGame id (zeroPatch family) zeroPatchPrfDistinguisher n))
        (ProbComp.eval (prfIdealGame id id zeroPatchPrfDistinguisher n)) =
      1 - (1 : ℝ≥0) / 2 ^ n := by
  rw [eval_prfRealGame_zeroPatch_distinguisher, Game.advantage_pure_true_left,
    Game.failProbability_eq, Game.succProbability,
    eval_prfIdealGame_zeroPatch_distinguisher_true]
  ennreal_to_nnreal

/-- Any concrete adaptive PRF adversary class `Within` admitting `zeroPatchPrfDistinguisher` at
`(n, r)` fails `Game.IndistinguishableWithin` below `1 - (1 : ℝ≥0) / 2 ^ n`. -/
theorem not_prf_zeroPatch_indistinguishableWithin {Resource : Type*}
    (family : List Bool → List Bool → List Bool)
    {Within : ℕ → Resource → OracleDistinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hW : Within n r zeroPatchPrfDistinguisher)
    (hε : ε n r < 1 - (1 : ℝ≥0) / 2 ^ n) :
    ¬ Game.IndistinguishableWithin
      (fun adversary k => ProbComp.eval (prfRealGame id (zeroPatch family) adversary k))
      (fun adversary k => ProbComp.eval (prfIdealGame id id adversary k)) Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r zeroPatchPrfDistinguisher hW (by
    rwa [advantage_prf_zeroPatch_eq family n])

end Cslib.Crypto
