/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Languages.Probabilistic.Memoize
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.Union

/-!
# Ideal Local Random Oracle Functionality

This module defines the ideal single-session local random oracle functionality
$\mathcal{F}_{\mathrm{ro}}$ (`fro`) in this library's call-bounded, static-corruption UC port
model (`CslibFrontier.Crypto.Protocols.UC.Execution`).

All parties (`onInput i q`) and the adversary (`onBackdoor q`) share one lazily sampled
association-list cache via `Cslib.memoize`. Because `IdealFunctionality` does not pass `κ` into
`onInput` or `onBackdoor`, `RandomOracleState` records `κ` at initialization. For
`κ`-dependent output lengths, `froDyadic` draws a uniform `bits κ`-bit natural number in a single
`ProbComp.unifFin` call (`dyadicSample`), yielding an unconditional `IsBounded 1` budget on every
state.

## Functionality box (textbook style)

```text
+-----------------------------------------------------------------------------------------+
| Ideal Functionality fro (n : N, sample : N -> Query -> ProbComp Value)                  |
|   [BEq Query] [LawfulBEq Query]                                                         |
|   Special case: froDyadic n Query bits uses dyadicSample bits                           |
|     (uniform on {0, ..., 2^(bits kappa) - 1} in 1 draw).                                |
| Parties: i : Fin n. Static C routed externally by corruptRouter C.                      |
| Locality: LOCAL single-session setup. As a fixed subroutine in UC.compose, fro exposes  |
|   only query/sample (no cache inspection/overwrite); an ideal-world simulator for an    |
|   outer functionality may simulate and program its own internal RO copy.                |
| State:   secParam := kappa, cache : List (Query x Value) := [].                         |
+-----------------------------------------------------------------------------------------+
| Party i -- q : Query:                                                                   |
|   Run evalRandomOracle sample q (memoize (sample secParam) q on cache):                 |
|     - cache hit (q, v): return some v, cache unchanged.                                 |
|     - cache miss:       sample v <- sample secParam q, prepend (q, v) to cache,         |
|                         return some v.  (Synchronous; honest queries are not leaked.)   |
| Backdoor -- q : Query:                                                                  |
|   Run the same evalRandomOracle sample q on the shared cache; return v.                 |
+-----------------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Model-specific mechanics (pull vs. textbook push)

* **Synchronous pull returns (no adversary delay or query leakage)**: both party queries
  (`onInput i q`) and backdoor queries (`onBackdoor q`) return immediately in a single activation
  via `Cslib.memoize` over the shared association-list `cache`; honest party queries are never
  forwarded to the backdoor.
* **Security parameter stored in state**: because `IdealFunctionality` does not pass `κ` into
  `onInput` or `onBackdoor`, `RandomOracleState` records `secParam := κ` at `init κ _`.
* **Local setup vs. global setup (subroutine vs. simulated oracle)**: `fro` models a **local**
  single-session random oracle. When `fro` is wired in as the fixed real-world subroutine via
  `UC.compose`, `corruptRouter` and `fro.onBackdoor` expose only query evaluation (returning a
  cached answer or sampling and recording a fresh one), with no cache-inspection or overwrite
  operation. What makes `fro` local is that an ideal-world simulator realizing a higher-level
  functionality simulates the hybrid protocol internally and may observe or program its own
  private copy of the oracle cache. This contrasts with a shared global setup (framework in
  `GlobalSetup.lean`; no global random oracle is defined there), which the environment queries
  directly without simulator interposition; [CanettiDPW2007] studies that global-setup setting
  and is cited here only for the contrast.
* **Lawful equality contract and arbitrary sampler**: `fro` does not force `sample` to be uniform
  (`froDyadic` specializes to single-call uniform `bits κ`-bit draws via `dyadicSample`, giving
  `IsBounded 1`). Both `fro` and `froDyadic` require `[LawfulBEq Query]` so repeated queries hit
  their cached entry (`evalRandomOracle_repeat`).
* **Single implicit session and call budgets**: callers needing session-tagged queries can
  instantiate the polymorphic `Query` parameter with a session-prefixed type.
  `Protocol.PolyBounded` counts oracle calls and private coin draws only; local computation is
  unbounded.

## How to audit this file

See `manual/workflows/uc-tcb-audit.md` for the full UC TCB checklist. Any theorem over `fro` or
`froDyadic` depends on `RandomOracleState`, `evalRandomOracle`, `Cslib.memoize`
(`CslibFrontier/Foundations/Control/Monad/Memoize.lean`), `fro`, `dyadicSample`, and `froDyadic`
below, plus the caller's `sample` or `bits` schedule (and note that sharing one local `fro`
across independent sessions leaves this model).

## Main definitions

* `Cslib.Crypto.Protocols.UC.RandomOracleState`, `Cslib.Crypto.Protocols.UC.evalRandomOracle`,
  `Cslib.Crypto.Protocols.UC.evalRandomOracleOn`, `Cslib.Crypto.Protocols.UC.fro`: generic ideal
  local random oracle and composite-state table evaluator.
* `Cslib.Crypto.Protocols.UC.dyadicSample`, `Cslib.Crypto.Protocols.UC.froDyadic`: computable
  single-call uniform `bits κ`-bit sampler and local random oracle over `ℕ`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_dyadicSample_apply`,
  `Cslib.Crypto.Protocols.UC.eval_dyadicSample_eq_sampleBinaryNat`,
  `Cslib.Crypto.Protocols.UC.eval_dyadicSample_le`,
  `Cslib.Crypto.Protocols.UC.toOuterMeasure_dyadicSample_mem_list_le`.
* `Cslib.Crypto.Protocols.UC.fro_polyBounded`, `Cslib.Crypto.Protocols.UC.froDyadic_polyBounded`.
* `Cslib.Crypto.Protocols.UC.evalRandomOracle_secParam_eq`,
  `Cslib.Crypto.Protocols.UC.evalRandomOracle_repeat`,
  `Cslib.Crypto.Protocols.UC.evalRandomOracleOn_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.evalRandomOracleOn_repeat`,
  `Cslib.Crypto.Protocols.UC.evalRandomOracleOn_mem_support`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: background on the UC framework
  (ideal functionalities and hybrid protocols). The port model used here is this library's own.
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007]: background on global setup, with which the local oracle of this
  module is contrasted. No functionality of that paper is formalized here.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Probability
open scoped ENNReal

/-! ### State and core functionality -/

/-- Private state of `fro`: stores the initialization security parameter and the lazy cache. -/
structure RandomOracleState (Query Value : Type) : Type where
  /-- Security parameter captured when `fro` is initialized. -/
  secParam : ℕ
  /-- Association list mapping previously queried inputs to their sampled outputs. -/
  cache : List (Query × Value) := []
  deriving DecidableEq, Repr

/-- One lazy random-oracle evaluation reading `s.secParam` and updating `s.cache` via `memoize`. -/
def evalRandomOracle {Query Value : Type} [BEq Query]
    (sample : ℕ → Query → ProbComp Value) (q : Query) :
    StateT (RandomOracleState Query Value) ProbComp Value := fun s => do
  let (v, cache') ← (memoize (sample s.secParam) q).run s.cache
  return (v, { s with cache := cache' })

/-- Ideal single-session local random oracle $\mathcal{F}_{\mathrm{ro}}$ for `n` parties.
All party ports (`onInput i q`) and the backdoor (`onBackdoor q`) share one lazy cache; honest
party queries are not leaked to the adversary.

The distribution of a fresh answer is supplied by the caller: `sample κ q` is drawn the first
time that `q` is asked, and it need not be uniform. `froDyadic` is the specialisation to uniform
`bits κ`-bit draws.

Equality on `Query` has to be lawful. Then a repeated query finds its own cache entry and gets
the same answer at every port (`evalRandomOracle_repeat`); with an equality that does not
recognise its own keys the memoised sampler would not be a random function. The raw step
`evalRandomOracle` and its call-count lemmas do not need this. The definition itself does not
use the instance either: it is part of the contract of the interface, which is why the
unused-arguments linter is silenced here. -/
@[nolint unusedArguments]
def fro (n : ℕ) {Query Value : Type} [BEq Query] [LawfulBEq Query]
    (sample : ℕ → Query → ProbComp Value) :
    IdealFunctionality n Query Value Query Value where
  State := RandomOracleState Query Value
  init κ _ := pure { secParam := κ, cache := [] }
  onInput _ q := do
    let v ← evalRandomOracle sample q
    return some v
  onBackdoor q := evalRandomOracle sample q

/-- Computable single-call uniform sampler over `{0, ..., 2 ^ bits κ - 1} ⊆ ℕ`.
Returns `0` with probability `1` when `bits κ = 0`. -/
def dyadicSample (bits : ℕ → ℕ) (κ : ℕ) : ProbComp ℕ := do
  let x ← ProbComp.unifFin (2 ^ bits κ - 1)
  return x.val

/-- Computable local random oracle returning uniform `bits κ`-bit natural numbers in 1 call. -/
def froDyadic (n : ℕ) (Query : Type) [BEq Query] [LawfulBEq Query] (bits : ℕ → ℕ) :
    IdealFunctionality n Query ℕ Query ℕ :=
  fro n fun κ _ => dyadicSample bits κ

/-! ### Distribution and budget lemmas for `dyadicSample` -/

/-- `dyadicSample` uses at most one uniform draw for every security parameter. -/
theorem dyadicSample_isQueryBounded (bits : ℕ → ℕ) (κ : ℕ) :
    (dyadicSample bits κ).IsQueryBounded 1 :=
  (OracleComp.IsCostBounded.query (spec := unifSpec) (cost := fun _ => 1)
    (2 ^ bits κ - 1)).bind_pure

/-- Exact point-mass formula for `dyadicSample`: uniform on `{0, ..., 2 ^ bits κ - 1}`. -/
theorem eval_dyadicSample_apply (bits : ℕ → ℕ) (κ y : ℕ) :
    (dyadicSample bits κ).eval y = if y < 2 ^ bits κ then ((2 : ℝ≥0∞) ^ bits κ)⁻¹ else 0 := by
  have hcard : 2 ^ bits κ - 1 + 1 = 2 ^ bits κ := Nat.sub_add_cancel Nat.one_le_two_pow
  have heval : (dyadicSample bits κ).eval =
      (PMF.uniformOfFintype (Fin (2 ^ bits κ - 1 + 1))).map Fin.val := by
    simp only [dyadicSample, ProbComp.eval_bind, ProbComp.eval_unifFin, ProbComp.eval_pure]
    rfl
  rw [heval]
  split_ifs with hy
  · rw [Cslib.Probability.PMF.map_apply_eq_of_unique _ (a₀ := ⟨y, by omega⟩) rfl
      fun _ _ h => Fin.ext h]
    simp [PMF.uniformOfFintype_apply, hcard]
  · exact Cslib.Probability.PMF.map_apply_eq_zero_of_forall_ne _ fun x _ h => hy (by omega)

/-- `dyadicSample` coincides in law with `ProbComp.sampleBinaryNat`. -/
theorem eval_dyadicSample_eq_sampleBinaryNat (bits : ℕ → ℕ) (κ : ℕ) :
    (dyadicSample bits κ).eval = (ProbComp.sampleBinaryNat (bits κ)).eval := by
  ext y
  rw [eval_dyadicSample_apply, ProbComp.eval_sampleBinaryNat]
  split_ifs with hy
  · rw [Cslib.Probability.PMF.map_apply_eq_of_unique _ (a₀ := ⟨y, hy⟩) rfl
      fun _ _ h => Fin.ext h, PMF.uniformOfFintype_apply]
    simp
  · exact (Cslib.Probability.PMF.map_apply_eq_zero_of_forall_ne _ fun x _ h => by omega).symm

/-- Every outcome of `dyadicSample` has probability at most `2 ^ (-bits κ)`. -/
theorem eval_dyadicSample_le (bits : ℕ → ℕ) (κ y : ℕ) :
    (dyadicSample bits κ).eval y ≤ ((2 : ℝ≥0∞) ^ bits κ)⁻¹ := by
  rw [eval_dyadicSample_apply]
  split_ifs
  · exact le_rfl
  · exact zero_le

/-- A `dyadicSample` draw lands in `keys` with probability at most `keys.length / 2 ^ bits κ`. -/
theorem toOuterMeasure_dyadicSample_mem_list_le (bits : ℕ → ℕ) (κ : ℕ) (keys : List ℕ) :
    (dyadicSample bits κ).eval.toOuterMeasure {y | y ∈ keys} ≤
      keys.length * ((2 : ℝ≥0∞) ^ bits κ)⁻¹ := by
  refine Cslib.Probability.PMF.toOuterMeasure_mem_list_le (dyadicSample bits κ).eval id
    (fun y => ?_) keys
  simpa only [id_eq, Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton] using
    eval_dyadicSample_le bits κ y

/-! ### Evaluation, call budgets, and consistency of `fro` -/

/-- Evaluating `evalRandomOracle` matches `memoize` on the evaluated sampler, keeping `secParam`. -/
theorem eval_evalRandomOracle {Query Value : Type} [BEq Query]
    (sample : ℕ → Query → ProbComp Value) (q : Query) (s : RandomOracleState Query Value) :
    ((evalRandomOracle sample q).run s).eval =
      (memoize (fun q' => (sample s.secParam q').eval) q s.cache).map
        fun (v, cache') => (v, { s with cache := cache' }) := by
  change (ProbComp.eval ((memoize (sample s.secParam) q s.cache) >>= fun (v, cache') =>
      pure (v, { s with cache := cache' }))) = _
  rw [ProbComp.eval_bind, ProbComp.eval_memoize]
  rfl

/-- Call bound on one `evalRandomOracle` step whenever the sampler makes at most `B` calls. -/
theorem evalRandomOracle_isQueryBounded {Query Value : Type} [BEq Query]
    {sample : ℕ → Query → ProbComp Value} {B : ℕ}
    (hB : ∀ κ q, (sample κ q).IsQueryBounded B) (q : Query) (s : RandomOracleState Query Value) :
    ((evalRandomOracle sample q).run s).IsQueryBounded B :=
  (OracleComp.IsCostBounded.memoize (sample s.secParam) q s.cache (hB s.secParam q)).bind_pure

/-- `fro` has per-activation call budget `B` whenever its sampler makes at most `B` calls. -/
theorem fro_isBounded (n : ℕ) {Query Value : Type} [BEq Query] [LawfulBEq Query]
    {sample : ℕ → Query → ProbComp Value} {B : ℕ}
    (hB : ∀ κ q, (sample κ q).IsQueryBounded B) (κ : ℕ) (C : Finset (Fin n)) :
    ((fro n sample).toProtocol κ C).IsBounded B := by
  refine ⟨OracleComp.IsCostBounded.pure _ B, fun q s => ?_⟩
  rcases q with ⟨_, q⟩ | q
  · exact Machine.isQueryBounded_sample (evalRandomOracle_isQueryBounded hB q s).bind_pure
  · exact Machine.isQueryBounded_sample (evalRandomOracle_isQueryBounded hB q s)

/-- `fro` has constant polynomial call budget `Polynomial.C B` when its sampler uses `≤ B` calls. -/
theorem fro_polyBounded (n : ℕ) {Query Value : Type} [BEq Query] [LawfulBEq Query]
    {sample : ℕ → Query → ProbComp Value} {B : ℕ}
    (hB : ∀ κ q, (sample κ q).IsQueryBounded B) :
    (fro n sample).toProtocol.PolyBounded (Polynomial.C B) := fun κ C => by
  rw [Polynomial.eval_C]
  exact fro_isBounded n hB κ C

/-- `froDyadic` makes at most `1` call per activation on every state. -/
theorem froDyadic_isBounded (n : ℕ) (Query : Type) [BEq Query] [LawfulBEq Query]
    (bits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    ((froDyadic n Query bits).toProtocol κ C).IsBounded 1 :=
  fro_isBounded n (fun κ' _ => dyadicSample_isQueryBounded bits κ') κ C

/-- `froDyadic` has polynomial call budget `1`. -/
theorem froDyadic_polyBounded (n : ℕ) (Query : Type) [BEq Query] [LawfulBEq Query]
    (bits : ℕ → ℕ) :
    (froDyadic n Query bits).toProtocol.PolyBounded 1 := fun κ C => by
  rw [Polynomial.eval_one]
  exact froDyadic_isBounded n Query bits κ C

/-- Every supported transition of `evalRandomOracle` preserves `s.secParam`. -/
theorem evalRandomOracle_secParam_eq {Query Value : Type} [BEq Query]
    (sample : ℕ → Query → ProbComp Value) (q : Query) (s : RandomOracleState Query Value)
    {v : Value} {s' : RandomOracleState Query Value}
    (h : (v, s') ∈ ((evalRandomOracle sample q).run s).eval.support) :
    s'.secParam = s.secParam := by
  rw [eval_evalRandomOracle, PMF.mem_support_map_iff] at h
  obtain ⟨⟨_, _⟩, _, heq⟩ := h
  cases heq
  rfl

/-- Two immediate evaluations of `evalRandomOracle` at the same query return identical values and
sample at most once. -/
theorem evalRandomOracle_repeat {Query Value : Type} [BEq Query] [LawfulBEq Query]
    (sample : ℕ → Query → ProbComp Value) (q : Query) (s : RandomOracleState Query Value) :
    (do
      let (v₁, s₁) ← (evalRandomOracle sample q).run s
      let (v₂, s₂) ← (evalRandomOracle sample q).run s₁
      return ((v₁, v₂), s₂)) =
    (do
      let (v, s₁) ← (evalRandomOracle sample q).run s
      return ((v, v), s₁)) := by
  cases h : s.cache.lookup q with
  | some v =>
    simp only [evalRandomOracle, StateT.run, memoize_of_some _ _ _ _ h, bind_pure_comp,
      map_pure, pure_bind]
  | none =>
    simp only [evalRandomOracle, StateT.run, memoize_of_none _ _ _ h, bind_assoc, pure_bind]
    congr 1 with v
    have hhit : ((q, v) :: s.cache).lookup q = some v := by simp [List.lookup]
    simp only [memoize_of_some _ _ _ _ hhit, pure_bind]

/-! ### Embedded random-oracle table helpers -/

/-- Evaluate `evalRandomOracle sample q` against a cache embedded inside a composite state `S`. -/
def evalRandomOracleOn {S Query Value : Type} [BEq Query] (sample : ℕ → Query → ProbComp Value)
    (getSec : S → ℕ) (getCache : S → List (Query × Value))
    (setCache : S → List (Query × Value) → S) (q : Query) (s : S) : ProbComp (Value × S) := do
  let (v, ro') ← (evalRandomOracle sample q).run { secParam := getSec s, cache := getCache s }
  return (v, setCache s ro'.cache)

/-- Call bound on one `evalRandomOracleOn` step when `sample (getSec s) q` makes at most `B`
calls. -/
theorem evalRandomOracleOn_isQueryBounded {S Query Value : Type} [BEq Query]
    (sample : ℕ → Query → ProbComp Value) (getSec : S → ℕ)
    (getCache : S → List (Query × Value)) (setCache : S → List (Query × Value) → S)
    (q : Query) (s : S) {B : ℕ} (hB : (sample (getSec s) q).IsQueryBounded B) :
    (evalRandomOracleOn sample getSec getCache setCache q s).IsQueryBounded B :=
  ((OracleComp.IsCostBounded.memoize (sample (getSec s)) q (getCache s) hB).bind_pure).bind_pure

/-- Two immediate evaluations of `evalRandomOracleOn` at the same query return identical values and
sample at most once. -/
theorem evalRandomOracleOn_repeat {S Query Value : Type} [BEq Query] [LawfulBEq Query]
    (sample : ℕ → Query → ProbComp Value) (getSec : S → ℕ)
    (getCache : S → List (Query × Value)) (setCache : S → List (Query × Value) → S)
    (q : Query) (s : S) (hget : ∀ c, getCache (setCache s c) = c)
    (hput : ∀ c, setCache (setCache s c) c = setCache s c) :
    (do let (v₁, s₁) ← evalRandomOracleOn sample getSec getCache setCache q s
        let (v₂, s₂) ← evalRandomOracleOn sample getSec getCache setCache q s₁
        return ((v₁, v₂), s₂)) =
    (do let (v, s₁) ← evalRandomOracleOn sample getSec getCache setCache q s
        return ((v, v), s₁)) := by
  cases h : (getCache s).lookup q with
  | some v =>
    simp only [evalRandomOracleOn, evalRandomOracle, StateT.run, hget,
      memoize_of_some _ _ _ _ h, hput, bind_pure_comp, map_pure, pure_bind]
  | none =>
    simp only [evalRandomOracleOn, evalRandomOracle, StateT.run, hget,
      memoize_of_none _ _ _ h, bind_assoc, pure_bind]
    congr 1 with v
    have hhit : ((q, v) :: getCache s).lookup q = some v := by simp
    simp only [memoize_of_some _ _ _ _ hhit, hput, pure_bind]

/-- Every supported outcome of `evalRandomOracleOn` is either a cache hit leaving `s` unchanged or
a cache miss prepending `(q, v)` to the cache via `setCache`. -/
theorem evalRandomOracleOn_mem_support {S Query Value : Type} [BEq Query]
    (sample : ℕ → Query → ProbComp Value) (getSec : S → ℕ) (getCache : S → List (Query × Value))
    (setCache : S → List (Query × Value) → S) (q : Query) (s : S)
    (hself : setCache s (getCache s) = s) {v : Value} {s' : S}
    (h : (v, s') ∈ (evalRandomOracleOn sample getSec getCache setCache q s).eval.support) :
    ((getCache s).lookup q = some v ∧ s' = s) ∨
      ((getCache s).lookup q = none ∧ s' = setCache s ((q, v) :: getCache s)) := by
  simp only [evalRandomOracleOn, evalRandomOracle, StateT.run, bind_assoc, pure_bind] at h
  cases hlk : (getCache s).lookup q with
  | some v₀ =>
    simp only [memoize_of_some _ _ _ _ hlk, pure_bind, ProbComp.eval_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at h
    exact Or.inl ⟨h.1 ▸ rfl, h.2.trans hself⟩
  | none =>
    simp only [memoize_of_none _ _ _ hlk, bind_assoc, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_pure] at h
    rcases (PMF.mem_support_map_iff (f := fun v₀ => (v₀, setCache s ((q, v₀) :: getCache s)))
        (p := (sample (getSec s) q).eval) _).mp h with ⟨_, -, heq⟩
    exact Or.inr ⟨rfl, (Prod.mk.inj heq).1 ▸ (Prod.mk.inj heq).2.symm⟩

end Cslib.Crypto.Protocols.UC
