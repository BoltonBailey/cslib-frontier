/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Impossibilities.BlackBoxSeparation.Framework
public import CslibFrontier.Crypto.Impossibilities.BlackBoxSeparation.Simon
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.UniformGuess
import CslibFrontier.Crypto.Negligible.Dyadic

/-!
# Black-Box Separations: Query-Model Simon (1998) `OWF ↛ CRHF` Steps

This module instantiates the world-parametric black-box separation framework
(`BlackBoxSeparation.Framework`, after `[ReingoldTrevisanVadhan2004]`) on **query-complexity**
`OWF ↛ CRHF` separation steps after `[Simon1998]`. Combining both halves proved in
`BlackBoxSeparation.Simon` (the 1-query `Coll` attack against every `2:1`-shrinking unkeyed
deterministic `f`-only oracle circuit and the `(q_f + 3 * q_C * d + 2) / N` adaptive OWF inversion
bound relative to fixed length-doubling `f` and stateless freshly randomized `Coll`), we prove:

* `not_exists_query_fOnly_owf_to_crhf_randColl_avg` and
  `not_exists_query_fOnly_owf_to_crhf_randColl_asymptotic_avg`: intermediate query-complexity
  `f`-only-implementation separation steps in the oracle-distribution world (`_avg`). These fall
  short of full RTV04 PPT relativizing separations relative to a fixed deterministic oracle
  `(f, Coll)` because adversaries are computationally unbounded (`simonWeight`-bounded only),
  `Q.Impl` is restricted to `f`-only `OracleCircuit`s (withholding `Coll`), and `Coll` is a
  stateless freshly randomized channel.
* `not_exists_fullyBlackBox_owf_to_crhf` (concrete, affine-in-advantage loss curve) and
  `not_exists_fullyBlackBox_owf_to_crhf_asymptotic` (asymptotic, `c`-indexed non-negligibility
  preservation on single-slice `f_n`-only primitives): single-oracle world-parametric query-model
  fully black-box separation steps from a length-doubling OWF to a `2:1`-shrinking unkeyed
  deterministic `f`-only CRHF.

## Scope and limitations

1. **Query-complexity (computationally unbounded) adversaries and circuits**: `simonOWFPrimitive`,
   `simonCRHFPrimitive`, and their asymptotic counterparts bound only `simonWeight` (allowing
   arbitrary/noncomputable Lean programs with zero cost for local computation or coin flips), and
   `OracleCircuit` is an unbounded-computation `d`-query decision tree. Because
   `¬ RelativizingReduction` puts `Q.Admissible` in an existential position, unbounded `Q.Adv`
   makes `Q.avg.Secure` strictly stronger than PPT-CRHF security (witnessed below by a `0`-weight
   classical pigeonhole breaker on `0`-depth shrinking circuits).
2. **`f`-only CRHF constructions (withholding `Coll` from `Q.Impl`)**: `OracleCircuit` queries `f`
   only and cannot query `Coll`. Withholding `Coll` from `Q.Impl` yields an `f`-only-implementation
   (semi-black-box-style) separation rather than an RTV04 relativizing separation relative to
   `(f, Coll)` (witnessed below by an augmented-oracle `RelativizingReduction` boundary example).
3. **Stateless freshly randomized `Coll` channel**: `simonCollComp` / `simonOracle` resamples
   fresh independent randomness on every `.coll C` query rather than fixing a deterministic oracle
   `(f, Coll)` (witnessed below by the `7 / 8` repeat-query disagreement on `modTwoCircuit`).
4. **Single-slice (`same-n`) and length-doubling oracle restriction**: `SimonOracle n` fixes
   length-doubling `f_n : Fin (2 ^ n) → Fin (2 ^ n * 2 ^ n)` (not directly a length-preserving OWP
   without a wrapper), and `simonAsymptoticOWFPrimitive` / `simonAsymptoticCRHFPrimitive` are
   `SliceLocal`: `C n` and `(reduce () A c) n` access only slice `f_n`, ruling out cross-slice
   `f_{m(n)}` or multi-length queries (so `SliceLocal` excludes `Q_shift`-style cross-slice
   reindexing and leaves only index-shifting inside `Negligible → Negligible` across independent
   slices). Valid asymptotic CRHFs also require `2 * (C n).codSize ≤ (C n).domSize` for all `n`.
5. **Concrete vs. asymptotic advantage loss**: `not_exists_fullyBlackBox_owf_to_crhf` covers
   concrete affine-in-advantage loss curves `c b * x + err b`;
   `not_exists_fullyBlackBox_owf_to_crhf_asymptotic` rules out all `c`-indexed
   `AsymptoticFullyBlackBoxReduction`s (covering arbitrary polynomial-degree advantage loss,
   `poly(n, 1/ε)`-budget reductions, and world-dependent losses on single-slice `f_n`-only
   primitives).

Private checked negative attack witnesses and boundary witnesses verify constant-function `0`-query
inversion (`Game.succProbability = 1`), `0`-query and `1`-query `2:1`-shrinking hashes
`Fin 4 → Fin 2` broken in `1` `Coll` query, `7 / 8` repeat-query disagreement of stateless
randomized `Coll` on `modTwoCircuit`, a `0`-weight unbounded classical breaker, the `f`-only vs.
full-oracle `RelativizingReduction` boundary, and non-vacuous firing at `N = 64, d_max = 2`.

The companion random-oracle key-exchange separation bridge lives in
`CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.BlackBoxSeparation`.

## Main definitions

* `Cslib.Crypto.BlackBoxSeparation.simonOWFPrimitive`,
  `Cslib.Crypto.BlackBoxSeparation.simonCRHFPrimitive`: concrete query-model RTV primitives
  relative to length-doubling `f` and stateless freshly randomized `Coll`.
* `Cslib.Crypto.BlackBoxSeparation.SimonOracle`,
  `Cslib.Crypto.BlackBoxSeparation.simonOracleDist`,
  `Cslib.Crypto.BlackBoxSeparation.simonAsymptoticOWFPrimitive`,
  `Cslib.Crypto.BlackBoxSeparation.simonAsymptoticCRHFPrimitive`: single-slice asymptotic
  query-model RTV primitives at `N n = 2 ^ n`, `M_out n = 2 ^ n * 2 ^ n`.

## Main results

* `Cslib.Crypto.BlackBoxSeparation.not_exists_query_fOnly_owf_to_crhf_randColl_avg`,
  `Cslib.Crypto.BlackBoxSeparation.not_exists_fullyBlackBox_owf_to_crhf`: concrete query-model
  Simon (1998) `OWF ↛ CRHF` separation steps (for unkeyed deterministic `f`-only oracle circuits
  relative to stateless freshly randomized `Coll`).
* `Cslib.Crypto.BlackBoxSeparation.simonAsymptoticOWF_secure`,
  `Cslib.Crypto.BlackBoxSeparation.simonAsymptoticCRHF_broken`,
  `Cslib.Crypto.BlackBoxSeparation.not_exists_query_fOnly_owf_to_crhf_randColl_asymptotic_avg`,
  `Cslib.Crypto.BlackBoxSeparation.not_exists_fullyBlackBox_owf_to_crhf_asymptotic`: single-slice
  asymptotic (`Negligible` / `PolynomiallyBounded`) query-model Simon (1998) `OWF ↛ CRHF`
  separation steps.

## References

Citations use bibliographic metadata only (`references.bib`); paywalled proceedings texts were not
locally inspected and no paper-internal numbering is claimed:

* [D. R. Simon, *Finding Collisions on a One-Way Street: Can Secure Hash Functions Be Based on
  General Assumptions?*][Simon1998], EUROCRYPT '98, LNCS 1403, 334–345.
* [O. Reingold, L. Trevisan, S. Vadhan, *Notions of Reducibility between Cryptographic
  Primitives*][ReingoldTrevisanVadhan2004], TCC 2004, LNCS 2951, 1–20.
-/

public section

namespace Cslib.Crypto.BlackBoxSeparation

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Concrete Simon (1998) `OWF ↛ CRHF` RTV Separation -/

/-- Concrete query-model one-way function primitive relative to length-doubling `f` and Simon's
stateless freshly randomized `Coll` channel at parameter `N`: the canonical implementation `()` is
`f : Fin N → Fin (N * N)` itself, and an adversary is `W`-admissible when its total `simonWeight`
is at most `W` (computationally unbounded query model). -/
@[expose] noncomputable def simonOWFPrimitive (N : ℕ) [NeZero N] :
    OraclePrimitive (Fin N → Fin (N * N)) :=
  OraclePrimitive.oneSided Unit
    (Fin (N * N) → ProbOracleComp (SimonSpec N (N * N)) (Fin N))
    ℕ
    (fun _ _ => True)
    (fun W A => ∀ y, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) simonWeight) (A y) W)
    (fun f _ A => simonInversionGameFor f A)

/-- Concrete query-model `2:1`-shrinking CRHF primitive relative to length-doubling `f` and Simon's
stateless freshly randomized `Coll` channel at parameter `N` and depth cap `d_max`: valid
implementations are unkeyed deterministic `f`-only oracle circuits `C : Fin D → Fin R` (not
querying `Coll`, computationally unbounded decision trees) with `2 * R ≤ D` and `C.depth ≤ d_max`,
and adversaries are computationally unbounded `simonWeight`-bounded programs. -/
@[expose] noncomputable def simonCRHFPrimitive (N d_max : ℕ) :
    OraclePrimitive (Fin N → Fin (N * N)) :=
  OraclePrimitive.oneSided (OracleCircuit N (N * N))
    ((C : OracleCircuit N (N * N)) →
      ProbOracleComp (SimonSpec N (N * N)) (Fin C.domSize × Fin C.domSize))
    ℕ
    (fun _ C => 2 * C.codSize ≤ C.domSize ∧ C.depth ≤ d_max)
    (fun W A => ∀ C, C.depth ≤ d_max →
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) simonWeight) (A C) W)
    (fun f C A => simonCollisionGame f C (A C))

/-- **Intermediate Concrete Query-Model `f`-Only Separation Step (`OWF ↛ CRHF`, Randomized `Coll`,
Oracle-Distribution World)**: step after `[Simon1998]` / `[ReingoldTrevisanVadhan2004]` falling
short of an RTV04 PPT relativizing separation relative to a fixed deterministic oracle `(f, Coll)`:
adversaries are computationally unbounded (`simonWeight`-bounded only), `Q.Impl` is restricted to
unkeyed deterministic `f`-only `OracleCircuit`s (withholding `Coll`), and `Coll` is a stateless
freshly randomized channel. In the oracle-distribution world `PMF (Fin N → Fin (N * N))`, no
`RelativizingReduction` exists between these query-model primitives whenever
`loss (3 * d_max) ((mapBudget (3 * d_max) + 2) / N) < 1 / 2`. -/
theorem not_exists_query_fOnly_owf_to_crhf_randColl_avg (N d_max : ℕ) [NeZero N]
    (mapBudget : ℕ → ℕ) (loss : ℕ → ℝ≥0 → ℝ≥0)
    (hlt : loss (3 * d_max) (((mapBudget (3 * d_max) + 2 : ℕ) : ℝ≥0) / (N : ℝ≥0)) < 1 / 2) :
    ¬ RelativizingReduction (simonOWFPrimitive N).avg (simonCRHFPrimitive N d_max).avg
        mapBudget loss := by
  let μ : PMF (Fin N → Fin (N * N)) := PMF.uniformOfFintype (Fin N → Fin (N * N))
  refine not_relativizingReduction_of_separating_oracle μ (3 * d_max)
    (((mapBudget (3 * d_max) + 2 : ℕ) : ℝ≥0) / (N : ℝ≥0)) (1 / 2 : ℝ≥0) ()
    (fun _ _ => trivial) ?_ ?_ hlt
  · intro A hA
    exact (OraclePrimitive.avg_oneSided_advantage μ () A).trans_le
      (simon_owf_secure_of_weight A hA)
  · intro C hC
    obtain ⟨f₀, hf₀⟩ := μ.support_nonempty
    obtain ⟨hshrink, hdepth⟩ := hC f₀ hf₀
    refine ⟨fun C' => simonCollBreaker C', fun C' hC' =>
      (weight_bounded_simonCollBreaker C').mono (Nat.mul_le_mul_left 3 hC'), ?_⟩
    have hEq : (simonCRHFPrimitive N d_max).avg.advantage μ C (fun C' => simonCollBreaker C') =
        (simonAvgCollisionGame N (N * N) C (simonCollBreaker C)).succProbability :=
      OraclePrimitive.avg_oneSided_advantage μ C (fun C' => simonCollBreaker C')
    rw [hEq]
    exact simon_coll_breaks_crhf_avg N (N * N) C hshrink

/-- **Concrete Query-Model Fully Black-Box Separation Step (`OWF ↛ CRHF`, Affine-in-Advantage Loss,
Randomized `Coll`)**: intermediate step after `[Simon1998]` for single-oracle affine-in-advantage
(`c b * x + err b`) fully black-box reductions constructing a `d_max`-depth unkeyed deterministic
`f`-only `2:1`-shrinking `OracleCircuit` (not querying `Coll`) from length-doubling `f` relative to
stateless freshly randomized `Coll` and computationally unbounded `simonWeight`-bounded
adversaries, whenever
`c (3 * d_max) * ((mapBudget (3 * d_max) + 2) / N) + err (3 * d_max) < 1 / 2`. -/
theorem not_exists_fullyBlackBox_owf_to_crhf (N d_max : ℕ) [NeZero N]
    (mapBudget : ℕ → ℕ) (c err : ℕ → ℝ≥0)
    (hlt : c (3 * d_max) * (((mapBudget (3 * d_max) + 2 : ℕ) : ℝ≥0) / (N : ℝ≥0)) +
      err (3 * d_max) < 1 / 2) :
    ¬ Nonempty (FullyBlackBoxReduction (simonOWFPrimitive N) (simonCRHFPrimitive N d_max)
        mapBudget (fun b x => c b * x + err b)) :=
  fun ⟨R⟩ => not_exists_query_fOnly_owf_to_crhf_randColl_avg N d_max mapBudget
    (fun b x => c b * x + err b) hlt
    (R.toAvgOfOneSided (fun _ _ _ => rfl) (fun _ _ _ => rfl)).toRelativizing

/-! ### Asymptotic Simon (1998) `OWF ↛ CRHF` Separation -/

/-- Family of oracle worlds at security parameter `n`: random length-doubling functions
`f : Fin (2 ^ n) → Fin (2 ^ n * 2 ^ n)`. -/
abbrev SimonOracle (n : ℕ) : Type := Fin (2 ^ n) → Fin (2 ^ n * 2 ^ n)

/-- Uniform distribution on `SimonOracle n` at each security parameter `n`. -/
noncomputable abbrev simonOracleDist (n : ℕ) : PMF (SimonOracle n) :=
  PMF.uniformOfFintype (SimonOracle n)

/-- Single-slice asymptotic query-model OWF primitive relative to length-doubling `f_n` and Simon's
stateless freshly randomized `Coll` channel at `N n = 2 ^ n`: at parameter `n`, adversaries access
only slice `w n` and are computationally unbounded with polynomially bounded `simonWeight`. -/
@[expose] noncomputable def simonAsymptoticOWFPrimitive :
    AsymptoticOraclePrimitive SimonOracle :=
  AsymptoticOraclePrimitive.oneSided Unit
    ((n : ℕ) → Fin (2 ^ n * 2 ^ n) →
      ProbOracleComp (SimonSpec (2 ^ n) (2 ^ n * 2 ^ n)) (Fin (2 ^ n)))
    (fun _ _ => True)
    (fun A => ∃ W : ℕ → ℕ, PolynomiallyBounded W ∧
      ∀ n y, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) simonWeight) (A n y) (W n))
    (fun w _ A n => simonInversionGameFor (w n) (A n))

/-- Single-slice asymptotic query-model `2:1`-shrinking CRHF primitive relative to length-doubling
`f_n` and Simon's stateless freshly randomized `Coll` channel at `N n = 2 ^ n`: valid
implementations are unkeyed deterministic `f_n`-only oracle circuit families (not querying `Coll`,
accessing only single slice `f_n` with no cross-slice `f_{m(n)}` or multi-length queries)
satisfying `2 * (C n).codSize ≤ (C n).domSize` for all `n` and polynomially bounded depth, and
admissible adversaries are computationally unbounded with polynomially bounded `simonWeight` on
every polynomial-depth circuit family. -/
@[expose] noncomputable def simonAsymptoticCRHFPrimitive :
    AsymptoticOraclePrimitive SimonOracle :=
  AsymptoticOraclePrimitive.oneSided
    ((n : ℕ) → OracleCircuit (2 ^ n) (2 ^ n * 2 ^ n))
    ((n : ℕ) → (C : OracleCircuit (2 ^ n) (2 ^ n * 2 ^ n)) →
      ProbOracleComp (SimonSpec (2 ^ n) (2 ^ n * 2 ^ n)) (Fin C.domSize × Fin C.domSize))
    (fun _ C => (∀ n, 2 * (C n).codSize ≤ (C n).domSize) ∧
      PolynomiallyBounded (fun n => (C n).depth))
    (fun A => ∀ D : ℕ → ℕ, PolynomiallyBounded D →
      ∃ W : ℕ → ℕ, PolynomiallyBounded W ∧
        ∀ n (C : OracleCircuit (2 ^ n) (2 ^ n * 2 ^ n)), C.depth ≤ D n →
          OracleComp.IsCostBounded (Sum.elim (fun _ => 0) simonWeight) (A n C) (W n))
    (fun w C A n => simonCollisionGame (w n) (C n) (A n (C n)))

/-- `simonAsymptoticOWFPrimitive` is slice-local: at security parameter `n`, its experiments read
only the `n`-th oracle slice `w n`. -/
theorem simonAsymptoticOWFPrimitive_sliceLocal : simonAsymptoticOWFPrimitive.SliceLocal :=
  fun _ _ _ _ _ h =>
    ⟨by simp [simonAsymptoticOWFPrimitive, AsymptoticOraclePrimitive.oneSided, h], rfl⟩

/-- `simonAsymptoticCRHFPrimitive` is slice-local: at security parameter `n`, its experiments read
only the `n`-th oracle slice `w n`. -/
theorem simonAsymptoticCRHFPrimitive_sliceLocal : simonAsymptoticCRHFPrimitive.SliceLocal :=
  fun _ _ _ _ _ h =>
    ⟨by simp [simonAsymptoticCRHFPrimitive, AsymptoticOraclePrimitive.oneSided, h], rfl⟩

/-- Relative to `simonOracleDist`, the canonical OWF `()` is asymptotically secure against all
polynomially `simonWeight`-bounded adversaries. -/
theorem simonAsymptoticOWF_secure :
    (simonAsymptoticOWFPrimitive.avg simonAsymptoticOWFPrimitive_sliceLocal).Secure
      simonOracleDist () := by
  intro A ⟨W, hWpoly, hWbound⟩
  have hpoly2 : PolynomiallyBounded (fun n => W n + 2) := hWpoly.add (.const 2)
  refine negligible_of_le (Cslib.PolynomiallyBounded.negligible_div_two_pow hpoly2) fun n => ?_
  have hgame : (simonAsymptoticOWFPrimitive.avg simonAsymptoticOWFPrimitive_sliceLocal).game1
        simonOracleDist () A n =
      simonInversionGame (2 ^ n) (2 ^ n * 2 ^ n) (A n) := by
    change (simonOracleDist n).bind (fun O =>
        simonInversionGameFor (AsymptoticOraclePrimitive.patchOracle simonOracleDist n O n) (A n)) =
      _
    simp only [AsymptoticOraclePrimitive.patchOracle_self]
    rfl
  have hgame2 : (simonAsymptoticOWFPrimitive.avg simonAsymptoticOWFPrimitive_sliceLocal).game2
      simonOracleDist () A n = PMF.pure false := by
    change (simonOracleDist n).bind (fun _ => PMF.pure false) = _
    exact PMF.bind_const _ _
  rw [hgame, hgame2, Game.advantage_pure_false]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using simon_owf_secure_of_weight (A n) (hWbound n)

/-- Relative to `simonOracleDist`, every valid polynomial-depth `2:1`-shrinking CRHF family is
asymptotically broken by the 1-query `Coll` breaker `simonCollBreaker`. -/
theorem simonAsymptoticCRHF_broken
    (C : (n : ℕ) → OracleCircuit (2 ^ n) (2 ^ n * 2 ^ n))
    (hC : (simonAsymptoticCRHFPrimitive.avg simonAsymptoticCRHFPrimitive_sliceLocal).Valid
      simonOracleDist C) :
    (simonAsymptoticCRHFPrimitive.avg simonAsymptoticCRHFPrimitive_sliceLocal).Broken
      simonOracleDist C := by
  let w0 : (n : ℕ) → SimonOracle n := fun n => Classical.choose (simonOracleDist n).support_nonempty
  have hw0 : ∀ n, w0 n ∈ (simonOracleDist n).support := fun n =>
    Classical.choose_spec (simonOracleDist n).support_nonempty
  obtain ⟨hshrink, _⟩ := hC w0 hw0
  refine AsymptoticOraclePrimitive.broken_of_const_le (c := (1 / 2 : ℝ≥0)) (by norm_num)
    (fun _ C' => simonCollBreaker C') ?_ fun n => ?_
  · intro D hD
    refine ⟨fun n => 3 * D n, (PolynomiallyBounded.const 3).mul hD, fun n C' hCd =>
      (weight_bounded_simonCollBreaker C').mono (Nat.mul_le_mul_left 3 hCd)⟩
  · have hgame : (simonAsymptoticCRHFPrimitive.avg simonAsymptoticCRHFPrimitive_sliceLocal).game1
          simonOracleDist C (fun _ C' => simonCollBreaker C') n =
        simonAvgCollisionGame (2 ^ n) (2 ^ n * 2 ^ n) (C n) (simonCollBreaker (C n)) := by
      change (simonOracleDist n).bind (fun O =>
          simonCollisionGame (AsymptoticOraclePrimitive.patchOracle simonOracleDist n O n) (C n)
            (simonCollBreaker (C n))) = _
      simp only [AsymptoticOraclePrimitive.patchOracle_self]
      rfl
    have hgame2 : (simonAsymptoticCRHFPrimitive.avg simonAsymptoticCRHFPrimitive_sliceLocal).game2
        simonOracleDist C (fun _ C' => simonCollBreaker C') n = PMF.pure false := by
      change (simonOracleDist n).bind (fun _ => PMF.pure false) = _
      exact PMF.bind_const _ _
    rw [hgame, hgame2, Game.advantage_pure_false]
    exact simon_coll_breaks_crhf_avg (2 ^ n) (2 ^ n * 2 ^ n) (C n) (hshrink n)

/-- **Intermediate Asymptotic Query-Model `f`-Only Separation Step (`OWF ↛ CRHF`, Randomized
`Coll`, Single-Slice Oracle-Distribution World)**: step after `[Simon1998]` /
`[ReingoldTrevisanVadhan2004]` falling short of an RTV04 PPT relativizing separation relative to a
fixed deterministic oracle `(f, Coll)`: adversaries are computationally unbounded
(`simonWeight`-bounded only), `Q.Impl` is restricted to single-slice unkeyed deterministic
`f_n`-only `OracleCircuit` families (withholding `Coll`, with no cross-slice `f_{m(n)}` or
multi-length queries, and requiring `2 * (C n).codSize ≤ (C n).domSize` for all `n`), and `Coll` is
a stateless freshly randomized channel. In the single-slice oracle-distribution world
`PMF (SimonOracle n)`, no `AsymptoticRelativizingReduction` exists between these query-model
primitives. -/
theorem not_exists_query_fOnly_owf_to_crhf_randColl_asymptotic_avg :
    ¬ AsymptoticRelativizingReduction
        (simonAsymptoticOWFPrimitive.avg simonAsymptoticOWFPrimitive_sliceLocal)
        (simonAsymptoticCRHFPrimitive.avg simonAsymptoticCRHFPrimitive_sliceLocal) :=
  not_asymptoticRelativizingReduction_of_separating_oracle simonOracleDist ()
    (fun _ _ => trivial) simonAsymptoticOWF_secure simonAsymptoticCRHF_broken

/-- **Asymptotic Single-Slice Query-Model Fully Black-Box Separation Step (`OWF ↛ CRHF`,
Randomized `Coll`)**: intermediate step after `[Simon1998]` ruling out all single-oracle
world-parametric `c`-indexed `AsymptoticFullyBlackBoxReduction`s (covering arbitrary
polynomial-degree advantage loss, `poly(n, 1/ε)`-budget reductions, and world-dependent losses)
from length-doubling `f_n` to unkeyed deterministic `f_n`-only `2:1`-shrinking `OracleCircuit`
families (`2 * (C n).codSize ≤ (C n).domSize` for all `n`, not querying `Coll`) relative to
stateless freshly randomized `Coll` and computationally unbounded `simonWeight`-bounded
adversaries. Because both primitives are `SliceLocal`, `C n` and `(reduce () A c) n` access only
the single oracle slice `f_n` (excluding cross-slice `f_{m(n)}` or multi-length queries and leaving
only index-shifting inside `Negligible → Negligible` across independent slices). -/
theorem not_exists_fullyBlackBox_owf_to_crhf_asymptotic :
    ¬ Nonempty (AsymptoticFullyBlackBoxReduction simonAsymptoticOWFPrimitive
        simonAsymptoticCRHFPrimitive) :=
  not_asymptoticFullyBlackBoxReduction_of_separating_distribution
    simonAsymptoticOWFPrimitive_sliceLocal simonAsymptoticCRHFPrimitive_sliceLocal
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) simonOracleDist ()
    (fun _ _ => trivial) simonAsymptoticOWF_secure simonAsymptoticCRHF_broken

/-! ### Private Checked Negative Attack Witnesses and Non-Vacuity Witnesses -/

/-- Concrete `0`-query `2:1`-shrinking hash circuit `Fin 4 → Fin 2` mapping `x ↦ x mod 2`. -/
private def modTwoCircuit : OracleCircuit 4 16 where
  domSize := 4
  domPos := by decide
  codSize := 2
  depth := 0
  eval x := pure ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩
  queryBounded _ := OracleComp.IsCostBounded.pure _ 0

/-- Concrete `1`-query `2:1`-shrinking hash circuit `Fin 4 → Fin 2` mapping `x ↦ f(x) mod 2`. -/
private def oracleModTwoCircuit : OracleCircuit 4 16 where
  domSize := 4
  domPos := by decide
  codSize := 2
  depth := 1
  eval x := do
    let y ← OracleComp.query x
    pure ⟨y.val % 2, Nat.mod_lt _ (by decide)⟩
  queryBounded _ := OracleComp.IsCostBounded.liftBind _ _ 0 fun _ =>
    OracleComp.IsCostBounded.pure _ 0

/-- **Negative OWF Attack Witness**: the constant function `f x = 0` is inverted in `0` queries by
`fun _ => pure 0` with `Game.succProbability = 1`. -/
private example (N M_out : ℕ) [NeZero N] [NeZero M_out] :
    Game.succProbability
        (simonInversionGameFor (fun _ : Fin N => (0 : Fin M_out)) (fun _ => pure 0)) = 1 := by
  have hpure : simonInversionGameFor (fun _ : Fin N => (0 : Fin M_out)) (fun _ => pure 0) =
      PMF.pure true := by
    simp only [simonInversionGameFor, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbOracleComp.run_pure, ProbComp.eval_pure, decide_true, PMF.bind_const]
  rw [hpure, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

/-- **Negative CRHF Attack Witnesses**: `modTwoCircuit` (depth `0`) has exact 1-query collision
probability `1 / 2`, and `oracleModTwoCircuit` (depth `1`) has `Game.succProbability ≥ 1 / 2`. -/
private example (f : Fin 4 → Fin 16) :
    Game.succProbability (simonCollisionGame f modTwoCircuit (simonCollBreaker modTwoCircuit)) =
      1 / 2 ∧
    1 / 2 ≤ Game.succProbability
      (simonCollisionGame f oracleModTwoCircuit (simonCollBreaker oracleModTwoCircuit)) := by
  refine ⟨?_, simon_coll_breaks_crhf_half f oracleModTwoCircuit (by decide)⟩
  rw [← NNReal.coe_inj, Game.coe_succProbability, simon_coll_exact_prob]
  have him : (Finset.univ.image (modTwoCircuit.evalAt f)).card = 2 := by
    have hEq : Finset.univ.image (modTwoCircuit.evalAt f) = Finset.univ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨⟨y.val, lt_trans y.isLt (by decide)⟩, Fin.ext (Nat.mod_eq_of_lt y.isLt)⟩
    rw [hEq, Finset.card_univ, Fintype.card_fin]
    rfl
  rw [him]
  norm_num [modTwoCircuit]

/-- **Boundary Witness (Stateless Freshly Randomized `Coll`)**: on `modTwoCircuit`
(`Fin 4 → Fin 2`, `x ↦ x % 2`), two consecutive `.coll modTwoCircuit` queries to `simonOracle f`
disagree with exact probability `7 / 8` (and agree with probability `1 / 8`), witnessing that
`simonOracle f` is a stateless freshly randomized channel rather than a fixed deterministic
oracle. -/
private example (f : Fin 4 → Fin 16) :
    let twoCalls : ProbOracleComp (SimonSpec 4 16) Bool := do
      let p₁ ← ProbOracleComp.query (SimonOp.coll modTwoCircuit)
      let p₂ ← ProbOracleComp.query (SimonOp.coll modTwoCircuit)
      return decide (p₁ ≠ p₂)
    Game.succProbability (ProbComp.eval (twoCalls.run (simonOracle f))) = 7 / 8 := by
  intro twoCalls
  have hμ (x x' : Fin modTwoCircuit.domSize) :
      ProbComp.eval (simonCollComp f modTwoCircuit) (x, x') =
        if x'.val % 2 = x.val % 2 then (8 : ℝ≥0∞)⁻¹ else 0 := by
    let _ : Nonempty (Fin modTwoCircuit.domSize) := ⟨⟨0, modTwoCircuit.domPos⟩⟩
    simp only [simonCollComp, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_apply, tsum_fintype]
    rw [Finset.sum_eq_single x (fun _ _ hne => by
        simp only [PMF.pure_apply, Prod.mk.injEq]
        rw [Finset.sum_eq_zero fun _ _ => by simp [hne.symm], mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
    have hcard : Fintype.card {z : Fin modTwoCircuit.domSize //
        modTwoCircuit.evalAt f z = modTwoCircuit.evalAt f x} = 2 := by
      change Fintype.card {z : Fin 4 // (⟨z.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
        ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩} = 2
      fin_cases x <;> decide
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, PMF.pure_apply, Prod.mk.injEq,
      true_and, hcard, Nat.cast_ofNat]
    by_cases hmod : x'.val % 2 = x.val % 2
    · rw [ite_eq_left hmod, Finset.sum_eq_single (⟨x', Fin.ext hmod⟩ :
          {z : Fin modTwoCircuit.domSize // modTwoCircuit.evalAt f z = modTwoCircuit.evalAt f x})
        (fun z _ hne => by simp [show x' ≠ z.val from fun h => hne (Subtype.ext h.symm)])
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, mul_one]
      simp only [modTwoCircuit, Nat.cast_ofNat]
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    · rw [ite_eq_right hmod, Finset.sum_eq_zero fun z _ => by
        have hne : x' ≠ z.val := fun h => hmod (by
          simpa [modTwoCircuit, OracleCircuit.evalAt, OracleComp.evalPure, h] using
            congrArg Fin.val z.property)
        simp [hne], mul_zero]
  have heval : ProbComp.eval (twoCalls.run (simonOracle f)) false = (8 : ℝ≥0∞)⁻¹ := by
    simp only [twoCalls, ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
      simonOracle_coll, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply, tsum_fintype]
    trans ∑ p : Fin modTwoCircuit.domSize × Fin modTwoCircuit.domSize,
        ProbComp.eval (simonCollComp f modTwoCircuit) p *
          ProbComp.eval (simonCollComp f modTwoCircuit) p
    · refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
      rw [Finset.sum_eq_single p (fun _ _ hne => by simp [PMF.pure_apply, hne.symm])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [ne_eq, not_true_eq_false, decide_false, PMF.pure_apply_self, mul_one]
    · simp_rw [Fintype.sum_prod_type, hμ]
      change (∑ x : Fin 4, ∑ x' : Fin 4,
          (if x'.val % 2 = x.val % 2 then (8 : ℝ≥0∞)⁻¹ else 0) *
            if x'.val % 2 = x.val % 2 then (8 : ℝ≥0∞)⁻¹ else 0) = (8 : ℝ≥0∞)⁻¹
      simp_rw [Fin.sum_univ_four]
      norm_num
      trans (8 : ℝ≥0∞) * (8 : ℝ≥0∞)⁻¹ * (8 : ℝ≥0∞)⁻¹
      · ring
      · rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hsum := Game.succProbability_add_failProbability
    (ProbComp.eval (twoCalls.run (simonOracle f)))
  rw [Game.failProbability, heval, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat] at hsum
  exact (eq_tsub_of_add_eq hsum).trans (by
    rw [← NNReal.coe_inj, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num)

/-- **Boundary Witness (Computationally Unbounded `0`-Weight CRHF Breaker)**: a noncomputable
`0`-query classical pigeonhole adversary is `0`-admissible in `simonCRHFPrimitive N 0` yet breaks
every `0`-depth `2:1`-shrinking circuit with `Game.succProbability = 1`, witnessing that
`simonCRHFPrimitive` is query-bounded rather than PPT. -/
private example (N : ℕ) [NeZero N] (f : Fin N → Fin (N * N)) (C : OracleCircuit N (N * N))
    (hshrink : 2 * C.codSize ≤ C.domSize) (hdepth : C.depth = 0) :
    let A : (C' : OracleCircuit N (N * N)) →
        ProbOracleComp (SimonSpec N (N * N)) (Fin C'.domSize × Fin C'.domSize) :=
      fun C' =>
        if h : ∃ p : Fin C'.domSize × Fin C'.domSize,
            p.1 ≠ p.2 ∧ C'.evalAt (fun _ => 0) p.1 = C'.evalAt (fun _ => 0) p.2 then
          pure h.choose
        else pure (⟨0, C'.domPos⟩, ⟨0, C'.domPos⟩)
    (simonCRHFPrimitive N 0).Admissible (0 : ℕ) A ∧
    Game.succProbability (simonCollisionGame f C (A C)) = 1 := by
  intro A
  refine ⟨fun C' _ => ?_, ?_⟩
  · dsimp only [A]
    split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0
  · have hlt : Fintype.card (Fin C.codSize) < Fintype.card (Fin C.domSize) := by
      simp only [Fintype.card_fin]
      have := C.domPos
      omega
    obtain ⟨x, y, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (C.evalAt (fun _ => 0)) hlt
    have hex : ∃ p : Fin C.domSize × Fin C.domSize,
        p.1 ≠ p.2 ∧ C.evalAt (fun _ => 0) p.1 = C.evalAt (fun _ => 0) p.2 := ⟨(x, y), hne, heq⟩
    have hconst (z : Fin C.domSize) : C.evalAt f z = C.evalAt (fun _ => 0) z := by
      have hlen : (OracleComp.queriesWith (fun _ => 0) (C.eval z)).length = 0 :=
        Nat.eq_zero_of_le_zero ((hdepth ▸ C.queryBounded z).length_queriesWith_le _)
      exact (OracleComp.interpret_id_congr (fun _ => 0) f (C.eval z) fun q hq =>
        absurd hq (by rw [List.eq_nil_of_length_eq_zero hlen]; simp)).1
    have hAC : A C = pure hex.choose := dite_eq_left hex
    have hspec := hex.choose_spec
    have hpure : simonCollisionGame f C (A C) = PMF.pure true := by
      simp only [simonCollisionGame, hAC, ProbOracleComp.run_pure, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.pure_bind, hconst]
      rw [decide_eq_true ⟨hspec.1, hspec.2⟩]
    rw [hpure, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

/-- **Boundary Witness (`f`-Only vs. Full-Oracle `RelativizingReduction`)**: relative to the
averaged Simon oracle at `N = 64` (`d_max = 2`, `mapBudget = id`, `loss = fun _ x => x`),
restricting `Q.Impl` to `f`-only `OracleCircuit`s refutes `RelativizingReduction`, whereas
extending `Q.Impl` with an implementation reading an independent uniform oracle `r : Fin 64`
(uninspected by `Coll`) satisfies `RelativizingReduction`. -/
private example :
    let P : OraclePrimitive Unit :=
      OraclePrimitive.oneSided Unit
        (Fin (64 * 64) → ProbOracleComp (SimonSpec 64 (64 * 64)) (Fin 64)) ℕ
        (fun _ _ => True)
        (fun W A => ∀ y, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) simonWeight) (A y) W)
        (fun _ _ A => simonInversionGame 64 (64 * 64) A)
    let Q_fOnly : OraclePrimitive Unit :=
      OraclePrimitive.oneSided (OracleCircuit 64 (64 * 64))
        ((C : OracleCircuit 64 (64 * 64)) →
          ProbOracleComp (SimonSpec 64 (64 * 64)) (Fin C.domSize × Fin C.domSize)) ℕ
        (fun _ C => 2 * C.codSize ≤ C.domSize ∧ C.depth ≤ 2)
        (fun W A => ∀ C, C.depth ≤ 2 →
          OracleComp.IsCostBounded (Sum.elim (fun _ => 0) simonWeight) (A C) W)
        (fun _ C A => simonAvgCollisionGame 64 (64 * 64) C (A C))
    let Q_full : OraclePrimitive Unit :=
      OraclePrimitive.oneSided (OracleCircuit 64 (64 * 64) ⊕ Unit)
        (((C : OracleCircuit 64 (64 * 64)) →
          ProbOracleComp (SimonSpec 64 (64 * 64)) (Fin C.domSize × Fin C.domSize)) ×
          ProbOracleComp (SimonSpec 64 (64 * 64)) (Fin 64)) ℕ
        (fun _ g => match g with
          | .inl C => 2 * C.codSize ≤ C.domSize ∧ C.depth ≤ 2
          | .inr () => True)
        (fun W A => (∀ C, C.depth ≤ 2 →
          OracleComp.IsCostBounded (Sum.elim (fun _ => 0) simonWeight) (A.1 C) W) ∧
          OracleComp.IsCostBounded (Sum.elim (fun _ => 0) simonWeight) A.2 W)
        (fun _ g A => match g with
          | .inl C => simonAvgCollisionGame 64 (64 * 64) C (A.1 C)
          | .inr () =>
            (PMF.uniformOfFintype (Fin 64 → Fin (64 * 64))).bind fun f =>
              (PMF.uniformOfFintype (Fin 64)).bind fun r =>
                (ProbComp.eval (A.2.run (simonOracle f))).map fun guess => decide (guess = r))
    ¬ RelativizingReduction P Q_fOnly id (fun _ x => x) ∧
    RelativizingReduction P Q_full id (fun _ x => x) := by
  intro P Q_fOnly Q_full
  refine ⟨?_, ⟨fun _ b ε ⟨_, _, hsec⟩ => ⟨Sum.inr (), trivial, fun A _ => ?_⟩⟩⟩
  · refine not_relativizingReduction_of_separating_oracle () (3 * 2)
      (((3 * 2 + 2 : ℕ) : ℝ≥0) / (64 : ℝ≥0)) (1 / 2 : ℝ≥0) () trivial
      (fun A hA => (OraclePrimitive.oneSided_advantage () () A).trans_le
        (simon_owf_secure_of_weight A hA))
      (fun C ⟨hsh, _⟩ => ⟨fun C' => simonCollBreaker C', fun C' hC' =>
        (weight_bounded_simonCollBreaker C').mono (Nat.mul_le_mul_left 3 hC'),
        (OraclePrimitive.oneSided_advantage () C _).symm ▸
          simon_coll_breaks_crhf_avg 64 (64 * 64) C hsh⟩)
      (by norm_num)
  · have hQeq : Q_full.advantage () (Sum.inr ()) A = (64 : ℝ≥0)⁻¹ := by
      change Game.advantage ((PMF.uniformOfFintype (Fin 64 → Fin (64 * 64))).bind fun f =>
          (PMF.uniformOfFintype (Fin 64)).bind fun r =>
            (ProbComp.eval (A.2.run (simonOracle f))).map fun guess => decide (guess = r))
          (PMF.pure false) = (64 : ℝ≥0)⁻¹
      rw [Game.advantage_pure_false]
      simpa only [Fintype.card_fin, Nat.cast_ofNat] using
        Game.succProbability_bind_uniformOfFintype_decide_eq
          (PMF.uniformOfFintype (Fin 64 → Fin (64 * 64)))
          (fun f => ProbComp.eval (A.2.run (simonOracle f)))
    have hP0 : (64 : ℝ≥0)⁻¹ ≤ P.advantage () () (fun _ => pure 0) := by
      change (64 : ℝ≥0)⁻¹ ≤ Game.advantage (simonInversionGame 64 (64 * 64) (fun _ => pure 0))
        (PMF.pure false)
      rw [Game.advantage_pure_false, ← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
        ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat, simonInversionGame, PMF.bind_apply]
      calc (64 : ℝ≥0∞)⁻¹ = ∑' _ : Fin 64 → Fin (64 * 64),
              PMF.uniformOfFintype (Fin 64 → Fin (64 * 64)) _ * (64 : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        _ ≤ _ := tsum_le_tsum fun f => mul_le_mul_of_nonneg_left (by
            simp only [simonInversionGameFor, ProbComp.eval_bind, ProbComp.eval_uniform,
              ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_apply,
              tsum_fintype]
            refine (Finset.single_le_sum (fun _ _ => zero_le)
              (Finset.mem_univ (0 : Fin 64))).trans_eq' ?_
            simp [PMF.uniformOfFintype_apply]) zero_le
    exact hQeq.trans_le (hP0.trans (hsec (fun _ => pure 0)
      (fun _ => OracleComp.IsCostBounded.pure _ b)))

/-- **Concrete Non-Vacuity Witness (Query-Model Simon 1998 Bound & Separation Steps)**: at `N = 64`,
`d_max = 2`, `mapBudget = id`, `c = 1`, `err = 0`, the Simon OWF bound is `8 / 64 = 1 / 8 < 1 / 2`,
so both `not_exists_query_fOnly_owf_to_crhf_randColl_avg` and
`not_exists_fullyBlackBox_owf_to_crhf` fire with strictly non-vacuous hypotheses. -/
private example :
    ((3 * 2 + 2 : ℕ) : ℝ≥0) / (64 : ℝ≥0) < 1 / 2 ∧
    ¬ RelativizingReduction (simonOWFPrimitive 64).avg (simonCRHFPrimitive 64 2).avg
        id (fun _ x => 1 * x + 0) ∧
    ¬ Nonempty (FullyBlackBoxReduction (simonOWFPrimitive 64) (simonCRHFPrimitive 64 2)
        id (fun _ x => 1 * x + 0)) := by
  have hlt : ((1 : ℝ≥0) * (((id (3 * 2) + 2 : ℕ) : ℝ≥0) / (64 : ℝ≥0)) + 0) < 1 / 2 := by
    norm_num
  refine ⟨by norm_num,
    not_exists_query_fOnly_owf_to_crhf_randColl_avg 64 2 id (fun _ x => 1 * x + 0) hlt,
    not_exists_fullyBlackBox_owf_to_crhf 64 2 id (fun _ => 1) (fun _ => 0) hlt⟩

end Cslib.Crypto.BlackBoxSeparation
