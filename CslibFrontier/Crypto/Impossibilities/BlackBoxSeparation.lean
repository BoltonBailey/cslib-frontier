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
import CslibFrontier.Crypto.Negligible.Dyadic
import Mathlib.Tactic.NormNum

/-!
# Black-Box Separations: Simon (1998) `OWF ↛ CRHF`

This module instantiates the world-parametric black-box separation framework
(`BlackBoxSeparation.Framework`, after `[ReingoldTrevisanVadhan2004]`) on Simon's (1998)
`OWF ↛ CRHF` separation (`[Simon1998]`): combining both halves proved in
`BlackBoxSeparation.Simon` (the 1-query `Coll` attack against every `2:1`-shrinking unkeyed
deterministic `f`-oracle circuit and the `(q_f + 3 * q_C * d + 2) / N` adaptive OWF inversion
bound relative to `(f, Coll)`), we rule out concrete and asymptotic oracle-distribution
relativizing (`_avg`) and single-oracle world-parametric fully black-box reductions constructing a
`2:1`-shrinking collision-resistant hash function from a one-way function:

* `not_exists_relativizing_owf_to_crhf_avg`,
  `not_exists_fullyBlackBox_owf_to_crhf` (concrete, affine loss curve);
* `not_exists_relativizing_owf_to_crhf_asymptotic_avg`,
  `not_exists_fullyBlackBox_owf_to_crhf_asymptotic` (asymptotic, full non-negligibility
  preservation via `Negligible` and `PolynomiallyBounded`, including arbitrary polynomial-degree
  advantage loss, world-dependent losses, and security-parameter reindexing).

Private checked negative attack witnesses and concrete parameter-regime witnesses verify that
constant functions are inverted in `0` queries (`Game.succProbability = 1`), concrete `0`-query
and `1`-query `2:1`-shrinking hashes `Fin 4 → Fin 2` are broken in `1` `Coll` query, and the
concrete separation hypothesis fires non-vacuously at `N = 64, d_max = 2`.

The companion random-oracle key-exchange separation bridge lives in
`CslibFrontier.Crypto.Computational.KeyExchange.RandomOracle.BlackBoxSeparation`.

## Main definitions

* `Cslib.Crypto.BlackBoxSeparation.simonOWFPrimitive`,
  `Cslib.Crypto.BlackBoxSeparation.simonCRHFPrimitive`: concrete RTV primitives relative to
  `(f, Coll)`.
* `Cslib.Crypto.BlackBoxSeparation.SimonOracle`,
  `Cslib.Crypto.BlackBoxSeparation.simonOracleDist`,
  `Cslib.Crypto.BlackBoxSeparation.simonAsymptoticOWFPrimitive`,
  `Cslib.Crypto.BlackBoxSeparation.simonAsymptoticCRHFPrimitive`: asymptotic RTV primitives at
  `N n = 2 ^ n`, `M_out n = 2 ^ n * 2 ^ n`.

## Main results

* `Cslib.Crypto.BlackBoxSeparation.not_exists_relativizing_owf_to_crhf_avg`,
  `Cslib.Crypto.BlackBoxSeparation.not_exists_fullyBlackBox_owf_to_crhf`: concrete Simon (1998)
  `OWF ↛ CRHF` separation theorems (for unkeyed deterministic `f`-oracle circuits).
* `Cslib.Crypto.BlackBoxSeparation.simonAsymptoticOWF_secure`,
  `Cslib.Crypto.BlackBoxSeparation.simonAsymptoticCRHF_broken`,
  `Cslib.Crypto.BlackBoxSeparation.not_exists_relativizing_owf_to_crhf_asymptotic_avg`,
  `Cslib.Crypto.BlackBoxSeparation.not_exists_fullyBlackBox_owf_to_crhf_asymptotic`: asymptotic
  (`Negligible` / `PolynomiallyBounded`) Simon (1998) `OWF ↛ CRHF` separation theorems.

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

/-- Concrete one-way function primitive relative to Simon's oracle `(f, Coll)` at parameter `N`:
the canonical implementation `()` is the length-doubling oracle function `f : Fin N → Fin (N * N)`
itself, and an adversary is `W`-admissible when its total `simonWeight` is at most `W`. -/
@[expose] noncomputable def simonOWFPrimitive (N : ℕ) [NeZero N] :
    OraclePrimitive (Fin N → Fin (N * N)) :=
  OraclePrimitive.oneSided Unit
    (Fin (N * N) → ProbOracleComp (SimonSpec N (N * N)) (Fin N))
    ℕ
    (fun _ _ => True)
    (fun W A => ∀ y, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) simonWeight) (A y) W)
    (fun f _ A => simonInversionGameFor f A)

/-- Concrete `2:1`-shrinking CRHF primitive relative to Simon's oracle `(f, Coll)` at parameter `N`
and circuit depth cap `d_max`: valid implementations are deterministic `f`-oracle circuits
`C : Fin D → Fin R` with `2 * R ≤ D` and `C.depth ≤ d_max`. -/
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

/-- **Simon (1998) Concrete Relativizing Separation (`OWF ↛ CRHF`, Oracle-Distribution World)**: in
the oracle-distribution world `PMF (Fin N → Fin (N * N))` relative to `(f, Coll)`, no relativizing
reduction constructs a `d_max`-depth unkeyed deterministic `f`-oracle `2:1`-shrinking CRHF circuit
(querying `f` only, not `Coll`) from an OWF whenever
`loss (3 * d_max) ((mapBudget (3 * d_max) + 2) / N) < 1 / 2`. -/
theorem not_exists_relativizing_owf_to_crhf_avg (N d_max : ℕ) [NeZero N]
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

/-- **Simon (1998) Concrete Fully Black-Box Separation (`OWF ↛ CRHF`)**: no single-oracle affine
fully black-box reduction constructs a `d_max`-depth unkeyed deterministic `f`-oracle
`2:1`-shrinking CRHF circuit (querying `f` only, not `Coll`) from an OWF whenever
`c (3 * d_max) * ((mapBudget (3 * d_max) + 2) / N) + err (3 * d_max) < 1 / 2`. -/
theorem not_exists_fullyBlackBox_owf_to_crhf (N d_max : ℕ) [NeZero N]
    (mapBudget : ℕ → ℕ) (c err : ℕ → ℝ≥0)
    (hlt : c (3 * d_max) * (((mapBudget (3 * d_max) + 2 : ℕ) : ℝ≥0) / (N : ℝ≥0)) +
      err (3 * d_max) < 1 / 2) :
    ¬ Nonempty (FullyBlackBoxReduction (simonOWFPrimitive N) (simonCRHFPrimitive N d_max)
        mapBudget (fun b x => c b * x + err b)) :=
  fun ⟨R⟩ => not_exists_relativizing_owf_to_crhf_avg N d_max mapBudget
    (fun b x => c b * x + err b) hlt
    (R.toAvgOfOneSided (fun _ _ _ => rfl) (fun _ _ _ => rfl)).toRelativizing

/-! ### Asymptotic Simon (1998) `OWF ↛ CRHF` Separation -/

/-- Family of oracle worlds at security parameter `n`: random length-doubling functions
`f : Fin (2 ^ n) → Fin (2 ^ n * 2 ^ n)`. -/
abbrev SimonOracle (n : ℕ) : Type := Fin (2 ^ n) → Fin (2 ^ n * 2 ^ n)

/-- Uniform distribution on `SimonOracle n` at each security parameter `n`. -/
noncomputable abbrev simonOracleDist (n : ℕ) : PMF (SimonOracle n) :=
  PMF.uniformOfFintype (SimonOracle n)

/-- Asymptotic OWF primitive relative to Simon's `(f, Coll)` oracle at `N n = 2 ^ n`: admissible
adversary families have polynomially bounded `simonWeight`. -/
@[expose] noncomputable def simonAsymptoticOWFPrimitive :
    AsymptoticOraclePrimitive SimonOracle :=
  AsymptoticOraclePrimitive.oneSided Unit
    ((n : ℕ) → Fin (2 ^ n * 2 ^ n) →
      ProbOracleComp (SimonSpec (2 ^ n) (2 ^ n * 2 ^ n)) (Fin (2 ^ n)))
    (fun _ _ => True)
    (fun A => ∃ W : ℕ → ℕ, PolynomiallyBounded W ∧
      ∀ n y, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) simonWeight) (A n y) (W n))
    (fun w _ A n => simonInversionGameFor (w n) (A n))

/-- Asymptotic `2:1`-shrinking CRHF primitive relative to Simon's `(f, Coll)` oracle at
`N n = 2 ^ n`: valid implementations are arbitrary polynomial-depth `2:1`-shrinking oracle circuit
families `C n : Fin D_n → Fin R_n`, and admissible adversaries have polynomially bounded
`simonWeight` on every polynomial-depth circuit family. -/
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

/-- **Simon (1998) Asymptotic Relativizing Separation (`OWF ↛ CRHF`, Oracle-Distribution World)**:
in the single-slice oracle-distribution world `PMF (SimonOracle n)` relative to `(f, Coll)`, there
exists no world-parametric asymptotic relativizing reduction constructing an unkeyed deterministic
`f`-oracle `2:1`-shrinking CRHF circuit family (querying `f` only, not `Coll`) from a one-way
function. -/
theorem not_exists_relativizing_owf_to_crhf_asymptotic_avg :
    ¬ AsymptoticRelativizingReduction
        (simonAsymptoticOWFPrimitive.avg simonAsymptoticOWFPrimitive_sliceLocal)
        (simonAsymptoticCRHFPrimitive.avg simonAsymptoticCRHFPrimitive_sliceLocal) :=
  not_asymptoticRelativizingReduction_of_separating_oracle simonOracleDist ()
    (fun _ _ => trivial) simonAsymptoticOWF_secure simonAsymptoticCRHF_broken

/-- **Simon (1998) Asymptotic Fully Black-Box Separation (`OWF ↛ CRHF`)**: no single-oracle
world-parametric asymptotic fully black-box reduction (arbitrary non-negligibility preservation,
including polynomial-degree advantage loss, world-dependent losses, and security-parameter
reindexing) constructs an unkeyed deterministic `f`-oracle `2:1`-shrinking CRHF circuit family
(querying `f` only, not `Coll`) from a one-way function. -/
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

/-- **Concrete Non-Vacuity Witness (Simon 1998 OWF Bound & RTV Separation)**: at `N = 64`,
`d_max = 2`, `mapBudget = id`, `c = 1`, `err = 0`, the Simon OWF bound is `8 / 64 = 1 / 8 < 1 / 2`,
so `not_exists_fullyBlackBox_owf_to_crhf` fires with strictly non-vacuous hypotheses. -/
private example :
    ((3 * 2 + 2 : ℕ) : ℝ≥0) / (64 : ℝ≥0) < 1 / 2 ∧
    ¬ Nonempty (FullyBlackBoxReduction (simonOWFPrimitive 64) (simonCRHFPrimitive 64 2)
        id (fun _ x => 1 * x + 0)) := by
  have hlt : ((1 : ℝ≥0) * (((id (3 * 2) + 2 : ℕ) : ℝ≥0) / (64 : ℝ≥0)) + 0) < 1 / 2 := by
    norm_num
  refine ⟨by norm_num, not_exists_fullyBlackBox_owf_to_crhf 64 2 id (fun _ => 1) (fun _ => 0) hlt⟩

end Cslib.Crypto.BlackBoxSeparation
