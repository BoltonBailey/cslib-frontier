/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Crypto.Computational.ChouOrlandiOT.Security
public import CslibFrontier.Crypto.Computational.DiffieHellman.WordControlConcrete
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete bounds, conditional reductions, and sharpness for Chou–Orlandi OT

Packages `CslibFrontier.Crypto.Computational.ChouOrlandiOT.Scheme` and
`CslibFrontier.Crypto.Computational.ChouOrlandiOT.Security` into concrete query-bounded and
`ComputesOracleInTimeOn` bounds, `ControlProfile` reduction infrastructure,
`Game.IndistinguishableWithin`, `< 1` parameter regimes, and sharpness/refutation separations:

* **Concrete statistical receiver privacy:** `coReceiverGame`, `coReceiver_indistinguishableWithin`
  (`(2 : ℝ≥0) / 2 ^ n` over arbitrary `{Resource}` and `Within`),
  `coReceiver_invalidKey_indistinguishableWithin` (exact `0` error on malformed keys), and the
  `0`-query uniform strict-PPT distinguisher `coReceiverZeroElemDistinguisher` achieving nonzero
  advantage at least `((2 ^ (n + (encNat (F.order d)).length) : ℝ≥0)⁻¹)` on every odd-order group
  (`advantage_coReceiverZeroElemDistinguisher_ge`,
  `not_coReceiver_indistinguishableWithin_lt_bias`).
* **Concrete ROM sender-privacy bounds (`IsQueryBounded` / `ComputesOracleInTimeOn`):** explicit
  pointwise advantage inequalities from arbitrary query bounds
  (`advantage_coSender_le_of_isQueryBounded`, `advantage_coSender_cdh_le_of_isQueryBounded`) and
  `ComputesOracleInTimeOn` clocks (`advantage_coSender_le_of_computesOracleInTimeOn`).
* **Conditional intermediate finite-control ROM sender-privacy reduction steps (`#4088`, `#5285`):**
  `coSender_indistinguishableWithin_sqDH_of_reduction_le` and
  `coSender_indistinguishableWithin_of_reduction_le` are NOT self-contained concrete security
  theorems: `WithinCOControlResources` places only `IsQueryBounded` (and no tape/state/step
  `ControlProfile` budget) on the receiver `R`, instead assuming caller-supplied type-(iv)
  `WithinWordCDHControl` / `WithinWordSqDHControl` witnesses directly on the proof's constructed
  reductions (`PrimeOrderGroupFamily.wordZeroCDHSolver`, `F.coToSqDH gen R r.c r.deg`, and
  `sqDHToCDH (F.coToSqDH gen R r.c r.deg)`). Non-constructive existential `ControlProfile`
  certificates for those reductions follow from `exists_withinControlProfile_of_isPPTOn`
  (`exists_withinWordSqDHControl_coToSqDH`, `exists_withinWordCDHControl_coToCDH`,
  `exists_withinCOControlResources_of_isOraclePPT`), and asymptotic `COSenderPrivacy` follows from
  `cdh_coSenderPrivacy_of_wordControlWithin` via
  `PrimeOrderGroupFamily.cdh_of_wordControlWithin`.
* **Sharp `0` vs `1` ideal-OT query threshold for sender privacy:** the `2`-query uniform strict
  oracle-PPT receiver `coZeroKeySenderDistinguisher` (`1` OT query at `F.encode d 0` and `1` RO
  query at `F.encode d 0`) recovers `m₀` with probability `1`
  (`eval_coSenderRealGame_coZeroKeySenderDistinguisher`), establishing distinguishing advantage at
  least `1 / 2` against every receiver-dependent simulator `S R` (shared across message generators)
  making `0` queries to `coIdealOTHandler`
  (`half_le_max_advantage_coZeroKeySenderDistinguisher_of_zeroQuery`,
  `not_coSender_indistinguishableWithin_zeroQuerySim`).

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coReceiverGame`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coReceiverZeroElemDistinguisher`: concrete
  receiver-privacy game and `0`-query odd-order bias distinguisher.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coSenderInputLen`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coSenderConcreteError`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coSenderCDHConcreteError`: explicit sender-privacy
  input-length envelope and concrete Square-DH / CDH error surfaces.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.COControlResources`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.WithinCOControlResources`: finite-control reduction
  resource bundle and caller-supplied admissibility predicate for ROM sender privacy.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coZeroKeySenderDistinguisher`: `2`-query uniform
  strict oracle-PPT receiver breaking any `0`-OT-query simulator.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coReceiver_indistinguishableWithin`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coReceiver_invalidKey_indistinguishableWithin`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_coReceiverZeroElemDistinguisher_ge`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.not_coReceiver_indistinguishableWithin_lt_bias`:
  concrete receiver security bounds and odd-order nonzero bias separation.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_coSender_le_of_isQueryBounded`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_coSender_cdh_le_of_isQueryBounded`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_coSender_le_of_computesOracleInTimeOn`:
  concrete pointwise ROM sender-privacy advantage bounds.
* `DecodablePrimeOrderGroupFamily.coSender_indistinguishableWithin_sqDH_of_reduction_le`,
  `DecodablePrimeOrderGroupFamily.coSender_indistinguishableWithin_of_reduction_le`,
  `DecodablePrimeOrderGroupFamily.cdh_coSenderPrivacy_of_wordControlWithin`:
  conditional intermediate finite-control reduction steps (`#4088`, `#5285`) and asymptotic
  `COSenderPrivacy` recovery.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.eval_coSenderRealGame_coZeroKeySenderDistinguisher`,
  `DecodablePrimeOrderGroupFamily.half_le_max_advantage_coZeroKeySenderDistinguisher_of_zeroQuery`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.not_coSender_indistinguishableWithin_zeroQuerySim`:
  sharp `0`-OT-query receiver-dependent simulator impossibility bound.

## Scope

Inherits the standalone word-level ROM scope of `ChouOrlandiOT.Security`: single-instance static
non-UC sender privacy where the malicious receiver `R` outputs a single `Bool` with no auxiliary
input `z` and no separate joint `(m₀, m₁)` post-distinguisher `D` (so folding `D` into `R` places
`∃ sim` after `D`), message-pair samplers `gen` are restricted to uniform strict-PPT (`IsPPTOn`,
used by `isPPTOn_coToSqDH` for uniform `CDH`), and `coSenderEncOracle` hashes `k_i` alone; no
locator claims against [ChouOrlandi2015] are made beyond bibliographic metadata.

## References

* [ChouOrlandi2015] T. Chou and C. Orlandi, *The Simplest Protocol for Oblivious Transfer*,
  LATINCRYPT 2015.
-/

public section

namespace Cslib.Crypto

open Probability Probability.ControlTime Turing.MultiTapeTM Protocols.BellareMicaliOT
open PrimeOrderGroupFamily
open scoped NNReal ENNReal

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Concrete statistical receiver privacy and odd-order nonzero bias -/

/-- Concrete receiver-privacy game for `F.coReceiverProb` under setup `setup` and sender message
`pkWord : F.Desc → List Bool`, passing `(d, msgOpt)` to distinguisher `D`. -/
@[expose] noncomputable def coReceiverGame (setup : ℕ → PMF F.Desc)
    (pkWord : F.Desc → List Bool) (c : Bool)
    (D : F.Desc → Option (List Bool) → ProbComp Bool) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let r ← F.coReceiverProb n d c (pkWord d)
    D d (r.map COReceiverState.message)

/-- **Concrete statistical receiver privacy:** `F.coReceiverGame` has distinguishing advantage at
most `(2 : ℝ≥0) / 2 ^ n` over arbitrary `{Resource}`, `setup`, `pkWord`, and `Within`. -/
theorem coReceiver_indistinguishableWithin (setup : ℕ → PMF F.Desc)
    (pkWord : F.Desc → List Bool) {Resource : Type*}
    (Within : ℕ → Resource → (F.Desc → Option (List Bool) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => F.coReceiverGame setup pkWord false D n)
      (fun D n => F.coReceiverGame setup pkWord true D n)
      Within (fun n _ => (2 : ℝ≥0) / 2 ^ n) := by
  intro n _ D _
  unfold coReceiverGame Game.withSetup
  simp only [ProbComp.eval_bind]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [NNReal.dist_eq, ← Game.coe_advantage]
  simpa only [ProbComp.eval_bind] using F.advantage_coReceiverProb_le n d (pkWord d) (D d)

/-- **Exact `0`-error receiver privacy on malformed sender keys:** whenever `F.isElem (d, pkWord d)
= false` across `(setup n).support`, `c = false` and `c = true` induce identical games. -/
theorem coReceiver_invalidKey_indistinguishableWithin (setup : ℕ → PMF F.Desc)
    (pkWord : F.Desc → List Bool)
    (hbad : ∀ n, ∀ d ∈ (setup n).support, F.isElem (d, pkWord d) = false)
    {Resource : Type*}
    (Within : ℕ → Resource → (F.Desc → Option (List Bool) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => F.coReceiverGame setup pkWord false D n)
      (fun D n => F.coReceiverGame setup pkWord true D n)
      Within (fun _ _ => 0) := by
  intro n _ D _
  have heq : F.coReceiverGame setup pkWord false D n =
      F.coReceiverGame setup pkWord true D n := by
    unfold coReceiverGame Game.withSetup
    refine PMF.bind_congr_on_support _ _ _ fun d hd => ?_
    simp only [coReceiverProb, hbad n d hd, Bool.false_eq_true, ↓reduceIte]
  dsimp only
  rw [heq]
  simp

/-- `0`-query receiver distinguisher testing whether the receiver's first message equals
`some (F.encode d 0)`. -/
@[expose] noncomputable def coReceiverZeroElemDistinguisher :
    F.Desc → Option (List Bool) → ProbComp Bool :=
  fun d msgOpt => pure (msgOpt == some (F.encode d 0))

/-- `F.coReceiverZeroElemDistinguisher` is uniformly strict PPT on
`encProd F.encDesc (encOption encBits)`. -/
theorem isPPTOn_coReceiverZeroElemDistinguisher :
    IsPPTOn (encProd F.encDesc (encOption encBits)) encBool
      (fun p => F.coReceiverZeroElemDistinguisher p.1 p.2) := by
  have hd : ComputableInPolyTime (fun p : F.Desc × Option (List Bool) => p.1)
      (encProd F.encDesc (encOption encBits)) F.encDesc := by fun_prop
  have _ := PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd
  have hopt : ComputableInPolyTime (fun p : F.Desc × Option (List Bool) => some (F.encode p.1 0))
      (encProd F.encDesc (encOption encBits)) (encOption encBits) := by fun_prop
  have hsnd : ComputableInPolyTime (fun p : F.Desc × Option (List Bool) => p.2)
      (encProd F.encDesc (encOption encBits)) (encOption encBits) := by fun_prop
  exact (hsnd.beq hopt).isPPTOn

private theorem mod_eq_sub_one_lt_card {w q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    (Finset.univ.filter fun x : Fin (2 ^ w) => x.val % q = q - 1).card + 1 ≤
      (Finset.univ.filter fun x : Fin (2 ^ w) => x.val % q = 0).card := by
  have hq1 : 1 < q := hq.one_lt
  have hndvd : ¬ q ∣ 2 ^ w := fun h =>
    hq2 ((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow h) |>.resolve_left hq.ne_one)
  let s1 := Finset.univ.filter fun x : Fin (2 ^ w) => x.val % q = q - 1
  let s0 := Finset.univ.filter fun x : Fin (2 ^ w) => x.val % q = 0
  have hmod {m : ℕ} (hm : m % q = q - 1) : (m + 1) % q = 0 := by
    rw [Nat.add_mod, hm, Nat.mod_eq_of_lt hq1, Nat.sub_add_cancel hq.pos, Nat.mod_self]
  have hstep : ∀ x ∈ s1, x.val + 1 < 2 ^ w := fun x hx => by
    by_contra hge
    exact hndvd (Nat.dvd_of_mod_eq_zero
      ((by omega : x.val + 1 = 2 ^ w) ▸ hmod (Finset.mem_filter.mp hx).2))
  have hmem0 : (⟨0, pow_pos (by decide) w⟩ : Fin (2 ^ w)) ∈ s0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  let f : Fin (2 ^ w) → Fin (2 ^ w) := fun x =>
    if h : x.val + 1 < 2 ^ w then ⟨x.val + 1, h⟩ else x
  refine Nat.add_le_of_le_sub (Finset.card_pos.mpr ⟨_, hmem0⟩) ?_
  rw [← Finset.card_erase_of_mem hmem0]
  refine Finset.card_le_card_of_injOn f (fun a ha => ?_) (fun a ha b hb hab => ?_)
  · have ha' := hstep a ha
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    · simp only [f, ha', ↓reduceDIte]
      exact fun h => absurd (congrArg Fin.val h) (Nat.succ_ne_zero _)
    · simp only [f, ha', ↓reduceDIte]
      exact hmod (Finset.mem_filter.mp ha).2
  · have ha' := hstep a ha
    have hb' := hstep b hb
    simp only [f, ha', hb', ↓reduceDIte, Fin.ext_iff] at hab
    exact Fin.ext (by omega)

private theorem eval_coReceiverZeroElemDistinguisher (n : ℕ) (d : F.Desc) (c : Bool) :
    (F.coReceiverGame (fun _ => PMF.pure d) (fun d => F.encode d (F.generator d)) c
      F.coReceiverZeroElemDistinguisher n) true =
      ProbComp.eval (F.sampleExp n d) (if c then F.order d - 1 else 0) := by
  have h2 : 2 ≤ F.order d := (F.prime_order d).two_le
  have hsub (k : ℕ) (hk : k ∈ (ProbComp.eval (F.sampleExp n d)).support) :
      (some (F.encode d (coReceiverMsg (F.generator d) ((1 : ZMod (F.order d)) • F.generator d)
        (if c then 1 else 0) (k : ZMod (F.order d)))) = some (F.encode d 0)) ↔
        k = if c then F.order d - 1 else 0 := by
    have hklt : k < F.order d := F.toPrimeOrderGroupFamily.lt_order_of_mem_support_sampleExp hk
    simp only [Option.some.injEq, (F.encode_injective d).eq_iff,
      ← zero_smul (ZMod (F.order d)) (F.generator d)]
    have hmsg : coReceiverMsg (F.generator d) ((1 : ZMod (F.order d)) • F.generator d)
        (if c then 1 else 0) (k : ZMod (F.order d)) =
        (((if c then 1 else 0 : ZMod (F.order d)) + (k : ZMod (F.order d))) •
          F.generator d) := by
      cases c <;> simp [coReceiverMsg, add_smul, one_smul]
    rw [hmsg, (F.smul_generator_injective d).eq_iff]
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add,
        ZMod.natCast_eq_zero_iff]
      exact ⟨fun hdvd => Nat.eq_zero_of_dvd_of_lt hdvd hklt, fun h => h ▸ dvd_zero _⟩
    · simp only [↓reduceIte]
      rw [add_comm, ← Nat.cast_one, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      constructor
      · intro ⟨m, hm⟩
        have hle : F.order d ≤ k + 1 := Nat.le_of_dvd (Nat.succ_pos k) ⟨m, hm⟩
        have hm1 : m = 1 := by nlinarith
        omega
      · intro hk1
        rw [hk1, Nat.sub_add_cancel (by omega)]
  unfold coReceiverGame Game.withSetup coReceiverZeroElemDistinguisher
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  rw [show F.encode d (F.generator d) =
      F.encode d ((1 : ZMod (F.order d)) • F.generator d) by rw [one_smul],
    F.coReceiverProb_eq_map_sampleExp]
  simp only [PMF.bind_map, PMF.bind_apply, PMF.pure_apply, Function.comp_def,
    Option.map_some, eq_comm (a := true), beq_iff_eq]
  refine (tsum_congr fun k => ?_).trans (tsum_ite_eq _ _)
  by_cases hk : k ∈ (ProbComp.eval (F.sampleExp n d)).support
  · have hiff := hsub k hk
    simp only [hiff, mul_ite, mul_one, mul_zero]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hk]

/-- **Odd-order nonzero receiver bias:** for every group `d` of odd prime order (`F.order d ≠ 2`)
and every `n : ℕ`, `F.coReceiverZeroElemDistinguisher` achieves distinguishing advantage at least
`((2 ^ (n + (encNat (F.order d)).length) : ℝ≥0)⁻¹) > 0` on `pk = F.encode d (F.generator d)`. -/
theorem advantage_coReceiverZeroElemDistinguisher_ge (n : ℕ) (d : F.Desc) (hq2 : F.order d ≠ 2) :
    ((2 ^ (n + (encNat (F.order d)).length) : ℝ≥0)⁻¹) ≤
      Game.advantage
        (F.coReceiverGame (fun _ => PMF.pure d) (fun d => F.encode d (F.generator d))
          false F.coReceiverZeroElemDistinguisher n)
        (F.coReceiverGame (fun _ => PMF.pure d) (fun d => F.encode d (F.generator d))
          true F.coReceiverZeroElemDistinguisher n) := by
  let w := n + (encNat (F.order d)).length
  let g (c : Bool) := F.coReceiverGame (fun _ => PMF.pure d)
    (fun d => F.encode d (F.generator d)) c F.coReceiverZeroElemDistinguisher n
  have hpow2 : (((2 : ℝ≥0∞) ^ w)⁻¹).toNNReal = (2 ^ w : ℝ≥0)⁻¹ := by
    ennreal_to_nnreal
  have succ_eq (c : Bool) : (g c).succProbability =
      ((Finset.univ.filter fun x : Fin (2 ^ w) =>
        x.val % F.order d = if c then F.order d - 1 else 0).card : ℝ≥0) / 2 ^ w := by
    rw [Game.succProbability, eval_coReceiverZeroElemDistinguisher F n d c,
      PrimeOrderGroupFamily.sampleExp, ProbComp.eval_sampleModNat, PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      eq_comm (a := if c then F.order d - 1 else 0), ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, w, ENNReal.toNNReal_mul, hpow2]
    simp [div_eq_mul_inv]
  have hcard := mod_eq_sub_one_lt_card (w := w) (F.prime_order d) hq2
  have hsub : ((2 : ℝ) ^ w)⁻¹ ≤
      ((g false).succProbability : ℝ) - ((g true).succProbability : ℝ) := by
    rw [succ_eq false, succ_eq true]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hpow : (0 : ℝ) < 2 ^ w := by positivity
    push_cast
    rw [inv_eq_one_div, ← sub_div, le_div_iff₀ hpow, div_mul_cancel₀ _ hpow.ne']
    cast_linarith [hcard]
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [NNReal.dist_eq]
  exact hsub.trans (le_abs_self _)

/-- No finite-control `WithinControlProfile` receiver-privacy bound can achieve error strictly
below `(2 ^ (n + |encNat (F.order d)|))⁻¹` on any odd-order group `d`. -/
theorem not_coReceiver_indistinguishableWithin_lt_bias (d : F.Desc) (hq2 : F.order d ≠ 2) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ),
        ε n B < (2 ^ (n + (encNat (F.order d)).length) : ℝ≥0)⁻¹ →
        ¬ Game.IndistinguishableWithin
          (fun D k => F.coReceiverGame (fun _ => PMF.pure d)
            (fun d => F.encode d (F.generator d)) false D k)
          (fun D k => F.coReceiverGame (fun _ => PMF.pure d)
            (fun d => F.encode d (F.generator d)) true D k)
          (fun n B D => WithinControlProfile (encProd F.encDesc (encOption encBits)) encBool
            n B fun p => D p.1 p.2)
          ε := by
  obtain ⟨B, hB, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn F.isPPTOn_coReceiverZeroElemDistinguisher
  exact ⟨B, hB, fun n hε => Game.IndistinguishableWithin.not_of_lt n B
    F.coReceiverZeroElemDistinguisher (hw n)
    (hε.trans_le (F.advantage_coReceiverZeroElemDistinguisher_ge n d hq2))⟩

/-! ### Concrete ROM sender-privacy bounds and conditional finite-control reductions -/

/-- Encoded receiver-input length envelope `2 * descBound + 2 * pkBound + 3` for
`encProd F.encDesc encBits (d, F.encode d (a • F.generator d))`. -/
@[expose] def coSenderInputLen (descBound pkBound : ℕ) : ℕ :=
  2 * descBound + 2 * pkBound + 3

/-- Concrete Square-DH-backed sender-privacy error bound from query cap `qMax`, zero-exponent CDH
error `εZero`, and Square-DH error `εSqDH`. -/
@[expose] noncomputable def coSenderConcreteError (qMax n : ℕ) (εZero εSqDH : ℝ≥0) : ℝ≥0 :=
  (2 : ℝ≥0) / 2 ^ n + εZero + ((2 * (qMax + 1) : ℕ) : ℝ≥0) ^ 2 * εSqDH

/-- Concrete CDH-backed sender-privacy error bound using Jensen's `NNReal.sqrt` Square-DH to CDH
loss. -/
@[expose] noncomputable def coSenderCDHConcreteError (qMax n : ℕ) (εZero εCDH : ℝ≥0) : ℝ≥0 :=
  (2 : ℝ≥0) / 2 ^ n + εZero + ((2 * (qMax + 1) : ℕ) : ℝ≥0) ^ 2 * NNReal.sqrt εCDH

/-- Concrete `< 1` regime criterion for `coSenderConcreteError`: holds whenever `3 ≤ n`
(so `2 / 2 ^ n ≤ 1 / 4`), `εZero < 1 / 4`, and
`((2 * (qMax + 1) : ℕ) : ℝ≥0) ^ 2 * εSqDH ≤ 1 / 2`. -/
theorem coSenderConcreteError_lt_one {qMax n : ℕ} {εZero εSqDH : ℝ≥0}
    (hn : 3 ≤ n) (h0 : εZero < 1 / 4)
    (hsq : ((2 * (qMax + 1) : ℕ) : ℝ≥0) ^ 2 * εSqDH ≤ 1 / 2) :
    coSenderConcreteError qMax n εZero εSqDH < 1 := by
  have h8 : (8 : ℝ≥0) ≤ (2 : ℝ≥0) ^ n := by
    exact_mod_cast
      ((show (8 : ℕ) = 2 ^ 3 by decide).symm ▸ Nat.pow_le_pow_right (by omega) hn)
  have hdiv : (2 : ℝ≥0) / 2 ^ n ≤ 1 / 4 := by
    calc (2 : ℝ≥0) / 2 ^ n ≤ 2 / 8 := by gcongr
      _ = 1 / 4 := by norm_num
  unfold coSenderConcreteError
  exact (add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hdiv h0) hsq).trans_eq (by norm_num)

/-- Concrete `< 1` regime criterion for `coSenderCDHConcreteError`: holds whenever `3 ≤ n`,
`εZero < 1 / 4`, and `((2 * (qMax + 1) : ℕ) : ℝ≥0) ^ 4 * εCDH ≤ 1 / 4`, eliminating
`NNReal.sqrt` directly. -/
theorem coSenderCDHConcreteError_lt_one {qMax n : ℕ} {εZero εCDH : ℝ≥0}
    (hn : 3 ≤ n) (h0 : εZero < 1 / 4)
    (hcdh : ((2 * (qMax + 1) : ℕ) : ℝ≥0) ^ 4 * εCDH ≤ 1 / 4) :
    coSenderCDHConcreteError qMax n εZero εCDH < 1 := by
  have hsq : ((2 * (qMax + 1) : ℕ) : ℝ≥0) ^ 2 * NNReal.sqrt εCDH ≤ 1 / 2 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, Real.coe_sqrt]
    have hcdh' : ((2 * (qMax + 1) : ℕ) : ℝ) ^ 4 * (εCDH : ℝ) ≤ 1 / 4 := by
      exact_mod_cast hcdh
    have hsq_le :
        (((2 * (qMax + 1) : ℕ) : ℝ) ^ 2 * Real.sqrt (εCDH : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg _), ← pow_mul]
      linarith
    have hs := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)] at hs
  exact coSenderConcreteError_lt_one hn h0 hsq

private theorem queryBounded_of_bound {R : ℕ → List Bool → FunctionOracleComp Bool Bool}
    {q : ℕ → ℕ} {c deg : ℕ}
    (hR : ∀ m input, (R m input).IsQueryBounded (q (encProd encUnary encBits (m, input)).length))
    (hq : ∀ m, q m ≤ c * (m + 1) ^ deg) (m : ℕ) (input : List Bool) :
    (R m input).IsQueryBounded ((c * 2 ^ deg) * (m + input.length + 2) ^ deg) := by
  refine (hR m input).mono ((hq _).trans ?_)
  have hlen : (encProd encUnary encBits (m, input)).length + 1 ≤ 2 * (m + input.length + 2) := by
    enc_len
  calc c * ((encProd encUnary encBits (m, input)).length + 1) ^ deg
      ≤ c * (2 * (m + input.length + 2)) ^ deg :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen deg)
    _ = (c * 2 ^ deg) * (m + input.length + 2) ^ deg := by rw [mul_pow, mul_assoc]

private theorem le_coSenderBound {adv ε0 ε1 ε0' ε1' : ℝ≥0} {n qMax : ℕ}
    (hadv : (adv : ℝ) ≤ ((1 / 2 ^ n : ℝ≥0) : ℝ) + ((1 / 2 ^ n : ℝ≥0) : ℝ) +
      (ε0 : ℝ) + ((2 * (qMax + 1) : ℕ) : ℝ) ^ 2 * (ε1 : ℝ))
    (h0 : (ε0 : ℝ) ≤ (ε0' : ℝ)) (h1 : (ε1 : ℝ) ≤ (ε1' : ℝ)) :
    adv ≤ (2 : ℝ≥0) / 2 ^ n + ε0' + ((2 * (qMax + 1) : ℕ) : ℝ≥0) ^ 2 * ε1' := by
  rw [← NNReal.coe_le_coe]
  have h12 : (((2 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ) =
      ((1 / 2 ^ n : ℝ≥0) : ℝ) + ((1 / 2 ^ n : ℝ≥0) : ℝ) := by
    push_cast; ring
  rw [NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, h12]
  exact hadv.trans (by gcongr)

private theorem advantage_coSender_of_bound (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (hgenLen : ∀ n d m, m ∈ (ProbComp.eval (gen n d)).support →
      m.1.length = msgLen n ∧ m.2.length = msgLen n)
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) {n descBound pkBound c deg : ℕ}
    (hsetup : ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descBound)
    (hpk : ∀ d (a : ZMod (F.order d)),
      (F.encDesc d).length ≤ descBound → (F.encode d (a • F.generator d)).length ≤ pkBound)
    (hq : ∀ m input, (R m input).IsQueryBounded (c * (m + input.length + 2) ^ deg)) :
    let QMax := c * (n + coSenderInputLen descBound pkBound + 2) ^ deg
    (Game.advantage (F.coSenderRealGame setup msgLen gen R n)
      (coSenderIdealGame setup gen (F.coSim msgLen R) n) : ℝ) ≤
      ((1 / 2 ^ n : ℝ≥0) : ℝ) + ((1 / 2 ^ n : ℝ≥0) : ℝ) +
        Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
          F.toPrimeOrderGroupFamily.wordZeroCDHSolver n) +
        ((2 * (QMax + 1) : ℕ) : ℝ) ^ 2 *
          Game.succProbability
            (F.toPrimeOrderGroupFamily.sqDHWordGame setup (F.coToSqDH gen R c deg) n) := by
  obtain ⟨d₀, hd₀⟩ := (setup n).support_nonempty
  let setup' : ℕ → PMF F.Desc := fun m => if m = n then setup n else PMF.pure d₀
  have hs_n : setup' n = setup n := by simp [setup']
  have hsetup' : ∀ m, ∀ d ∈ (setup' m).support, (F.encDesc d).length ≤ descBound := by
    intro m d hd
    by_cases hmn : m = n
    · subst hmn
      exact hsetup d (by simpa [setup'] using hd)
    · simp only [setup', hmn, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hd
      rw [hd]
      exact hsetup d₀ hd₀
  have h1 : F.coSenderRealGame setup' msgLen gen R n =
      F.coSenderRealGame setup msgLen gen R n := by
    simp [coSenderRealGame, Game.withSetup, hs_n]
  have h2 : coSenderIdealGame setup' gen (F.coSim msgLen R) n =
      coSenderIdealGame setup gen (F.coSim msgLen R) n := by
    simp [coSenderIdealGame, Game.withSetup, hs_n]
  have h3 : F.toPrimeOrderGroupFamily.cdhWordGame setup'
        F.toPrimeOrderGroupFamily.wordZeroCDHSolver n =
      F.toPrimeOrderGroupFamily.cdhWordGame setup
        F.toPrimeOrderGroupFamily.wordZeroCDHSolver n := by
    simp [PrimeOrderGroupFamily.cdhWordGame, hs_n]
  have h4 : F.toPrimeOrderGroupFamily.sqDHWordGame setup' (F.coToSqDH gen R c deg) n =
      F.toPrimeOrderGroupFamily.sqDHWordGame setup (F.coToSqDH gen R c deg) n := by
    simp [PrimeOrderGroupFamily.sqDHWordGame, hs_n]
  have hadv := F.advantage_coSenderReal_coSenderIdeal_le setup' msgLen gen hgenLen R
    hsetup' (fun _ d a hd => hpk d a hd) hq n
  rw [h1, h2, h3, h4] at hadv
  exact hadv

/-- Concrete pointwise Square-DH sender-privacy bound from query-bounded receivers: lifts an
explicit query envelope `q m ≤ c * (m + 1) ^ deg` on `R` (with no runtime hypothesis) to a
concrete `coSenderConcreteError` inequality against `F.coToSqDH` at `n`. -/
theorem advantage_coSender_le_of_isQueryBounded
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (hgenLen : ∀ n d m, m ∈ (ProbComp.eval (gen n d)).support →
      m.1.length = msgLen n ∧ m.2.length = msgLen n)
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) {descBound pkBound : ℕ}
    (hsetup : ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descBound)
    (hpk : ∀ d (a : ZMod (F.order d)),
      (F.encDesc d).length ≤ descBound → (F.encode d (a • F.generator d)).length ≤ pkBound)
    {q : ℕ → ℕ} {c deg : ℕ}
    (hR : ∀ m input, (R m input).IsQueryBounded (q (encProd encUnary encBits (m, input)).length))
    (hq : ∀ m, q m ≤ c * (m + 1) ^ deg) :
    let QMax := (c * 2 ^ deg) * (n + coSenderInputLen descBound pkBound + 2) ^ deg
    Game.advantage (F.coSenderRealGame setup msgLen gen R n)
      (coSenderIdealGame setup gen (F.coSim msgLen R) n) ≤
      coSenderConcreteError QMax n
        (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
          F.toPrimeOrderGroupFamily.wordZeroCDHSolver n))
        (Game.succProbability
          (F.toPrimeOrderGroupFamily.sqDHWordGame setup
            (F.coToSqDH gen R (c * 2 ^ deg) deg) n)) := by
  intro QMax
  have hbound := F.advantage_coSender_of_bound setup msgLen gen hgenLen R hsetup hpk
    (queryBounded_of_bound hR hq)
  exact le_coSenderBound hbound le_rfl le_rfl

/-- Concrete pointwise CDH sender-privacy bound from query-bounded receivers: reduces `F.coToSqDH`
further to word-level `CDH` via `sqDHToCDH`, charging `coSenderCDHConcreteError` at `n`. -/
theorem advantage_coSender_cdh_le_of_isQueryBounded
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (hgenLen : ∀ n d m, m ∈ (ProbComp.eval (gen n d)).support →
      m.1.length = msgLen n ∧ m.2.length = msgLen n)
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) {descBound pkBound : ℕ}
    (hsetup : ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descBound)
    (hpk : ∀ d (a : ZMod (F.order d)),
      (F.encDesc d).length ≤ descBound → (F.encode d (a • F.generator d)).length ≤ pkBound)
    {q : ℕ → ℕ} {c deg : ℕ}
    (hR : ∀ m input, (R m input).IsQueryBounded (q (encProd encUnary encBits (m, input)).length))
    (hq : ∀ m, q m ≤ c * (m + 1) ^ deg) :
    let QMax := (c * 2 ^ deg) * (n + coSenderInputLen descBound pkBound + 2) ^ deg
    Game.advantage (F.coSenderRealGame setup msgLen gen R n)
      (coSenderIdealGame setup gen (F.coSim msgLen R) n) ≤
      coSenderCDHConcreteError QMax n
        (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
          F.toPrimeOrderGroupFamily.wordZeroCDHSolver n))
        (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
          (F.toPrimeOrderGroupFamily.sqDHToCDH (F.coToSqDH gen R (c * 2 ^ deg) deg)) n)) := by
  intro QMax
  refine (F.advantage_coSender_le_of_isQueryBounded
    setup msgLen gen hgenLen R n hsetup hpk hR hq).trans ?_
  have hsq : Game.succProbability
      (F.toPrimeOrderGroupFamily.sqDHWordGame setup (F.coToSqDH gen R (c * 2 ^ deg) deg) n) ≤
      NNReal.sqrt (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
        (F.toPrimeOrderGroupFamily.sqDHToCDH (F.coToSqDH gen R (c * 2 ^ deg) deg)) n)) := by
    rw [← NNReal.coe_le_coe, Real.coe_sqrt]
    exact Real.le_sqrt_of_sq_le
      (F.toPrimeOrderGroupFamily.sq_succProbability_sqDHWordGame_le_cdhWordGame setup
        (F.coToSqDH gen R (c * 2 ^ deg) deg) n)
  dsimp only [coSenderConcreteError, coSenderCDHConcreteError]
  gcongr

/-- Concrete pointwise sender-privacy bound from `ComputesOracleInTimeOn` clocks: derives the query
cap directly via `ComputesOracleInTimeOn.isQueryBounded`. -/
theorem advantage_coSender_le_of_computesOracleInTimeOn
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (hgenLen : ∀ n d m, m ∈ (ProbComp.eval (gen n d)).support →
      m.1.length = msgLen n ∧ m.2.length = msgLen n)
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) {descBound pkBound : ℕ}
    (hsetup : ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descBound)
    (hpk : ∀ d (a : ZMod (F.order d)),
      (F.encDesc d).length ≤ descBound → (F.encode d (a • F.generator d)).length ≤ pkBound)
    {t : ℕ → ℕ} {c deg : ℕ}
    (hR : ComputesOracleInTimeOn (encProd encUnary encBits) encBool
      (fun x => t (encProd encUnary encBits x).length) (fun x => R x.1 x.2))
    (ht : ∀ m, t m ≤ c * (m + 1) ^ deg) :
    let QMax := (c * 2 ^ deg) * (n + coSenderInputLen descBound pkBound + 2) ^ deg
    Game.advantage (F.coSenderRealGame setup msgLen gen R n)
      (coSenderIdealGame setup gen (F.coSim msgLen R) n) ≤
      coSenderCDHConcreteError QMax n
        (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
          F.toPrimeOrderGroupFamily.wordZeroCDHSolver n))
        (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
          (F.toPrimeOrderGroupFamily.sqDHToCDH (F.coToSqDH gen R (c * 2 ^ deg) deg)) n)) :=
  F.advantage_coSender_cdh_le_of_isQueryBounded
    setup msgLen gen hgenLen R n hsetup hpk (fun m input => hR.isQueryBounded (m, input)) ht

/-- Existential `ControlProfile` certificate for `F.coToSqDH gen R c deg` via
`exists_withinControlProfile_of_isPPTOn` (non-constructive; does not extract explicit overhead
constants from a control budget on `R`). -/
theorem exists_withinWordSqDHControl_coToSqDH
    {gen : ℕ → F.Desc → ProbComp (List Bool × List Bool)}
    (hgen : IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits) fun p => gen p.1 p.2)
    {R : ℕ → List Bool → FunctionOracleComp Bool Bool} (hR : IsOraclePPT encBool R)
    (c deg : ℕ) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, F.toPrimeOrderGroupFamily.WithinWordSqDHControl n B (F.coToSqDH gen R c deg) :=
  exists_withinControlProfile_of_isPPTOn
    ((F.isPPTOn_coToSqDH hgen hR c deg).congr fun ⟨_, _, _⟩ => rfl)

/-- Existential `ControlProfile` certificate for `sqDHToCDH (F.coToSqDH gen R c deg)` via
`exists_withinControlProfile_of_isPPTOn` (non-constructive; does not extract explicit overhead
constants from a control budget on `R`). -/
theorem exists_withinWordCDHControl_coToCDH
    {gen : ℕ → F.Desc → ProbComp (List Bool × List Bool)}
    (hgen : IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits) fun p => gen p.1 p.2)
    {R : ℕ → List Bool → FunctionOracleComp Bool Bool} (hR : IsOraclePPT encBool R)
    (c deg : ℕ) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, F.toPrimeOrderGroupFamily.WithinWordCDHControl n B
        (F.toPrimeOrderGroupFamily.sqDHToCDH (F.coToSqDH gen R c deg)) :=
  exists_withinControlProfile_of_isPPTOn
    (F.toPrimeOrderGroupFamily.isPPTOn_sqDHToCDH (F.isPPTOn_coToSqDH hgen hR c deg))

/-- Finite-control and query-envelope resource bundle for conditional Chou–Orlandi sender-privacy
reduction steps (`COControlResources`). -/
structure COControlResources where
  /-- Upper bound on group-parameter encoding length `(F.encDesc d).length`. -/
  descBound : ℕ
  /-- Upper bound on group-element encoding length `(F.encode d (a • F.generator d)).length`. -/
  pkBound : ℕ
  /-- Query polynomial coefficient for `R`. -/
  c : ℕ
  /-- Query polynomial degree for `R`. -/
  deg : ℕ
  /-- Finite-control profile for the zero-exponent CDH solver `wordZeroCDHSolver`. -/
  zeroCDH : ControlProfile
  /-- Finite-control profile for the main Square-DH / CDH reduction solver. -/
  sqCDH : ControlProfile

/-- Concrete Square-DH-backed error bound for `COControlResources`. -/
@[expose] noncomputable def coSenderControlSqDHError (εZero εSqDH : ℕ → ControlProfile → ℝ≥0)
    (n : ℕ) (r : COControlResources) : ℝ≥0 :=
  coSenderConcreteError
    (r.c * (n + coSenderInputLen r.descBound r.pkBound + 2) ^ r.deg)
    n (εZero n r.zeroCDH) (εSqDH n r.sqCDH)

/-- Concrete CDH-backed error bound for `COControlResources`. -/
@[expose] noncomputable def coSenderControlError (εCDH : ℕ → ControlProfile → ℝ≥0)
    (n : ℕ) (r : COControlResources) : ℝ≥0 :=
  coSenderCDHConcreteError
    (r.c * (n + coSenderInputLen r.descBound r.pkBound + 2) ^ r.deg)
    n (εCDH n r.zeroCDH) (εCDH n r.sqCDH)

/-- Caller-supplied reduction admissibility predicate relative to `COControlResources`: requires
setup/public-key length bounds at `n`, polynomial query bound `r.c * (m + |input| + 2) ^ r.deg`
on `R` (with no control budget on `R` itself), and type-(iv) finite-control profiles directly on
`wordZeroCDHSolver` and `coToSqDH` (or its CDH lift `useCDH = true`). -/
@[expose] def WithinCOControlResources (useCDH : Bool) (setup : ℕ → PMF F.Desc)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool)) (n : ℕ) (r : COControlResources)
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) : Prop :=
  (∀ d ∈ (setup n).support, (F.encDesc d).length ≤ r.descBound) ∧
    (∀ d (a : ZMod (F.order d)),
      (F.encDesc d).length ≤ r.descBound → (F.encode d (a • F.generator d)).length ≤ r.pkBound) ∧
    (∀ m input, (R m input).IsQueryBounded (r.c * (m + input.length + 2) ^ r.deg)) ∧
    F.toPrimeOrderGroupFamily.WithinWordCDHControl n r.zeroCDH
      F.toPrimeOrderGroupFamily.wordZeroCDHSolver ∧
    if useCDH then
      F.toPrimeOrderGroupFamily.WithinWordCDHControl n r.sqCDH
        (F.toPrimeOrderGroupFamily.sqDHToCDH (F.coToSqDH gen R r.c r.deg))
    else
      F.toPrimeOrderGroupFamily.WithinWordSqDHControl n r.sqCDH (F.coToSqDH gen R r.c r.deg)

/-- Admitted-class non-vacuity for `WithinCOControlResources`: every uniform PPT message sampler
`gen`, uniform strict oracle-PPT receiver `R`, and setup description length bound `descBound`
induces `pkBound`, query envelope `(c, deg)`, and existential polynomially bounded finite-control
profiles `(zeroCDH, sqCDH)` satisfying `F.WithinCOControlResources` at every `n`. -/
theorem exists_withinCOControlResources_of_isOraclePPT
    (useCDH : Bool) (setup : ℕ → PMF F.Desc)
    {gen : ℕ → F.Desc → ProbComp (List Bool × List Bool)}
    (hgen : IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits) fun p => gen p.1 p.2)
    {R : ℕ → List Bool → FunctionOracleComp Bool Bool} (hR : IsOraclePPT encBool R)
    (descBound : ℕ → ℕ)
    (hsetup : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descBound n) :
    ∃ (pkBound : ℕ → ℕ) (c deg : ℕ) (zeroCDH sqCDH : ControlProfile),
      PolynomiallyBounded zeroCDH.profile ∧ PolynomiallyBounded sqCDH.profile ∧
        ∀ n, F.WithinCOControlResources useCDH setup gen n
          ⟨descBound n, pkBound n, c, deg, zeroCDH, sqCDH⟩ R := by
  obtain ⟨c, deg, hQuery⟩ := hR.query_bounds
  obtain ⟨ce, ke, henc⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  let pkBound (n : ℕ) : ℕ := ce * (descBound n + 1) ^ ke
  have hpk : ∀ n d (a : ZMod (F.order d)),
      (F.encDesc d).length ≤ descBound n → (F.encode d (a • F.generator d)).length ≤ pkBound n :=
    fun n d a hd => (henc d (a • F.generator d)).trans
      (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (Nat.add_le_add_right hd 1) ke))
  obtain ⟨zeroCDH, hzPoly, hz⟩ :=
    F.toPrimeOrderGroupFamily.exists_withinWordCDHControl_wordZeroCDHSolver
  cases useCDH
  · obtain ⟨sqCDH, hsPoly, hs⟩ := F.exists_withinWordSqDHControl_coToSqDH hgen hR c deg
    exact ⟨pkBound, c, deg, zeroCDH, sqCDH, hzPoly, hsPoly, fun n =>
      ⟨hsetup n, hpk n, fun m inp => (hQuery m inp).1, hz n, by simpa using hs n⟩⟩
  · obtain ⟨sqCDH, hsPoly, hs⟩ := F.exists_withinWordCDHControl_coToCDH hgen hR c deg
    exact ⟨pkBound, c, deg, zeroCDH, sqCDH, hzPoly, hsPoly, fun n =>
      ⟨hsetup n, hpk n, fun m inp => (hQuery m inp).1, hz n, by simpa using hs n⟩⟩

/-- Conditional intermediate reduction step for Square-DH-backed Chou–Orlandi ROM sender privacy
(not a standalone concrete security theorem): `WithinCOControlResources false` places only
`IsQueryBounded` on `R` and assumes caller-supplied type-(iv) `WithinWordCDHControl` /
`WithinWordSqDHControl` witnesses directly on the proof's constructed reductions
(`wordZeroCDHSolver` and `F.coToSqDH gen R r.c r.deg`) rather than deriving them from a control
budget on `R` (`#4088`, `#5285`). -/
theorem coSender_indistinguishableWithin_sqDH_of_reduction_le
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (hgenLen : ∀ n d m, m ∈ (ProbComp.eval (gen n d)).support →
      m.1.length = msgLen n ∧ m.2.length = msgLen n)
    {εZero εSqDH : ℕ → ControlProfile → ℝ≥0}
    (hZero : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame setup)
      (WithinWordCDHControl F.toPrimeOrderGroupFamily) εZero)
    (hSqDH : Game.SuccWithin (F.toPrimeOrderGroupFamily.sqDHWordGame setup)
      (WithinWordSqDHControl F.toPrimeOrderGroupFamily) εSqDH) :
    Game.IndistinguishableWithin
      (fun R n => F.coSenderRealGame setup msgLen gen R n)
      (fun R n => coSenderIdealGame setup gen (F.coSim msgLen R) n)
      (F.WithinCOControlResources false setup gen)
      (coSenderControlSqDHError εZero εSqDH) := by
  intro n r R ⟨hsetup, hpk, hq, hw0, hwSq⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at hwSq
  have hadv := F.advantage_coSender_of_bound setup msgLen gen hgenLen R hsetup hpk hq
  have hz : (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
      F.toPrimeOrderGroupFamily.wordZeroCDHSolver n) : ℝ) ≤ εZero n r.zeroCDH := by
    exact_mod_cast hZero n r.zeroCDH F.toPrimeOrderGroupFamily.wordZeroCDHSolver hw0
  have hs : (Game.succProbability (F.toPrimeOrderGroupFamily.sqDHWordGame setup
      (F.coToSqDH gen R r.c r.deg) n) : ℝ) ≤ εSqDH n r.sqCDH := by
    exact_mod_cast hSqDH n r.sqCDH (F.coToSqDH gen R r.c r.deg) hwSq
  exact le_coSenderBound hadv hz hs

/-- Conditional intermediate reduction step for CDH-backed Chou–Orlandi ROM sender privacy (not a
standalone concrete security theorem): `WithinCOControlResources true` places only `IsQueryBounded`
on `R` and assumes caller-supplied type-(iv) `WithinWordCDHControl` witnesses directly on the
proof's constructed reductions (`wordZeroCDHSolver` and `sqDHToCDH (F.coToSqDH gen R r.c r.deg)`)
rather than deriving them from a control budget on `R` (`#4088`, `#5285`). -/
theorem coSender_indistinguishableWithin_of_reduction_le
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (hgenLen : ∀ n d m, m ∈ (ProbComp.eval (gen n d)).support →
      m.1.length = msgLen n ∧ m.2.length = msgLen n)
    {εCDH : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame setup)
      (WithinWordCDHControl F.toPrimeOrderGroupFamily) εCDH) :
    Game.IndistinguishableWithin
      (fun R n => F.coSenderRealGame setup msgLen gen R n)
      (fun R n => coSenderIdealGame setup gen (F.coSim msgLen R) n)
      (F.WithinCOControlResources true setup gen)
      (coSenderControlError εCDH) := by
  intro n r R ⟨hsetup, hpk, hq, hw0, hwCDH⟩
  simp only [↓reduceIte] at hwCDH
  have hadv := F.advantage_coSender_of_bound setup msgLen gen hgenLen R hsetup hpk hq
  have hz : (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
      F.toPrimeOrderGroupFamily.wordZeroCDHSolver n) : ℝ) ≤ εCDH n r.zeroCDH := by
    exact_mod_cast hCDH n r.zeroCDH F.toPrimeOrderGroupFamily.wordZeroCDHSolver hw0
  have hcdh : Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
      (F.toPrimeOrderGroupFamily.sqDHToCDH (F.coToSqDH gen R r.c r.deg)) n) ≤
      εCDH n r.sqCDH :=
    hCDH n r.sqCDH _ hwCDH
  have hs : (Game.succProbability (F.toPrimeOrderGroupFamily.sqDHWordGame setup
      (F.coToSqDH gen R r.c r.deg) n) : ℝ) ≤ (NNReal.sqrt (εCDH n r.sqCDH) : ℝ) := by
    rw [Real.coe_sqrt]
    exact (Real.le_sqrt_of_sq_le
      (F.toPrimeOrderGroupFamily.sq_succProbability_sqDHWordGame_le_cdhWordGame setup
        (F.coToSqDH gen R r.c r.deg) n)).trans (Real.sqrt_le_sqrt (by exact_mod_cast hcdh))
  exact le_coSenderBound hadv hz hs

/-- **Asymptotic recovery:** concrete `WithinWordCDHControl` bounds negligible along all
polynomially bounded step profiles imply single-instance, `Bool`-output, PPT-sampled-input ROM
sender privacy `F.COSenderPrivacy setup msgLen`. -/
theorem cdh_coSenderPrivacy_of_wordControlWithin
    {setup : ℕ → PMF F.Desc} {εCDH : ℕ → ControlProfile → ℝ≥0}
    (hCDH : Game.SuccWithin (F.toPrimeOrderGroupFamily.cdhWordGame setup)
      (WithinWordCDHControl F.toPrimeOrderGroupFamily) εCDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εCDH n B)
    {descBound : ℕ → ℕ} (hdesc : PolynomiallyBounded descBound)
    (hsetup : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descBound n)
    {msgLen : ℕ → ℕ} (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    F.COSenderPrivacy setup msgLen :=
  CDH.coSenderPrivacy (PrimeOrderGroupFamily.cdh_of_wordControlWithin hCDH hneg) hdesc hsetup hlen

/-! ### Sharp `0` vs `1` ideal-OT query threshold for sender privacy -/

/-- `2`-query uniform strict oracle-PPT malicious receiver (`1` OT query at `F.encode d 0` plus `1`
RO query at `F.encode d 0`), recovering `m₀` deterministically because `a • 0 = 0` for every
sender secret scalar `a`. -/
@[expose] noncomputable def coZeroKeySenderDistinguisher
    (d : F.Desc) (msgLen : ℕ) (w0 : List Bool) (_ : ℕ) (_ : List Bool) :
    FunctionOracleComp Bool Bool := do
  let zeroWord := F.encode d 0
  let ctLen := (encSilentOption encCOCiphertextPair
    (some ⟨List.replicate msgLen false, List.replicate msgLen false⟩)).length
  let ctWord ← List.take ctLen <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, zeroWord)
  let ctOpt := (Decoder.option (Decoder.bits.pair Decoder.bits)).decode ctWord
  let pad0 ← List.take msgLen <$>
    ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, zeroWord)
  return decide (Cslib.BitString.listXor msgLen [pad0, ctOpt.elim [] Prod.fst] = w0)

/-- `F.coZeroKeySenderDistinguisher d msgLen w0` makes at most `2` oracle queries (`1` OT +
`1` RO). -/
theorem isQueryBounded_coZeroKeySenderDistinguisher (d : F.Desc) (msgLen : ℕ) (w0 : List Bool)
    (n : ℕ) (input : List Bool) :
    (F.coZeroKeySenderDistinguisher d msgLen w0 n input).IsQueryBounded 2 := by
  unfold coZeroKeySenderDistinguisher
  simp only [bind_pure_comp, Functor.map_map, bind_map_left]
  refine ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by decide)

/-- `F.coZeroKeySenderDistinguisher d msgLen w0` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_coZeroKeySenderDistinguisher (d : F.Desc) (msgLen : ℕ) (w0 : List Bool) :
    IsOraclePPT encBool (F.coZeroKeySenderDistinguisher d msgLen w0) := by
  unfold IsOraclePPT coZeroKeySenderDistinguisher
  have _ := (Decoder.option (Decoder.bits.pair Decoder.bits)).computableInPolyTime
  realize_ppt

private theorem encCtPair_len_eq (ct0 ct1 : List Bool) {msgLen : ℕ}
    (h0 : ct0.length = msgLen) (h1 : ct1.length = msgLen) :
    (encSilentOption encCOCiphertextPair (some ⟨ct0, ct1⟩)).length =
      (encSilentOption encCOCiphertextPair
        (some ⟨List.replicate msgLen false, List.replicate msgLen false⟩)).length := by
  simp only [encSilentOption_some, encCOCiphertextPair_apply, encProd_apply, encBits_apply,
    List.length_cons, List.length_append, length_delimit, h0, h1, List.length_replicate]

private theorem decode_encCtPair_eq (ct0 ct1 : List Bool) :
    (Decoder.option (Decoder.bits.pair Decoder.bits)).decode
        (encSilentOption encCOCiphertextPair (some ⟨ct0, ct1⟩)) =
      some (ct0, ct1) := by
  have h := (Decoder.option (Decoder.bits.pair Decoder.bits)).decode_enc (some (ct0, ct1))
  simpa [encSilentOption, encCOCiphertextPair_apply] using h

private theorem coZeroKey_decrypt_eq (msgLen : ℕ) (pad0 m0 ct1 : List Bool)
    (hm0 : m0.length = msgLen) (hp0 : pad0.length = msgLen) (hct1 : ct1.length = msgLen) :
    Cslib.BitString.listXor msgLen
        [List.take msgLen pad0,
          ((Decoder.option (Decoder.bits.pair Decoder.bits)).decode
            (List.take
              (encSilentOption encCOCiphertextPair
                (some ⟨List.replicate msgLen false, List.replicate msgLen false⟩)).length
              (encSilentOption encCOCiphertextPair
                (some ⟨Cslib.BitString.listXor msgLen [List.take msgLen pad0, m0], ct1⟩)))).elim
            [] Prod.fst] =
      m0 := by
  have htake0 : List.take msgLen pad0 = pad0 := List.take_of_length_le hp0.le
  have hctlen : (encSilentOption encCOCiphertextPair
      (some ⟨Cslib.BitString.listXor msgLen [List.take msgLen pad0, m0], ct1⟩)).length =
      (encSilentOption encCOCiphertextPair
        (some ⟨List.replicate msgLen false, List.replicate msgLen false⟩)).length :=
    encCtPair_len_eq _ _ (BitString.length_listXor _ _) hct1
  rw [List.take_of_length_le hctlen.le, decode_encCtPair_eq, Option.elim_some, htake0]
  exact BitString.listXor_pair_self_left_of_length pad0 hm0

/-- Against `F.coSenderRealGame`, `F.coZeroKeySenderDistinguisher` recovers `decide (m₀ = w0)`
with exact probability `1` for every `m₀` of length `msgLen` and every `m₁`. -/
theorem eval_coSenderRealGame_coZeroKeySenderDistinguisher (d : F.Desc) {msgLen : ℕ}
    (w0 m0 m1 : List Bool) (hm0 : m0.length = msgLen) (n : ℕ) :
    F.coSenderRealGame (fun _ => PMF.pure d) (fun _ => msgLen)
        (fun _ _ => pure (m0, m1)) (F.coZeroKeySenderDistinguisher d msgLen w0) n =
      PMF.pure (decide (m0 = w0)) := by
  simp only [coSenderRealGame, Game.withSetup, coSetupProb, coZeroKeySenderDistinguisher,
    pmf_norm, ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    coRealHandler, Bool.false_eq_true, ↓reduceIte, coSenderEncOracle, F.isElem_encode,
    coLazyROHandler, List.find?_nil, BitString.eval_sampleList, Prod.map_apply, id_eq]
  refine (PMF.bind_congr_on_support _ _ _ fun aNat _ => ?_).trans (PMF.bind_const _ _)
  have hk0 : F.smul (d, ofBits (encNat aNat), F.encode d 0) = F.encode d 0 := by
    rw [F.smul_encode, smul_zero]
  set k1 := F.smul (d, ofBits (encNat aNat),
    F.wordSub d (F.encode d 0) (F.smul (d, aNat, F.encode d (F.generator d))))
  simp only [hk0]
  refine (PMF.bind_congr_on_support _ _ _ fun pad0 hpad0 => ?_).trans (PMF.bind_const _ _)
  have hp0len : pad0.length = msgLen := BitString.length_of_mem_support_uniformList hpad0
  by_cases hk : k1 = F.encode d 0
  · simp only [hk, List.find?_cons, beq_self_eq_true, pmf_norm, Prod.map_apply, id_eq]
    exact congrArg (fun x => PMF.pure (decide (x = w0)))
      (coZeroKey_decrypt_eq msgLen pad0 m0 _ hm0 hp0len (BitString.length_listXor _ _))
  · have hbe : (k1 == F.encode d 0) = false := beq_false_of_ne hk
    have hbe' : (F.encode d 0 == k1) = false := beq_false_of_ne (Ne.symm hk)
    simp only [List.find?_cons, hbe', List.find?_nil, pmf_norm, BitString.eval_sampleList,
      hbe, beq_self_eq_true, Prod.map_apply, id_eq]
    refine (PMF.bind_congr_on_support _ _ _ fun pad1 _ => ?_).trans (PMF.bind_const _ _)
    exact congrArg (fun x => PMF.pure (decide (x = w0)))
      (coZeroKey_decrypt_eq msgLen pad0 m0 _ hm0 hp0len (BitString.length_listXor _ _))

/-- **Unconditional `0`-OT-query simulator separation (`≥ 1 / 2`):** any ideal simulator `S`
making `0` queries to `coIdealOTHandler` incurs distinguishing advantage at least `1 / 2` on one
of `([true], [false])` or `([false], [false])` against `F.coZeroKeySenderDistinguisher d 1 [true]`,
regardless of private coins, runtime, or group strength. -/
theorem half_le_max_advantage_coZeroKeySenderDistinguisher_of_zeroQuery
    (d : F.Desc) (S : ℕ → F.Desc → FunctionOracleComp Unit Bool) (n : ℕ)
    (h0 : (S n d).IsQueryBounded 0) :
    (1 / 2 : ℝ≥0) ≤ max
      (Game.advantage
        (F.coSenderRealGame (fun _ => PMF.pure d) (fun _ => 1)
          (fun _ _ => pure ([true], [false])) (F.coZeroKeySenderDistinguisher d 1 [true]) n)
        (coSenderIdealGame (fun _ => PMF.pure d) (fun _ _ => pure ([true], [false])) S n))
      (Game.advantage
        (F.coSenderRealGame (fun _ => PMF.pure d) (fun _ => 1)
          (fun _ _ => pure ([false], [false])) (F.coZeroKeySenderDistinguisher d 1 [true]) n)
        (coSenderIdealGame (fun _ => PMF.pure d) (fun _ _ => pure ([false], [false])) S n)) := by
  have heq_id : coSenderIdealGame (fun _ => PMF.pure d) (fun _ _ => pure ([true], [false])) S n =
      coSenderIdealGame (fun _ => PMF.pure d) (fun _ _ => pure ([false], [false])) S n := by
    simp only [coSenderIdealGame, Game.withSetup, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.eval_runState, PMF.pure_bind]
    exact ProbOracleComp.map_fst_runWith_of_isQueryBounded_zero _ _ h0 false false
  have hrT := F.eval_coSenderRealGame_coZeroKeySenderDistinguisher (msgLen := 1) d [true]
    [true] [false] rfl n
  have hrF := F.eval_coSenderRealGame_coZeroKeySenderDistinguisher (msgLen := 1) d [true]
    [false] [false] rfl n
  have hT : decide ([true] = [true]) = true := by decide
  have hF : decide ([false] = [true]) = false := by decide
  rw [hT] at hrT
  rw [hF] at hrF
  rw [hrT, hrF, heq_id]
  let gid := coSenderIdealGame (fun _ => PMF.pure d) (fun _ _ => pure ([false], [false])) S n
  change (1 / 2 : ℝ≥0) ≤
    max (Game.advantage (PMF.pure true) gid) (Game.advantage (PMF.pure false) gid)
  have htri : (1 : ℝ≥0) ≤
      Game.advantage (PMF.pure true) gid + Game.advantage (PMF.pure false) gid := by
    have h1 : Game.advantage (PMF.pure true) (PMF.pure false) = 1 := by
      rw [Game.advantage_pure_false]
      unfold Game.succProbability
      simp
    rw [← h1]
    have ha : Game.advantage (PMF.pure true) gid ≤ Game.advantage (PMF.pure true) gid := le_rfl
    have hb : Game.advantage gid (PMF.pure false) ≤ Game.advantage (PMF.pure false) gid :=
      (Game.advantage_comm _ _).le
    game_trans [gid] using [ha, hb]
  have h2m : (1 : ℝ≥0) ≤
      2 * max (Game.advantage (PMF.pure true) gid) (Game.advantage (PMF.pure false) gid) :=
    htri.trans ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm)
  rw [← NNReal.coe_le_coe]
  cast_linarith [h2m]

/-- No receiver-dependent `0`-OT-query simulator `S` (shared across message generators, matching
`COSenderPrivacy` and `coSender_indistinguishableWithin_of_reduction_le`) can satisfy concrete
`Game.IndistinguishableWithin` on `coSenderRealGame` vs `coSenderIdealGame` below `1 / 2` for
uniform oracle-PPT `q`-query receivers with budget `2 ≤ q`. -/
theorem not_coSender_indistinguishableWithin_zeroQuerySim
    (d : F.Desc)
    (S : (ℕ → List Bool → FunctionOracleComp Bool Bool) →
      ℕ → F.Desc → FunctionOracleComp Unit Bool)
    {ε : ℕ → ℕ → ℝ≥0} {n q : ℕ}
    (h0 : ∀ R, (S R n d).IsQueryBounded 0) (hq : 2 ≤ q) (hε : ε n q < 1 / 2) :
    ¬ (Game.IndistinguishableWithin
        (fun R k => F.coSenderRealGame (fun _ => PMF.pure d) (fun _ => 1)
          (fun _ _ => pure ([true], [false])) R k)
        (fun R k => coSenderIdealGame (fun _ => PMF.pure d)
          (fun _ _ => pure ([true], [false])) (S R) k)
        (fun _ q R => IsOraclePPT encBool R ∧ ∀ m input, (R m input).IsQueryBounded q) ε ∧
      Game.IndistinguishableWithin
        (fun R k => F.coSenderRealGame (fun _ => PMF.pure d) (fun _ => 1)
          (fun _ _ => pure ([false], [false])) R k)
        (fun R k => coSenderIdealGame (fun _ => PMF.pure d)
          (fun _ _ => pure ([false], [false])) (S R) k)
        (fun _ q R => IsOraclePPT encBool R ∧ ∀ m input, (R m input).IsQueryBounded q) ε) := by
  let R₀ := F.coZeroKeySenderDistinguisher d 1 [true]
  have hW : IsOraclePPT encBool R₀ ∧ ∀ m input, (R₀ m input).IsQueryBounded q :=
    ⟨F.isOraclePPT_coZeroKeySenderDistinguisher d 1 [true],
      fun m input => (F.isQueryBounded_coZeroKeySenderDistinguisher d 1 [true] m input).mono hq⟩
  rintro ⟨hT, hF⟩
  have hmax :=
    (F.half_le_max_advantage_coZeroKeySenderDistinguisher_of_zeroQuery d (S R₀) n (h0 R₀)).trans
      (max_le (hT n q R₀ hW) (hF n q R₀ hW))
  exact not_lt_of_ge hmax hε

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
