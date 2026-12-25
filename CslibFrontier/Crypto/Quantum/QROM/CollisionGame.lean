/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Negligible.Dyadic
public import CslibFrontier.Crypto.Quantum.QROM.CompressedOracleRange
public import CslibFrontier.Crypto.Quantum.QROM.QuantumOracle
import CslibFrontier.Crypto.Quantum.QROM.CollisionQrom
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.NormNum

/-!
# QROM Collision-Resistance Game Bridge

Connects `qrom_collision_bound_cubic` (`CslibFrontier.Crypto.Quantum.QROM.CollisionQrom`) to the
setup-parameterized game `Cslib.Crypto.collisionGameFor`, concrete `Game.SuccWithin` bounds in
`ℝ≥0`, and negligibility of the resulting bit-width bound along polynomially bounded query
schedules and polynomially lower-bounded digest widths.

## Main definitions

* `Cslib.Crypto.QROM.qromCollisionBoundCubic`: `(12 * q ^ 3 + 48) / cardY` in `ℝ≥0`.
* `Cslib.Crypto.QROM.qromCollisionBoundBits`: `qromCollisionBoundCubic (2 ^ σ) q` for `σ` bits.
* `Cslib.Crypto.QROM.WithinQromCollision`: pointwise readout-domination predicate relating a
  `CollisionFinderFor (ι → Y)` to a `q`-query subnormalized `QuantumOracleAlg ι Y W`.

## Main results

* `Cslib.Crypto.QROM.qromCollisionBoundBits_lt_of_pow_le`: strict `1 / 2 ^ s` bound from
  `q ≤ 2 ^ k`, `2 ≤ k`, and `3 * k + s + 4 ≤ σ`.
* `Cslib.Crypto.QROM.succWithin_collisionGameFor_qrom`,
  `Cslib.Crypto.QROM.succWithin_collisionGameFor_qrom_bitString`: `Game.SuccWithin` bounds for
  `collisionGameFor` over uniform `H : ι → Y` (and `Y := BitString σ`).
* `Cslib.Crypto.QROM.negligible_qromCollisionBoundBits`: negligibility for polynomially bounded `q`
  and polynomially lower-bounded `σ`.

## Scope

`WithinQromCollision` is a readout-domination interface connecting classical `CollisionFinderFor`
games to the abstract `QuantumOracleAlg` compressed-oracle model (`qrom_collision_bound_cubic`:
sequential, unitary, single-query `addStep` calls, single final measurement, `‖Q.init‖ ≤ 1`), not a
compiler from multi-tape Turing machines or quantum circuits to `QuantumOracleAlg`. The underlying
`qrom_collision_bound_cubic` is an unverified-locator bound after `[Zhandry2019]` matching the
`O(|Y|^{1/3})` query exponent of `[BHT1998]`, with a different explicit constant.

## References

* [G. Brassard, P. Høyer, A. Tapp, *Quantum Cryptanalysis of Hash and Claw-Free
  Functions*][BHT1998], LATIN 1998, LNCS 1380, pp. 163–169 (matching quantum algorithm; verified
  in preprint *Quantum Algorithm for the Collision Problem*, `arXiv:quant-ph/9705002v1`, Section 2,
  algorithm `Collision`, Theorems 1–2, and Corollary 3, printed/PDF pp. 3–6).
* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Finset Cslib.Quantum Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Concrete QROM collision bounds -/

/-- Cubic compressed-oracle collision bound `(12 * q ^ 3 + 48) / cardY` in `ℝ≥0` for `q` quantum
queries and range size `cardY` (intended for positive `cardY`; totalized to `0` at `cardY = 0`). -/
@[expose] noncomputable def qromCollisionBoundCubic (cardY q : ℕ) : ℝ≥0 :=
  ((12 * q ^ 3 + 48 : ℕ) : ℝ≥0) / (cardY : ℝ≥0)

/-- Specialization of `qromCollisionBoundCubic` to a `σ`-bit oracle range (`cardY = 2 ^ σ`). -/
@[expose] noncomputable def qromCollisionBoundBits (σ q : ℕ) : ℝ≥0 :=
  qromCollisionBoundCubic (2 ^ σ) q

private theorem twelve_mul_cube_add_48_lt_two_pow {q k : ℕ} (hq : q ≤ 2 ^ k) (hk : 2 ≤ k) :
    12 * q ^ 3 + 48 < 2 ^ (3 * k + 4) := by
  have hpow : q ^ 3 ≤ 2 ^ (3 * k) :=
    (Nat.pow_le_pow_left hq 3).trans_eq (by rw [← Nat.pow_mul, Nat.mul_comm k 3])
  have h16 : 16 ≤ 2 ^ (3 * k) :=
    (Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 4 ≤ 3 * k) : 2 ^ 4 ≤ 2 ^ (3 * k))
  calc 12 * q ^ 3 + 48 ≤ 12 * 2 ^ (3 * k) + 3 * 2 ^ (3 * k) := by omega
    _ < 16 * 2 ^ (3 * k) := by omega
    _ = 2 ^ 4 * 2 ^ (3 * k) := rfl
    _ = 2 ^ (3 * k + 4) := by rw [← Nat.pow_add, Nat.add_comm 4 (3 * k)]

/-- For `q ≤ 2 ^ k` with `2 ≤ k` (ensuring `48 < 4 * 2 ^ (3 * k)`), any digest width
`σ ≥ 3 * k + s + 4` gives the strict bound `qromCollisionBoundBits σ q < 1 / 2 ^ s`. -/
theorem qromCollisionBoundBits_lt_of_pow_le {σ q k s : ℕ}
    (hq : q ≤ 2 ^ k) (hk : 2 ≤ k) (hσ : 3 * k + s + 4 ≤ σ) :
    qromCollisionBoundBits σ q < (1 : ℝ≥0) / (2 : ℝ≥0) ^ s := by
  unfold qromCollisionBoundBits qromCollisionBoundCubic
  have hσ_pos : (0 : ℝ≥0) < ((2 ^ σ : ℕ) : ℝ≥0) := Nat.cast_pos.mpr (Nat.pow_pos Nat.zero_lt_two)
  rw [div_lt_div_iff₀ hσ_pos (pow_pos (by norm_num : (0 : ℝ≥0) < 2) s), one_mul]
  have hnat : (12 * q ^ 3 + 48) * 2 ^ s < 2 ^ σ := calc
    (12 * q ^ 3 + 48) * 2 ^ s < 2 ^ (3 * k + 4) * 2 ^ s :=
      Nat.mul_lt_mul_of_pos_right (twelve_mul_cube_add_48_lt_two_pow hq hk)
        (Nat.pow_pos Nat.zero_lt_two)
    _ = 2 ^ (3 * k + s + 4) := by rw [← Nat.pow_add, Nat.add_right_comm]
    _ ≤ 2 ^ σ := Nat.pow_le_pow_right Nat.zero_lt_two hσ
  have hpow : (2 : ℝ≥0) ^ s = ((2 ^ s : ℕ) : ℝ≥0) := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [hpow, ← Nat.cast_mul]; exact Nat.cast_lt.mpr hnat

/-! ### `Game.SuccWithin` bridge from Zhandry's compressed oracle -/

/-- `WithinQromCollision toBits n q A` holds when some subnormalized `QuantumOracleAlg ι Y W`
(`‖Q.init‖ ≤ 1`) and readouts `outX₁, outX₂` dominate, at every `H : ι → Y`, the probability that
`A n H` outputs a colliding pair `(toBits x₁, toBits x₂)` (`x₁ ≠ x₂`, `H x₁ = H x₂`) via the
`q`-query readout probability of `Q.runAt addStep H q`. This is a readout-domination interface, not
a compiler from Turing machines or quantum circuits into `QuantumOracleAlg`. -/
@[expose] def WithinQromCollision {ι Y : Type} [Fintype ι] [DecidableEq ι]
    [Fintype Y] [DecidableEq Y] [AddGroup Y]
    (toBits : ι → List Bool) (n q : ℕ) (A : CollisionFinderFor (ι → Y)) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (Q : QuantumOracleAlg ι Y W) (outX₁ outX₂ : ι × Y × W → ι),
    ‖Q.init‖ ≤ 1 ∧
    ∀ H : ι → Y,
      (ProbComp.eval (A n H)).toOuterMeasure
        {p : List Bool × List Bool |
          ∃ x₁ x₂ : ι, p = (toBits x₁, toBits x₂) ∧ x₁ ≠ x₂ ∧ H x₁ = H x₂} ≤
        ENNReal.ofReal (measureProb (Q.runAt addStep H q)
          (univ.filter fun a => outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a)))

private theorem collisionExperiment_true_le {ι Y Digest : Type} [DecidableEq Digest]
    {view : Y → Digest} (hview : Function.Injective view)
    {toBits : ι → List Bool} {enc : List Bool → ι}
    {valid : ℕ → (ι → Y) → List Bool → Bool}
    (hvalid : ∀ n H bs, valid n H bs = true → toBits (enc bs) = bs)
    {n : ℕ} {A : CollisionFinderFor (ι → Y)} {H : ι → Y} {b : ℝ≥0∞}
    (hmatch : (ProbComp.eval (A n H)).toOuterMeasure
      {p | ∃ x₁ x₂ : ι, p = (toBits x₁, toBits x₂) ∧ x₁ ≠ x₂ ∧ H x₁ = H x₂} ≤ b) :
    ProbComp.eval (collisionExperiment (Digest := fun _ => Digest)
      (fun H' bs => view (H' (enc bs))) valid A n H) true ≤ b := by
  simp only [collisionExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  change ((ProbComp.eval (A n H)).map fun p => isCollisionFor (Digest := fun _ => Digest)
    (fun H' bs => view (H' (enc bs))) valid n H p.1 p.2) true ≤ _
  rw [Cslib.Probability.PMF.map_apply_eq_toOuterMeasure]
  refine ((ProbComp.eval (A n H)).toOuterMeasure.mono fun p hp => ?_).trans hmatch
  obtain ⟨hv₁, hv₂, hne, hheq⟩ := isCollisionFor_eq_true_iff.mp hp
  have hx₁ : toBits (enc p.1) = p.1 := hvalid n H p.1 hv₁
  have hx₂ : toBits (enc p.2) = p.2 := hvalid n H p.2 hv₂
  exact ⟨enc p.1, enc p.2, Prod.ext hx₁.symm hx₂.symm,
    fun h => hne (hx₁.symm.trans ((congrArg toBits h).trans hx₂)), hview hheq⟩

/-- **QROM collision-resistance game bridge.** For finite `ι`, finite additive `Y` with
`R : QromRange Y`, injective `view : Y → Digest`, and `(toBits, enc)` satisfying
`toBits (enc bs) = bs` on every `valid` input `bs`, `collisionGameFor` over uniform `H : ι → Y`
satisfies `Game.SuccWithin` against `WithinQromCollision toBits` with bound
`qromCollisionBoundCubic (Fintype.card Y) q` (via `qrom_collision_bound_cubic`,
unverified-locator bound after [Zhandry2019]; exponent [BHT1998]). -/
theorem succWithin_collisionGameFor_qrom {ι Y Digest : Type}
    [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [DecidableEq Digest]
    (R : QromRange Y) (view : Y → Digest) (hview : Function.Injective view)
    (toBits : ι → List Bool) (enc : List Bool → ι)
    (valid : ℕ → (ι → Y) → List Bool → Bool)
    (hvalid : ∀ n H bs, valid n H bs = true → toBits (enc bs) = bs) :
    Game.SuccWithin
      (collisionGameFor (fun _ => PMF.uniformOfFintype (ι → Y)) (Digest := fun _ => Digest)
        (fun H bs => view (H (enc bs))) valid)
      (WithinQromCollision toBits) (fun _ q => qromCollisionBoundCubic (Fintype.card Y) q) := by
  intro n q A ⟨W, _, Q, outX₁, outX₂, hinit, hmatch⟩
  let m (H : ι → Y) : ℝ := measureProb (Q.runAt addStep H q)
    (univ.filter fun a => outX₁ a ≠ outX₂ a ∧ H (outX₁ a) = H (outX₂ a))
  have hqb : (𝔼 H : ι → Y, m H) ≤ (12 * (q : ℝ) ^ 3 + 48) / (Fintype.card Y : ℝ) :=
    qrom_collision_bound_cubic R Q hinit outX₁ outX₂ q
  have hcard_pos : (0 : ℝ) < (Fintype.card (ι → Y) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hle : collisionGameFor (fun _ => PMF.uniformOfFintype (ι → Y)) (Digest := fun _ => Digest)
      (fun H bs => view (H (enc bs))) valid A n true ≤
      (qromCollisionBoundCubic (Fintype.card Y) q : ℝ≥0∞) := calc
    collisionGameFor (fun _ => PMF.uniformOfFintype (ι → Y)) (Digest := fun _ => Digest)
          (fun H bs => view (H (enc bs))) valid A n true
      = (Fintype.card (ι → Y) : ℝ≥0∞)⁻¹ * ∑ H : ι → Y,
          ProbComp.eval (collisionExperiment (Digest := fun _ => Digest)
            (fun H' bs => view (H' (enc bs))) valid A n H) true := by
        rw [collisionGameFor, Game.withSetup, Cslib.Probability.PMF.uniformOfFintype_bind_apply]
    _ ≤ (Fintype.card (ι → Y) : ℝ≥0∞)⁻¹ * ∑ H : ι → Y, ENNReal.ofReal (m H) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun H _ => collisionExperiment_true_le hview hvalid (hmatch H)) zero_le
    _ = ENNReal.ofReal (𝔼 H : ι → Y, m H) := by
        rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
          ENNReal.ofReal_mul (inv_nonneg.mpr hcard_pos.le), ENNReal.ofReal_inv_of_pos hcard_pos,
          ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun H _ => measureProb_nonneg _ _]
    _ ≤ ENNReal.ofReal ((12 * (q : ℝ) ^ 3 + 48) / (Fintype.card Y : ℝ)) :=
        ENNReal.ofReal_le_ofReal hqb
    _ = (qromCollisionBoundCubic (Fintype.card Y) q : ℝ≥0∞) := by
        have hnum : 12 * (q : ℝ) ^ 3 + 48 = ((12 * q ^ 3 + 48 : ℕ) : ℝ) := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
        have hY_ne : (Fintype.card Y : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        rw [hnum, qromCollisionBoundCubic, ENNReal.coe_div hY_ne, ENNReal.coe_natCast,
          ENNReal.coe_natCast, ENNReal.ofReal_div_of_pos hY_pos, ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
  rw [Game.succProbability]
  ennreal_to_nnreal using hle

/-- Specialization of `succWithin_collisionGameFor_qrom` to `Y := BitString σ` via
`bitStringQromRange σ`. -/
theorem succWithin_collisionGameFor_qrom_bitString {ι Digest : Type}
    [Fintype ι] [DecidableEq ι] [DecidableEq Digest] (σ : ℕ)
    (view : BitString σ → Digest) (hview : Function.Injective view)
    (toBits : ι → List Bool) (enc : List Bool → ι)
    (valid : ℕ → (ι → BitString σ) → List Bool → Bool)
    (hvalid : ∀ n H bs, valid n H bs = true → toBits (enc bs) = bs) :
    Game.SuccWithin
      (collisionGameFor (fun _ => PMF.uniformOfFintype (ι → BitString σ))
        (Digest := fun _ => Digest) (fun H bs => view (H (enc bs))) valid)
      (WithinQromCollision toBits) (fun _ q => qromCollisionBoundBits σ q) := by
  simpa only [qromCollisionBoundBits, Cslib.BitString.card] using
    succWithin_collisionGameFor_qrom (bitStringQromRange σ) view hview toBits enc valid hvalid

/-! ### Asymptotic negligibility -/

/-- `qromCollisionBoundBits (σ n) (q n)` is negligible whenever `q` is polynomially bounded and
`σ` is polynomially lower-bounded. -/
theorem negligible_qromCollisionBoundBits {q σ : ℕ → ℕ}
    (hq : PolynomiallyBounded q) (hσ : PolynomiallyLowerBounded σ) :
    Negligible (fun n => qromCollisionBoundBits (σ n) (q n)) := by
  simp only [qromCollisionBoundBits, qromCollisionBoundCubic, Nat.cast_pow, Nat.cast_ofNat]
  negligible

/-! ### Non-vacuity and boundary witnesses -/

private abbrev witnessX0 : BitString 1 := fun _ => false
private abbrev witnessX1 : BitString 1 := fun _ => true
private abbrev witnessValid : ℕ → (BitString 1 → BitString 7) → List Bool → Bool :=
  fun _ _ bs => decide (bs.length = 1)
private abbrev witnessHash (H : BitString 1 → BitString 7) (bs : List Bool) : BitString 7 :=
  H (Cslib.BitString.ofList 1 bs)
private abbrev witnessFinder : CollisionFinderFor (BitString 1 → BitString 7) := fun _ H =>
  pure (if H witnessX0 = 0 then (List.ofFn witnessX0, List.ofFn witnessX1)
    else (List.ofFn witnessX0, List.ofFn witnessX0))
private noncomputable abbrev witnessGame (n : ℕ) : Game :=
  collisionGameFor (fun _ => PMF.uniformOfFintype (BitString 1 → BitString 7))
    (Digest := fun _ => BitString 7) witnessHash witnessValid witnessFinder n
private noncomputable abbrev witnessAlg : QuantumOracleAlg (BitString 1) (BitString 7) Unit :=
  ⟨1, ket (witnessX0, (0 : BitString 7), ()), fun _ => LinearIsometry.id⟩
private abbrev witnessOut2 : BitString 1 × BitString 7 × Unit → BitString 1
  | (_, y, _) => if y = 0 then witnessX1 else witnessX0

private theorem witness_x0_ne_x1 : witnessX0 ≠ witnessX1 :=
  fun h => Bool.false_ne_true (congrFun h ⟨0, Nat.zero_lt_one⟩)

private theorem witness_ofFn_inj {m : ℕ} {a b : BitString m} (h : List.ofFn a = List.ofFn b) :
    a = b := by
  simpa only [Cslib.BitString.ofList_ofFn] using congrArg (Cslib.BitString.ofList m) h

private theorem witness_eq_zero_iff (H : BitString 1 → BitString 7) :
    H witnessX0 = 0 ∧ H witnessX1 = 0 ↔ H = 0 := by
  refine ⟨fun ⟨h0, h1⟩ => funext fun x => ?_, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
  have hx (b : Bool) (hb : x ⟨0, Nat.zero_lt_one⟩ = b) : x = fun _ : Fin 1 => b :=
    funext fun i => (congrArg x (Fin.ext (Nat.lt_one_iff.mp i.isLt) :
      i = ⟨0, Nat.zero_lt_one⟩)).trans hb
  by_cases hb : x ⟨0, Nat.zero_lt_one⟩ = true
  · rw [hx true hb]; exact h1
  · rw [hx false (Bool.eq_false_iff.mpr hb)]; exact h0

private theorem witness_withinQrom (n : ℕ) :
    WithinQromCollision (List.ofFn : BitString 1 → List Bool) n 1 witnessFinder := by
  refine ⟨Unit, inferInstance, witnessAlg, fun _ => witnessX0, witnessOut2,
    (norm_ket _).le, fun H => ?_⟩
  dsimp only [witnessFinder]
  rw [ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply]
  by_cases hH : H witnessX0 = 0 ∧ H witnessX1 = 0
  · rw [ite_eq_left hH.1]
    have hrun : witnessAlg.runAt addStep H 1 = ket (witnessX0, H witnessX0, ()) := by
      dsimp only [witnessAlg, QuantumOracleAlg.runAt, runValue]
      rw [LinearIsometry.id_apply, LinearIsometry.id_apply, valueOracle_addStep_ket, zero_add]
    have hmeas : measureProb (witnessAlg.runAt addStep H 1)
        (univ.filter fun a => witnessX0 ≠ witnessOut2 a ∧ H witnessX0 = H (witnessOut2 a)) = 1 := by
      rw [hrun, measureProb_ket]
      refine ite_eq_left (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      dsimp only [witnessOut2]
      rw [ite_eq_left hH.1]
      exact ⟨witness_x0_ne_x1, hH.1.trans hH.2.symm⟩
    exact le_of_eq (by
      rw [ite_eq_left ⟨witnessX0, witnessX1, rfl, witness_x0_ne_x1, hH.1.trans hH.2.symm⟩,
        hmeas, ENNReal.ofReal_one])
  · by_cases h0 : H witnessX0 = 0
    · rw [ite_eq_left h0]
      refine (ite_eq_right ?_).trans_le zero_le
      rintro ⟨_, _, hp, _, heq⟩
      exact hH ⟨h0, by
        rw [witness_ofFn_inj (Prod.mk.inj hp).2, ← heq, ← witness_ofFn_inj (Prod.mk.inj hp).1, h0]⟩
    · rw [ite_eq_right h0]
      refine (ite_eq_right ?_).trans_le zero_le
      rintro ⟨_, _, hp, hne, _⟩
      exact hne ((witness_ofFn_inj (Prod.mk.inj hp).1).symm.trans
        (witness_ofFn_inj (Prod.mk.inj hp).2))

private theorem witness_succProbability (n : ℕ) :
    Game.succProbability (witnessGame n) = (1 : ℝ≥0) / 16384 := by
  have htne : List.ofFn witnessX0 ≠ List.ofFn witnessX1 := fun h =>
    witness_x0_ne_x1 (witness_ofFn_inj h)
  have hpt (H : BitString 1 → BitString 7) : ProbComp.eval (collisionExperiment
      (Digest := fun _ => BitString 7) witnessHash witnessValid witnessFinder n H) true =
      if H = 0 then 1 else 0 := by
    simp only [collisionExperiment, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    by_cases hH : H = 0
    · subst hH
      simp only [Pi.zero_apply, ↓reduceIte]
      have hv (x : BitString 1) : witnessValid n 0 (List.ofFn x) = true := by
        simp only [witnessValid, List.length_ofFn, decide_true]
      rw [isCollisionFor_eq_true_iff.mpr ⟨hv _, hv _, htne, rfl⟩, PMF.pure_apply_self]
    · by_cases h0 : H witnessX0 = 0
      · rw [ite_eq_right hH, ite_eq_left h0]
        dsimp only
        have hf : isCollisionFor (Digest := fun _ => BitString 7) witnessHash witnessValid n H
            (List.ofFn witnessX0) (List.ofFn witnessX1) = false := by
          rw [Bool.eq_false_iff]
          intro hc
          obtain ⟨_, _, _, hheq⟩ := isCollisionFor_eq_true_iff.mp hc
          exact hH ((witness_eq_zero_iff H).mp ⟨h0, by
            simpa only [witnessHash, Cslib.BitString.ofList_ofFn, h0] using hheq.symm⟩)
        rw [hf, PMF.pure_apply, ite_eq_right Bool.false_ne_true.symm]
      · rw [ite_eq_right hH, ite_eq_right h0]
        dsimp only
        rw [isCollisionFor_self, PMF.pure_apply, ite_eq_right Bool.false_ne_true.symm]
  have hcard : Fintype.card (BitString 1 → BitString 7) = 16384 := by
    rw [Fintype.card_fun, Cslib.BitString.card, Cslib.BitString.card]
    decide
  have htrue : witnessGame n true = ((1 / 16384 : ℝ≥0) : ℝ≥0∞) := by
    dsimp only [witnessGame]
    rw [collisionGameFor, Game.withSetup, Cslib.Probability.PMF.uniformOfFintype_bind_apply]
    simp_rw [hpt]
    rw [sum_ite_eq', ite_eq_left (mem_univ _), mul_one, hcard, Nat.cast_ofNat, one_div,
      ENNReal.coe_inv (by norm_num : (16384 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
  rw [Game.succProbability, htrue, ENNReal.toNNReal_coe]

-- Sharp `q = 1` oracle-reading witness (`BitString 1 → BitString 7`, all `n : ℕ`).
private example (n : ℕ) :
    0 < Game.succProbability (witnessGame n) ∧
      Game.succProbability (witnessGame n) = (1 : ℝ≥0) / 16384 ∧
      Game.succProbability (witnessGame n) ≤ qromCollisionBoundBits 7 1 ∧
      qromCollisionBoundBits 7 1 = (15 : ℝ≥0) / 32 ∧ qromCollisionBoundBits 7 1 < 1 := by
  have hle := succWithin_collisionGameFor_qrom_bitString 7 id Function.injective_id List.ofFn
    (Cslib.BitString.ofList 1) witnessValid
    (fun _ _ _ hv => Cslib.BitString.ofFn_ofList (of_decide_eq_true hv))
    n 1 witnessFinder (witness_withinQrom n)
  have hbound : qromCollisionBoundBits 7 1 = (15 : ℝ≥0) / 32 := by
    unfold qromCollisionBoundBits qromCollisionBoundCubic
    rw [show (12 * 1 ^ 3 + 48 : ℕ) = 60 by decide, show (2 ^ 7 : ℕ) = 128 by decide,
      Nat.cast_ofNat, Nat.cast_ofNat]; norm_num
  exact ⟨by rw [witness_succProbability n]; norm_num, witness_succProbability n, hle, hbound,
    by rw [hbound]; norm_num⟩

-- Unbounded pigeonhole finder fails `WithinQromCollision` at `q = 0` (`1 > 48 / 64`).
private example : ∃ A : CollisionFinderFor (BitString 7 → BitString 6),
    ∀ n, ¬ WithinQromCollision (List.ofFn : BitString 7 → List Bool) n 0 A := by
  have hcol (H : BitString 7 → BitString 6) : ∃ x₁ x₂ : BitString 7, x₁ ≠ x₂ ∧ H x₁ = H x₂ :=
    Classical.byContradiction fun h => by
      have hcard : 2 ^ 7 ≤ 2 ^ 6 := by
        simpa only [Cslib.BitString.card] using Fintype.card_le_of_injective H fun x₁ x₂ heq =>
          Classical.byContradiction fun hne => h ⟨x₁, x₂, hne, heq⟩
      exact absurd hcard (by decide)
  let A : CollisionFinderFor (BitString 7 → BitString 6) :=
    fun _ H => pure (List.ofFn (hcol H).choose, List.ofFn (hcol H).choose_spec.choose)
  refine ⟨A, fun n hw => ?_⟩
  have hle := succWithin_collisionGameFor_qrom_bitString 6 id Function.injective_id List.ofFn
    (Cslib.BitString.ofList 7) (fun _ _ bs => decide (bs.length = 7))
    (fun _ _ _ hv => Cslib.BitString.ofFn_ofList (of_decide_eq_true hv)) n 0 A hw
  have hpt (H : BitString 7 → BitString 6) : ProbComp.eval (collisionExperiment
      (Digest := fun _ => BitString 6) (fun H' bs => id (H' (Cslib.BitString.ofList 7 bs)))
      (fun _ _ bs => decide (bs.length = 7)) A n H) = PMF.pure true := by
    obtain ⟨hne, heq⟩ := (hcol H).choose_spec.choose_spec
    rw [collisionExperiment, ProbComp.eval_bind]
    dsimp only [A]
    rw [ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_pure]
    exact congrArg PMF.pure (isCollisionFor_eq_true_iff.mpr
      ⟨by simp only [List.length_ofFn, decide_true],
        by simp only [List.length_ofFn, decide_true], fun h => hne (witness_ofFn_inj h),
        by
          dsimp only [id_eq]
          rw [Cslib.BitString.ofList_ofFn, Cslib.BitString.ofList_ofFn]
          exact heq⟩)
  have h1 : collisionGameFor (fun _ => PMF.uniformOfFintype (BitString 7 → BitString 6))
      (Digest := fun _ => BitString 6) (fun H bs => id (H (Cslib.BitString.ofList 7 bs)))
      (fun _ _ bs => decide (bs.length = 7)) A n = PMF.pure true := by
    simp only [collisionGameFor, Game.withSetup, hpt, PMF.bind_const]
  rw [h1, Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hle
  have hlt : qromCollisionBoundBits 6 0 < 1 := by
    unfold qromCollisionBoundBits qromCollisionBoundCubic
    rw [show (12 * 0 ^ 3 + 48 : ℕ) = 48 by decide, show (2 ^ 6 : ℕ) = 64 by decide,
      Nat.cast_ofNat, Nat.cast_ofNat]; norm_num
  exact not_lt_of_ge hle hlt

-- 384-bit digest, `100`-bit query budget (`q ≤ 2 ^ 100 ⇒ ε < 1 / 2 ^ 80`).
private example {q : ℕ} (hq : q ≤ 2 ^ 100) : qromCollisionBoundBits 384 q < 1 / (2 : ℝ≥0) ^ 80 :=
  qromCollisionBoundBits_lt_of_pow_le hq (by omega) (by omega)

-- 384-bit digest, `125`-bit query budget (`q ≤ 2 ^ 125 ⇒ ε < 1`).
private example {q : ℕ} (hq : q ≤ 2 ^ 125) : qromCollisionBoundBits 384 q < 1 := by
  simpa only [pow_zero, div_one] using
    qromCollisionBoundBits_lt_of_pow_le (s := 0) hq (by omega) (by omega)

-- Sharpness of `2 ≤ k` in `qromCollisionBoundBits_lt_of_pow_le` (`k = 1, q = 2, σ = 7`).
private example : 1 < qromCollisionBoundBits 7 2 := by
  unfold qromCollisionBoundBits qromCollisionBoundCubic
  rw [show (12 * 2 ^ 3 + 48 : ℕ) = 144 by decide, show (2 ^ 7 : ℕ) = 128 by decide,
    Nat.cast_ofNat, Nat.cast_ofNat]; norm_num

end Cslib.Crypto.QROM
