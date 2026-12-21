/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.PRG.Circuit
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.TableGenerator

import CslibFrontier.Crypto.Primitives.PRG.Game
import CslibFrontier.Crypto.Primitives.PRG.Parallel.Concrete
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Concrete circuit-fooling bounds and attacks for the Nisan–Wigderson generator

This module lifts the Nisan–Wigderson circuit-fooling theorems of
`CslibFrontier/Crypto/Primitives/PRG/NisanWigderson/` into
`Cslib.Crypto.Game.IndistinguishableWithin` and pairs them with explicit non-vacuity attacks
breaking `generator D f` under predicate bias or coinciding design blocks
([NisanWigderson1994], [AroraBarak09]):

* **Concrete `Game.IndistinguishableWithin` circuit fooling**:
  * `nwGenerator_indistinguishableWithin`: non-strict circuit-approximation hardness of `f k` (for
    `0 < m k`) up to size `SMax k + 1 + m k * (2 ^ a k * (2 * a k + 3) + 1) + 1` fools all De
    Morgan circuits (`IsCircuitTest S`) of size `S ≤ SMax k` with advantage at most `ε k` (via
    `exists_complexity_le_half_add_div_le_card_eq`, handling `m k = 0` via
    `Cslib.Crypto.PRG.Generator.advantage_eq_zero_of_subsingleton` and `!test` via
    `PMF.map_not_true`).
  * `nwGenerator_averageCaseHard_indistinguishableWithin`: `IsAverageCaseHard (f k) (s k)` (for
    `0 < m k`) with non-strict slack `(m k : ℝ) ≤ (ε k : ℝ) * s k` implies
    `Game.IndistinguishableWithin` at `S ≤ SMax k`.
  * `tableGenerator_indistinguishableWithin_one_sixth`: lifts `exists_tableGenerator_fools` into
    `Game.IndistinguishableWithin` with error `1 / 6` against `IsCircuitTest (SMax k)` (guarding
    the hardness premise with `0 < m k →` and discharging `m k = 0` via
    `Cslib.Crypto.PRG.Generator.advantage_eq_zero_of_subsingleton`).
* **`0`-gate projection bias break**: `nwWireTest` (cost `0` gates) distinguishes `generator D f`
  from uniform with exact advantage `|dens {x | f x = true} - 1 / 2|` for every design `D` and bit
  `i : Fin m` (`advantage_nwGenerator_nwWireTest`), directly exhibiting a `0`-gate projection attack
  whenever `f` is biased (`0`-gate circuits are projections, whereas constant approximators cost `1`
  gate).
* **`5`-gate block-equality break**: when two distinct design blocks coincide (`D.block i =
  D.block j` for `i ≠ j`), the `5`-gate equality circuit `nwBlockEqTest` breaks `generator D f`
  with exact advantage `1 / 2` for every `f`, even balanced or exponentially hard ones
  (`advantage_nwGenerator_nwBlockEqTest_of_block_eq`).
* Together with `Cslib.Crypto.Game.IndistinguishableWithin.not_of_lt` and upstream
  `Cslib.Crypto.PRG.Generator.one_sub_card_div_le_advantage_rangeAdversary`, these attacks refute
  circuit and unbounded `Game.IndistinguishableWithin` security whenever their thresholds fail.

## Scope

* Unlike abstract TM transition-only predicates (`#5285`, `#11120`), `IsCircuitTest S` directly
  restricts distinguishers to non-uniform De Morgan circuits of size at most `S`.

## Main definitions

* `Cslib.Crypto.PRG.NisanWigderson.nwWireTest`: `0`-gate single-bit projection distinguisher.
* `Cslib.Crypto.PRG.NisanWigderson.nwBlockEqTest`: `5`-gate two-coordinate equality circuit.

## Main results

* `Cslib.Crypto.PRG.NisanWigderson.nwGenerator_indistinguishableWithin`,
  `Cslib.Crypto.PRG.NisanWigderson.nwGenerator_averageCaseHard_indistinguishableWithin`,
  `Cslib.Crypto.PRG.NisanWigderson.tableGenerator_indistinguishableWithin_one_sixth`: concrete
  `Game.IndistinguishableWithin` circuit-fooling bounds.
* `Cslib.Crypto.PRG.NisanWigderson.isCircuitTest_nwWireTest`,
  `Cslib.Crypto.PRG.NisanWigderson.advantage_nwGenerator_nwWireTest`: exact `0`-gate bias break.
* `Cslib.Crypto.PRG.NisanWigderson.isCircuitTest_nwBlockEqTest`,
  `Cslib.Crypto.PRG.NisanWigderson.advantage_nwGenerator_nwBlockEqTest_of_block_eq`: exact `5`-gate
  `1 / 2`-advantage attack when two design blocks coincide.

## References

* [N. Nisan, A. Wigderson, *Hardness vs randomness*][NisanWigderson1994].
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 20.
-/

public section

namespace Cslib.Crypto.PRG.NisanWigderson

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto Cslib.Probability Finset
open scoped NNReal

/-! ### Concrete `Game.IndistinguishableWithin` circuit fooling -/

private theorem realExperiment_sub_idealExperiment_le {ℓ n a m S : ℕ}
    (D : Design ℓ n a m) (f : BooleanFunction n) (hm : 0 < m) {ε : ℝ}
    (hf : ∀ g : BooleanFunction n,
      complexity interpretation (single g) ≤ S + m * (2 ^ a * (2 * a + 3) + 1) + 1 →
        (#{x | g x = f x} : ℝ) / 2 ^ n ≤ 1 / 2 + ε / m)
    (test : BooleanFunction m) (htest : complexity interpretation (single test) ≤ S) :
    ((generator D f).realExperiment (fun y => _root_.PMF.pure (test y)) true).toReal -
      (Generator.idealExperiment (fun y => _root_.PMF.pure (test y)) true).toReal ≤ ε := by
  obtain ⟨g, hg, hfg⟩ := exists_complexity_le_half_add_div_le_card_eq D f test hm le_rfl
  have hle := hfg.trans (hf g (by omega))
  exact (div_le_div_iff_of_pos_right (Nat.cast_pos.2 hm)).1 (by linarith)

/-- **Concrete Nisan–Wigderson circuit fooling**: whenever `0 < m k`, every De Morgan circuit of
size at most `SMax k + 1 + m k * (2 ^ a k * (2 * a k + 3) + 1) + 1` agrees with `f k` on at most
`1 / 2 + ε k / m k` of the inputs, then `generator (D k) (f k)` is
`Game.IndistinguishableWithin` from uniform with error `ε k` against all De Morgan circuits of size
`S ≤ SMax k` (including `m k = 0`, where real and ideal output distributions agree). -/
theorem nwGenerator_indistinguishableWithin {ℓ n a m : ℕ → ℕ}
    (D : ∀ k, Design (ℓ k) (n k) (a k) (m k)) (f : ∀ k, BooleanFunction (n k))
    (SMax : ℕ → ℕ) (ε : ℕ → ℝ≥0)
    (hf : ∀ k, 0 < m k → ∀ (g : BooleanFunction (n k)),
      complexity interpretation (single g) ≤
          SMax k + 1 + m k * (2 ^ a k * (2 * a k + 3) + 1) + 1 →
        (#{x | g x = f k x} : ℝ) / 2 ^ n k ≤ 1 / 2 + (ε k : ℝ) / m k) :
    Game.IndistinguishableWithin
      (fun (A : ∀ k, PRG.Adversary (BitString (m k))) k =>
        (generator (D k) (f k)).realExperiment (A k))
      (fun (A : ∀ k, PRG.Adversary (BitString (m k))) k =>
        Generator.idealExperiment (A k))
      (fun k (S : ℕ) A => S ≤ SMax k ∧ IsCircuitTest S (A k))
      (fun k _ => ε k) := by
  rintro k S A ⟨hS, test, hcomp, hAeq⟩
  rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game, hAeq]
  rcases Nat.eq_zero_or_pos (m k) with hm0 | hm0
  · have : Subsingleton (BitString (m k)) := hm0 ▸ inferInstance
    simp [Generator.advantage_eq_zero_of_subsingleton]
  · have hbd (t : BooleanFunction (m k)) (ht : complexity interpretation (single t) ≤ SMax k + 1) :=
      realExperiment_sub_idealExperiment_le (D k) (f k) hm0 (fun g hg => hf k hm0 g (by omega)) t ht
    have h1 := hbd test (by omega)
    have h2 := hbd (fun y => !test y) ((complexity_not_le test).trans (by omega))
    have hnot (p : _root_.PMF (BitString (m k))) :
        ((p.bind fun y => _root_.PMF.pure (!test y)) true).toReal =
          1 - ((p.bind fun y => _root_.PMF.pure (test y)) true).toReal := by
      rw [show (p.bind fun y => _root_.PMF.pure (!test y)) true =
          1 - (p.bind fun y => _root_.PMF.pure (test y)) true from PMF.map_not_true p test]
      ennreal_to_real
    simp only [Generator.advantage, Generator.realExperiment, Generator.idealExperiment,
      hnot] at h1 h2 ⊢
    exact abs_sub_le_iff.2 ⟨h1, by linarith⟩

/-- **Concrete Nisan–Wigderson fooling from average-case hardness**: if `f k` is `IsAverageCaseHard`
at size `s k` with `SMax k + 1 + m k * (2 ^ a k * (2 * a k + 3) + 1) + 1 ≤ s k` whenever `0 < m k`
and non-strict slack `(m k : ℝ) ≤ (ε k : ℝ) * s k`, then `generator (D k) (f k)` is
`Game.IndistinguishableWithin` from uniform against circuits of size `S ≤ SMax k`. -/
theorem nwGenerator_averageCaseHard_indistinguishableWithin {ℓ n a m s : ℕ → ℕ}
    (D : ∀ k, Design (ℓ k) (n k) (a k) (m k)) (f : ∀ k, BooleanFunction (n k))
    (SMax : ℕ → ℕ) (ε : ℕ → ℝ≥0)
    (hf : ∀ k, 0 < m k → IsAverageCaseHard (f k) (s k))
    (hs : ∀ k, 0 < m k → SMax k + 1 + m k * (2 ^ a k * (2 * a k + 3) + 1) + 1 ≤ s k)
    (hslack : ∀ k, (m k : ℝ) ≤ (ε k : ℝ) * s k) :
    Game.IndistinguishableWithin
      (fun (A : ∀ k, PRG.Adversary (BitString (m k))) k =>
        (generator (D k) (f k)).realExperiment (A k))
      (fun (A : ∀ k, PRG.Adversary (BitString (m k))) k =>
        Generator.idealExperiment (A k))
      (fun k (S : ℕ) A => S ≤ SMax k ∧ IsCircuitTest S (A k))
      (fun k _ => ε k) := by
  refine nwGenerator_indistinguishableWithin D f SMax ε fun k hm0 g hg => ?_
  have hs0 : 0 < s k := Nat.lt_of_lt_of_le (Nat.succ_pos _) (hs k hm0)
  have h1 : 1 / (s k : ℝ) ≤ (ε k : ℝ) / m k :=
    (div_le_div_iff₀ (Nat.cast_pos.2 hs0) (Nat.cast_pos.2 hm0)).2 (by linarith [hslack k])
  exact ((isAverageCaseHard_iff_of_pos hs0).1 (hf k hm0) g (hg.trans (hs k hm0))).trans
    (by linarith)

/-- **`tableGenerator` in `Game.IndistinguishableWithin`**: for parameter families `(n, SMax, m)`
and truth-table functions `f` satisfying `c * (n k + SMax k + m k + 1) ^ c < complexity (f k)`
whenever `0 < m k` (for `c` from `exists_tableGenerator_fools`), `tableGenerator` fools all
`IsCircuitTest S` tests with `S ≤ SMax k` within concrete error `1 / 6`. -/
theorem tableGenerator_indistinguishableWithin_one_sixth :
    ∃ c : ℕ, ∀ (n SMax m : ℕ → ℕ) (f : ∀ k, BooleanFunction (n k)),
      (∀ k, 0 < m k →
        c * (n k + SMax k + m k + 1) ^ c < complexity interpretation (single (f k))) →
      Game.IndistinguishableWithin
        (fun (A : ∀ k, PRG.Adversary (BitString (m k))) k =>
          (Generator.mk (tableGenerator (n k) (SMax k) (m k) (f k))).realExperiment (A k))
        (fun (A : ∀ k, PRG.Adversary (BitString (m k))) k =>
          Generator.idealExperiment (A k))
        (fun k (S : ℕ) A => S ≤ SMax k ∧ IsCircuitTest S (A k))
        (fun _ _ => (1 / 6 : ℝ≥0)) := by
  obtain ⟨c, hc⟩ := exists_tableGenerator_fools
  refine ⟨c, fun n SMax m f hhard k S A ⟨hS, test, hcomp, hAeq⟩ => ?_⟩
  rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game, hAeq]
  rcases Nat.eq_zero_or_pos (m k) with hm0 | hm0
  · have : Subsingleton (BitString (m k)) := hm0 ▸ inferInstance
    simp [Generator.advantage_eq_zero_of_subsingleton]
  · rw [Generator.advantage_pure_eq]
    simp only [Generator.coe_mk]
    exact (hc (n k) (SMax k) (m k) (f k) (hhard k hm0) test (hcomp.trans hS)).le.trans
      (by norm_num)

/-! ### `0`-gate projection bias break for `generator D f` -/

/-- The `0`-gate projection test returning output coordinate `i`. -/
@[expose] noncomputable def nwWireTest (m : ℕ) (i : Fin m) : PRG.Adversary (BitString m) :=
  fun y => _root_.PMF.pure (y i)

/-- Evaluation formula for `nwWireTest`. -/
@[simp] theorem nwWireTest_apply (m : ℕ) (i : Fin m) (y : BitString m) :
    nwWireTest m i y = _root_.PMF.pure (y i) :=
  rfl

/-- `nwWireTest m i` is computed by a `0`-gate De Morgan circuit. -/
theorem isCircuitTest_nwWireTest (m : ℕ) (i : Fin m) : IsCircuitTest 0 (nwWireTest m i) :=
  ⟨fun y => y i, (Synthesis.of_mem (s := inputs m) ⟨i, rfl⟩).complexity_le, rfl⟩

/-- **Exact `0`-gate projection advantage against Nisan–Wigderson**: for every design `D`, Boolean
function `f`, and coordinate `i : Fin m`, the `0`-gate test `nwWireTest m i` achieves distinguishing
advantage `|dens {x | f x = true} - 1 / 2|`. -/
theorem advantage_nwGenerator_nwWireTest {ℓ n a m : ℕ} (D : Design ℓ n a m)
    (f : BooleanFunction n) (i : Fin m) :
    (generator D f).advantage (nwWireTest m i) =
      |(Finset.dens {x : Fin n → Bool | f x = true} : ℝ) - 1 / 2| := by
  classical
  have hreal : (generator D f).realExperiment (nwWireTest m i) =
      (PMF.uniformOfFintype (Fin n → Bool)).map f := by
    simp only [Generator.realExperiment, Generator.outputDist, nwWireTest, _root_.PMF.bind_map,
      Function.comp_def, generator_apply]
    rw [D.uniformOfFintype_bind_eq i]
    simp only [Design.restrict_extend, _root_.PMF.bind_const]
    rfl
  have hideal : Generator.idealExperiment (nwWireTest m i) = PMF.uniformOfFintype Bool := by
    rw [Generator.idealExperiment, ← PMF.pi_uniformOfFintype]
    exact PMF.pi_map_eval _ i
  rw [Generator.advantage, hreal, hideal, PMF.toReal_uniformOfFintype_map_apply_true,
    PMF.uniformOfFintype_bool_apply_toReal]

/-! ### `5`-gate block-equality break when two design blocks coincide -/

/-- `5`-gate equality circuit test checking whether output bits `i` and `j` agree. -/
@[expose] noncomputable def nwBlockEqTest (m : ℕ) (i j : Fin m) : PRG.Adversary (BitString m) :=
  fun y => _root_.PMF.pure (!(xor (y i) (y j)))

/-- Evaluation formula for `nwBlockEqTest`. -/
@[simp] theorem nwBlockEqTest_apply (m : ℕ) (i j : Fin m) (y : BitString m) :
    nwBlockEqTest m i j y = _root_.PMF.pure (!(xor (y i) (y j))) :=
  rfl

/-- `nwBlockEqTest m i j` is computed by a De Morgan circuit of size at most `5`. -/
theorem isCircuitTest_nwBlockEqTest (m : ℕ) (i j : Fin m) :
    IsCircuitTest 5 (nwBlockEqTest m i j) := by
  have hwire (k : Fin m) : complexity interpretation (single fun y : BitString m => y k) ≤ 0 :=
    (Synthesis.of_mem (s := inputs m) ⟨k, rfl⟩).complexity_le
  exact ⟨_, (complexity_not_le _).trans (Nat.add_le_add_right
    ((complexity_xor_le _ _).trans (by linarith [hwire i, hwire j])) 1), rfl⟩

/-- **`5`-gate block-equality attack**: if two distinct blocks `i ≠ j` of design `D` coincide,
then `nwBlockEqTest m i j` distinguishes `generator D f` from uniform with exact advantage `1 / 2`
for EVERY Boolean function `f` (even balanced or maximally circuit-hard `f`). -/
theorem advantage_nwGenerator_nwBlockEqTest_of_block_eq {ℓ n a m : ℕ} (D : Design ℓ n a m)
    (f : BooleanFunction n) {i j : Fin m} (hij : i ≠ j) (hblock : D.block i = D.block j) :
    (generator D f).advantage (nwBlockEqTest m i j) = 1 / 2 := by
  classical
  have hord : ∀ {s₁ s₂ : Finset (Fin ℓ)}, s₁ = s₂ → ∀ {h₁ : #s₁ = n} {h₂ : #s₂ = n},
      s₁.orderEmbOfFin h₁ = s₂.orderEmbOfFin h₂
    | _, _, rfl, _, _ => rfl
  have hall : ({z : BitString ℓ | (!(xor (generator D f z i) (generator D f z j))) = true} :
      Finset (BitString ℓ)) = univ :=
    eq_univ_of_forall fun z => by
      simp [generator_apply, Design.restrict,
        hord hblock (h₁ := D.card_block i) (h₂ := D.card_block j)]
  have hfilt : (univ.filter fun y : BitString m => (!(xor (y i) (y j))) = true) =
      univ.filter fun y : BitString m => parityOn {i, j} y = false :=
    filter_congr fun y _ => by
      simp only [parityOn_insert (notMem_singleton.2 hij), parityOn_singleton]
      cases y i <;> cases y j <;> decide
  unfold nwBlockEqTest
  rw [Generator.advantage, Generator.toReal_realExperiment_pure,
    Generator.toReal_idealExperiment_pure, hall, dens_univ, hfilt,
    Cslib.dens_filter_parityOn_eq ⟨i, mem_insert_self i _⟩ false]
  norm_num

end Cslib.Crypto.PRG.NisanWigderson
