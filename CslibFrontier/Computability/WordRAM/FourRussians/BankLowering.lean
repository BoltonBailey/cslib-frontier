/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Lowering
public import CslibFrontier.Computability.WordRAM.FourRussians.TableBuild

/-!
# Shared Lowering-to-Bank Glue for Four-Russians Compilation

Factors the conversion from `MixedLowering` witnesses to `BankSpec` table banks and the
shared cost/width bounds used by both whole-algorithm reduction (`AlgoReduce`) and fixed-capacity
data-structure elimination (`StateTransitionFixed`).

## Main definitions

* `Cslib.WordRAM.FourRussians.mixedBankSpec`: builds a `BankSpec` directly from a `MixedLowering`.
* `Cslib.WordRAM.FourRussians.mixedWMin`: minimum word width `wMin` sufficient for sub-operation
  programs, base width `w₀`, and `cMax + 1`.

## Main results

* `Cslib.WordRAM.FourRussians.sum_pow_bound_extra_build`: translates `MixedLowering.size_bound` into
  linear bounds on `BankSpec.extraWords` and `BankSpec.buildTime + extraBuild`.
* `Cslib.WordRAM.FourRussians.mixedWMin_bounds`,
  `Cslib.WordRAM.FourRussians.elimMixed_prefix_bounds'`: extract `w₀ ≤ w`, `cMax + 1 ≤ w`,
  sub-program length bounds, and bank `Ok w` readiness from `mixedWMin L ≤ w` and `Fits`.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM

/-- Construct a `BankSpec` directly from a `MixedLowering` witness. -/
@[expose] noncomputable def mixedBankSpec {F : MixedOpFamily} {S : StorageBackend} {ε : ℝ}
    (L : MixedLowering F S ε) : BankSpec L.qTab where
  cMax := L.cMax
  hc2 := L.two_le_cMax
  rSplit := L.rSplit
  w₀ := L.w₀
  hr1 := L.one_le_rSplit
  hrw := L.rSplit_lt_w₀
  isCompat := L.isCompat
  slack := L.slack
  hsl := L.slack_lt_w₀
  subOps := L.subOps
  nRegs := fun t => (L.subOps_compatible t).2.choose
  prog := fun t => (L.subOps_compatible t).2.choose_spec.choose
  hnw := fun t => (L.subOps_compatible t).2.choose_spec.choose_spec.1
  hrun := fun t k x => (L.subOps_compatible t).2.choose_spec.choose_spec.2 k x

/-- Bound both `extraWords` and `buildTime + extraBuild` by a uniform constant times
`2 ^ ((L.cMax + 1) * Lc) + 2 ^ (ε * Lf)`. -/
theorem sum_pow_bound_extra_build {F : MixedOpFamily} {ε : ℝ}
    (L : MixedLowering F StorageBackend.wordAligned ε) {C : ℕ}
    (hsum : ∀ Lc Lf, ((∑ t : Fin L.qTab,
        2 ^ (L.subCap Lc Lf t + 1) * 2 ^ (L.cMax * (L.subCap Lc Lf t + 1)) : ℕ) : ℝ) ≤
      (C : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)))
    (extraBuild : ℕ) :
    let B := mixedBankSpec L
    let Ctot := 2 * C + B.buildCostConst * (C + 1) + extraBuild
    ∀ Lc Lf,
      ((B.extraWords Lc Lf : ℕ) : ℝ) ≤
        (Ctot : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
      ((B.buildTime Lc Lf + extraBuild : ℕ) : ℝ) ≤
        (Ctot : ℝ) * ((2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) := by
  intro B Ctot Lc Lf
  let X : ℝ := (2 : ℝ) ^ ((L.cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)
  let Ssum := ∑ t : Fin L.qTab, 2 ^ (B.cap Lc Lf t + 1) * 2 ^ (L.cMax * (B.cap Lc Lf t + 1))
  have h1le : (1 : ℝ) ≤ X :=
    le_add_of_le_of_nonneg (one_le_pow₀ (by norm_num)) (by positivity)
  have hS : (Ssum : ℝ) ≤ (C : ℝ) * X := by
    have hcap_eq : (fun t => B.cap Lc Lf t) = L.subCap Lc Lf :=
      funext fun t => (L.subCap_eq Lc Lf t).symm
    simpa only [Ssum, hcap_eq] using hsum Lc Lf
  have hbt : B.buildTime Lc Lf + extraBuild =
      B.buildCostConst * Ssum + (B.buildCostConst + extraBuild) :=
    Nat.add_assoc _ _ _
  have hbt_le : ((B.buildTime Lc Lf + extraBuild : ℕ) : ℝ) ≤ (Ctot : ℝ) * X :=
    calc ((B.buildTime Lc Lf + extraBuild : ℕ) : ℝ)
        = (B.buildCostConst : ℝ) * (Ssum : ℝ) + ((B.buildCostConst + extraBuild : ℕ) : ℝ) := by
            rw [hbt]
            push_cast
            ring
      _ ≤ (B.buildCostConst : ℝ) * ((C : ℝ) * X) +
            ((B.buildCostConst + extraBuild : ℕ) : ℝ) * X := by
            gcongr
            exact le_mul_of_one_le_right (by positivity) h1le
      _ = ((B.buildCostConst * C + (B.buildCostConst + extraBuild) : ℕ) : ℝ) * X := by
            push_cast
            ring
      _ ≤ (Ctot : ℝ) * X := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (show B.buildCostConst * C + (B.buildCostConst + extraBuild) ≤ Ctot by
              dsimp only [Ctot]
              nlinarith)
  exact ⟨(Nat.cast_le.mpr ((B.extraWords_le_buildTime Lc Lf).trans (Nat.le_add_right _ _))).trans
    hbt_le, hbt_le⟩

/-- Minimum word width `wMin` sufficient for `w₀`, `cMax + 1`, and sub-operation programs. -/
@[expose] noncomputable def mixedWMin {F : MixedOpFamily} {S : StorageBackend} {ε : ℝ}
    (L : MixedLowering F S ε) : ℕ :=
  max (max (mixedBankSpec L).w₀ (L.cMax + 1))
    ((Finset.univ.sup fun t : Fin L.qTab => ((mixedBankSpec L).prog t).length) + 1)

/-- Extract base width, `cMax + 1`, and sub-program length bounds from `mixedWMin L ≤ w`. -/
theorem mixedWMin_bounds {F : MixedOpFamily} {S : StorageBackend} {ε : ℝ}
    (L : MixedLowering F S ε) {w : ℕ} (hw : mixedWMin L ≤ w) :
    L.w₀ ≤ w ∧ (mixedBankSpec L).w₀ ≤ w ∧ L.cMax + 1 ≤ w ∧
      ∀ t, ((mixedBankSpec L).prog t).length ≤ 2 ^ w := by
  let B := mixedBankSpec L
  have hw0 : B.w₀ ≤ w := (le_max_left _ _).trans ((le_max_left _ _).trans hw)
  have hcmax : L.cMax + 1 ≤ w := (le_max_right _ _).trans ((le_max_left _ _).trans hw)
  refine ⟨hw0, hw0, hcmax, fun t => ?_⟩
  have hlt : (B.prog t).length < w :=
    (Finset.le_sup (f := fun s : Fin L.qTab => (B.prog s).length) (Finset.mem_univ t)).trans_lt
      ((by omega : _ < (Finset.univ.sup fun s : Fin L.qTab => (B.prog s).length) + 1).trans_le
        ((le_max_right _ _).trans hw))
  exact (hlt.trans Nat.lt_two_pow_self).le

/-- Derive bank `Ok w` readiness and width bounds from `max (L.aMax * Lf) (mixedWMin L) ≤ w`
and `Fits w (M + (mixedBankSpec L).extraWords Lc Lf)`. -/
theorem elimMixed_prefix_bounds' {F : MixedOpFamily} {ε : ℝ}
    (L : MixedLowering F StorageBackend.wordAligned ε) {w Lc Lf M : ℕ}
    (haw : max (L.aMax * Lf) (mixedWMin L) ≤ w)
    (hfit : Fits w (M + (mixedBankSpec L).extraWords Lc Lf)) :
    (mixedBankSpec L).w₀ ≤ w ∧
      (∀ t, ((mixedBankSpec L).prog t).length ≤ 2 ^ w) ∧
      ((mixedBankSpec L).bank M w Lc Lf).Ok w ∧ Fits w w := by
  let B := mixedBankSpec L
  obtain ⟨_, hw0, _, hprog_all⟩ := mixedWMin_bounds L ((le_max_right _ _).trans haw)
  have hcap_all : ∀ t, B.cMax * (B.cap Lc Lf t + 1) ≤ w := fun t =>
    (B.cMax_mul_cap_add_one_lt_of_fits_scr (by grind [Fits]) t).le
  exact ⟨hw0, hprog_all, B.bank_ok M w Lc Lf (by grind [Fits]) hcap_all, Nat.lt_two_pow_self⟩

end Cslib.WordRAM.FourRussians
