/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.NIH.Protocol
import CslibFrontier.Computability.Communication.NOF.Protocol
import CslibFrontier.Computability.Communication.NOF.WeaklyUnboundedGIP
public import CslibFrontier.Computability.Communication.ViewProtocol.Discrepancy
import CslibFrontier.Computability.Communication.ViewProtocol.TwoParty
import CslibFrontier.Computability.Communication.WeaklyUnbounded
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Regression tests for `Cslib.Communication.ViewProtocol` across four distinct observation maps:

1. **Number-in-hand (NIH)** (`NIH.view`): concrete execution/depth/leafCount checks,
   `NIH.discrepancy_method`, and Yao averaging (`ViewProtocol.exists_det_protocol_adv_ge`).
2. **Number-on-forehead (NOF)** (`NOF.view`): unified `ViewProtocol` concrete execution, depth,
   and leaf count.
3. **Two-party bridge** (`TwoPartyView` / `Protocol.viewProtocolEquiv`): round-trip equivalence
   and concrete execution/depth/leafCount checks.
4. **Custom hypergraph / subset view** (`pathView` on 4 bits with 3 players observing overlapping
   pairs `{0,1}`, `{1,2}`, `{2,3}` — neither NIH nor NOF): positive and negative `IsViewCylinder`
   witnesses, exact protocol upper and lower bounds, a sharp non-trivial `(1, 1 / 4)`
   `ViewProtocol.Corrupted` witness (`δ = 1 / 4 < 1 / 2`) exercising
   `Corrupted.mul_sub_distributionalError_le` and `Corrupted.mul_sub_le_of_ecomplexityFun_le`, and
   `IsEmpty ι` boundary checks.
5. **Unified weakly-unbounded-error complexity (`PP^{cc}`)**: concrete zero-error deterministic
   witnesses of depths `0`, `1`, and `2` confirming `PublicCoin.ppComplexityFun` pays exact depth
   `c` (not `c + 1`) and agrees across two-party, `ViewProtocol`, and two-player NOF views.
-/

open Cslib Cslib.Communication Finset Probability

namespace ViewProtocolTests

/-! ### 1. Number-in-hand (NIH) view instantiation -/

section NIHTests

/-- Three-player NIH protocol computing `x 0 ^^ x 1 ^^ x 2` via `ViewProtocol.sendEach`. -/
private def nihXor3 : ViewProtocol (fun _ : Fin 3 => Bool) Bool :=
  ViewProtocol.sendEach 3 id (fun _ b => b) fun bits => .output (bits 0 ^^ bits 1 ^^ bits 2)

example : nihXor3.run NIH.view ![true, false, true] = false := rfl
example : nihXor3.run NIH.view ![true, true, true] = true := rfl

example : nihXor3.depth ≤ 3 :=
  (ViewProtocol.depth_sendEach_le (d := 0) fun _ => le_rfl).trans (by decide)

example : nihXor3.leafCount = 8 := rfl

/-- `NIH.discrepancy_method` and `ViewProtocol.exists_det_protocol_adv_ge` instantiate cleanly on
distributions over `Fin 3 → Bool`. -/
example (D₁ D₀ : PMF (Fin 3 → Bool)) (μ : ViewProtocol.PublicCoin (fun _ : Fin 3 => Bool) Bool)
    (hcost : μ.depth ≤ (3 : ℕ)) :
    ∃ p : ViewProtocol (fun _ : Fin 3 => Bool) Bool,
      p.depth ≤ 3 ∧
        ViewProtocol.randAdv NIH.view D₁ D₀ μ ≤
          (1 / 2 : ℝ) * ∑ ℓ : Fin p.leafCount,
            |(D₁.toOuterMeasure {x | ∀ i, x i ∈ p.leafSide ℓ i}).toReal -
              (D₀.toOuterMeasure {x | ∀ i, x i ∈ p.leafSide ℓ i}).toReal| := by
  obtain ⟨p, hp, hadv⟩ := ViewProtocol.exists_det_protocol_adv_ge NIH.view D₁ D₀ μ hcost
  exact ⟨p, hp, hadv.trans (NIH.discrepancy_method D₁ D₀ p)⟩

end NIHTests

/-! ### 2. Number-on-forehead (NOF) view instantiation -/

section NOFTests

/-- Three-player NOF protocol via `ViewProtocol`: player `0` checks `x 1 == x 2`. -/
private def nofEq12 : NOF.Protocol (fun _ : Fin 3 => Bool) Bool :=
  .speak 0 (fun v => v ⟨1, by decide⟩ == v ⟨2, by decide⟩) (.output false) (.output true)

example : nofEq12.run ![false, true, true] = true := rfl
example : nofEq12.depth = 1 := rfl
example : nofEq12.leafCount = 2 := rfl

end NOFTests

/-! ### 3. Two-party bridge via `Protocol.viewProtocolEquiv` -/

section TwoPartyTests

/-- Two-party equality protocol on `Bool × Bool`. -/
private def twoPartyEq : Protocol Bool Bool Bool :=
  .alice id
    (.bob (fun y => !y) (.output false) (.output true))
    (.bob id (.output false) (.output true))

example : Protocol.ofViewProtocol twoPartyEq.toViewProtocol = twoPartyEq :=
  (Protocol.viewProtocolEquiv Bool Bool Bool).left_inv twoPartyEq

example (x y : Bool) : twoPartyEq.toViewProtocol.run twoPartyView (x, y) = (x == y) := by
  cases x <;> cases y <;> rfl

example : twoPartyEq.toViewProtocol.depth = 2 := rfl
example : twoPartyEq.toViewProtocol.leafCount = 4 := rfl

end TwoPartyTests

/-! ### 4. Custom hypergraph / subset view (path hypergraph on 4 bits) -/

section HypergraphTests

/-- Three players observe overlapping 2-element subsets of a 4-bit input `ω : Fin 4 → Bool`:
player `0` sees `(ω 0, ω 1)`, player `1` sees `(ω 1, ω 2)`, player `2` sees `(ω 2, ω 3)`.
This observation model is neither NIH (views overlap) nor NOF (each player misses two bits). -/
public def pathView (i : Fin 3) (ω : Fin 4 → Bool) : Bool × Bool :=
  match i with
  | ⟨0, _⟩ => (ω 0, ω 1)
  | ⟨1, _⟩ => (ω 1, ω 2)
  | ⟨2, _⟩ => (ω 2, ω 3)

/-- Two-bit protocol computing the 4-bit parity `ω 0 ^^ ω 1 ^^ ω 2 ^^ ω 3` under `pathView`:
player `0` broadcasts `ω 0 ^^ ω 1`, then player `2` broadcasts the full parity. -/
private def pathParity : ViewProtocol (fun _ : Fin 3 => Bool × Bool) Bool :=
  .speak 0 (fun v => v.1 ^^ v.2)
    (.speak 2 (fun v => v.1 ^^ v.2) (.output false) (.output true))
    (.speak 2 (fun v => !(v.1 ^^ v.2)) (.output false) (.output true))

private theorem run_pathParity (ω : Fin 4 → Bool) :
    pathParity.run pathView ω = (ω 0 ^^ ω 1 ^^ ω 2 ^^ ω 3) := by
  simp only [pathParity, pathView, ViewProtocol.run_speak, ViewProtocol.run_output]
  cases ω 0 <;> cases ω 1 <;> cases ω 2 <;> cases ω 3 <;> rfl

example : pathParity.depth = 2 := rfl
example : pathParity.leafCount = 4 := rfl

example : ViewProtocol.ecomplexityFun pathView (fun ω => ω 0 ^^ ω 1 ^^ ω 2 ^^ ω 3) ≤ 2 :=
  ViewProtocol.ecomplexityFun_le_iff.mpr ⟨pathParity, funext run_pathParity, le_rfl⟩

/-- Positive `IsViewCylinder` witness for `pathView`: `{ω | ω 0 = ω 1 ∧ ω 2 = ω 3}` is a view
cylinder since player `0` tests `ω 0 == ω 1` and player `2` tests `ω 2 == ω 3`. -/
example : ViewProtocol.IsViewCylinder pathView {ω : Fin 4 → Bool | ω 0 = ω 1 ∧ ω 2 = ω 3} := by
  refine ViewProtocol.isViewCylinder_iff.mpr
    ⟨fun i v => match i with
      | ⟨0, _⟩ => v.1 == v.2
      | ⟨1, _⟩ => true
      | ⟨2, _⟩ => v.1 == v.2, ?_⟩
  ext ω
  simp only [Set.mem_ofPred_eq, ViewProtocol.mem_viewCylinder]
  constructor
  · rintro ⟨h01, h23⟩ i
    fin_cases i <;> simp [pathView, h01, h23]
  · intro h
    exact ⟨by simpa [pathView] using h 0, by simpa [pathView] using h 2⟩

/-- Negative `IsViewCylinder` witness for `pathView`: `{ω | ω 0 = ω 3}` is NOT a view cylinder
because `(true, false, false, false)` shares every player's view with one of
`(false, false, false, false)` or `(true, false, false, true)`. -/
example : ¬ViewProtocol.IsViewCylinder pathView {ω : Fin 4 → Bool | ω 0 = ω 3} := by
  intro hC
  obtain ⟨S, hS⟩ := hC
  have mem (ω : Fin 4 → Bool) : ω 0 = ω 3 ↔ ∀ i, pathView i ω ∈ S i := Set.ext_iff.mp hS ω
  have h0000 := (mem ![false, false, false, false]).mp rfl
  have h1001 := (mem ![true, false, false, true]).mp rfl
  have h1000 : ∀ i : Fin 3, pathView i ![true, false, false, false] ∈ S i := by
    intro i
    fin_cases i
    · exact h1001 0
    · exact h0000 1
    · exact h0000 2
  exact absurd ((mem ![true, false, false, false]).mpr h1000) (by decide)

/-- Non-trivial lower bound on `pathView`: `ω 0 ^^ ω 3` requires at least 1 bit. -/
example : 1 ≤ ViewProtocol.ecomplexityFun pathView (fun ω => ω 0 ^^ ω 3) := by
  refine ViewProtocol.le_ecomplexityFun_iff.mpr fun p hp => ?_
  cases p with
  | output z =>
    have h0 := congrFun hp ![false, false, false, false]
    have h1 := congrFun hp ![true, false, false, false]
    simp only [ViewProtocol.run_output] at h0 h1
    exact absurd (h0.symm.trans h1) (by decide)
  | speak _ _ _ _ => simp

/-- Signed parity imbalance on a fixed `(ω 1, ω 2)` fiber of a `pathView` cylinder: at most `1`
across all `(ω 0, ω 3) ∈ Bool × Bool`. -/
private def pathFiberImbalance (a₀ a₁ m c₀ c₁ b₁ b₂ : Bool) : ℤ :=
  ∑ b₀ : Bool, ∑ b₃ : Bool,
    if (cond b₀ a₁ a₀) && m && (cond b₃ c₁ c₀) then
      if (b₀ ^^ b₁ ^^ b₂ ^^ b₃) = true then 1 else -1
    else 0

private theorem pathFiberImbalance_le_one :
    ∀ a₀ a₁ m c₀ c₁ b₁ b₂ : Bool, pathFiberImbalance a₀ a₁ m c₀ c₁ b₁ b₂ ≤ 1 := by
  decide

private def splitFin4Equiv : (Bool × Bool) × (Bool × Bool) ≃ (Fin 4 → Bool) where
  toFun
    | ((b₁, b₂), (b₀, b₃)) => ![b₀, b₁, b₂, b₃]
  invFun ω := ((ω 1, ω 2), (ω 0, ω 3))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv ω := funext fun i => by fin_cases i <;> rfl

/-- Sharp non-trivial `ViewProtocol.Corrupted` witness on `pathView`: under the uniform
distribution, 4-bit parity is `(1, 1 / 4)`-corrupted on `true` (`δ = 1 / 4 < 1 / 2`), which
exercises `Corrupted.mul_sub_distributionalError_le` on `pathParity` and rules out any zero-bit
zero-error public-coin protocol via `Corrupted.mul_sub_le_of_ecomplexityFun_le`. -/
example :
    let ν := PMF.uniformOfFintype (Fin 4 → Bool)
    let f : (Fin 4 → Bool) → Bool := fun ω => ω 0 ^^ ω 1 ^^ ω 2 ^^ ω 3
    ViewProtocol.Corrupted pathView ν f true 1 (1 / 4) ∧
      1 * ((ν.toOuterMeasure {ω | f ω = true}).toReal -
          pathParity.distributionalError pathView ν (fun ω b => f ω = b)) ≤
        pathParity.distributionalError pathView ν (fun ω b => f ω = b) +
          2 ^ pathParity.depth * (1 / 4) ∧
      ¬ViewProtocol.PublicCoin.ecomplexityFun pathView 0 f ≤ (0 : ℕ) := by
  intro ν f
  have hν_val (ω : Fin 4 → Bool) : (ν ω).toReal = (16 : ℝ)⁻¹ := by
    simp [ν, PMF.uniformOfFintype_apply]
  have hcorr : ViewProtocol.Corrupted pathView ν f true 1 (1 / 4) := by
    intro φ
    have hdiff :
        (∑ ω with ω ∈ ViewProtocol.viewCylinder pathView φ,
            if f ω = true then (ν ω).toReal else 0) -
          (∑ ω with ω ∈ ViewProtocol.viewCylinder pathView φ,
            if f ω = true then 0 else (ν ω).toReal) ≤ 1 / 4 := by
      have hterm :
          (∑ ω with ω ∈ ViewProtocol.viewCylinder pathView φ,
              if f ω = true then (ν ω).toReal else 0) -
            (∑ ω with ω ∈ ViewProtocol.viewCylinder pathView φ,
              if f ω = true then 0 else (ν ω).toReal) =
            (16 : ℝ)⁻¹ * ∑ ω : Fin 4 → Bool,
              if ω ∈ ViewProtocol.viewCylinder pathView φ then
                if f ω = true then (1 : ℝ) else -1
              else 0 := by
        simp only [sum_filter, ← sum_sub_distrib, mul_sum, hν_val]
        refine sum_congr rfl fun ω _ => ?_
        by_cases hmem : ω ∈ ViewProtocol.viewCylinder pathView φ <;>
          by_cases hf : f ω = true <;> simp [hmem, hf]
      rw [hterm]
      have hsum_le :
          (∑ ω : Fin 4 → Bool,
            if ω ∈ ViewProtocol.viewCylinder pathView φ then
              if f ω = true then (1 : ℝ) else -1
            else 0) ≤ 4 := by
        rw [← Fintype.sum_equiv splitFin4Equiv _ _ fun _ => rfl, Fintype.sum_prod_type]
        calc ∑ p : Bool × Bool, ∑ q : Bool × Bool,
                (if splitFin4Equiv (p, q) ∈ ViewProtocol.viewCylinder pathView φ then
                  if f (splitFin4Equiv (p, q)) = true then (1 : ℝ) else -1
                else 0)
            ≤ ∑ _p : Bool × Bool, (1 : ℝ) := by
              refine sum_le_sum fun ⟨b₁, b₂⟩ _ => ?_
              have hcast :
                  (∑ q : Bool × Bool,
                    if splitFin4Equiv ((b₁, b₂), q) ∈ ViewProtocol.viewCylinder pathView φ then
                      if f (splitFin4Equiv ((b₁, b₂), q)) = true then (1 : ℝ) else -1
                    else 0) =
                  (pathFiberImbalance (φ 0 (false, b₁)) (φ 0 (true, b₁)) (φ 1 (b₁, b₂))
                    (φ 2 (b₂, false)) (φ 2 (b₂, true)) b₁ b₂ : ℝ) := by
                rw [Fintype.sum_prod_type, pathFiberImbalance]
                push_cast
                refine sum_congr rfl fun b₀ _ => sum_congr rfl fun b₃ _ => ?_
                have hmem :
                    splitFin4Equiv ((b₁, b₂), (b₀, b₃)) ∈ ViewProtocol.viewCylinder pathView φ ↔
                      ((cond b₀ (φ 0 (true, b₁)) (φ 0 (false, b₁)) && φ 1 (b₁, b₂) &&
                        cond b₃ (φ 2 (b₂, true)) (φ 2 (b₂, false))) = true) := by
                  simp only [ViewProtocol.mem_viewCylinder, Fin.forall_fin_succ,
                    Fin.isValue, IsEmpty.forall_iff, and_true, pathView, splitFin4Equiv,
                    Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
                    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
                    Bool.and_eq_true]
                  cases b₀ <;> cases b₃ <;> simp [and_assoc]
                have hf_eq : f (splitFin4Equiv ((b₁, b₂), (b₀, b₃))) = (b₀ ^^ b₁ ^^ b₂ ^^ b₃) :=
                  rfl
                rw [hf_eq, if_congr hmem rfl rfl]
              rw [hcast]
              exact_mod_cast pathFiberImbalance_le_one ..
          _ = 4 := by norm_num
      linarith
    linarith
  refine ⟨hcorr, hcorr.mul_sub_distributionalError_le zero_le_one pathParity, fun h0 => ?_⟩
  have hbound := hcorr.mul_sub_le_of_ecomplexityFun_le zero_le_one h0
  have hmass : (ν.toOuterMeasure {ω | f ω = true}).toReal = 1 / 2 := by
    rw [Probability.PMF.toOuterMeasure_apply_toReal]
    have hcount : (#(univ.filter fun ω : Fin 4 → Bool => f ω = true) : ℕ) = 8 := by decide
    simp only [Set.mem_ofPred_eq, hν_val, ← sum_filter, sum_const, nsmul_eq_mul, hcount]
    norm_num
  rw [hmass] at hbound
  norm_num at hbound

/-- Boundary witness with `IsEmpty ι`: every protocol has 1 leaf and constant functions have
discrepancy `1`. -/
example (p : ViewProtocol (fun _ : Empty => Bool) Bool) : p.leafCount = 1 :=
  p.leafCount_eq_one_of_isEmpty

example (ν : PMF Bool) :
    ViewProtocol.discrepancy (V := fun _ : Empty => Bool)
      (fun i : Empty => i.elim) ν (fun _ => false) = 1 := by
  refine le_antisymm ViewProtocol.discrepancy_le_one ?_
  have h := ViewProtocol.abs_sum_le_discrepancy (V := fun _ : Empty => Bool)
    (fun i : Empty => i.elim) ν (fun _ => false) fun _ _ => true
  simp only [ViewProtocol.viewCylinder, Set.mem_ofPred_eq, IsEmpty.forall_iff, filter_true,
    BitString.signVal_false, mul_one, PMF.sum_toReal, abs_one] at h
  exact h

end HypergraphTests

/-! ### 5. Unified weakly-unbounded-error complexity (`PP^{cc}`) -/

section WeaklyUnboundedTests

open scoped ENNReal

/-- Zero-error depth-`0` witness: a constant two-party Boolean function has `PP^{cc}` cost `0`
(not `1`), agreeing with `ViewProtocol.PublicCoin.ppComplexityFun` at `twoPartyView`. -/
example :
    PublicCoin.ppComplexityFun (fun (_ _ : Bool) => false) = 0 ∧
      PublicCoin.ppComplexityFun (fun (_ _ : Bool) => false) =
        ViewProtocol.PublicCoin.ppComplexityFun twoPartyView (fun _ : Bool × Bool => false) :=
  ⟨PublicCoin.ppComplexityFun_const false, rfl⟩

/-- Concrete depth-`1` deterministic protocol returning Alice's bit. -/
private def aliceBit : Protocol Bool Bool Bool :=
  .alice id (.output false) (.output true)

/-- Zero-error depth-`1` witness: `fun x _ : Bool => x` has exact deterministic depth `1` and
exact `PublicCoin.ppComplexityFun = 1` (paying `c = 1`, not `c + 1 = 2`), agreeing between
two-party and `ViewProtocol`. -/
example :
    Protocol.ecomplexityFun (fun (x _ : Bool) => x) = 1 ∧
      PublicCoin.ppComplexityFun (fun (x _ : Bool) => x) = 1 ∧
      PublicCoin.ppComplexityFun (fun (x _ : Bool) => x) =
        ViewProtocol.PublicCoin.ppComplexityFun twoPartyView (fun q : Bool × Bool => q.1) := by
  have hrun : aliceBit.run = fun (x _ : Bool) => x := by
    funext x y; cases x <;> rfl
  have hpp_le : PublicCoin.ppComplexityFun (fun (x _ : Bool) => x) ≤ 1 := by
    simpa [aliceBit] using PublicCoin.ppComplexityFun_le_depth hrun
  have hpp_ge : (1 : ℝ≥0∞) ≤ PublicCoin.ppComplexityFun (fun (x _ : Bool) => x) := by
    rw [PublicCoin.le_ppComplexityFun_iff]
    intro c γ μ hγ hγ1 hc hsol
    have hc1 : 1 ≤ c := by
      by_contra hlt
      have hc0 : c = 0 := by omega
      subst hc0
      obtain ⟨p, hp_mem, hp_err⟩ := hsol.exists_distributionalError_le
        (PMF.uniformOfFintype (Bool × Bool)) fun _ _ => ⟨trivial, trivial⟩
      have hp_depth : p.depth = 0 := by
        have hle : (p.depth : ℕ∞) ≤ 0 := (PublicCoin.depth_le_depth hp_mem).trans hc
        exact_mod_cast le_antisymm hle bot_le
      cases p with
      | output z =>
        have herr : (Protocol.output z : Protocol Bool Bool Bool).distributionalError
            (PMF.uniformOfFintype (Bool × Bool)) (fun x _ b => x = b) = 1 / 2 := by
          have hval (q : Bool × Bool) :
              (PMF.uniformOfFintype (Bool × Bool) q).toReal = (4 : ℝ)⁻¹ := by
            simp [PMF.uniformOfFintype_apply]
          simp only [Protocol.distributionalError, PMF.errorProb,
            Probability.PMF.toOuterMeasure_apply_toReal, hval, Set.mem_ofPred_eq,
            Protocol.run_output]
          cases z <;> norm_num [Fintype.sum_prod_type]
        linarith
      | alice _ _ _ | bob _ _ _ => simp at hp_depth
    have hlog := ViewProtocol.PublicCoin.logb_inv_two_mul_nonneg hγ hγ1
    have hge_real : (1 : ℝ) ≤ (c : ℝ) + Real.logb 2 (1 / (2 * γ)) := by
      have : (1 : ℝ) ≤ c := Nat.one_le_cast.mpr hc1
      linarith
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hge_real
  have hdet : Protocol.ecomplexityFun (fun (x _ : Bool) => x) = 1 := by
    refine le_antisymm (by simpa [aliceBit] using Protocol.ecomplexityFun_le_depth hrun) ?_
    have hle := hpp_ge.trans (PublicCoin.ppComplexityFun_le_protocol (fun (x _ : Bool) => x))
    exact ENat.toENNReal_le.mp (by simpa using hle)
  exact ⟨hdet, le_antisymm hpp_le hpp_ge, rfl⟩

/-- Every deterministic two-party protocol on `Bool × Bool` of depth at most `1` has uniform
distributional error `1 / 2` against `fun x y => x == y`. -/
private theorem eq_distributionalError_eq_half_of_depth_le_one (p : Protocol Bool Bool Bool)
    (hdp : p.depth ≤ 1) :
    p.distributionalError (PMF.uniformOfFintype (Bool × Bool)) (fun x y b => (x == y) = b) =
      1 / 2 := by
  have hval (q : Bool × Bool) : (PMF.uniformOfFintype (Bool × Bool) q).toReal = (4 : ℝ)⁻¹ := by
    simp [PMF.uniformOfFintype_apply]
  simp only [Protocol.distributionalError, PMF.errorProb,
    Probability.PMF.toOuterMeasure_apply_toReal, hval, Set.mem_ofPred_eq]
  cases p with
  | output z => cases z <;> norm_num [Fintype.sum_prod_type]
  | alice send p₀ p₁ =>
    cases p₀ with
    | output z₀ =>
      cases p₁ with
      | output z₁ =>
        cases hf : send false <;> cases ht : send true <;> cases z₀ <;> cases z₁ <;>
          simp [Fintype.sum_prod_type, hf, ht] <;> norm_num
      | alice _ _ _ | bob _ _ _ => simp at hdp
    | alice _ _ _ | bob _ _ _ => simp at hdp
  | bob send p₀ p₁ =>
    cases p₀ with
    | output z₀ =>
      cases p₁ with
      | output z₁ =>
        cases hf : send false <;> cases ht : send true <;> cases z₀ <;> cases z₁ <;>
          simp [Fintype.sum_prod_type, hf, ht] <;> norm_num
      | alice _ _ _ | bob _ _ _ => simp at hdp
    | alice _ _ _ | bob _ _ _ => simp at hdp

/-- Zero-error depth-`2` witness: 2-bit equality `twoPartyEq` has exact
`PublicCoin.ppComplexityFun = 2` (paying `c = 2`, not `c + 1 = 3`), and agrees between two-party
and `ViewProtocol`. -/
example :
    PublicCoin.ppComplexityFun (fun (x y : Bool) => x == y) = 2 ∧
      PublicCoin.ppComplexityFun (fun (x y : Bool) => x == y) =
        ViewProtocol.PublicCoin.ppComplexityFun twoPartyView
          (fun q : Bool × Bool => q.1 == q.2) := by
  have hrun : twoPartyEq.run = fun (x y : Bool) => x == y := by
    funext x y
    cases x <;> cases y <;> rfl
  have hpp_le : PublicCoin.ppComplexityFun (fun (x y : Bool) => x == y) ≤ 2 := by
    simpa [twoPartyEq] using PublicCoin.ppComplexityFun_le_depth hrun
  have hpp_ge : (2 : ℝ≥0∞) ≤ PublicCoin.ppComplexityFun (fun (x y : Bool) => x == y) := by
    rw [PublicCoin.le_ppComplexityFun_iff]
    intro c γ μ hγ hγ1 hc hsol
    have hc2 : 2 ≤ c := by
      by_contra hlt
      obtain ⟨p, hp_mem, hp_err⟩ := hsol.exists_distributionalError_le
        (PMF.uniformOfFintype (Bool × Bool)) fun _ _ => ⟨trivial, trivial⟩
      have hp_depth : p.depth ≤ 1 := by
        have hnat : p.depth ≤ c := by exact_mod_cast (PublicCoin.depth_le_depth hp_mem).trans hc
        omega
      linarith [eq_distributionalError_eq_half_of_depth_le_one p hp_depth]
    have hlog := ViewProtocol.PublicCoin.logb_inv_two_mul_nonneg hγ hγ1
    have hge_real : (2 : ℝ) ≤ (c : ℝ) + Real.logb 2 (1 / (2 * γ)) := by
      have : (2 : ℝ) ≤ c := by exact_mod_cast hc2
      linarith
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
    rw [h2]
    exact ENNReal.ofReal_le_ofReal hge_real
  exact ⟨le_antisymm hpp_le hpp_ge, rfl⟩

/-- Two-player NOF and two-party `PublicCoin.ppComplexityFun` agree on 2-bit equality via
`ViewProtocol.PublicCoin.ppComplexityFun_equiv`. -/
example :
    NOF.PublicCoin.ppComplexityFun (fun x : Fin 2 → Bool => x 0 == x 1) =
      PublicCoin.ppComplexityFun (fun (x y : Bool) => x == y) := by
  let e : Bool ≃ Fin 2 :=
    { toFun := fun b => if b then 0 else 1
      invFun := fun i => i == 0
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  let h : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun q => ![q.1, q.2]
      invFun := fun x => (x 0, x 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun x => funext fun i => by fin_cases i <;> rfl }
  let g : ∀ b : Bool, TwoPartyView Bool Bool b ≃ NOF.View (fun _ : Fin 2 => Bool) (e b) :=
    fun b => match b with
      | false =>
        { toFun := fun x _ => x.down
          invFun := fun v => ULift.up (v ⟨0, by decide⟩)
          left_inv := fun ⟨_⟩ => rfl
          right_inv := fun v => funext fun ⟨j, hj⟩ => by
            obtain rfl : j = 0 := by fin_cases j <;> first | rfl | exact absurd rfl hj
            rfl }
      | true =>
        { toFun := fun y _ => y.down
          invFun := fun v => ULift.up (v ⟨1, by decide⟩)
          left_inv := fun ⟨_⟩ => rfl
          right_inv := fun v => funext fun ⟨j, hj⟩ => by
            obtain rfl : j = 1 := by fin_cases j <;> first | rfl | exact absurd rfl hj
            rfl }
  have hcomm (b : Bool) (q : Bool × Bool) :
      NOF.view (e b) (h q) = g b (twoPartyView b q) := by
    cases b <;> funext ⟨j, hj⟩
    · obtain rfl : j = 0 := by fin_cases j <;> first | rfl | exact absurd rfl hj
      rfl
    · obtain rfl : j = 1 := by fin_cases j <;> first | rfl | exact absurd rfl hj
      rfl
  exact ViewProtocol.PublicCoin.ppComplexityFun_equiv twoPartyView NOF.view e h g hcomm
    (fun q => q.1 == q.2)

end WeaklyUnboundedTests

end ViewProtocolTests
