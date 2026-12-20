/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.LinearAlgebra.BoundedRealCertificate
import CslibFrontier.Algorithms.LinearAlgebra.BoxGainCertificate
import CslibFrontier.Algorithms.LinearAlgebra.CascadeInstability
import CslibFrontier.Algorithms.LinearAlgebra.LyapunovCertificate
import CslibFrontier.Foundations.Analysis.ODE.AcyclicStability

/-!
# Bounded-real, box-gain, and cascade-instability LTI certificate tests

Consolidated kernel-checked positive and negative certificate tests for `RatLTI` bounded-real,
box-gain, and cascade-instability checkers.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Merged.BoundedRealCertificate

namespace CslibFrontierTests.BoundedRealCertificate

open Complex Matrix Cslib.LinearAlgebra

/-! ### Operator norm against entry bounds -/

/-- `ẋ = -x + B u`, `y = x` with `B = [[1, -1], [1, 1]]`. -/
def rot : RatLTI 2 2 2 :=
  ⟨[[-1, 0], [0, -1]], [[1, -1], [1, 1]], [[1, 0], [0, 1]], [[0, 0], [0, 0]]⟩

/-- `P = I`, its Lyapunov certificate, and the tight witness for the negated bounded-real matrix
`[[I, -B], [-Bᵀ, 2 I]]`, whose `LDLᵀ` diagonal is `(1, 1, 0, 0)`. -/
def rotCert : BoundedRealCert where
  stableP := [[1, 0], [0, 1]]
  stable := ⟨⟨[[1], [0, 1]], [1, 1]⟩, ⟨[[1], [0, 1]], [2, 2]⟩⟩
  P := [[1, 0], [0, 1]]
  storage := ⟨[[1], [0, 1]], [1, 1]⟩
  lmi := ⟨[[1], [0, 1], [-1, -1, 1], [1, -1, 0, 1]], [1, 1, 0, 0]⟩

theorem rot_check : rotCert.check rot 2 = true := by decide +kernel

open scoped Matrix.Norms.L2Operator in
/-- **`‖H‖∞ ≤ √2`** in the `ℓ²` operator norm. -/
example (ω : ℝ) : ‖rot.toSystem.transferFunction (ω * I)‖ ≤ Real.sqrt 2 := by
  simpa using BoundedRealCert.norm_transferFunction_le rot_check ω

/-- Every entry is bounded by `1` on the whole axis, and attains `1` at `ω = 0`. -/
example : rot.gainLe 0 0 ⟨0, none⟩ 1 = true ∧ rot.gainLe 0 1 ⟨0, none⟩ 1 = true ∧
    rot.gainLe 1 0 ⟨0, none⟩ 1 = true ∧ rot.gainLe 1 1 ⟨0, none⟩ 1 = true := by
  decide +kernel

example : rot.sqGainAt 0 1 0 = 1 := by decide +kernel

/-- Driving the first input alone at `ω = 0`: `‖H(0) e₀‖² = 2 > 199/100`. -/
def rotWitness : GainWitness := ⟨0, [1], []⟩

theorem rot_witness : rotWitness.check rot (199 / 100) = true := by decide +kernel

/-- The bound `√2` is tight: no certificate exists for `γ² = 199/100`. -/
example (c : BoundedRealCert) : c.check rot (199 / 100) = false :=
  rotWitness.check_eq_false rot_witness c

open scoped Matrix.Norms.L2Operator in
example : ((199 / 100 : ℚ) : ℝ) < ‖rot.toSystem.transferFunction (((0 : ℚ) : ℝ) * I)‖ ^ 2 :=
  rotWitness.lt_sq_norm_transferFunction rot_witness

/-- **A nonsymmetric storage matrix.** For `P = [[1, 2], [0, 1]]` the recomputed rows of
`-M = [[2 P - I, -P B], [-Bᵀ P, 2 I]]` have the lower-left block `-Bᵀ P = [[-1, -3], [1, 1]]`, as
in `Cslib.ForMathlib.LTISystem.boundedRealMatrix`, and not `-(P B)ᵀ = [[-3, -1], [-1, -1]]`. -/
example : rot.boundedRealRows [[1, 2], [0, 1]] 2 =
    [[1, 4, -3, -1], [0, 1, -1, -1], [-1, -3, 2, 0], [1, 1, 0, 2]] := by
  decide +kernel

/-! ### A combined excitation -/

/-- `ẋ = -x + B u`, `y = x` with `B = [[1, 1], [1, 1]]`. -/
def ones : RatLTI 2 2 2 :=
  ⟨[[-1, 0], [0, -1]], [[1, 1], [1, 1]], [[1, 0], [0, 1]], [[0, 0], [0, 0]]⟩

/-- Both inputs in phase at `ω = 0`. -/
def onesWitness : GainWitness := ⟨0, [1, 1], []⟩

theorem ones_witness : onesWitness.check ones 3 = true := by decide +kernel

/-- No single input refutes `γ² = 3` at `ω = 0`, nor do the antiphase and quadrature inputs. -/
example : (GainWitness.single 0 0).check ones 3 = false ∧
    (GainWitness.single 0 1).check ones 3 = false ∧
    (⟨0, [1, -1], []⟩ : GainWitness).check ones 3 = false ∧
    (⟨0, [1, 0], [0, 1]⟩ : GainWitness).check ones 3 = false := by
  decide +kernel

/-- The combined input exceeds the bound: `3 ‖v‖² < ‖H(0) v‖²` for `v = (1, 1)`. -/
example : ((3 : ℚ) : ℝ) * ‖WithLp.toLp 2 (onesWitness.vec 2)‖ ^ 2 <
    ‖WithLp.toLp 2 (ones.toSystem.transferFunction (((0 : ℚ) : ℝ) * I) *ᵥ
      onesWitness.vec 2)‖ ^ 2 :=
  (onesWitness.lt_sq_norm_transferFunction_mulVec ones_witness).2

/-! ### SISO witnesses lift -/

theorem rot_entry_violated : rot.gainLeVerdict 0 0 ⟨0, some 1⟩ (99 / 100) = .violated 0 := by
  decide +kernel

example : (GainWitness.single 0 ((0 : Fin 2) : ℕ)).check rot (99 / 100) = true :=
  GainWitness.check_single_of_gainLeVerdict rot_entry_violated

/-! ### Small gain -/

/-- `1 / (s + 1)`. -/
def g₁ : RatLTI 1 1 1 := ⟨[[-1]], [[1]], [[1]], [[0]]⟩

/-- `2 / (s + 3)`. -/
def g₂ : RatLTI 1 1 1 := ⟨[[-3]], [[2]], [[1]], [[0]]⟩

/-- `|g₁| ≤ 1`, with `P = 1` and the negated matrix `[[1, -1], [-1, 1]]`. -/
def c₁ : BoundedRealCert :=
  ⟨[[1]], ⟨⟨[[1]], [1]⟩, ⟨[[1]], [2]⟩⟩, [[1]], ⟨[[1]], [1]⟩, ⟨[[1], [-1, 1]], [1, 0]⟩⟩

/-- `|g₂|² ≤ 4/9`, with `P = 1/3` and the negated matrix `[[1, -2/3], [-2/3, 4/9]]`. -/
def c₂ : BoundedRealCert :=
  ⟨[[1]], ⟨⟨[[1]], [1]⟩, ⟨[[1]], [6]⟩⟩, [[(1 / 3 : ℚ)]], ⟨[[1]], [(1 / 3 : ℚ)]⟩,
    ⟨[[1], [(-2 / 3 : ℚ), 1]], [1, 0]⟩⟩

theorem g₁_check : c₁.check g₁ 1 = true := by decide +kernel
theorem g₂_check : c₂.check g₂ (4 / 9) = true := by decide +kernel
theorem g₁_wf : g₁.check = true := by decide +kernel

/-- **The loop with gain `σ = -7/5` is internally stable**, by small gain:
`σ² γ₁² γ₂² = 196/225 < 1`. -/
example : Cslib.ForMathlib.Matrix.IsHurwitz (Cslib.ForMathlib.LTISystem.feedback g₁.toSystem
    g₂.toSystem (-7 / 5 : ℚ)
    (Cslib.ForMathlib.LTISystem.wellPosed_of_D_eq_zero _ _ (g₁.toSystem_D g₁_wf))).A := by
  refine BoundedRealCert.feedback_isHurwitz g₁_check g₂_check (by norm_num) _

end CslibFrontierTests.BoundedRealCertificate

end CslibFrontierTests.Merged.BoundedRealCertificate

namespace CslibFrontierTests.Merged.BoxGainCertificate

namespace CslibFrontierTests.BoxGainCertificate

open Polynomial Complex Cslib.LinearAlgebra.BoxGain

/-- The constant `X = 2`. -/
def X2 : ParPoly := [⟨[], [2]⟩]

/-- The empty `Y`. -/
def Y0 : ParPoly := []

/-- The box `t ∈ [0, 1]` with no variables. -/
def box1 : BoxSpec where
  m := 1
  at0 := [0]
  at1 := [1]
  vars := []

/-- One weight for the term of `X`, none for `Y`. -/
def W1 : List Weights := [⟨[1], []⟩]

/-- The piece `[0, ∞)` with `λ = κ = 1/4`, `μ = β = κ' = 1`, the slack `eps` and the modes
`modes`. -/
def piece (eps : List ℚ) (modes : List Mode) : PieceCert where
  lo := 0
  hi := none
  ref := 0
  lam := [1 / 4]
  mu := [1]
  beta := [1]
  kap := [1 / 4]
  kapY := [1]
  eps := eps
  mode := modes

/-- The split box: `nonpos` on `[0, 1/2]`, `apriori` on `[1/2, 1]`. -/
def splitTree : BoxTree (List PieceCert) :=
  .split 0 (1 / 2) (.leaf [piece [] [.nonpos]]) (.leaf [piece [] [.apriori]])

/-- **The split check**, through the modes `nonpos` and `apriori`. -/
theorem split_check : boxCheck box1 X2 Y0 1 0 W1 splitTree = true := by decide +kernel

/-- The bound that `split_check` certifies. -/
theorem split_sound {t : ℕ → ℝ} (ht : ∀ i < box1.m, 0 ≤ t i ∧ t i ≤ 1) (ω : ℝ) :
    ((1 : ℚ) : ℝ) * normSq (Y0.eval (box1.val t) ((ω : ℂ) * I)) <
      normSq (X2.eval (box1.val t) ((ω : ℂ) * I)) :=
  boxCheck_sound split_check ht (by push_cast; positivity)

/-- **A missing mode is `lowerBound`**, whose sign check `Ch + ε C₀ = -1 + 1 = 0` is the zero
polynomial, which `nonnegOn` rejects. -/
theorem missing_mode_rejected :
    boxCheck box1 X2 Y0 1 0 W1 (.leaf [piece [1 / 4] []]) = false := by decide +kernel

/-- The same cell in mode `nonpos` is accepted without a split. -/
theorem nonpos_accepted :
    boxCheck box1 X2 Y0 1 0 W1 (.leaf [piece [] [.nonpos]]) = true := by decide +kernel

/-- `coversFrom` stops at the first unbounded piece: a tail after it is not inspected. -/
theorem coversFrom_tail :
    coversFrom 0 [piece [] [.nonpos], { piece [] [.nonpos] with lo := 5 }] = true := by
  decide +kernel

/-- A variable index beyond `vars` reads as the coordinate `0` with shift `0`. -/
theorem val_undeclared (t : ℕ → ℝ) : box1.val t 3 = t 0 := by
  simp [BoxSpec.val, box1]

/-- A coordinate beyond `at0` and `at1` has both endpoints `0`. -/
theorem val_missing_endpoints (t : ℕ → ℝ) :
    BoxSpec.val { box1 with vars := [⟨1, 0⟩] } t 0 = 0 := by
  simp [BoxSpec.val, box1]

end CslibFrontierTests.BoxGainCertificate

end CslibFrontierTests.Merged.BoxGainCertificate

namespace CslibFrontierTests.Merged.CascadeInstability

namespace CslibFrontierTests.CascadeInstability

open Filter Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

/-- The stable lag `ẋ = -x + u`, `y = x`. -/
def lag : RatLTI 1 1 1 := ⟨[[-1]], [[1]], [[1]], [[0]]⟩

/-- The negative-resistance oscillator `A = !![0, 1; -1, 1]`, driven in its second state, with
output `x₁`. -/
def osc : RatLTI 2 1 1 := ⟨[[0, 1], [-1, 1]], [[0], [1]], [[1, 0]], [[0]]⟩

/-- The oscillator's `P`, negative definite. -/
def Posc : List (List ℚ) := [[-38/13, 16/13], [16/13, -30/13]]

/-- Rate `1/4`, `x₀ = (1, 0)` of energy `-38/13`, residual `1`. -/
def certOsc : InstabilityCert := ⟨1/4, [1, 0], ⟨[[1], [0, 1]], [1, 1]⟩⟩

theorem certOsc_ok : certOsc.check 2 osc.A Posc = true := by decide +kernel

/-! ### The oscillator upstream -/

/-- **The padded certificate is accepted for the cascade**, by the padding theorem. -/
theorem padded_ok :
    (certOsc.padUpstream 2 1).check 3 (osc.series lag).A
      (InstabilityCert.padUpstreamRows 2 1 Posc) = true :=
  InstabilityCert.check_padUpstream lag certOsc_ok

/-- **The cascade's model has an unbounded trajectory**, from the padded certificate. -/
theorem upstream_unbounded :
    Tendsto (fun t : ℝ => ‖WithLp.toLp 2 (NormedSpace.exp
      (t • (ofLists 3 3 (osc.series lag).A).map ((↑) : ℚ → ℝ)) *ᵥ
        (fun i => ((ofList 3 (certOsc.padUpstream 2 1).x₀ i : ℚ) : ℝ)))‖) atTop atTop :=
  InstabilityCert.tendsto_norm_of_check padded_ok
    (by norm_num [certOsc, InstabilityCert.padUpstream])

/-! ### The oscillator downstream -/

/-- **The cascade is not Lyapunov stable**, from the oscillator's certificate alone. -/
theorem downstream_not_isLyapunovStable :
    ¬(toEuclideanCLM (𝕜 := ℝ)
      (Cslib.ForMathlib.LTISystem.series lag.toSystem osc.toSystem).A).IsLyapunovStable :=
  fun hs =>
  InstabilityCert.not_isLyapunovStable_of_check certOsc_ok (by norm_num [certOsc])
    (Cslib.ForMathlib.LTISystem.isLyapunovStable_of_series hs).2

/-- **The oscillator's growth bound holds for the cascade** from `(0, x₀)`. -/
theorem downstream_growth {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (-((fun i => ((ofList 2 certOsc.x₀ i : ℚ) : ℝ)) ⬝ᵥ
        (ofLists 2 2 Posc).map ((↑) : ℚ → ℝ) *ᵥ (fun i => ((ofList 2 certOsc.x₀ i : ℚ) : ℝ))) /
        ‖toEuclideanCLM (𝕜 := ℝ) ((ofLists 2 2 Posc).map ((↑) : ℚ → ℝ))‖) *
        Real.exp (certOsc.rate * t) ≤
      ‖WithLp.toLp 2 (NormedSpace.exp
        (t • (Cslib.ForMathlib.LTISystem.series lag.toSystem osc.toSystem).A) *ᵥ
        Sum.elim 0 (fun i => ((ofList 2 certOsc.x₀ i : ℚ) : ℝ)))‖ :=
  InstabilityCert.sqrt_mul_exp_le_norm_series_right lag certOsc_ok ht

/-- The rows of `diag(0, P)` for the cascade with the oscillator downstream. -/
def PdiagDown : List (List ℚ) := [[0, 0, 0], [0, -38/13, 16/13], [0, 16/13, -30/13]]

/-- The cascade's state matrix is `[[-1, 0, 0], [0, 0, 1], [1, -1, 1]]`: the coupling is
`K = (0, 1)ᵀ`. -/
example : (lag.series osc).A = [[-1, 0, 0], [0, 0, 1], [1, -1, 1]] := by
  decide +kernel

/-- **Padding the downstream certificate fails**: no certificate of rate `1/4` is accepted for
the cascade with `diag(0, P)`, because the residual form is `-47/13` at `(1, 0, -1)`. -/
theorem downstream_padding_rejected :
    ¬∃ c : InstabilityCert, c.rate = 1/4 ∧ c.check 3 (lag.series osc).A PdiagDown = true :=
  InstabilityCert.not_exists_check_of_quadForm_neg (v := [1, 0, -1]) (by decide +kernel)

/-- The residual form at the rejection witness is exactly `-47/13`. -/
example : quadForm 3 (lyapunovResidual 3 (shiftRows 3 (1/4) (lag.series osc).A) PdiagDown)
    [1, 0, -1] = -47/13 := by decide +kernel

end CslibFrontierTests.CascadeInstability

end CslibFrontierTests.Merged.CascadeInstability
