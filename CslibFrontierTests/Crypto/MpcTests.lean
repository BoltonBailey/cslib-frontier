/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.AllToAllConcrete
import CslibFrontier.Crypto.Protocols.MPC.BeaverSquaring.Concrete
import CslibFrontier.Crypto.Protocols.MPC.DaBit.Concrete
import CslibFrontier.Crypto.Protocols.MPC.MaliciousGMW.Concrete
import CslibFrontier.Crypto.Protocols.MPC.MaskedOT.Concrete
import CslibFrontier.Crypto.Protocols.MPC.OTCombiner.Concrete
import CslibFrontier.Crypto.Protocols.MPC.ProductRelation.Concrete
import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainComposition.Concrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Uniform
import CslibFrontier.Probability.PMF.Bind
import CslibFrontierTests.Crypto.MaliciousMPC

/-!
# MPC protocol, OT combiner, daBit, Beaver squaring, and malicious security tests

Consolidated concrete checks and non-vacuity refutations for BGW, Beaver triples, broadcast
and all-to-all channels, OT combiners, daBit/edaBit, Beaver squaring, malicious MPC,
malicious GMW hybrid compiler, Yao composition, and OT triples.
-/

set_option linter.privateModule false

/-! ## BGW -/

section BGWSection

namespace CslibFrontierTests.Crypto.BGW

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.BGW
open Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.SecretSharing.Shamir

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Canonical 3-party degree-1 Shamir parameters over `ZMod 5` with nonzero evaluation points
`point i = i.val + 1 ∈ {1, 2, 3}` and threshold `t = 1` (`2 * t = 2 < 3`). -/
def params3 : Params (ZMod 5) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val + 1 : ZMod 5)
  point_injective := by decide
  point_nonzero := by decide

local instance (s : Finset (Fin 3)) : Decidable (authorized params3 s) :=
  inferInstanceAs (Decidable (params3.threshold + 1 ≤ s.card))

/-- Degree-1 randomness `rA = ![2]` for secret `a = 3` (`P_A(X) = 3 + 2X`). -/
def rA : Randomness params3 := ![2]

/-- Degree-1 randomness `rB = ![4]` for secret `b = 4` (`P_B(X) = 4 + 4X`). -/
def rB : Randomness params3 := ![4]

/-- Degree-2 zero-masking randomness `rZ = ![1, 3]` for `bgwMulStep`. -/
def rZ : Fin (2 * params3.threshold) → ZMod 5 := ![1, 3]

/-- Per-party degree-1 resharing randomness for BGW degree reduction. -/
def rSub : Fin 3 → Randomness params3 := ![![1], ![2], ![4]]

/-- Concrete 3-party input vector `![3, 4, 2]` with sum `3 + 4 + 2 = 4 : ZMod 5`. -/
def sampleInputs3 : Fin 3 → ZMod 5 := ![3, 4, 2]

/-! ### 1. Linear homomorphisms and authorized reconstruction -/

/-- Concrete evaluation of `share params3 0 3`: sharing `3` with zero randomness gives
`![3, 3, 3]`. -/
example : (fun i : Fin 3 => share params3 0 3 i) = ![3, 3, 3] := by
  ext i
  rw [share_zero_randomness]
  fin_cases i <;> rfl

/-- Reconstructing `share params3 rA 3` on the 2-party coalition `{0, 1}` recovers `3 : ZMod 5`
directly via `reconstruct_share_eq_secret`. -/
example :
    reconstruct params3 ({0, 1} : Finset (Fin 3))
      (fun i : ({0, 1} : Finset (Fin 3)) => share params3 rA 3 i) = 3 :=
  reconstruct_share_eq_secret params3 rA 3 (by decide)

/-- Any 2-party coalition is authorized for `params3` (`threshold + 1 = 2`). -/
example : authorized params3 ({0, 1} : Finset (Fin 3)) := by
  decide

/-- Reconstructing pointwise share sums over the 2-party coalition `{0, 1}` recovers
`3 + 4 = 2 : ZMod 5`. -/
example :
    reconstruct params3 ({0, 1} : Finset (Fin 3))
      (fun i : ({0, 1} : Finset (Fin 3)) =>
        share params3 rA 3 i + share params3 rB 4 i) = (2 : ZMod 5) :=
  reconstruct_share_add params3 rA rB 3 4 (by decide)

/-- Reconstructing scalar-multiplied shares over `{1, 2}` recovers `2 * 3 = 1 : ZMod 5`. -/
example :
    reconstruct params3 ({1, 2} : Finset (Fin 3))
      (fun i : ({1, 2} : Finset (Fin 3)) =>
        (2 : ZMod 5) * share params3 rA 3 i) = (1 : ZMod 5) :=
  reconstruct_share_smul params3 2 rA 3 (by decide)

/-- Additivity of `Shamir.reconstruct` on concrete share vectors over `{0, 1}`. -/
example (σ₁ σ₂ : ({0, 1} : Finset (Fin 3)) → ZMod 5) :
    reconstruct params3 ({0, 1} : Finset (Fin 3)) (σ₁ + σ₂) =
      reconstruct params3 ({0, 1} : Finset (Fin 3)) σ₁ +
        reconstruct params3 ({0, 1} : Finset (Fin 3)) σ₂ :=
  reconstruct_add params3 ({0, 1} : Finset (Fin 3)) σ₁ σ₂

/-! ### 2. Multiplicative property and BGW degree reduction (`2 * t < 3`) -/

/-- Reconstructing the pointwise product of degree-1 shares across all 3 parties recovers
`3 * 4 = 2 : ZMod 5`. -/
example :
    Polynomial.reconstruct params3.point
      (fun i : Fin 3 => share params3 rA 3 i * share params3 rB 4 i) = (2 : ZMod 5) :=
  reconstruct_mul_share_eq_mul params3 (by decide) rA rB 3 4

/-- Reconstructing the degree-2 zero-randomized product `bgwMulStep` across all 3 parties recovers
`3 * 4 = 2 : ZMod 5`. -/
example :
    Polynomial.reconstruct params3.point
      (bgwMulStep params3 rA 3 rB 4 rZ) = (2 : ZMod 5) :=
  reconstruct_bgwMulStep_eq_mul params3 (by decide) rA 3 rB 4 rZ

/-- After BGW degree reduction, the 2-party coalition `{0, 2}` reconstructs `3 * 4 = 2 : ZMod 5`
from the degree-1 reduced shares. -/
example :
    reconstruct params3 ({0, 2} : Finset (Fin 3))
      (fun i : ({0, 2} : Finset (Fin 3)) =>
        bgwDegreeReduceShare params3
          (fun j k => share params3 (rSub j)
            (share params3 rA 3 j * share params3 rB 4 j) k) i) = (2 : ZMod 5) :=
  reconstruct_bgwDegreeReduceShare_mul_eq_mul params3 (by decide) rA rB 3 4 rSub (by decide)

/-! ### 3. Unauthorized-coalition marginal uniformity -/

/-- Singleton coalition `{0}` (`|{0}| = 1 ≤ threshold`) has a uniform marginal share distribution
for any secret in `ZMod 5`. -/
example (secret : ZMod 5) :
    (PMF.uniformOfFintype (Randomness params3)).map
      (fun coeffs (i : ({0} : Finset (Fin 3))) => share params3 coeffs secret i) =
    PMF.uniformOfFintype (({0} : Finset (Fin 3)) → ZMod 5) :=
  uniformOfFintype_map_restrict_share params3 {0} (by decide) secret

/-- Empty coalition `∅` marginal share distribution is uniform. -/
example (secret : ZMod 5) :
    (PMF.uniformOfFintype (Randomness params3)).map
      (fun coeffs (i : (∅ : Finset (Fin 3))) => share params3 coeffs secret i) =
    PMF.uniformOfFintype ((∅ : Finset (Fin 3)) → ZMod 5) :=
  uniformOfFintype_map_restrict_share params3 ∅ (by decide) secret

/-! ### 4. Synchronous BGW protocols: end-to-end execution and $1$-privacy -/

/-- End-to-end execution of `bgwDegreeReductionProtocol params3` on degree-1 shares of `3` and `4`:
a supported outcome exists and the 2-party coalition `{0, 1}` reconstructs `3 * 4 = 2 : ZMod 5`
from the protocol outputs. -/
example :
    ∃ res ∈ ((bgwDegreeReductionProtocol params3).evalWith noOracleWorld
        (fun i => (share params3 rA 3 i, share params3 rB 4 i))).support,
      reconstruct params3 ({0, 1} : Finset (Fin 3))
        (({0, 1} : Finset (Fin 3)).restrict res.2) = (2 : ZMod 5) := by
  obtain ⟨res, hres⟩ :=
    PMF.support_nonempty ((bgwDegreeReductionProtocol params3).evalWith noOracleWorld
      (fun i => (share params3 rA 3 i, share params3 rB 4 i)))
  refine ⟨res, hres, ?_⟩
  exact reconstruct_output_bgwDegreeReductionProtocol_eq_mul (s := {0, 1}) params3 (by decide)
    rA rB 3 4 hres (by decide)

/-- Coalition view simulation for `bgwDegreeReductionProtocol params3` on singleton coalition
`{0}`. -/
example (uv : Fin 3 → ZMod 5 × ZMod 5) :
    let I : Finset (Fin 3) := {0}
    ((bgwDegreeReductionProtocol params3).evalWith noOracleWorld uv).map (fun r => I.restrict r.1) =
      ProbComp.eval (bgwDegreeReductionViewSim params3 I (I.restrict uv)) :=
  map_restrict_evalWith_bgwDegreeReductionProtocol params3 {0} (by decide) uv

/-- End-to-end execution of `bgwSumProtocol params3` on `sampleInputs3 = ![3, 4, 2]`: a supported
execution exists and every party outputs `3 + 4 + 2 = 4 : ZMod 5`. -/
example :
    ∃ res ∈ ((bgwSumProtocol params3).evalWith noOracleWorld sampleInputs3).support,
      res.2 = ![4, 4, 4] := by
  obtain ⟨res, hres⟩ :=
    PMF.support_nonempty ((bgwSumProtocol params3).evalWith noOracleWorld sampleInputs3)
  refine ⟨res, hres, ?_⟩
  rw [output_bgwSumProtocol params3 sampleInputs3 hres]
  decide

/-- Full joint view-and-output $1$-privacy of `bgwSumProtocol params3` on singleton coalition `{1}`
and inputs `sampleInputs3`. -/
example :
    let I : Finset (Fin 3) := {1}
    ProbComp.eval (idealJoint (bgwSumFunctionality 3) I (bgwSumSim params3 I) sampleInputs3) =
      (bgwSumProtocol params3).realJoint noOracleWorld I sampleInputs3 :=
  perfectSemiHonestPrivateLe_bgwSum params3 {1} (by decide) sampleInputs3

/-- Edge case `I = ∅` for `perfectSemiHonestPrivateLe_bgwSum`. -/
example :
    let I : Finset (Fin 3) := ∅
    ProbComp.eval (idealJoint (bgwSumFunctionality 3) I (bgwSumSim params3 I) sampleInputs3) =
      (bgwSumProtocol params3).realJoint noOracleWorld I sampleInputs3 :=
  perfectSemiHonestPrivateLe_bgwSum params3 ∅ (by decide) sampleInputs3

/-- Zero `semiHonestAdvantage` for any distinguisher `D` against singleton coalition `{2}` in
`bgwSumProtocol params3`. -/
example (D : ((i : ({2} : Finset (Fin 3))) →
      PartyView (fun _ => ZMod 5) (fun _ => Randomness params3)
        (bgwSumSchedule 3 (ZMod 5)) i) × (Fin 3 → ZMod 5) → ProbComp Bool) :
    semiHonestAdvantage (bgwSumProtocol params3) noOracleWorld (bgwSumFunctionality 3)
      {2} (bgwSumSim params3 {2}) sampleInputs3 D = 0 :=
  (perfectSemiHonestPrivateLe_bgwSum params3).semiHonestAdvantage_eq_zero
    (by decide) sampleInputs3 D

/-- `bgwSumFunctionality` requires only `[AddCommMonoid F]` (here `ℕ`, not a field), and the
exposed BGW definitions unfold from an external `module` without `import all`, including off-domain
inputs (`I = Finset.univ` with `I.card > params3.threshold`). -/
example :
    bgwSumFunctionality (F := ℕ) 3 ![1, 2, 3] = pure (fun _ => 6) ∧
    bgwDegreeReduceShare params3 (fun _ _ => (0 : ZMod 5)) 0 = 0 ∧
    bgwSumSim params3 Finset.univ (fun _ => (0 : ZMod 5)) (fun _ => 0) =
      pure (fun i : (Finset.univ : Finset (Fin 3)) => bgwSumViewOf params3 i.val 0 0 0 0) ∧
    (∀ v ∈ (ProbComp.eval
        (bgwDegreeReductionViewSim params3 Finset.univ (fun _ => (1, 2)))).support,
      (v ⟨0, Finset.mem_univ 0⟩).input = (1, 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [bgwSumFunctionality, Functionality.ofDeterministic, Fin.sum_univ_three]
  · simp [bgwDegreeReduceShare, Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero]
  · simp [bgwSumSim]
  · intro v hv
    simp only [bgwDegreeReductionViewSim, bind_pure_comp, ProbComp.eval_map,
      PMF.mem_support_map_iff] at hv
    obtain ⟨_, _, rfl⟩ := hv
    rfl

end CslibFrontierTests.Crypto.BGW

end BGWSection

/-! ## Beaver -/

section BeaverSection

namespace CslibFrontierTests.Crypto.Beaver

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Beaver
open scoped ENNReal NNReal

/-! ### 1. Concrete 3-party and 1-party Beaver triples & multiplication over `ZMod 5` -/

/-- Explicit valid 3-party Beaver triple over `ZMod 5`:
`a = (1, 2, 4)` (sum `2`), `b = (3, 1, 0)` (sum `4`), `c = (4, 2, 2)` (sum `3 = 2 * 4`). -/
def sampleTriple3 : Fin 3 → TripleShare (ZMod 5) :=
  ![⟨1, 3, 4⟩, ⟨2, 1, 2⟩, ⟨4, 0, 2⟩]

/-- Explicit 3-party input shares over `ZMod 5`:
`x = (2, 1, 1)` (sum `4`) and `y = (0, 2, 1)` (sum `3`), with product `4 * 3 = 2` in `ZMod 5`. -/
def sampleInputs3 : Fin 3 → ZMod 5 × ZMod 5 :=
  ![(2, 0), (1, 2), (1, 1)]

example : (∑ i : Fin 3, (sampleTriple3 i).c) =
    (∑ i : Fin 3, (sampleTriple3 i).a) * (∑ i : Fin 3, (sampleTriple3 i).b) := by
  decide

example : sampleTriple3 ∈
    (ProbComp.eval (beaverTripleFunctionality 5 3 (fun _ => ()))).support := by
  rw [mem_support_beaverTripleFunctionality_iff]
  decide

/-- Proper-coalition marginal uniformity of `beaverTripleFunctionality 5 3` on `I = {0, 1}`. -/
example :
    (ProbComp.eval (beaverTripleFunctionality 5 3 (fun _ => ()))).map
      ({0, 1} : Finset (Fin 3)).restrict =
    PMF.uniformOfFintype ((i : ({0, 1} : Finset (Fin 3))) → TripleShare (ZMod 5)) :=
  eval_restrict_beaverTripleFunctionality {0, 1} (by decide) (fun _ => ())

/-- Edge case `m = 1`, `I = ∅` for `eval_restrict_beaverTripleFunctionality`. -/
example :
    (ProbComp.eval (beaverTripleFunctionality 5 1 (fun _ => ()))).map
      (∅ : Finset (Fin 1)).restrict =
    PMF.uniformOfFintype ((i : (∅ : Finset (Fin 1))) → TripleShare (ZMod 5)) :=
  eval_restrict_beaverTripleFunctionality ∅ (by decide) (fun _ => ())

/-- Concrete Beaver output shares reconstruct `(2 + 1 + 1) * (0 + 2 + 1) = 4 * 3 = 2` in
`ZMod 5`. -/
example :
    let op := ∑ j : Fin 3, localMaskedOpening (sampleInputs3 j) (sampleTriple3 j)
    (∑ i : Fin 3, beaverMulShare i op (sampleTriple3 i)) = (2 : ZMod 5) := by
  decide

/-- End-to-end execution of `beaverMulProtocol 5 3` on `sampleInputs3`: a supported execution
exists and its output shares sum to `2 : ZMod 5` by `sum_output_beaverMulProtocol`. -/
example :
    ∃ res ∈ ((beaverMulProtocol 5 3).evalWith (beaverTripleWorld 5 3) sampleInputs3).support,
      (∑ i : Fin 3, res.2 i) = (2 : ZMod 5) := by
  obtain ⟨res, hres⟩ :=
    PMF.support_nonempty ((beaverMulProtocol 5 3).evalWith (beaverTripleWorld 5 3) sampleInputs3)
  refine ⟨res, hres, ?_⟩
  rw [sum_output_beaverMulProtocol sampleInputs3 hres]
  decide

/-- Concrete 2-of-3 coalition `{0, 1}` in `beaverMulProtocol 5 3` has identical ideal and real
joint view-and-output distributions on `sampleInputs3`. -/
example :
    let I : Finset (Fin 3) := {0, 1}
    ProbComp.eval (idealJoint (sharedMulFunctionality 3) I
      (beaverMulSim 5 3 I) sampleInputs3) =
    (beaverMulProtocol 5 3).realJoint (beaverTripleWorld 5 3) I sampleInputs3 :=
  perfectSemiHonestPrivate_beaverMul 5 3 {0, 1} sampleInputs3

/-- Edge case `m = 1`, `I = ∅` for `perfectSemiHonestPrivate_beaverMul`. -/
example :
    let I : Finset (Fin 1) := ∅
    let xy : Fin 1 → ZMod 5 × ZMod 5 := ![(3, 4)]
    ProbComp.eval (idealJoint (sharedMulFunctionality 1) I
      (beaverMulSim 5 1 I) xy) =
    (beaverMulProtocol 5 1).realJoint (beaverTripleWorld 5 1) I xy :=
  perfectSemiHonestPrivate_beaverMul 5 1 ∅ ![(3, 4)]

/-- Boundary cases `I = Finset.univ` (`m = 3`) and `m = 0` for `perfectSemiHonestPrivate_beaverMul`
and `sum_beaverMulShare_eq_mul`. -/
example :
    ProbComp.eval (idealJoint (sharedMulFunctionality 3) Finset.univ
      (beaverMulSim 5 3 Finset.univ) sampleInputs3) =
    (beaverMulProtocol 5 3).realJoint (beaverTripleWorld 5 3) Finset.univ sampleInputs3 :=
  perfectSemiHonestPrivate_beaverMul 5 3 Finset.univ sampleInputs3

example (xy : Fin 0 → ZMod 5 × ZMod 5) :
    ProbComp.eval (idealJoint (sharedMulFunctionality 0) ∅ (beaverMulSim 5 0 ∅) xy) =
      (beaverMulProtocol 5 0).realJoint (beaverTripleWorld 5 0) ∅ xy :=
  perfectSemiHonestPrivate_beaverMul 5 0 ∅ xy

example (xy : Fin 0 → ZMod 5 × ZMod 5) (t : Fin 0 → TripleShare (ZMod 5)) :
    (∑ i : Fin 0, beaverMulShare i (∑ j : Fin 0, localMaskedOpening (xy j) (t j)) (t i)) =
      (∑ i : Fin 0, (xy i).1) * (∑ i : Fin 0, (xy i).2) :=
  sum_beaverMulShare_eq_mul xy t (by simp)

/-! ### 2. Concrete tampered-opening attack illustration over `ZMod 5` -/

/-- Valid 2-party Beaver triple over `ZMod 5`: `a = (2, 4)` (sum `1`), `b = (3, 3)` (sum `1`),
`c = (4, 2)` (sum `1 = 1 * 1`), on which `tamperedOpeningExtract` recovers every secret `x`. -/
def sampleTriple2 : Fin 2 → TripleShare (ZMod 5) :=
  ![⟨2, 3, 4⟩, ⟨4, 3, 2⟩]

example : ∀ x : ZMod 5,
    let op₀ := localMaskedOpening (x, 0) (sampleTriple2 0)
    let z'₀ := beaverMulShare (m := 2) 0 (op₀ + tamperedOpening (sampleTriple2 1)) (sampleTriple2 0)
    tamperedOpeningExtract (sampleTriple2 1) op₀ z'₀ = x := by
  decide

example (x : ZMod 5) :
    ProbComp.eval (tamperedOpeningReal 5 x) = PMF.pure x :=
  eval_tamperedOpeningReal 5 x

-- Non-vacuous `m = 0` check exercising all four `[NeZero m]`-free Beaver theorems.
example (t : Fin 0 → TripleShare (ZMod 5)) (xy : Fin 0 → ZMod 5 × ZMod 5) :
    t ∈ (ProbComp.eval (beaverTripleFunctionality 5 0 (fun _ => ()))).support ∧
    (∑ i : Fin 0, (t i).c) = (∑ i : Fin 0, (t i).a) * (∑ i : Fin 0, (t i).b) ∧
    (∑ i : Fin 0, beaverMulShare i (∑ j : Fin 0, localMaskedOpening (xy j) (t j)) (t i)) =
      (∑ i : Fin 0, (xy i).1) * (∑ i : Fin 0, (xy i).2) ∧
    ∀ res ∈ ((beaverMulProtocol 5 0).evalWith (beaverTripleWorld 5 0) xy).support,
      (∑ i : Fin 0, res.2 i) = (∑ i : Fin 0, (xy i).1) * (∑ i : Fin 0, (xy i).2) :=
  ⟨(mem_support_beaverTripleFunctionality_iff (p := 5) (m := 0) (fun _ => ()) t).mpr (by simp),
   sum_c_of_mem_support_beaverTripleFunctionality
     ((mem_support_beaverTripleFunctionality_iff (p := 5) (m := 0) (fun _ => ()) t).mpr
       (by simp)),
   sum_beaverMulShare_eq_mul xy t (by simp),
   fun _ hres => sum_output_beaverMulProtocol xy hres⟩

example :
    (1 : ℝ≥0) ≤
      Game.advantage (tamperedOpeningTestOne 5 (tamperedOpeningReal 5 0))
        (tamperedOpeningTestOne 5 (pure (0 : ZMod 5))) +
      Game.advantage (tamperedOpeningTestOne 5 (tamperedOpeningReal 5 1))
        (tamperedOpeningTestOne 5 (pure (0 : ZMod 5))) :=
  one_le_add_advantage_tamperedOpening (by decide) (pure 0)

/-- Against the constant-`0` blind guess `pure 0`, the tampered-opening hidden-bit game over
`ZMod 5` achieves distinguishing advantage at least `1 / 2`. -/
example :
    (1 / 2 : ℝ≥0) ≤
      Game.advantage (tamperedOpeningRealBitGame 5)
        (tamperedOpeningIdealBitGame 5 (pure (0 : ZMod 5))) :=
  le_advantage_tamperedOpeningBitGame (by decide) (pure 0)

end CslibFrontierTests.Crypto.Beaver

end BeaverSection

/-! ## Broadcast -/

section BroadcastSection

namespace CslibFrontierTests.Crypto.Broadcast

open Cslib Cslib.Probability Cslib.Crypto.Protocols.MPC

/-- Concrete 3-party pair list has length `3 * 3 = 9`. -/
example : (allPairs 3).length = 9 := by
  decide

/-- Concrete 3-party state vector over `ZMod 7`. -/
def sampleState : Fin 3 → ZMod 7 :=
  ![2, 5, 4]

/-- Concrete broadcast step combinator in `noOracleSpec` where each party `s` broadcasts
`2 * st s` and each party `i` outputs `st i + ∑ s, msgs s`. -/
def weightedSumSteps :
    Steps (fun _ : Fin 3 => ZMod 7) (fun _ : Fin 3 => ZMod 7)
      (allToAllSchedule 3 (spec := noOracleSpec) (ZMod 7)) :=
  broadcastSteps 3 (fun _ x => 2 * x) (fun _ x msgs => x + ∑ s : Fin 3, msgs s)

/-- Evaluating `weightedSumSteps` in `noOracleWorld` deterministically delivers
`fun s => 2 * sampleState s`. -/
example :
    weightedSumSteps.evalWith noOracleWorld sampleState =
      PMF.pure (fun i =>
        receivedScheduleOfInbox i (fun s => 2 * sampleState s) (allPairs 3)) :=
  evalWith_broadcastSteps 3 (fun _ x => 2 * x) (fun _ x msgs => x + ∑ s : Fin 3, msgs s)
    noOracleWorld sampleState

/-- Party `0`'s output on the broadcast values `fun s => 2 * sampleState s` equals
`2 + (4 + 3 + 1) = 3` in `ZMod 7`. -/
example :
    weightedSumSteps.outputAt 0 (sampleState 0)
      (receivedScheduleOfInbox (spec := noOracleSpec) 0 (fun s => 2 * sampleState s)
        (allPairs 3)) =
      (3 : ZMod 7) := by
  unfold weightedSumSteps
  rw [outputAt_broadcastSteps]
  decide

/-- Concrete pairwise step combinator where sender `s` sends `(rcv.val + 1) * st s` to receiver
`rcv` and each party `i` sums its received inbox. -/
def pairwiseWeightedSteps :
    Steps (fun _ : Fin 3 => ZMod 7) (fun _ : Fin 3 => ZMod 7)
      (allToAllSchedule 3 (spec := noOracleSpec) (ZMod 7)) :=
  allToAllStepsWith 3 (fun _ x rcv => (rcv.val + 1 : ZMod 7) * x)
    (fun _ _ inbox => ∑ s : Fin 3, inbox s)

/-- Evaluating `pairwiseWeightedSteps` in `noOracleWorld` deterministically delivers each party's
receiver-dependent inbox. -/
example :
    pairwiseWeightedSteps.evalWith noOracleWorld sampleState =
      PMF.pure (fun i =>
        receivedScheduleOfInbox i (fun s => (i.val + 1 : ZMod 7) * sampleState s)
          (allPairs 3)) :=
  evalWith_allToAllStepsWith 3 (fun _ x rcv => (rcv.val + 1 : ZMod 7) * x)
    (fun _ _ inbox => ∑ s : Fin 3, inbox s) noOracleWorld sampleState

/-- Party `1`'s output (`rcv.val + 1 = 2`) sums `2 * 2 + 2 * 5 + 2 * 4 = 1 : ZMod 7`. -/
example :
    pairwiseWeightedSteps.outputAt 1 (sampleState 1)
      (receivedScheduleOfInbox (spec := noOracleSpec) 1
        (fun s => ((1 : Fin 3).val + 1 : ZMod 7) * sampleState s) (allPairs 3)) =
      (1 : ZMod 7) := by
  unfold pairwiseWeightedSteps
  rw [outputAt_allToAllStepsWith]
  decide

/-- Summing `receivedScheduleOfInbox` recovers the full inbox vector, and `msgSchedule` has zero
additive oracle cost. -/
example :
    sumReceivedMsgs (spec := noOracleSpec) (allPairs 3) 0
        (receivedScheduleOfInbox (spec := noOracleSpec) 0 (fun s => 2 * sampleState s)
          (allPairs 3)) 1 = (3 : ZMod 7) ∧
      Schedule.oracleCost (m := 3) (spec := noOracleSpec) (fun op => Empty.elim op)
          (msgSchedule (ZMod 7) (allPairs 3)) = 0 := by
  rw [sumReceivedMsgs_receivedScheduleOfInbox, oracleCost_msgSchedule]
  refine ⟨by decide, rfl⟩

end CslibFrontierTests.Crypto.Broadcast

end BroadcastSection

/-! ## ConcreteMpcCombinerDaBitSquaring -/

section ConcreteMpcCombinerDaBitSquaringSection

namespace CslibFrontierTests.Crypto.ConcreteMpcCombinerDaBitSquaring

open Cslib Cslib.BitString Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.BeaverSquaring
open scoped ENNReal NNReal

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. OT combiner `< 1 / 2` simulator impossibility and `AtMostOneFaulty` boundary -/

/-- `AtMostOneFaulty` tolerates a single `.bothLeaky` fault on `Fin 3`, whereas two `.senderLeaky`
faults violate it. -/
example :
    AtMostOneFaulty (fun j : Fin 3 => if j = 0 then .bothLeaky else .ideal) ∧
    ¬ AtMostOneFaulty (fun j : Fin 3 => if j = 2 then .ideal else .senderLeaky) := by
  refine ⟨fun i j hij => ?_, fun h => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · have h01 := h 0 1 (by decide)
    simp at h01

/-- Concrete `< 1 / 2` simulator impossibility (`ε = 1 / 3`) and `< 1` real-vs-real attack
(`ε = 1 / 2`) for `rcOfSCProtocol`, `senderBatchOTCombiner`, and `scOfRCProtocol`. -/
example :
    (¬ ∃ (S : (I : Finset (Fin 2)) → CoalitionSimulator _ _ _ _ I), ∀ I x,
      Game.IndistinguishableWithin
        (jointIdealGame (batchOTFunctionality 1 (ZMod 2)) I (S I) x)
        (jointRealGame (rcOfSCProtocol 1 (ZMod 2))
          (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky)) I x)
        (fun _ (_ : Unit) D => D ≍ rcOfSCChoiceDistinguisher)
        (fun _ _ => (1 / 3 : ℝ≥0))) ∧
    (¬ Game.IndistinguishableWithin
      (jointRealGame (rcOfSCProtocol 1 (ZMod 2))
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky)) {0}
        (rcOfSCInput fun _ => false))
      (jointRealGame (rcOfSCProtocol 1 (ZMod 2))
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .receiverLeaky)) {0}
        (rcOfSCInput fun _ => true))
      (fun _ (_ : Unit) D => D = rcOfSCChoiceDistinguisher) (fun _ _ => (1 / 2 : ℝ≥0))) ∧
    (¬ ∃ (S : (I : Finset (Fin 2)) → CoalitionSimulator _ _ _ _ I), ∀ I x,
      Game.IndistinguishableWithin
        (jointIdealGame (batchOTFunctionality 1 (ZMod 2)) I (S I) x)
        (jointRealGame (senderBatchOTCombiner Bool false true 1 (ZMod 2))
          (otBehaviorWorld 1 (ZMod 2) (fun _ => .senderLeaky)) I x)
        (fun _ (_ : Unit) D => D ≍ senderBatchUnchosenDistinguisher)
        (fun _ _ => (1 / 3 : ℝ≥0))) ∧
    (¬ Game.IndistinguishableWithin
      (jointRealGame (scOfRCProtocol 1 (ZMod 2))
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky)) {1}
        (scOfRCInput fun _ _ => 0))
      (jointRealGame (scOfRCProtocol 1 (ZMod 2))
        (otBehaviorWorld 1 (ZMod 2) (fun b => if b then .ideal else .senderLeaky)) {1}
        (scOfRCInput fun _ bit => if bit then 1 else 0))
      (fun _ (_ : Unit) D => D = scOfRCUnchosenDistinguisher) (fun _ _ => (1 / 2 : ℝ≥0))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact not_indistinguishableWithin_rcOfSCProtocol
      (fun _ _ (_ : Unit) D => D ≍ rcOfSCChoiceDistinguisher)
      (fun _ _ => (1 / 3 : ℝ≥0)) (n₀ := 0) (r₀ := ()) HEq.rfl (by norm_num)
  · exact Game.IndistinguishableWithin.not_of_lt 0 () rcOfSCChoiceDistinguisher rfl (by
      rw [advantage_rcOfSCReal_extractChoice_eq_one]
      norm_num)
  · exact not_indistinguishableWithin_senderBatchOTCombiner (fun _ => .senderLeaky) rfl rfl
      (fun _ _ (_ : Unit) D => D ≍ senderBatchUnchosenDistinguisher)
      (fun _ _ => (1 / 3 : ℝ≥0)) (n₀ := 0) (r₀ := ()) HEq.rfl (by norm_num)
  · exact Game.IndistinguishableWithin.not_of_lt 0 () scOfRCUnchosenDistinguisher rfl (by
      rw [advantage_scOfRCReal_extractUnchosen_eq_one]
      norm_num)

/-- External `module` usability checks (without `import all`) for `evalWith_unleakOTProtocol`,
`unleakOTSim`, `receiverUnchosenAt`, and all three `OTCombiner.Concrete` counterexample
extractors and distinguishers. -/
example :
    (∃ res ∈ ((unleakOTProtocol Unit () 1 (ZMod 7)).evalWith
        (otBehaviorWorld 1 (ZMod 7) (fun _ => .ideal))
        (Fin.cases (fun _ bit => if bit then (5 : ZMod 7) else 2) (fun _ _ => true))).support,
      (res.1 0).received.1 0 rfl = none ∧
      (res.1 1).input 0 = true ∧
      (res.1 1).received.1 1 rfl = (fun _ => (5 : ZMod 7), none) ∧
      res.2 1 0 = 5) ∧
    (let x : (i : Fin 2) → (batchOTSpec 1 (ZMod 7)).Query () i :=
      fun
      | ⟨0, _⟩ => fun _ _ => 0
      | ⟨1, _⟩ => fun _ => true
    let y : (i : Fin 2) → (batchOTSpec 1 (ZMod 7)).Answer () i :=
      fun
      | ⟨0, _⟩ => ()
      | ⟨1, _⟩ => fun _ => 5
    ∃ v ∈ (ProbComp.eval (unleakOTSim Unit () 1 (ZMod 7) {1}
        (Finset.restrict {1} x) (Finset.restrict {1} y))).support,
      (v ⟨1, by decide⟩).input 0 = true ∧
      (v ⟨1, by decide⟩).received.1 1 rfl = (fun _ => (5 : ZMod 7), none)) ∧
    receiverUnchosenAt (fun _ => false)
      (fun _ => 0, some fun _ b => if b then 1 else 0)
      (fun _ => 0, some fun _ _ => 0)
      (fun _ => 0, none)
      (fun _ _ _ => 1) = some 0 ∧
    (let vSB : (i : ({1} : Finset (Fin 2))) → PartyView ((batchOTSpec 1 (ZMod 2)).Query ())
        (Schedule.ComposedCoins (fun _ => senderOTCoins 1 (ZMod 2)) (fun _ => Unit)
          (singleOTSchedule Unit () 1 (ZMod 2)))
        (Schedule.compose (fun _ => senderOTSchedule Bool false true 1 (ZMod 2))
          (singleOTSchedule Unit () 1 (ZMod 2))) i.val :=
      fun ⟨i, hi⟩ =>
        match i with
        | ⟨0, _⟩ => False.elim (Nat.zero_ne_one (congrArg Fin.val (Finset.mem_singleton.mp hi)))
        | ⟨1, _⟩ =>
          { input := fun _ => false
            coins := ((), fun _ hs => cast (congrArg (senderOTCoins 1 (ZMod 2)) hs.symm) (), ())
            received :=
              (Round.receivedOracleRefl (spec := leakyBatchOTSpec Bool 1 (ZMod 2)) (op := false) 1
                 (fun _ => 0, some fun _ _ => 1),
               Round.receivedOracleRefl (spec := leakyBatchOTSpec Bool 1 (ZMod 2)) (op := true) 1
                 (fun _ => 0, some fun _ _ => 0), ()) }
    senderBatchExtractUnchosen vSB = some 1 ∧
    ProbComp.eval
      (senderBatchUnchosenDistinguisher (vSB, Fin.cases () (fun _ _ => (0 : ZMod 2)))) =
        PMF.pure true) ∧
    (let zeroSenderCoins : ReceiverOTSenderCoins 1 (ZMod 2) :=
      ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩
    let scSubCoins0 : Schedule.SubCoins (fun _ => senderOTCoins 1 (ZMod 2))
        (receiverOTSchedule Bool false true 1 (ZMod 2)) 0 :=
      (fun _ hs => cast (congrArg (senderOTCoins 1 (ZMod 2)) hs.symm) (fun _ _ => 0),
       fun _ hs => cast (congrArg (senderOTCoins 1 (ZMod 2)) hs.symm) (fun _ _ => 0),
       fun _ hs => cast (congrArg (senderOTCoins 1 (ZMod 2)) hs.symm) (fun _ _ => 0), ())
    let vRC : (i : ({0} : Finset (Fin 2))) → PartyView ((batchOTSpec 1 (ZMod 2)).Query ())
        (Schedule.ComposedCoins (fun _ =>
          Schedule.ComposedCoins (fun _ => senderOTCoins 1 (ZMod 2))
            (receiverOTCoins 1 (ZMod 2)) (receiverOTSchedule Bool false true 1 (ZMod 2)))
          (fun _ => Unit) (singleOTSchedule Unit () 1 (ZMod 2)))
        (Schedule.compose
          (fun _ => Schedule.compose (fun _ => senderOTSchedule Bool false true 1 (ZMod 2))
            (receiverOTSchedule Bool false true 1 (ZMod 2)))
          (singleOTSchedule Unit () 1 (ZMod 2))) i.val :=
      fun ⟨i, hi⟩ =>
        match i with
        | ⟨1, _⟩ => False.elim (Nat.one_ne_zero (congrArg Fin.val (Finset.mem_singleton.mp hi)))
        | ⟨0, _⟩ =>
          { input := fun _ _ => 0
            coins := ((), fun _ hs =>
              cast (congrArg (fun s => Schedule.ComposedCoins (fun _ => senderOTCoins 1 (ZMod 2))
                (receiverOTCoins 1 (ZMod 2)) (receiverOTSchedule Bool false true 1 (ZMod 2)) s)
                hs.symm) (zeroSenderCoins, scSubCoins0), ())
            received :=
              (Round.receivedOracleRefl (spec := leakyBatchOTSpec Bool 1 (ZMod 2)) (op := false) 0
                 (some fun _ => false),
               Round.receivedOracleRefl (spec := leakyBatchOTSpec Bool 1 (ZMod 2)) (op := true) 0
                 none,
               Round.receivedOracleRefl (spec := leakyBatchOTSpec Bool 1 (ZMod 2)) (op := false) 0
                 none,
               Round.receivedOracleRefl (spec := leakyBatchOTSpec Bool 1 (ZMod 2)) (op := true) 0
                 none,
               Round.receivedOracleRefl (spec := leakyBatchOTSpec Bool 1 (ZMod 2)) (op := false) 0
                 (some fun _ => true),
               Round.receivedOracleRefl (spec := leakyBatchOTSpec Bool 1 (ZMod 2)) (op := true) 0
                 none,
               fun h => False.elim (Nat.zero_ne_one (congrArg Fin.val h)), ()) }
    rcOfSCExtractChoice vRC = some true ∧
    ProbComp.eval
      (rcOfSCChoiceDistinguisher (vRC, Fin.cases () (fun _ _ => (0 : ZMod 2)))) =
        PMF.pure true) ∧
    (let vSC : (i : ({1} : Finset (Fin 2))) → PartyView ((batchOTSpec 1 (ZMod 2)).Query ())
        (Schedule.ComposedCoins (fun _ =>
          Schedule.ComposedCoins (fun _ => receiverOTCoins 1 (ZMod 2))
            (senderOTCoins 1 (ZMod 2)) (senderOTSchedule Bool false true 1 (ZMod 2)))
          (fun _ => Unit) (singleOTSchedule Unit () 1 (ZMod 2)))
        (Schedule.compose
          (fun _ => Schedule.compose (fun _ => receiverOTSchedule Bool false true 1 (ZMod 2))
            (senderOTSchedule Bool false true 1 (ZMod 2)))
          (singleOTSchedule Unit () 1 (ZMod 2))) i.val :=
      fun ⟨i, hi⟩ =>
        match i with
        | ⟨0, _⟩ => False.elim (Nat.zero_ne_one (congrArg Fin.val (Finset.mem_singleton.mp hi)))
        | ⟨1, _⟩ =>
          { input := fun _ => false
            coins :=
              ((), fun _ hs =>
                cast (congrArg
                  (fun s => Schedule.ComposedCoins (fun _ => receiverOTCoins 1 (ZMod 2))
                    (senderOTCoins 1 (ZMod 2)) (senderOTSchedule Bool false true 1 (ZMod 2)) s)
                  hs.symm)
                  ((), fun _ hs' => cast (congrArg (receiverOTCoins 1 (ZMod 2)) hs'.symm)
                    (fun _ => false),
                   fun _ hs' => cast (congrArg (receiverOTCoins 1 (ZMod 2)) hs'.symm)
                     (fun _ => false), ()), ())
            received :=
              (Round.receivedOracleRefl (spec := leakyBatchOTSpec Bool 1 (ZMod 2)) (op := false) 1
                 (fun _ => 0, some fun _ b => if b then 1 else 0),
               Round.receivedOracleRefl (spec := leakyBatchOTSpec Bool 1 (ZMod 2)) (op := false) 1
                 (fun _ => 0, some fun _ _ => 0),
               Round.receivedOracleRefl (spec := leakyBatchOTSpec Bool 1 (ZMod 2)) (op := true) 1
                 (fun _ => 0, none),
               fun _ _ _ _ => (0 : ZMod 2),
               Round.receivedOracleRefl (spec := leakyBatchOTSpec Bool 1 (ZMod 2)) (op := false) 1
                 (fun _ => 0, some fun _ _ => 0),
               Round.receivedOracleRefl (spec := leakyBatchOTSpec Bool 1 (ZMod 2)) (op := false) 1
                 (fun _ => 0, some fun _ _ => 0),
               Round.receivedOracleRefl (spec := leakyBatchOTSpec Bool 1 (ZMod 2)) (op := true) 1
                 (fun _ => 0, none),
               fun _ _ _ _ => (0 : ZMod 2), ()) }
    scOfRCExtractUnchosen vSC = some 1 ∧
    ProbComp.eval
      (scOfRCUnchosenDistinguisher (vSC, Fin.cases () (fun _ _ => (0 : ZMod 2)))) =
        PMF.pure true) := by
  refine ⟨?_, ?_, ?_, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · rw [evalWith_unleakOTProtocol, PMF.support_pure]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  · simp [unleakOTSim, Round.receivedOracleRefl]
    rfl
  · rfl
  · simp [senderBatchUnchosenDistinguisher, senderBatchExtractUnchosen]
    rfl
  · simp [rcOfSCChoiceDistinguisher, rcOfSCExtractChoice]
    rfl
  · simp [scOfRCUnchosenDistinguisher, scOfRCExtractUnchosen]
    rfl

/-! ### 2. `daBit`/`edaBit`: distinct-input `B2A` privacy, `< 1` regime, and wrap boundary -/

/-- External `module` usability check for `inputIndistinguishableWithin_b2aProtocol`: two distinct
3-party input tuples `x₀ ≠ x₁` over `ZMod 7` with identical `{0}`-input and equal sum achieve
`0`-error input indistinguishability without `[NeZero 3]`. -/
example :
    let x₀ : Fin 3 → ZMod 2 := fun i => if i = 1 then 1 else 0
    let x₁ : Fin 3 → ZMod 2 := fun i => if i = 2 then 1 else 0
    x₀ ≠ x₁ ∧
    Game.IndistinguishableWithin
      (jointRealGame (b2aProtocol 7 3) (daBitWorld 7 3) {0} x₀)
      (jointRealGame (b2aProtocol 7 3) (daBitWorld 7 3) {0} x₁)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro x₀ x₁
  refine ⟨fun h => by have := congrFun h 1; simp [x₀, x₁] at this,
    inputIndistinguishableWithin_b2aProtocol 7 3 {0} (by decide) _ (by ext i; fin_cases i; rfl)
      (by decide)⟩

/-- Tight `< 1` regime (`ZMod 17`: `1 / 8 < 1 / 4 < 1`, refuting `ε = 1 / 16`) and unreduced
`q = 0` (`ZMod 0 = ℤ`) boundary at `x = 2 ^ 1 = 2` (`(2 : ℝ≥0)⁻¹ ^ 2 = 1 / 4 < 1`) via
`indistinguishableWithin_edaBitMask_inv_pow` without `[NeZero 0]`. -/
example :
    ((1 : ℝ≥0) / (2 : ℝ≥0) ^ (1 + 2) < (2 : ℝ≥0)⁻¹ ^ 2) ∧
    ((2 : ℝ≥0)⁻¹ ^ 2 < 1) ∧
    (¬ Game.IndistinguishableWithin (edaBitMaskRealGame 17 (1 + 2) 1)
      (edaBitMaskZeroGame 17 (1 + 2))
      (fun _ (_ : Unit) D => D = floodRangeDistinguisher 17 (1 + 2))
      (fun _ _ => (1 / 16 : ℝ≥0))) ∧
    Game.IndistinguishableWithin (edaBitMaskRealGame 0 (1 + 2) 2)
      (edaBitMaskZeroGame 0 (1 + 2)) (fun _ (_ : Unit) _ => True) (fun _ _ => (2 : ℝ≥0)⁻¹ ^ 2) := by
  refine ⟨by norm_num, by norm_num, Game.IndistinguishableWithin.not_of_lt 0 () _ rfl ?_,
    indistinguishableWithin_edaBitMask_inv_pow (q := 0) (k := 1) (s := 2) (x := 2) (by decide) _⟩
  rw [advantage_floodRange_tight (q := 17) (len := 1 + 2) (x := 1) (by decide) (by decide)]
  norm_num

/-- Sharpness of `x ≤ 2 ^ k`, no-slack `2 ^ len ≤ x` breakdown, and the `x + 2 ^ len ≤ q` wrap
boundary:
- Over `ZMod 7` (`k = 1`, `s = 1`, `len = 2`), `x = 2 ^ 1 + 1 = 3` (`3 + 4 ≤ 7`) achieves exact
  advantage `3 / 4 < 1`, refuting `(2 : ℝ≥0)⁻¹ ^ 1 = 1 / 2`.
- Over `ZMod 5` at `len = 1`, `x = 2` hits the no-slack `2 ^ len ≤ x` threshold (`2 + 2 ≤ 5`) with
  exact advantage `1` (`advantage_floodRange_noSlack`), refuting `ε = 1 / 2 < 1`.
- Over `ZMod 5` at `len = 2`, `x = 1` (`1 + 4 ≤ 5`) achieves exact `1 / 4 < 1` (refuting `1 / 5`),
  whereas `x = 2` (`2 + 4 > 5`) wraps `(2 : ZMod 5) + 3 = 0 < 4`, so `floodRangeDistinguisher 5 2`
  accepts on `r = fun _ => true`. -/
example :
    (¬ Game.IndistinguishableWithin (edaBitMaskRealGame 7 (1 + 1) 3)
      (edaBitMaskZeroGame 7 (1 + 1))
      (fun _ (_ : Unit) D => D = floodRangeDistinguisher 7 (1 + 1))
      (fun _ _ => (2 : ℝ≥0)⁻¹ ^ 1)) ∧
    (¬ Game.IndistinguishableWithin (edaBitMaskRealGame 5 1 2) (edaBitMaskZeroGame 5 1)
      (fun _ (_ : Unit) D => D = floodRangeDistinguisher 5 1) (fun _ _ => (1 / 2 : ℝ≥0))) ∧
    (¬ Game.IndistinguishableWithin (edaBitMaskRealGame 5 2 1) (edaBitMaskZeroGame 5 2)
      (fun _ (_ : Unit) D => D = floodRangeDistinguisher 5 2) (fun _ _ => (1 / 5 : ℝ≥0))) ∧
    floodRangeDistinguisher 5 2
      ((2 : ZMod 5) + bitsToZMod 5 (BitString.equivFin 2 |>.symm ⟨3, by decide⟩)) = pure true := by
  refine ⟨Game.IndistinguishableWithin.not_of_lt 0 () _ rfl ?_,
    Game.IndistinguishableWithin.not_of_lt 0 () _ rfl ?_,
    Game.IndistinguishableWithin.not_of_lt 0 () _ rfl ?_, ?_⟩
  · rw [advantage_floodRange_tight (q := 7) (len := 1 + 1) (x := 3) (by decide) (by decide)]
    norm_num
  · rw [advantage_floodRange_noSlack (q := 5) (len := 1) (x := 2) (by decide) (by decide)]
    norm_num
  · rw [advantage_floodRange_tight (q := 5) (len := 2) (x := 1) (by decide) (by decide)]
    norm_num
  · exact congrArg pure (by decide)

/-! ### 3. Beaver squaring `< 1` regime, `q = 2` degeneracy, and root-leak `< 1` attack -/

/-- Same-game `2 / 7 < 1` soundness and `< 2 / 7` sharpness on `squareSacrificeCheatGame 7 1 1`,
first non-trivial `< 1` prime `2 / 3 < 1` at `q = 3`, and the `q = 2` root-collision boundary:
over `ZMod 2`, `-1 = 1`, so `squareSacrificeCheatGame 2 1 1 () 0` succeeds with exact probability
`1 / 2 ≠ (2 : ℝ≥0) / 2`. -/
example :
    ((2 : ℝ≥0) / 3 < 1) ∧
    ((2 : ℝ≥0) / 7 < 1) ∧
    Game.SuccWithin (squareSacrificeCheatGame 7 1 1) (fun _ (_ : Unit) _ => True)
      (fun _ _ => 2 / 7) ∧
    (¬ Game.SuccWithin (squareSacrificeCheatGame 7 1 1)
      (fun _ (_ : Unit) A => A = ()) (fun _ _ => (1 / 7 : ℝ≥0))) ∧
    Game.succProbability (squareSacrificeCheatGame 2 1 1 () 0) = (1 / 2 : ℝ≥0) ∧
    Game.succProbability (squareSacrificeCheatGame 2 1 1 () 0) ≠ (2 / 2 : ℝ≥0) := by
  have h2 : Game.succProbability (squareSacrificeCheatGame 2 1 1 () 0) = (1 / 2 : ℝ≥0) := by
    rw [Game.succProbability, squareSacrificeCheatGame, squareSacrificePairGame, ProbComp.eval_bind,
      PMF.bind_apply, tsum_fintype]
    have hsum : (∑ t : ZMod 2, (ProbComp.eval (ProbComp.uniform (ZMod 2))) t *
        (ProbComp.eval (pure (decide (t * t * 1 = 1)))) true) = (2 : ℝ≥0∞)⁻¹ := by
      have h01 : (∑ t : ZMod 2, (ProbComp.eval (ProbComp.uniform (ZMod 2))) t *
          (ProbComp.eval (pure (decide (t * t * 1 = 1)))) true) =
          (ProbComp.eval (ProbComp.uniform (ZMod 2))) 0 *
            (ProbComp.eval (pure (decide ((0 : ZMod 2) * 0 * 1 = 1)))) true +
          (ProbComp.eval (ProbComp.uniform (ZMod 2))) 1 *
            (ProbComp.eval (pure (decide ((1 : ZMod 2) * 1 * 1 = 1)))) true :=
        Fin.sum_univ_two _
      rw [h01]
      simp [ProbComp.eval_uniform, ProbComp.eval_pure, PMF.uniformOfFintype_apply,
        PMF.pure_apply, ZMod.card]
    rw [hsum]
    simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  refine ⟨by norm_num, by norm_num, succWithin_squareSacrificeCheatGame (q := 7) (by decide) 1 _,
    Game.SuccWithin.not_of_lt 0 () () rfl ?_, h2, ?_⟩
  · rw [succProbability_squareSacrificeCheatGame_one (q := 7) (by decide)]
    norm_num
  · rw [h2]
    norm_num

/-- Concrete `< 1` root-leakage refutation over `ZMod 7` (`ε = 1 / 4 < 1 / 2 < 1`), contrasting
with `0`-error joint `(r², bit)` uniformity. -/
example :
    ((1 / 2 : ℝ≥0) < 1) ∧
    (¬ Game.IndistinguishableWithin (randBitRootLeakRealGame 7) (randBitRootLeakIdealGame 7)
      (fun _ (_ : Unit) D => D = randBitRootLeakDistinguisher 7) (fun _ _ => (1 / 4 : ℝ≥0))) := by
  refine ⟨by norm_num, Game.IndistinguishableWithin.not_of_lt 0 () _ rfl ?_⟩
  rw [advantage_randBitRootLeakDistinguisher (q := 7)]
  norm_num

/-- Empty-party (`m = 0`) boundary for `maskedSquareOpeningRealGame` (outside the `[NeZero m]`
domain of `indistinguishableWithin_maskedSquareOpening`), unfolding `maskedSquareOpeningRealGame`
through the exposed `sampleSquareShares` definition. -/
example :
    maskedSquareOpeningRealGame 7 0 Fin.elim0 (fun d => pure (decide (d = 0))) 0 =
      PMF.pure true := by
  simp [maskedSquareOpeningRealGame, sampleSquareShares, localMaskedSquareOpening,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_uniform, ProbComp.eval_pure,
    Function.comp_def, PMF.bind_const]

end CslibFrontierTests.Crypto.ConcreteMpcCombinerDaBitSquaring

end ConcreteMpcCombinerDaBitSquaringSection

/-! ## ConcreteMpcMalicious -/

section ConcreteMpcMaliciousSection

namespace Cslib.Crypto.Protocols.ConcreteMpcMaliciousTests

open Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Malicious
open CslibFrontierTests.Crypto.MaliciousMPC
open scoped ENNReal NNReal

/-! ### 1. Positive delivery, fairness, and blame regression on existing fixtures -/

/-- `idealXorRealModel` lifts through `StatisticallyMaliciousSecure.indistinguishableWithin`,
`ComputationallyMaliciousSecure.of_indistinguishableWithin`, and
`StatisticallyMaliciousSecure.abort_succWithin` with `0` concrete error across every `Within`,
and `noisyConstModel` lifts with nonzero `ε = 1 / 4`. -/
private theorem positive_idealXorRealModel_delivery_concrete {C : Finset (Fin 2)}
    (hC : C.card ≤ 2) (A : ∀ _lam, idealXorRealModel.Adv C) (t : Fin 2 → Bool)
    {Resource : Type*}
    (WithinD : ℕ → Resource →
      (∀ lam, ExecutionOutcome (Fin 2) (fun _ => Bool) C (idealXorRealModel.AdvOut (A lam)) →
        Game) → Prop)
    (WithinA : ℕ → Resource → (∀ _lam, idealXorRealModel.Adv C) → Prop) :
    (∃ S : ∀ _lam, IdealSimulator .delivery (Fin 2) (fun _ => Bool) (fun _ => Bool) C
        ((i : C) → Bool),
      Game.IndistinguishableWithin (maliciousRealGame (fun _ => idealXorRealModel) C A t)
        (maliciousIdealGame .delivery xorFunc C (fun _ => (i : C) → Bool) S t)
        WithinD (fun _ _ => 0)) ∧
      ComputationallyMaliciousSecure .delivery 2 (fun _ => idealXorRealModel) xorFunc
        (fun _ _ => True) (fun _ _ _ => True) (fun _ _ _ => True) ∧
      Game.SuccWithin (maliciousAbortGame (fun _ => idealXorRealModel) C t)
        WithinA (fun _ _ => 0) := by
  have hstat : ∀ _lam : ℕ, StatisticallyMaliciousSecure .delivery 2 0 idealXorRealModel xorFunc :=
    fun _ => perfectMaliciousSecure_idealXorRealModel.statisticallySecure
  obtain ⟨S, hS⟩ := StatisticallyMaliciousSecure.indistinguishableWithin hstat hC A
  refine ⟨⟨S, hS t WithinD⟩, ?_, StatisticallyMaliciousSecure.abort_succWithin hstat hC t WithinA⟩
  refine ComputationallyMaliciousSecure.of_indistinguishableWithin
    (fun _ _ _ (_ : Unit) _ => True) (fun _ _ _ _ => 0) (fun _ => True)
    (fun C' hC' A' _ => ?_) (fun _ _ _ _ _ _ => ⟨fun _ => (), trivial, fun _ => trivial⟩)
    (fun _ _ _ _ _ _ => negligible_zero)
  obtain ⟨S', hS'⟩ := StatisticallyMaliciousSecure.indistinguishableWithin hstat hC' A'
  exact ⟨S', trivial, fun t' => hS' t' (fun _ (_ : Unit) _ => True)⟩

/-- `noisyConstModel` lifts through `StatisticallyMaliciousSecure.indistinguishableWithin` and
`StatisticallyMaliciousSecure.abort_succWithin` with nonzero error `1 / 4`. -/
private theorem positive_noisyConstModel_delivery_concrete {C : Finset (Fin 2)}
    (hC : C.card ≤ 1) (A : ∀ _lam, noisyConstModel.Adv C) (t : Fin 2 → PUnit)
    {Resource : Type*}
    (WithinD : ℕ → Resource →
      (∀ lam, ExecutionOutcome (Fin 2) (fun _ => Bool) C (noisyConstModel.AdvOut (A lam)) →
        Game) → Prop)
    (WithinA : ℕ → Resource → (∀ _lam, noisyConstModel.Adv C) → Prop) :
    (∃ S : ∀ _lam, IdealSimulator .delivery (Fin 2) (fun _ => PUnit) (fun _ => Bool) C PUnit,
      Game.IndistinguishableWithin (maliciousRealGame (fun _ => noisyConstModel) C A t)
        (maliciousIdealGame .delivery constFalseFunc C (fun _ => PUnit) S t)
        WithinD (fun _ _ => (1 / 4 : ℝ≥0))) ∧
      Game.SuccWithin (maliciousAbortGame (fun _ => noisyConstModel) C t)
        WithinA (fun _ _ => (1 / 4 : ℝ≥0)) := by
  have hstat : ∀ _lam : ℕ,
      StatisticallyMaliciousSecure .delivery 1 ((1 / 4 : ℝ≥0) : ℝ≥0∞)
        noisyConstModel constFalseFunc :=
    fun _ => (show ((1 / 4 : ℝ≥0) : ℝ≥0∞) = 1 / 4 by norm_num) ▸
      statisticallyMaliciousSecure_noisyConstModel
  obtain ⟨S, hS⟩ := StatisticallyMaliciousSecure.indistinguishableWithin hstat hC A
  exact ⟨⟨S, hS t WithinD⟩, StatisticallyMaliciousSecure.abort_succWithin hstat hC t WithinA⟩

/-- `detectableFairXorModel` lifts via `StatisticallyDetectableFairSecure.falseBlame_succWithin`,
`StatisticallyMaliciousSecure.selectiveAbort_succWithin` (`.toFairSecure.statisticallySecure`),
and `StatisticallyMaliciousSecure.indistinguishableWithin` with `0` error. -/
private theorem positive_detectableFairXorModel_blame_and_fair_concrete {C : Finset (Fin 2)}
    (hC : C.card ≤ 1) (A : ∀ _lam, detectableFairXorModel.toRealModel.Adv C) (t : Fin 2 → Bool)
    {Resource : Type*}
    (WithinB : ℕ → Resource → (∀ _lam, detectableFairXorModel.Adv C) → Prop)
    (WithinU : ℕ → Resource → (∀ _lam, detectableFairXorModel.toRealModel.Adv C) → Prop)
    (WithinD : ℕ → Resource →
      (∀ lam, ExecutionOutcome (Fin 2) (fun _ => Bool) C
        (detectableFairXorModel.toRealModel.AdvOut (A lam)) → Game) →
      Prop) :
    Game.SuccWithin (detectableFalseBlameGame (fun _ => detectableFairXorModel) C t)
        WithinB (fun _ _ => 0) ∧
      Game.SuccWithin
        (maliciousSelectiveAbortGame (fun _ => detectableFairXorModel.toRealModel) C t)
        WithinU (fun _ _ => 0) ∧
      ∃ S : ∀ _lam, IdealSimulator .fair (Fin 2) (fun _ => Bool) (fun _ => Bool) C
          (detectableFairXorModel.toRealModel.AdvOut (A _lam)),
        Game.IndistinguishableWithin
          (maliciousRealGame (fun _ => detectableFairXorModel.toRealModel) C A t)
          (maliciousIdealGame .fair xorFunc C
            (fun lam => detectableFairXorModel.toRealModel.AdvOut (A lam)) S t)
          WithinD (fun _ _ => 0) := by
  have hdet : ∀ _lam : ℕ, StatisticallyDetectableFairSecure 1 ((0 : ℝ≥0) : ℝ≥0∞)
      detectableFairXorModel xorFunc :=
    fun _ => by
      simpa only [ENNReal.coe_zero] using
        perfectDetectableFairSecure_detectableFairXorModel.statisticallySecure
  have hfair : ∀ _lam : ℕ, StatisticallyMaliciousSecure .fair 1 0
      detectableFairXorModel.toRealModel xorFunc :=
    fun _ => perfectDetectableFairSecure_detectableFairXorModel.toFairSecure.statisticallySecure
  obtain ⟨S, hS⟩ := StatisticallyMaliciousSecure.indistinguishableWithin hfair hC A
  exact ⟨StatisticallyDetectableFairSecure.falseBlame_succWithin hdet hC t WithinB,
    StatisticallyMaliciousSecure.selectiveAbort_succWithin hfair hC t WithinU,
    ⟨S, hS t WithinD⟩⟩

/-! ### 2. Test-local toy models and abstract execution-rejection witnesses -/

/-- Two-party model over `Bool` wires where corrupted party `0` supplies a wire-flip flag applied
to honest party `1`'s deterministic output relative to `OptFunctionality.ofDeterministic f`. -/
private noncomputable def unauthenticatedMacRealModel
    (f : (∀ _ : Fin 2, Option Bool) → ∀ _ : Fin 2, Bool) :
    RealModel (Fin 2) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := Bool
  baseline _ := default
  AdvOut _ := Bool
  exec {C} flip t :=
    ((OptFunctionality.ofDeterministic f) (fun i => some (t i))).map fun y =>
      ⟨fun i _ => if (0 : Fin 2) ∈ C then some (xor (y i) flip) else some (y i), flip⟩

/-- Active wire-flipping adversary `flip = true` for `unauthenticatedMacRealModel`. -/
private def wireFlipAdversary (f : (∀ _ : Fin 2, Option Bool) → ∀ _ : Fin 2, Bool) :
    ∀ (_lam : ℕ), (unauthenticatedMacRealModel f).Adv {0} :=
  fun _ => true

/-- Distinguisher checking whether honest party `1` received `some (!expected)` instead of
`some expected`. -/
private noncomputable def wrongBoolOutputDistinguisher (expected : Bool) :
    ∀ (_lam : ℕ), ExecutionOutcome (Fin 2) (fun _ => Bool) {0} Bool → Game :=
  fun _ o => PMF.pure (decide (o.honestOut 1 (by decide) = some (!expected)))

/-- In this constant-output two-party toy model with coalition `{0}`, `wireFlipAdversary` flips
party `1`'s output with advantage `1`, refuting any `< 1` bound over `{Within}` admitting
`wrongBoolOutputDistinguisher`. -/
private theorem not_unauthenticatedMac_indistinguishableWithin_lt
    (f : (∀ _ : Fin 2, Option Bool) → ∀ _ : Fin 2, Bool) (g : OutputGuarantee)
    (y : ∀ _i : Fin 2, Bool) (hf : ∀ a, f a = y)
    (S : ∀ _lam, IdealSimulator g (Fin 2) (fun _ => Bool) (fun _ => Bool) {0} Bool)
    {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ _lam, ExecutionOutcome (Fin 2) (fun _ => Bool) {0} Bool → Game) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (lam : ℕ) (r : Resource)
    (hw : Within lam r (wrongBoolOutputDistinguisher (y 1))) (hε : ε lam r < 1) :
    ¬ Game.IndistinguishableWithin
        (maliciousRealGame (fun _ => unauthenticatedMacRealModel f) {0} (wireFlipAdversary f)
          (fun _ => false))
        (maliciousIdealGame g (OptFunctionality.ofDeterministic f) {0} (fun _ => Bool) S
          (fun _ => false))
        Within ε := by
  intro hsec
  have hreal : maliciousRealGame (fun _ => unauthenticatedMacRealModel f) {0}
      (wireFlipAdversary f) (fun _ => false) (wrongBoolOutputDistinguisher (y 1)) lam =
      PMF.pure true := by
    simp [maliciousRealGame, unauthenticatedMacRealModel, wireFlipAdversary,
      wrongBoolOutputDistinguisher, OptFunctionality.ofDeterministic, hf, PMF.map, PMF.pure_bind]
  have hideal : maliciousIdealGame g (OptFunctionality.ofDeterministic f) {0} (fun _ => Bool) S
      (fun _ => false) (wrongBoolOutputDistinguisher (y 1)) lam = PMF.pure false := by
    have hnone : ∀ o ∈ (idealExec g (OptFunctionality.ofDeterministic f) {0} (S lam)
        (fun _ => false)).support,
        wrongBoolOutputDistinguisher (y 1) lam o = PMF.pure false := by
      intro o ho
      have ho' : ∃ Sa : AbortSimulator (Fin 2) (fun _ => Bool) (fun _ => Bool) {0} Bool,
          o ∈ (idealWithAbort (OptFunctionality.ofDeterministic f) {0} Sa
            (fun _ => false)).support := by
        cases g with
        | delivery =>
          rw [idealExec, ← idealWithAbort_delivery_toAbortSimulator] at ho
          exact ⟨_, ho⟩
        | fair =>
          rw [idealExec, ← idealWithAbort_toAbortSimulator] at ho
          exact ⟨_, ho⟩
        | withAbort => exact ⟨_, ho⟩
      obtain ⟨_, ho''⟩ := ho'
      obtain ⟨t'C, ht'C⟩ := exists_effectiveInput_of_mem_support_idealWithAbort_deterministic ho''
      have hne : o.honestOut 1 (by decide) ≠ some (!(y 1)) := fun h => by
        have hfalse := (ht'C 1 (by decide) (!(y 1)) h).trans (congrFun (hf _) 1)
        cases hy1 : y 1 <;> simp [hy1] at hfalse
      simp [wrongBoolOutputDistinguisher, hne]
    exact (PMF.bind_congr_on_support _ _ _ hnone).trans (PMF.bind_const _ _)
  have hadv : Game.advantage
      (maliciousRealGame (fun _ => unauthenticatedMacRealModel f) {0} (wireFlipAdversary f)
        (fun _ => false) (wrongBoolOutputDistinguisher (y 1)) lam)
      (maliciousIdealGame g (OptFunctionality.ofDeterministic f) {0} (fun _ => Bool) S
        (fun _ => false) (wrongBoolOutputDistinguisher (y 1)) lam) = 1 := by
    rw [hreal, hideal]
    simp [Game.advantage, Game.succProbability]
  exact absurd (hadv.ge.trans (hsec lam r _ hw)) (not_le_of_gt hε)

/-- Three-party unanimous-abort toy model where coalition `{0}` causes both honest parties `1`
and `2` to receive `none` while outputting `advOut = true`. -/
private noncomputable def unanimousAbortFin3Model :
    RealModel.{0, 0} (Fin 3) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := Unit
  baseline _ := ()
  AdvOut _ := Bool
  exec {C} _ _ :=
    PMF.pure ⟨fun _ _ => if (0 : Fin 3) ∈ C then none else some false, true⟩

/-- Positive witness on `Fin 3`: unanimous abort passes `ExecutionOutcome.IsUnanimous` and has
probability `0` in `maliciousSelectiveAbortGame`. -/
private theorem positive_unanimousAbortFin3_succProbability_eq_zero (lam : ℕ) :
    Game.succProbability (maliciousSelectiveAbortGame (fun _ => unanimousAbortFin3Model) {0}
      (fun _ => false) (fun _ => ()) lam) = 0 := by
  have hunan : (⟨fun _ (_ : _ ∉ ({0} : Finset (Fin 3))) => (none : Option Bool), true⟩ :
      ExecutionOutcome (Fin 3) (fun _ => Bool) {0} Bool).IsUnanimous :=
    ExecutionOutcome.Aborted.isUnanimous fun _ _ => rfl
  simp [maliciousSelectiveAbortGame, unanimousAbortFin3Model, PMF.map, PMF.pure_bind, hunan,
    Game.succProbability]

/-- Three-party toy model where coalition `{0}` selectively cheats: `cheat = true` gives partial
delivery (party `1` receives `some false`, party `2` aborts with `none`) when `0 ∈ C`, while
`cheat = false` delivers `some false` to both honest parties. -/
private noncomputable def selectiveAbortRealModel :
    RealModel (Fin 3) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := Bool
  baseline _ := default
  AdvOut _ := PUnit
  exec {C} cheat _ :=
    PMF.pure
      ⟨fun i _ => if cheat ∧ (0 : Fin 3) ∈ C ∧ i = 2 then none else some false, PUnit.unit⟩

/-- Selective-abort witness `cheat = true` for `selectiveAbortRealModel`. -/
private def selectiveAbortAdversary : ∀ (_lam : ℕ), selectiveAbortRealModel.Adv {0} :=
  fun _ => true

private theorem not_selectiveAbort_abort_succWithin_lt {Resource : Type*}
    (Within : ℕ → Resource → (∀ (_lam : ℕ), selectiveAbortRealModel.Adv {0}) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (lam : ℕ) (r : Resource)
    (hw : Within lam r selectiveAbortAdversary) (hε : ε lam r < 1) :
    ¬ Game.SuccWithin (maliciousAbortGame (fun _ => selectiveAbortRealModel) {0} (fun _ => false))
        Within ε := by
  intro hsec
  have h1 : Game.succProbability (maliciousAbortGame (fun _ => selectiveAbortRealModel) {0}
      (fun _ => false) selectiveAbortAdversary lam) = 1 := by
    have hnot : ¬ (⟨fun i (_ : i ∉ ({0} : Finset (Fin 3))) =>
        if i = 2 then (none : Option Bool) else some false, PUnit.unit⟩ :
        ExecutionOutcome (Fin 3) (fun _ => Bool) {0} PUnit).Delivered := by
      intro hd
      have h2 := hd 2 (by decide)
      simp at h2
    simp [maliciousAbortGame, selectiveAbortRealModel, selectiveAbortAdversary, PMF.map,
      PMF.pure_bind, hnot, Game.succProbability]
  exact absurd (h1.ge.trans (hsec lam r _ hw)) (not_le_of_gt hε)

/-- Negative witness on `Fin 3`: `selectiveAbortRealModel` with one honest `some` and one honest
`none` wins `maliciousSelectiveAbortGame` with probability `1`. -/
private theorem selectiveAbort_fin3_succProbability_eq_one (lam : ℕ) :
    Game.succProbability (maliciousSelectiveAbortGame (fun _ => selectiveAbortRealModel) {0}
      (fun _ => false) selectiveAbortAdversary lam) = 1 := by
  have hnot : ¬ (⟨fun i (_ : i ∉ ({0} : Finset (Fin 3))) =>
      if i = 2 then (none : Option Bool) else some false, PUnit.unit⟩ :
      ExecutionOutcome (Fin 3) (fun _ => Bool) {0} PUnit).IsUnanimous := by
    rintro (hd | ha)
    · have h2 := hd 2 (by decide); simp at h2
    · have h1' := ha 1 (by decide); simp at h1'
  simp [maliciousSelectiveAbortGame, selectiveAbortRealModel, selectiveAbortAdversary, PMF.map,
    PMF.pure_bind, hnot, Game.succProbability]

private theorem not_selectiveAbort_selectiveAbort_succWithin_lt {Resource : Type*}
    (Within : ℕ → Resource → (∀ (_lam : ℕ), selectiveAbortRealModel.Adv {0}) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (lam : ℕ) (r : Resource)
    (hw : Within lam r selectiveAbortAdversary) (hε : ε lam r < 1) :
    ¬ Game.SuccWithin
        (maliciousSelectiveAbortGame (fun _ => selectiveAbortRealModel) {0} (fun _ => false))
        Within ε := by
  intro hsec
  exact absurd ((selectiveAbort_fin3_succProbability_eq_one lam).ge.trans (hsec lam r _ hw))
    (not_le_of_gt hε)

/-- Detectable-abort toy model whose adversary sets `blame := some target` directly. -/
private noncomputable def falseBlameRealModel :
    DetectableFairModel (Fin 2) (fun _ => Bool) (fun _ => Bool) where
  Adv _ := Fin 2
  baseline _ := default
  AdvOut _ := PUnit
  exec target _ := PMF.pure ⟨⟨fun _ _ => none, PUnit.unit⟩, some target⟩

private def falseBlameAdversary : ∀ (_lam : ℕ), falseBlameRealModel.Adv {0} :=
  fun _ => (1 : Fin 2)

private theorem not_falseBlame_succWithin_lt {Resource : Type*}
    (Within : ℕ → Resource → (∀ (_lam : ℕ), falseBlameRealModel.Adv {0}) → Prop)
    {ε : ℕ → Resource → ℝ≥0} (lam : ℕ) (r : Resource)
    (hw : Within lam r falseBlameAdversary) (hε : ε lam r < 1) :
    ¬ Game.SuccWithin (detectableFalseBlameGame (fun _ => falseBlameRealModel) {0} (fun _ => false))
        Within ε := by
  intro hsec
  have h1 : Game.succProbability (detectableFalseBlameGame (fun _ => falseBlameRealModel) {0}
      (fun _ => false) falseBlameAdversary lam) = 1 := by
    have heq : detectableFalseBlameGame (fun _ => falseBlameRealModel) {0} (fun _ => false)
        falseBlameAdversary lam = PMF.pure true := by
      rw [detectableFalseBlameGame]
      simp only [falseBlameRealModel, falseBlameAdversary, PMF.map, PMF.pure_bind]
      exact congrArg PMF.pure (decide_eq_true ⟨(1 : Fin 2), rfl, by decide⟩)
    simp [heq, Game.succProbability]
  exact absurd (h1.ge.trans (hsec lam r _ hw)) (not_le_of_gt hε)

private def constFalseDetFun : (∀ _ : Fin 2, Option Bool) → ∀ _ : Fin 2, Bool :=
  fun _ _ => false

/-- Concrete regression combining positive lifts on `idealXorRealModel`, `noisyConstModel`, and
`detectableFairXorModel` with abstract rejection witnesses on the test-local toy models. -/
example (t : Fin 2 → Bool)
    (Adet : ∀ _lam : ℕ, detectableFairXorModel.toRealModel.Adv {0})
    (S : ∀ _lam, IdealSimulator .delivery (Fin 2) (fun _ => Bool) (fun _ => Bool) {0} Bool) :
    (∃ Sid : ∀ _lam, IdealSimulator .delivery (Fin 2) (fun _ => Bool) (fun _ => Bool) {0}
        ((i : ({0} : Finset (Fin 2))) → Bool),
      Game.IndistinguishableWithin (maliciousRealGame (fun _ => idealXorRealModel) {0}
        (fun _ _ => (fun _ => none)) t)
        (maliciousIdealGame .delivery xorFunc {0}
          (fun _ => (i : ({0} : Finset (Fin 2))) → Bool) Sid t)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0)) ∧
    Game.SuccWithin (maliciousAbortGame (fun _ => noisyConstModel) {0} (fun _ => PUnit.unit))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) ∧
    Game.SuccWithin (detectableFalseBlameGame (fun _ => detectableFairXorModel) {0} t)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
    ¬ Game.IndistinguishableWithin
        (maliciousRealGame (fun _ => unauthenticatedMacRealModel constFalseDetFun) {0}
          (wireFlipAdversary constFalseDetFun) (fun _ => false))
        (maliciousIdealGame .delivery (OptFunctionality.ofDeterministic constFalseDetFun) {0}
          (fun _ => Bool) S (fun _ => false))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    Game.succProbability (maliciousSelectiveAbortGame (fun _ => unanimousAbortFin3Model) {0}
        (fun _ => false) (fun _ => ()) 0) = 0 ∧
    ¬ Game.SuccWithin
        (maliciousAbortGame (fun _ => selectiveAbortRealModel) {0} (fun _ => false))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin
        (maliciousSelectiveAbortGame (fun _ => selectiveAbortRealModel) {0} (fun _ => false))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.SuccWithin
        (detectableFalseBlameGame (fun _ => falseBlameRealModel) {0} (fun _ => false))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hpos1 := positive_idealXorRealModel_delivery_concrete (C := {0}) (by decide)
    (fun _ _ => (fun _ => none)) t (fun _ (_ : Unit) _ => True) (fun _ (_ : Unit) _ => True)
  have hposNoisy := positive_noisyConstModel_delivery_concrete (C := {0}) (by decide)
    (fun _ => PUnit.unit) (fun _ => PUnit.unit) (fun _ (_ : Unit) _ => True)
    (fun _ (_ : Unit) _ => True)
  have hpos2 :=
    positive_detectableFairXorModel_blame_and_fair_concrete (C := {0}) (by decide) Adet t
      (fun _ (_ : Unit) _ => True) (fun _ (_ : Unit) _ => True) (fun _ (_ : Unit) _ => True)
  exact ⟨hpos1.1, hposNoisy.2, hpos2.1,
    not_unauthenticatedMac_indistinguishableWithin_lt constFalseDetFun .delivery
      (fun _ => false) (fun _ => rfl) S (fun (_ : ℕ) (_ : Unit) _ => True) 0 () trivial
      (by norm_num),
    positive_unanimousAbortFin3_succProbability_eq_zero 0,
    not_selectiveAbort_abort_succWithin_lt (fun _ _ _ => True) 0 () trivial (by norm_num),
    not_selectiveAbort_selectiveAbort_succWithin_lt (fun _ _ _ => True) 0 () trivial (by norm_num),
    not_falseBlame_succWithin_lt (fun _ _ _ => True) 0 () trivial (by norm_num)⟩

end Cslib.Crypto.Protocols.ConcreteMpcMaliciousTests

end ConcreteMpcMaliciousSection

/-! ## ConcreteMpcYaoPlainComposition -/

section ConcreteMpcYaoPlainCompositionSection

namespace Cslib.Crypto.Protocols.ConcreteMpcYaoPlainCompositionTests

open Cslib.Crypto
open Cslib.Crypto.Garbling
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Yao
open Cslib.Probability
open scoped NNReal

/-- 2-input `AND` projective garbling scheme encoding wire bits identically as `[b]` (leaks input
tokens while satisfying `G.Correct` and `G.encode = projectiveEncode`). -/
private def leakyAndGarbling : Garbling.Scheme Unit where
  inLen _ := 2
  outLen _ := 1
  size _ := 1
  ev _ x := [x.getD 0 false && x.getD 1 false]
  coinLen _ _ _ _ := 0
  gb _ _ _ := ⟨[], [false, true, false, true], []⟩
  encode := projectiveEncode
  evalGarbled _ X := X
  decode _ Y := some [Y.getD 0 false && Y.getD 1 false]

private theorem leakyAndGarbling_correct : leakyAndGarbling.Correct := by
  intro k _ _ x hx g hg
  rw [Scheme.mem_support_eval_garble_iff] at hg
  rcases hg with ⟨coins, hlen, rfl⟩
  have hx2 : x.length = 2 := hx
  rcases x with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hx2
  cases a <;> cases b <;>
    exact by
      simp only [leakyAndGarbling]
      decide

/-- Two-round plain-model `noOracleSpec` OT schedule sending the receiver's choice bit `q 1 0` in
the clear to the sender (`transparentChoiceOTProtocol`). -/
private def transparentOTSchedule : Schedule 2 noOracleSpec :=
  [.message 1 0 (Fin 1 → Bool), .message 0 1 (Fin 1 → List Bool)]

/-- Plain-model transparent OT protocol leaking receiver choice bits to party `0`. -/
private noncomputable def transparentChoiceOTProtocol :
    Protocol 2 noOracleSpec transparentOTSchedule
      ((batchOTSpec 1 (List Bool)).Query ()) (fun _ => Unit)
      ((batchOTSpec 1 (List Bool)).Answer ()) where
  sampleCoins _ := pure ()
  steps := .message (fun (choice, _) => choice)
    (.message (fun ((offer, _), recv) j => offer j (recv rfl j))
      (.done fun (i : Fin 2) => match i with | 0 => fun _ => () | 1 => fun (_, recv) => recv rfl))

/-- Plain-model faithful OT schedule (sender sends offer table to receiver). -/
private def faithfulOTSchedule : Schedule 2 noOracleSpec :=
  [.message 0 1 (Fin 1 → Bool → List Bool)]

/-- Plain-model faithful OT protocol where sender sends the offer pair `q 0` to receiver
and receiver selects locally (`faithfulOneBitOTProtocol`), hiding `q 1` from party `0`. -/
private noncomputable def faithfulOneBitOTProtocol :
    Protocol 2 noOracleSpec faithfulOTSchedule
      ((batchOTSpec 1 (List Bool)).Query ()) (fun _ => Unit)
      ((batchOTSpec 1 (List Bool)).Answer ()) where
  sampleCoins _ := pure ()
  steps := .message (fun (offer, _) => offer)
    (.done fun i => match i with
      | 0 => fun _ => ()
      | 1 => fun ((choice, _), recv) j => recv rfl j (choice j))

private abbrev andParams : Params leakyAndGarbling :=
  ⟨(), 1, by decide⟩

private def andInput (x₀ x₁ : Bool) : (i : Fin 2) → Input andParams i :=
  Fin.cases (fun _ => x₀) (fun _ _ => x₁)

private def otLeakChoiceDistinguisher :
    ∀ (_n : ℕ), ((i : ({0} : Finset (Fin 2))) →
      PartyView (Input andParams) (Schedule.ComposedCoins (fun _ => fun _ => Unit) Coins
        (schedule andParams)) (Schedule.compose (fun _ => transparentOTSchedule)
        (schedule andParams)) i) × ((i : Fin 2) → List Bool) → ProbComp Bool :=
  fun _ ⟨v, _⟩ =>
    let view0 : PartyView (Input andParams)
        (Schedule.ComposedCoins (fun _ => fun _ => Unit) Coins (schedule andParams))
        (Schedule.compose (fun _ => transparentOTSchedule) (schedule andParams)) 0 :=
      v ⟨0, by decide⟩
    let ⟨_, otChoice, _⟩ := view0.received
    pure (otChoice rfl 0)

private theorem protocol_leakyAnd_sampleCoins (n : ℕ) :
    (protocol leakyAndGarbling n andParams).sampleCoins =
      fun i => pure (Fin.cases (motive := fun i => Coins i) [] (fun _ => ()) i) := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  change BitString.sampleList (leakyAndGarbling.coins n ()) = pure []
  simp [Scheme.coins, leakyAndGarbling, BitString.sampleList]

/-- Real-vs-real advantage-`1` break when OT leaks the receiver's choice bit
(`transparentChoiceOTProtocol`): distinguishes real executions on `(false, false)` vs
`(false, true)` and refutes `< 1` bounds over arbitrary `{Within}`. -/
private theorem not_transparentOT_composed_indistinguishableWithin_lt {Resource : Type*}
    (Within : ℕ → Resource → _ → Prop) {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r otLeakChoiceDistinguisher) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            transparentChoiceOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput false false))
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            transparentChoiceOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput false true))
        Within ε := by
  have hreal : ∀ b : Bool,
      composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
          transparentChoiceOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput false b)
        otLeakChoiceDistinguisher n =
        PMF.pure b := by
    intro b
    unfold composeOuterRealGame composedProtocol
    erw [Protocol.realJoint_compose_eq_kernelRun]
    rw [protocol_leakyAnd_sampleCoins, ProbComp.eval_pi_pure, PMF.pure_bind]
    simp only [protocol, oneSidedProtocol, Composition.kernelRun, Protocol.realJoint]
    erw [Protocol.evalWith_eq]
    dsimp only [transparentChoiceOTProtocol]
    rw [ProbComp.eval_pi_pure, PMF.pure_bind]
    erw [Steps.evalWith_message, Steps.evalWith_message, Steps.evalWith_done]
    simp only [PMF.map, Function.comp_def]
    repeat erw [PMF.pure_bind]
    simp only [otLeakChoiceDistinguisher, transferQuery, andInput,
      Round.deliverMessage, Fin.cases_zero, Fin.cases_succ]
    erw [ProbComp.eval_pure]
    cases b <;> rfl
  have hadv : Game.advantage
      (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
          transparentChoiceOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput false false)
        otLeakChoiceDistinguisher n)
      (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
          transparentChoiceOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput false true)
        otLeakChoiceDistinguisher n) = 1 := by
    rw [hreal false, hreal true]
    simp [Game.advantage, Game.succProbability]
  exact Game.IndistinguishableWithin.not_of_lt n r otLeakChoiceDistinguisher hw
    (lt_of_lt_of_eq hε hadv.symm)

private def garbleTokenLeakDistinguisher :
    ∀ (_n : ℕ), ((i : ({1} : Finset (Fin 2))) →
      PartyView (Input andParams) (Schedule.ComposedCoins (fun _ => fun _ => Unit) Coins
        (schedule andParams)) (Schedule.compose (fun _ => faithfulOTSchedule)
        (schedule andParams)) i) × ((i : Fin 2) → List Bool) → ProbComp Bool :=
  fun _ ⟨v, _⟩ =>
    let view1 : PartyView (Input andParams)
        (Schedule.ComposedCoins (fun _ => fun _ => Unit) Coins (schedule andParams))
        (Schedule.compose (fun _ => faithfulOTSchedule) (schedule andParams)) 1 :=
      v ⟨1, by decide⟩
    let ⟨msg, _⟩ := view1.received
    pure (((msg rfl).labels.headD []).headD false)

/-- Real-vs-real advantage-`1` break when garbling leaks input wire bits (`leakyAndGarbling`):
distinguishes real executions on `(false, false)` vs `(true, false)` (matching `AND` output
`[false]`) and refutes `< 1` bounds over arbitrary `{Within}`. -/
private theorem not_leakyGarbling_composed_indistinguishableWithin_lt {Resource : Type*}
    (Within : ℕ → Resource → _ → Prop) {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (hw : Within n r garbleTokenLeakDistinguisher) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            faithfulOneBitOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput false false))
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            faithfulOneBitOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput true false))
        Within ε := by
  have hreal : ∀ b : Bool,
      composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
          faithfulOneBitOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput b false)
        garbleTokenLeakDistinguisher n =
        PMF.pure b := by
    intro b
    unfold composeOuterRealGame composedProtocol
    erw [Protocol.realJoint_compose_eq_kernelRun]
    rw [protocol_leakyAnd_sampleCoins, ProbComp.eval_pi_pure, PMF.pure_bind]
    simp only [protocol, oneSidedProtocol, Composition.kernelRun, Protocol.realJoint]
    erw [Protocol.evalWith_eq]
    dsimp only [faithfulOneBitOTProtocol]
    rw [ProbComp.eval_pi_pure, PMF.pure_bind]
    erw [Steps.evalWith_message, Steps.evalWith_done]
    simp only [PMF.map, Function.comp_def]
    repeat erw [PMF.pure_bind]
    simp only [garbleTokenLeakDistinguisher, garblerMessage, leakyAndGarbling, projectiveToken,
      BitString.listRow, andInput, ProbComp.eval_pure, Round.deliverMessage]
    cases b <;> rfl
  have hadv : Game.advantage
      (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
          faithfulOneBitOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput false false)
        garbleTokenLeakDistinguisher n)
      (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
          faithfulOneBitOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput true false)
        garbleTokenLeakDistinguisher n) = 1 := by
    rw [hreal false, hreal true]
    simp [Game.advantage, Game.succProbability]
  exact Game.IndistinguishableWithin.not_of_lt n r garbleTokenLeakDistinguisher hw
    (lt_of_lt_of_eq hε hadv.symm)

/-- Party-`0` simulator for `faithfulOneBitOTProtocol`: party `0` receives no messages in
`faithfulOTSchedule`, so its view is determined solely by its own input. -/
private def faithfulOTGarblerSim (_n : ℕ) (_ : Unit) (J : Finset (Fin 2)) :
    CoalitionSimulator faithfulOTSchedule ((batchOTSpec 1 (List Bool)).Query ()) (fun _ => Unit)
      ((batchOTSpec 1 (List Bool)).Answer ()) J :=
  fun qI _ => pure fun i =>
    { input := qI i
      coins := ()
      received := match i.val with
        | 0 => ⟨fun h0 => absurd h0 (by decide), ()⟩
        | 1 => ⟨fun _ _ _ => [], ()⟩ }

private theorem faithfulOT_garbler_perfect
    (q : (i : Fin 2) → (batchOTSpec 1 (List Bool)).Query () i)
    (n : ℕ)
    (D : ((i : Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0}) →
        PartyView ((batchOTSpec 1 (List Bool)).Query ()) (fun _ => Unit) faithfulOTSchedule i) ×
      ((i : Fin 2) → (batchOTSpec 1 (List Bool)).Answer () i) → ProbComp Bool) :
    Game.advantage
      (composeOuterIdealGame (fun _ => batchOTFunctionality 1 (List Bool))
        (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
        (fun k => faithfulOTGarblerSim k () _) (fun _ => q) (fun _ => D) n)
      (composeOuterRealGame (fun _ => faithfulOneBitOTProtocol) (fun _ => noOracleWorld)
        (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
        (fun _ => q) (fun _ => D) n) = 0 := by
  have heq :
      composeOuterIdealGame (fun _ => batchOTFunctionality 1 (List Bool))
        (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
        (fun k => faithfulOTGarblerSim k () _) (fun _ => q) (fun _ => D) n =
      composeOuterRealGame (fun _ => faithfulOneBitOTProtocol) (fun _ => noOracleWorld)
        (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) {0})
        (fun _ => q) (fun _ => D) n := by
    unfold composeOuterIdealGame composeOuterRealGame
    erw [ProbComp.eval_bind, eval_idealJoint]
    simp only [batchOTFunctionality, faithfulOTGarblerSim, Protocol.realJoint]
    erw [Protocol.evalWith_eq]
    dsimp only [faithfulOneBitOTProtocol]
    rw [ProbComp.eval_pi_pure, PMF.pure_bind]
    erw [Steps.evalWith_message, Steps.evalWith_done]
    simp only [PMF.map, Function.comp_def]
    repeat erw [ProbComp.eval_pure]
    repeat erw [PMF.pure_bind]
    refine congrArg (fun p => ProbComp.eval (D p)) ?_
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · have hi0 : i.val = 0 := by simpa [Composition.subCoalition] using i.property
      ext
      · rfl
      · rcases i with ⟨i, hi⟩
        dsimp only at hi0
        subst hi0
        refine Prod.ext (funext fun h => by simp at h) rfl
    · fin_cases j <;> rfl
  rw [heq, Game.advantage_self]

/-- Non-vacuous positive instantiation of
`composedProtocol_garbler_indistinguishableWithin_of_transfer`: composing `leakyAndGarbling` with
`faithfulOneBitOTProtocol` achieves `0` advantage against a corrupted garbler (`{0}`) for all
`0 < n` and all distinguishers. -/
private theorem yao_faithfulOT_garbler_composed_concrete (x₀ x₁ : Bool) :
    ∃ S₂ : ∀ (_n : ℕ), (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator faithfulOTSchedule ((batchOTSpec 1 (List Bool)).Query ())
        (fun _ => Unit) ((batchOTSpec 1 (List Bool)).Answer ()) J,
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => functionality leakyAndGarbling andParams) (fun _ => {0})
        (fun n => composeSim (protocol leakyAndGarbling n andParams)
          (garblerSim leakyAndGarbling n andParams) (S₂ n)) (fun _ => andInput x₀ x₁))
      (composeOuterRealGame (fun n => composedProtocol leakyAndGarbling n andParams
          faithfulOneBitOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput x₀ x₁))
      (fun n (_ : Unit) _ => 0 < n ∧ True) (fun _ _ => 0) :=
  ⟨faithfulOTGarblerSim,
   composedProtocol_garbler_indistinguishableWithin_of_transfer rfl leakyAndGarbling_correct
     (fun _ => andParams) (fun _ => faithfulOneBitOTProtocol) (fun _ => noOracleWorld)
     faithfulOTGarblerSim (fun _ => andInput x₀ x₁) (fun _ (_ : Unit) _ => True)
     (fun _ (_ : Unit) _ => True) (fun _ r => r) (fun _ _ => 0)
     (fun n _ r_coins D_OT _ _ _ =>
       le_of_eq (faithfulOT_garbler_perfect
         (transferQueries n andParams (andInput x₀ x₁) r_coins) n (D_OT n)))
     (fun _ _ _ _ _ _ _ => trivial)⟩

/-- 2-input `XOR` projective garbling scheme masking both input wires with a single uniform bit `r`:
each wire encodes `false` as `[r]` and `true` as `[!r]`, so evaluation recovers `x₀ ^^ x₁` while
`(F, X, d) = ([], [r ^^ x₀, r ^^ x₁], [])` hides `x₀` and `x₁` individually given `x₀ ^^ x₁`. -/
private def xorGarbling : Garbling.Scheme Unit where
  inLen _ := 2
  outLen _ := 1
  size _ := 1
  ev _ x := [xor (x.getD 0 false) (x.getD 1 false)]
  coinLen _ _ _ _ := 1
  gb _ _ coins :=
    let r := coins.getD 0 false
    ⟨[], [r, !r, r, !r], []⟩
  encode := projectiveEncode
  evalGarbled _ X := [xor (X.getD 0 false) (X.getD 1 false)]
  decode _ Y := some Y

private theorem xorGarbling_correct : xorGarbling.Correct := by
  intro k _ _ x hx g hg
  rw [Scheme.mem_support_eval_garble_iff] at hg
  rcases hg with ⟨coins, hlen, rfl⟩
  have hc1 : coins.length = 1 := hlen
  have hx2 : x.length = 2 := hx
  rcases coins with _ | ⟨r, _ | _⟩ <;> simp at hc1
  rcases x with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hx2
  cases r <;> cases a <;> cases b <;>
    exact by
      simp only [xorGarbling]
      decide

private abbrev xorParams : Params xorGarbling :=
  ⟨(), 1, by decide⟩

private def xorInput (x₀ x₁ : Bool) : (i : Fin 2) → Input xorParams i :=
  Fin.cases (fun _ => x₀) (fun _ _ => x₁)

/-- Perfect `prv.sim` simulator for `xorGarbling`: samples a uniform masked first wire bit `u` and
sets the second wire bit to `u ^^ y`. -/
private noncomputable def xorPrvSim (_n : ℕ) (y : List Bool) (_ : Unit) : ProbComp PrvView := do
  let coins ← BitString.sampleList 1
  let u := coins.getD 0 false
  pure ⟨[], [u, xor u (y.getD 0 false)], []⟩

private theorem xorGarbling_prvView_eq_sim (n : ℕ) (q : Garbling.Query Unit)
    (hx : q.input.length = xorGarbling.inLen q.fn) :
    ProbComp.eval (xorGarbling.prvView n q) =
      ProbComp.eval (xorPrvSim n (xorGarbling.ev q.fn q.input)
        ((SideInfo.circ xorGarbling).phi q.fn)) := by
  rcases q with ⟨⟨⟩, x⟩
  have hx2 : x.length = 2 := hx
  rcases x with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hx2
  simp only [Scheme.prvView, xorPrvSim, ProbComp.eval_bind, Scheme.eval_garble,
    BitString.eval_sampleList, ProbComp.eval_pure, PMF.bind_map, Function.comp_def]
  have hcoins : xorGarbling.coins n () = 1 := rfl
  rw [hcoins]
  have hflip : (BitString.uniformList 1).map (List.map (xor a)) = BitString.uniformList 1 :=
    BitString.uniformList_map_of_bijective (List.map (xor a))
      (Function.Involutive.bijective fun w => by
        induction w with
        | nil => rfl
        | cons c cs ih =>
          simp only [List.map_cons, ih, List.cons.injEq, and_true]
          cases a <;> cases c <;> rfl)
      (fun w => List.length_map _) 1
  conv_lhs => rw [← hflip, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun w hw => ?_
  have hw1 : w.length = 1 := BitString.length_of_mem_support_uniformList hw
  rcases w with _ | ⟨u, _ | _⟩ <;> simp at hw1
  cases a <;> cases b <;> cases u <;>
    exact congrArg PMF.pure (by simp only [xorGarbling]; decide)

private theorem xorGarbling_prvSim_perfect {Resource : Type*}
    (WithinG : ℕ → Resource → (ℕ → PrvSimAdversary Unit Unit) → Prop) :
    Game.IndistinguishableWithin
      (prvSimGame xorGarbling (SideInfo.circ xorGarbling) xorPrvSim false)
      (prvSimGame xorGarbling (SideInfo.circ xorGarbling) xorPrvSim true)
      WithinG (fun _ _ => 0) := by
  intro n _ B _
  have heq :
      prvSimGame xorGarbling (SideInfo.circ xorGarbling) xorPrvSim false B n =
      prvSimGame xorGarbling (SideInfo.circ xorGarbling) xorPrvSim true B n := by
    simp only [prvSimGame, prvSimExperiment, ProbComp.eval_bind, Bool.false_eq_true, ↓reduceIte]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨q, st⟩ _ => ?_
    by_cases hx : q.input.length = xorGarbling.inLen q.fn
    · simp only [hx, ↓reduceIte, ProbComp.eval_bind]
      rw [xorGarbling_prvView_eq_sim n q hx]
    · simp only [hx, ↓reduceIte]
  rw [heq, Game.advantage_self]

/-- Party-`1` simulator for `transparentChoiceOTProtocol`: in `transparentOTSchedule`, party `1`
receives only its chosen OT output `ans 1` in round 2, matching the ideal `batchOTFunctionality`
answer verbatim. -/
private def transparentOTEvaluatorSim (_n : ℕ) (_ : Unit) (J : Finset (Fin 2)) :
    CoalitionSimulator transparentOTSchedule ((batchOTSpec 1 (List Bool)).Query ()) (fun _ => Unit)
      ((batchOTSpec 1 (List Bool)).Answer ()) J :=
  fun qI ansI => pure fun i =>
    { input := qI i
      coins := ()
      received := match i with
        | ⟨0, _⟩ => ⟨fun _ _ => false, fun h => by simp at h, ()⟩
        | ⟨1, hi⟩ => ⟨fun h => by simp at h, fun _ => ansI ⟨1, hi⟩, ()⟩ }

private theorem transparentOT_evaluator_perfect
    (q : (i : Fin 2) → (batchOTSpec 1 (List Bool)).Query () i)
    (n : ℕ)
    (D : ((i : Composition.subCoalition (Function.Embedding.refl (Fin 2)) {1}) →
        PartyView ((batchOTSpec 1 (List Bool)).Query ()) (fun _ => Unit) transparentOTSchedule i) ×
      ((i : Fin 2) → (batchOTSpec 1 (List Bool)).Answer () i) → ProbComp Bool) :
    Game.advantage
      (composeOuterIdealGame (fun _ => batchOTFunctionality 1 (List Bool))
        (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) {1})
        (fun k => transparentOTEvaluatorSim k () _) (fun _ => q) (fun _ => D) n)
      (composeOuterRealGame (fun _ => transparentChoiceOTProtocol) (fun _ => noOracleWorld)
        (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) {1})
        (fun _ => q) (fun _ => D) n) = 0 := by
  have heq :
      composeOuterIdealGame (fun _ => batchOTFunctionality 1 (List Bool))
        (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) {1})
        (fun k => transparentOTEvaluatorSim k () _) (fun _ => q) (fun _ => D) n =
      composeOuterRealGame (fun _ => transparentChoiceOTProtocol) (fun _ => noOracleWorld)
        (fun _ => Composition.subCoalition (Function.Embedding.refl (Fin 2)) {1})
        (fun _ => q) (fun _ => D) n := by
    unfold composeOuterIdealGame composeOuterRealGame
    erw [ProbComp.eval_bind, eval_idealJoint]
    simp only [batchOTFunctionality, transparentOTEvaluatorSim, Protocol.realJoint]
    erw [Protocol.evalWith_eq]
    dsimp only [transparentChoiceOTProtocol]
    rw [ProbComp.eval_pi_pure, PMF.pure_bind]
    erw [Steps.evalWith_message, Steps.evalWith_message, Steps.evalWith_done]
    simp only [PMF.map, Function.comp_def]
    repeat erw [ProbComp.eval_pure]
    repeat erw [PMF.pure_bind]
    refine congrArg (fun p => ProbComp.eval (D p)) ?_
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · have hi1 : i.val = 1 := by simpa [Composition.subCoalition] using i.property
      ext
      · rfl
      · rcases i with ⟨i, hi⟩
        dsimp only at hi1
        subst hi1
        refine Prod.ext (funext fun h => by simp at h)
          (Prod.ext (funext fun _ => rfl) rfl)
    · fin_cases j <;> rfl
  rw [heq, Game.advantage_self]

/-- Non-vacuous positive instantiation of
`composedOneSidedProtocol_garbler_indistinguishableWithin_of_transfer`: composing `xorGarbling`
with `faithfulOneBitOTProtocol` achieves `0` advantage against a corrupted garbler (`{0}`) for all
`0 < n` and all distinguishers. -/
private theorem yao_faithfulOT_oneSided_garbler_composed_concrete (x₀ x₁ : Bool) :
    ∃ S₂ : ∀ (_n : ℕ), (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator faithfulOTSchedule ((batchOTSpec 1 (List Bool)).Query ())
        (fun _ => Unit) ((batchOTSpec 1 (List Bool)).Answer ()) J,
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => oneSidedFunctionality xorGarbling xorParams) (fun _ => {0})
        (fun n => composeSim (oneSidedProtocol xorGarbling n xorParams)
          (oneSidedGarblerSim xorGarbling n xorParams) (S₂ n)) (fun _ => xorInput x₀ x₁))
      (composeOuterRealGame (fun n => composedOneSidedProtocol xorGarbling n xorParams
          faithfulOneBitOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => xorInput x₀ x₁))
      (fun n (_ : Unit) _ => 0 < n ∧ True) (fun _ _ => 0) :=
  ⟨faithfulOTGarblerSim,
   composedOneSidedProtocol_garbler_indistinguishableWithin_of_transfer rfl xorGarbling_correct
     (fun _ => xorParams) (fun _ => faithfulOneBitOTProtocol) (fun _ => noOracleWorld)
     faithfulOTGarblerSim (fun _ => xorInput x₀ x₁) (fun _ (_ : Unit) _ => True)
     (fun _ (_ : Unit) _ => True) (fun _ r => r) (fun _ _ => 0)
     (fun n _ r_coins D_OT _ _ _ =>
       le_of_eq (faithfulOT_garbler_perfect
         (transferQueries n xorParams (xorInput x₀ x₁) r_coins) n (D_OT n)))
     (fun _ _ _ _ _ _ _ => trivial)⟩

/-- Non-vacuous client test instantiating
`composedProtocol_evaluator_indistinguishableWithin_of_transfer` over `prvSimGame` with genuine
`0 + 0` advantage (composing `xorGarbling` + `xorPrvSim` with `transparentChoiceOTProtocol` +
`transparentOTEvaluatorSim`) and lifting both the evaluator `0 + 0` bound and the garbler `0` bound
to asymptotic `Game.Indistinguishable` via `Filter.eventually_gt_atTop 0`. -/
private theorem yao_evaluator_prvSim_and_asymptotic_bridge (x₀ x₁ : Bool) :
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => functionality xorGarbling xorParams) (fun _ => {1})
        (fun n => composeSim (protocol xorGarbling n xorParams)
          (evaluatorSim xorGarbling (SideInfo.circ xorGarbling) xorPrvSim n xorParams)
          (transparentOTEvaluatorSim n))
        (fun _ => xorInput x₀ x₁))
      (composeOuterRealGame (fun n => composedProtocol xorGarbling n xorParams
          transparentChoiceOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => xorInput x₀ x₁))
      (fun n (_ : Unit) _ => 0 < n ∧ True) (fun _ _ => (0 : ℝ≥0) + 0) ∧
    Game.Indistinguishable
      (composeOuterIdealGame (fun _ => functionality xorGarbling xorParams) (fun _ => {1})
        (fun n => composeSim (protocol xorGarbling n xorParams)
          (evaluatorSim xorGarbling (SideInfo.circ xorGarbling) xorPrvSim n xorParams)
          (transparentOTEvaluatorSim n))
        (fun _ => xorInput x₀ x₁))
      (composeOuterRealGame (fun n => composedProtocol xorGarbling n xorParams
          transparentChoiceOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => xorInput x₀ x₁))
      (fun _ => True) ∧
    ∃ S₂ : ∀ (_n : ℕ), (_ : Unit) → (J : Finset (Fin 2)) →
      CoalitionSimulator faithfulOTSchedule ((batchOTSpec 1 (List Bool)).Query ())
        (fun _ => Unit) ((batchOTSpec 1 (List Bool)).Answer ()) J,
    Game.Indistinguishable
      (composeOuterIdealGame (fun _ => functionality leakyAndGarbling andParams) (fun _ => {0})
        (fun n => composeSim (protocol leakyAndGarbling n andParams)
          (garblerSim leakyAndGarbling n andParams) (S₂ n)) (fun _ => andInput x₀ x₁))
      (composeOuterRealGame (fun n => composedProtocol leakyAndGarbling n andParams
          faithfulOneBitOTProtocol)
        (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput x₀ x₁))
      (fun _ => True) := by
  have heval :
      Game.IndistinguishableWithin
        (composeOuterIdealGame (fun _ => functionality xorGarbling xorParams) (fun _ => {1})
          (fun n => composeSim (protocol xorGarbling n xorParams)
            (evaluatorSim xorGarbling (SideInfo.circ xorGarbling) xorPrvSim n xorParams)
            (transparentOTEvaluatorSim n))
          (fun _ => xorInput x₀ x₁))
        (composeOuterRealGame (fun n => composedProtocol xorGarbling n xorParams
            transparentChoiceOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => xorInput x₀ x₁))
        (fun n (_ : Unit) _ => 0 < n ∧ True) (fun _ _ => (0 : ℝ≥0) + 0) :=
    composedProtocol_evaluator_indistinguishableWithin_of_transfer rfl xorGarbling_correct
      (fun _ => xorParams) (SideInfo.circ xorGarbling) xorPrvSim
      (fun _ => transparentChoiceOTProtocol) (fun _ => noOracleWorld)
      transparentOTEvaluatorSim (fun _ => xorInput x₀ x₁) (fun _ (_ : Unit) _ => True)
      (fun (_ : ℕ) (_ : Unit) (_ : ℕ → PrvSimAdversary Unit Unit) => True)
      (fun _ (_ : Unit) _ => True) (fun _ r => r) (fun _ r => r) (fun _ _ => 0) (fun _ _ => 0)
      (xorGarbling_prvSim_perfect _)
      (fun n _ r_coins D_OT _ _ _ =>
        le_of_eq (transparentOT_evaluator_perfect
          (transferQueries n xorParams (xorInput x₀ x₁) r_coins) n (D_OT n)))
      (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
  refine ⟨heval, ?_, ?_⟩
  · exact heval.indistinguishable (fun (_ : ℕ → Unit) => True)
      (fun _ _ =>
        ⟨fun _ => (), trivial, (Filter.eventually_gt_atTop 0).mono fun _ hn => ⟨hn, trivial⟩⟩)
      (fun _ _ => by simpa only [add_zero] using negligible_zero)
  · obtain ⟨S₂, hconc⟩ := yao_faithfulOT_garbler_composed_concrete x₀ x₁
    exact ⟨S₂, hconc.indistinguishable (fun (_ : ℕ → Unit) => True)
      (fun _ _ =>
        ⟨fun _ => (), trivial, (Filter.eventually_gt_atTop 0).mono fun _ hn => ⟨hn, trivial⟩⟩)
      (fun _ _ => negligible_zero)⟩

private theorem yao_transparentOT_and_leakyGarbling_broken (n : ℕ) :
    leakyAndGarbling.Correct ∧
    ¬ Game.IndistinguishableWithin
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            transparentChoiceOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput false false))
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            transparentChoiceOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {0}) (fun _ => andInput false true))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            faithfulOneBitOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput false false))
        (composeOuterRealGame (fun k => composedProtocol leakyAndGarbling k andParams
            faithfulOneBitOTProtocol)
          (fun _ => noOracleWorld) (fun _ => {1}) (fun _ => andInput true false))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨leakyAndGarbling_correct,
   not_transparentOT_composed_indistinguishableWithin_lt (fun _ _ _ => True) n () trivial
     (by norm_num),
   not_leakyGarbling_composed_indistinguishableWithin_lt (fun _ _ _ => True) n () trivial
     (by norm_num)⟩

end Cslib.Crypto.Protocols.ConcreteMpcYaoPlainCompositionTests

end ConcreteMpcYaoPlainCompositionSection

/-! ## ConcreteMpcOtTriple -/

section ConcreteMpcOtTripleSection

namespace CslibFrontierTests.Crypto.ConcreteMpcOtTriple

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC
  Cslib.Crypto.Protocols.MPC.ProductRelation
  Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

/-- Non-vacuity refutation for `maskedOTPadTest` with deterministic constant pads `(false, false)`:
a distinguisher inspecting the masked unchosen message distinguishes `real` from `pad = pure true`
with advantage `1`, refuting `ε = 1 / 2`. -/
private theorem maskedOT_constPad_refutation :
    ¬ Game.IndistinguishableWithin
      (maskedOTPadTestIdealGame (fun _ => Bool) (fun _ => Bool) (fun _ => pure (false, false))
        (fun _ => pure true) (fun _ => Fin.cases (false, false) (fun _ => false)))
      (maskedOTPadTestRealGame (fun _ => Bool) (fun _ => Bool) (fun _ => Bool.xor)
        (fun _ => pure (false, false)) (fun _ => Fin.cases (false, false) (fun _ => false)))
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => 1 / 2) := by
  intro hsec
  let test : (n : ℕ) → Bool → Bool → ProbComp Bool := fun _ _ u => pure (!u)
  have hle := hsec 0 0 test trivial
  have hideal :
      maskedOTPadTestIdealGame (fun _ => Bool) (fun _ => Bool) (fun _ => pure (false, false))
        (fun _ => pure true) (fun _ => Fin.cases (false, false) (fun _ => false)) test 0 =
      PMF.pure false := by
    simp [maskedOTPadTestIdealGame, test]
  have hreal :
      maskedOTPadTestRealGame (fun _ => Bool) (fun _ => Bool) (fun _ => Bool.xor)
        (fun _ => pure (false, false)) (fun _ => Fin.cases (false, false) (fun _ => false))
        test 0 =
      PMF.pure true := by
    have hbit :
        (Fin.cases (motive := OTIn Bool) (false, false) (fun _ => false) 1 : Bool) = false :=
      rfl
    have hpair :
        (Fin.cases (motive := OTIn Bool) (false, false) (fun _ => false) 0 : Bool × Bool) =
          (false, false) :=
      rfl
    simp [maskedOTPadTestRealGame, test, hbit, hpair]
  rw [hideal, hreal, Game.advantage_pure_false_left, Game.succProbability, PMF.pure_apply] at hle
  simp only [↓reduceIte] at hle
  have hleR : (1 : ℝ) ≤ 1 / 2 := by exact_mod_cast hle
  norm_num at hleR

/-- Witness for `∀ n, Fact (Nat.Prime 5)` in `ZMod 5` test targets. -/
private theorem instPrime5 : ∀ _ : ℕ, Fact (Nat.Prime 5) := fun _ => ⟨by decide⟩

/-- Non-vacuity refutation of `¬ ProductRelations`: on valid triple shares `((1,1,1), (0,0,0))` over
`ZMod 5` (`m = 1`), any honest-dealer output in `deal` support makes `honestPartiesRun` accept with
probability `1`, refuting `ε = 2 / 3 < 1`. -/
private theorem zmod5_productRelation_honest_not_sound :
    ¬ Game.SuccWithin
      (@productRelationSoundnessGame (fun _ => 5) (fun _ => 1) instPrime5 (fun _ => by decide))
      (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => 2 / 3) := by
  let t₁ : Fin 1 → Beaver.TripleShare (ZMod 5) := fun _ => ⟨1, 1, 1⟩
  let t₂ : Fin 1 → Beaver.TripleShare (ZMod 5) := fun _ => ⟨0, 0, 0⟩
  have hrel : ProductRelations t₁ t₂ := by
    intro k
    change ((1 : ZMod 5) + 0) * ((1 : ZMod 5) + 0) = 1 + 0
    decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨dd₀, hdd₀⟩ := (ProbComp.eval (ProductRelation.deal t₁ t₂)).support_nonempty
  exact @not_productRelation_succWithin_of_relations ℕ (fun _ => 5) (fun _ => 1) instPrime5
    (fun _ => by decide) 0 t₁ t₂ (fun (_ : ℕ) (_ : ℕ) _ => True) (fun _ _ => 2 / 3)
    0 hrel (fun _ => dd₀) hdd₀ trivial (by norm_num)


end CslibFrontierTests.Crypto.ConcreteMpcOtTriple

end ConcreteMpcOtTripleSection

/-! ## Malicious GMW Hybrid Compiler -/

section MaliciousGMWSection

namespace CslibFrontierTests.Crypto.MaliciousGMW

open Cslib Cslib.Crypto
open Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Malicious
open Cslib.Crypto.Protocols.MPC.MaliciousGMW
open Cslib.Circuits
open Cslib.Probability
open scoped ENNReal NNReal

/-- Cheating adversary against `twoPartyMulProtocol` at `C = {0}` that submits the constant
all-`true` OT sender table while claiming dummy witness `(false, false)` to `F_ZK^Ω`. -/
private noncomputable def cheatingZKAdversary :
    ActiveAdversary twoPartyMulProtocol ({0} : Finset (Fin 2)) Unit where
  State1 := Unit
  State2 := Unit
  phase1Commit _ := PMF.pure (fun _ => some (false, false), ())
  onAbort1 _ := PMF.pure ()
  phase2CoinToss _ _ := PMF.pure (fun _ => true, ())
  onAbort2 _ := PMF.pure ()
  phase3 :=
    .oracle
      (fun _ => PMF.pure (fun _ => true,
        fun s _ =>
          if hs0 : s = 0 then
            hs0.symm ▸ some (fun _ => true, ((false, false), false))
          else none,
        ()))
      (fun _ => PMF.pure ())
      (fun _ _ => PMF.pure ())
      (.done fun _ => PMF.pure (fun _ => true, ()))

/-- Phase-1 refusal adversary (`comC 0 = none`) against `twoPartyMulProtocol` at `C = {0}`. -/
private noncomputable def phase1AbortAdversary :
    ActiveAdversary twoPartyMulProtocol ({0} : Finset (Fin 2)) Unit where
  State1 := Unit
  State2 := Unit
  phase1Commit _ := PMF.pure (fun _ => none, ())
  onAbort1 _ := PMF.pure ()
  phase2CoinToss _ _ := PMF.pure (fun _ => false, ())
  onAbort2 _ := PMF.pure ()
  phase3 :=
    .oracle (fun _ => PMF.pure (fun _ => false, fun _ _ => none, ()))
      (fun _ => PMF.pure ()) (fun _ _ => PMF.pure ())
      (.done fun _ => PMF.pure (fun _ => false, ()))

/-- Phase-2 coin-toss abort adversary (`ok2 0 = false`) against `twoPartyMulProtocol`
at `C = {0}`. -/
private noncomputable def phase2AbortAdversary :
    ActiveAdversary twoPartyMulProtocol ({0} : Finset (Fin 2)) Unit where
  State1 := Unit
  State2 := Unit
  phase1Commit xC := PMF.pure (fun i => some (xC i), ())
  onAbort1 _ := PMF.pure ()
  phase2CoinToss _ _ := PMF.pure (fun _ => false, ())
  onAbort2 _ := PMF.pure ()
  phase3 :=
    .oracle (fun _ => PMF.pure (fun _ => false, fun _ _ => none, ()))
      (fun _ => PMF.pure ()) (fun _ _ => PMF.pure ())
      (.done fun _ => PMF.pure (fun _ => false, ()))

/-- Witness 1: positive `(true, true)` honest delivery (`honestOut 1 = some true`) for
`twoPartyAndProtocol`. -/
private theorem witness_maliciousGMW_honest_delivery :
    ∀ o ∈ (realHybridExec twoPartyAndProtocol ot14World ({0} : Finset (Fin 2))
        (honestAdversary twoPartyAndProtocol ({0} : Finset (Fin 2))) (fun _ => true)).support,
      o.honestOut 1 (by decide) = some true := by
  intro o ho
  rw [realHybridExec_honestAdversary, PMF.mem_support_map_iff] at ho
  rcases ho with ⟨⟨_, outs⟩, hsup, rfl⟩
  have hmem :
      outs ∈ ((twoPartyAndProtocol.evalWith ot14World (fun _ => true)).map Prod.snd).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨_, hsup, rfl⟩
  have hp := perfectSemiHonestPrivate_twoPartyAnd ∅ (fun _ => true)
  have hproj := congrArg (PMF.map Prod.snd) hp
  simp only [Protocol.realJoint, eval_idealJoint, twoPartyAndFunctionality,
    Functionality.ofDeterministic, Cslib.ProbComp.eval_pure, PMF.pure_bind,
    PMF.map_comp, Function.comp_def] at hproj
  change outs ∈ (PMF.map (fun x => (Prod.map (∅ : Finset (Fin 2)).restrict id x).2)
    (twoPartyAndProtocol.evalWith ot14World (fun _ => true))).support at hmem
  rw [← hproj, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨_, _, rfl⟩
  simp

/-- Witness 2a: cheating `F_ZK^Ω` witness (`cheatingZKAdversary`) triggers unanimous `o.Aborted`. -/
private theorem witness_maliciousGMW_cheating_zk_abort :
    ∀ o ∈ (realHybridExec twoPartyMulProtocol ot14World ({0} : Finset (Fin 2))
        cheatingZKAdversary (fun _ => (false, false))).support, o.Aborted := by
  intro o ho
  rw [realHybridExec_eq] at ho
  simp only [cheatingZKAdversary, Option.isSome_some, implies_true, ↓reduceDIte,
    allCorruptTrue_eq_true_iff, ↓reduceIte, pmf_norm] at ho
  rw [PMF.mem_support_bind_iff] at ho
  rcases ho with ⟨comR, _, ho⟩
  dsimp only [twoPartyMulProtocol] at ho
  rw [execSteps_oracle, PMF.pure_bind] at ho
  dsimp only at ho
  split_ifs at ho with hhall
  · exfalso
    have h00 : (Function.Embedding.refl (Fin 2)) 0 ∈ ({0} : Finset (Fin 2)) := by decide
    have h0 := hhall.2 0
    rw [resolveGuard_isSome_eq_guardChecksOk, guardChecksOk_eq_true_iff] at h0
    rcases h0 h00 with ⟨v, e, hcand, hv⟩
    simp only [↓reduceDIte, Option.some.injEq] at hcand
    rcases hcand with ⟨rfl, rfl⟩
    simp only [patchInput_mem _ _ _ h00, Option.get_some] at hv
    erw [verifyHybrid_apply] at hv
    have hne : ∀ b : Bool, (fun _ : Fin 4 => true) ≠ twoPartyMulQuery 0 ((false, false), b) := by
      intro b heq
      cases b
      · exact absurd (congrFun heq 0) (by decide)
      · exact absurd (congrFun heq 3) (by decide)
    exact absurd (fZKProveVerify_sound hv) (hne _)
  · rw [PMF.mem_support_map_iff] at ho
    rcases ho with ⟨a, _, rfl⟩
    exact fun _ _ => rfl

/-- Witness 2b: both Phase-1 refusal (`phase1AbortAdversary`) and Phase-2 coin-toss abort
(`phase2AbortAdversary`) trigger `o.Aborted`. -/
private theorem witness_maliciousGMW_phase12_abort :
    (∀ o ∈ (realHybridExec twoPartyMulProtocol ot14World ({0} : Finset (Fin 2))
        phase1AbortAdversary (fun _ => (false, false))).support, o.Aborted) ∧
    (∀ o ∈ (realHybridExec twoPartyMulProtocol ot14World ({0} : Finset (Fin 2))
        phase2AbortAdversary (fun _ => (false, false))).support, o.Aborted) := by
  have : Nonempty ({0} : Finset (Fin 2)) := ⟨⟨0, by decide⟩⟩
  refine ⟨fun o ho => ?_, fun o ho => ?_⟩
  · rw [realHybridExec_eq] at ho
    simp only [phase1AbortAdversary, PMF.pure_bind, Option.isSome_none, Bool.false_eq_true,
      forall_const, ↓reduceDIte] at ho
    rw [PMF.mem_support_map_iff] at ho
    rcases ho with ⟨_, _, rfl⟩
    exact fun _ _ => rfl
  · rw [realHybridExec_eq] at ho
    simp only [phase2AbortAdversary, PMF.pure_bind, Option.isSome_some, implies_true,
      ↓reduceDIte] at ho
    rw [PMF.mem_support_bind_iff] at ho
    rcases ho with ⟨_, _, ho⟩
    simp only [allCorruptTrue_eq_true_iff, Bool.false_eq_true, forall_const, ↓reduceIte] at ho
    rw [PMF.mem_support_map_iff] at ho
    rcases ho with ⟨_, _, rfl⟩
    exact fun _ _ => rfl

/-- Witness 3 checks the two-party identity circuit for `Game.IndistinguishableWithin`,
`Negligible` decay and error below one at `k = 67` for channel probabilities `1 / 2` and
`4999 / 10000`. For randomized GMW on a circuit that ignores its coin, it checks threshold two
in `rabinOTWorld` and instantiates full corruption with `honestAdversary`. -/
private theorem witness_maliciousGMW_gmwRabinOT_concrete :
    let C := Circuit.id Boolean.signature (2 * 1)
    let Cr : Circuit Boolean.signature (2 * 1 + 1) (2 * 1) := Circuit.wiring Boolean.signature
      (fun i => Fin.castSucc i)
    (gmwRabinOTError 2 1 1 67 C : ℝ) < 1 ∧
      Cslib.Crypto.Negligible (fun k => gmwRabinOTError 2 1 1 k C) ∧
      StatisticallyMaliciousSecure .withAbort 2
        ((gmwRabinOTError 2 1 1 67 C : ℝ≥0) : ℝ≥0∞)
        (idealHybridRealModel (gmwRabinOTProtocol 2 1 1 67 C) (biasedRationalRabinOTWorld 1 2))
        (OptFunctionality.ofTotalFunctionality (fun _ => 0)
          (Functionality.ofDeterministic (circuitFunctionality 2 1 1 C))) ∧
      (((gmwRabinOTError 2 1 1 67 C : ℝ≥0∞) +
          ((3 * 67 * 6 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 10000 : ℝ) < 1) ∧
        StatisticallyMaliciousSecure .withAbort 2
          ((gmwRabinOTError 2 1 1 67 C : ℝ≥0∞) +
            ((3 * 67 * 6 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 10000 : ℝ))
          (idealHybridRealModel (gmwRabinOTProtocol 2 1 1 67 C)
            (biasedRationalRabinOTWorld 4999 10000))
          (OptFunctionality.ofTotalFunctionality (fun _ => 0)
            (Functionality.ofDeterministic (circuitFunctionality 2 1 1 C)))) ∧
      StatisticallyMaliciousSecure .withAbort 2
        ((gmwRabinOTError 2 (1 + 1) 1 67 (Cr.comp (xorPreludeCircuit 2 1 1)) : ℝ≥0) : ℝ≥0∞)
        (idealHybridRealModel (gmwRabinOTRandomizedProtocol 2 1 1 1 67 Cr) rabinOTWorld)
        (OptFunctionality.ofTotalFunctionality (fun _ => 0)
          (randomizedCircuitFunctionality 2 1 1 1 Cr)) ∧
      (∃ S, ∀ x : Fin 2 → BitString 1,
        CloseTo
          (realHybridExec (gmwRabinOTRandomizedProtocol 2 1 1 1 67 Cr) rabinOTWorld Finset.univ
            (honestAdversary _ Finset.univ) x)
          (idealWithAbort
            (OptFunctionality.ofTotalFunctionality (fun _ => 0)
              (randomizedCircuitFunctionality 2 1 1 1 Cr))
            Finset.univ S x)
          ((gmwRabinOTError 2 (1 + 1) 1 67
            (Cr.comp (xorPreludeCircuit 2 1 1)) : ℝ≥0) : ℝ≥0∞)) ∧
      ∃ S, ∀ (x : Fin 2 → BitString 1)
        (Within : ℕ → ℕ → ((k : ℕ) → ExecutionOutcome (Fin 2) (fun _ => BitString 1)
          ({0} : Finset (Fin 2)) ((idealHybridRealModel (gmwRabinOTProtocol 2 1 1 k C)
            rabinOTWorld).AdvOut ⟨Unit, honestAdversary _ ({0} : Finset (Fin 2))⟩) →
            Game) →
          Prop),
        Game.IndistinguishableWithin
          (maliciousRealGame (fun k => idealHybridRealModel (gmwRabinOTProtocol 2 1 1 k C)
            rabinOTWorld) ({0} : Finset (Fin 2))
            (fun _ => ⟨Unit, honestAdversary _ ({0} : Finset (Fin 2))⟩) x)
          (maliciousIdealGame .withAbort (OptFunctionality.ofTotalFunctionality (fun _ => 0)
            (Functionality.ofDeterministic (circuitFunctionality 2 1 1 C)))
            ({0} : Finset (Fin 2)) _ S x)
          Within (fun k _ => gmwRabinOTError 2 1 1 k C) := by
  intro C Cr
  have hrounds : (gmwOT12Schedule 2 1 1 C).oracleRounds = 6 := by decide
  have hlog : 6 * Real.log (2 * ((gmwOT12Schedule 2 1 1 C).oracleRounds : ℝ)) < (67 : ℝ) := by
    rw [hrounds]
    have h12 : Real.log (2 * (6 : ℝ)) ≤ 2 * (6 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    norm_num at h12 ⊢
    linarith
  have hlt : (gmwRabinOTError 2 1 1 67 C : ℝ) < 1 :=
    gmwRabinOT_error_lt_one_of_gt_log 2 1 1 67 C (by
      rw [hrounds]
      norm_num) hlog
  refine ⟨hlt, gmwRabinOT_malicious_negligible 2 1 1 C, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa using idealHybrid_gmwRabinOT_biased_maliciousSecure 2 1 1 67 1 2 C (fun _ => 0)
  · have h2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hexp11 : (2048 : ℝ) < Real.exp ((67 : ℝ) / 6) := by
      have hp : (2 : ℝ) ^ 11 < (Real.exp 1) ^ 11 := by gcongr
      rw [← Real.exp_natCast_mul, mul_one] at hp
      norm_num at hp
      have hle : Real.exp 11 ≤ Real.exp ((67 : ℝ) / 6) := Real.exp_le_exp.mpr (by norm_num)
      linarith
    have hinv : Real.exp (-(67 : ℝ) / 6) < (2048 : ℝ)⁻¹ := by
      rw [show -(67 : ℝ) / 6 = -((67 : ℝ) / 6) by ring, Real.exp_neg]
      exact inv_strictAnti₀ (by positivity) hexp11
    have herr : (gmwRabinOTError 2 1 1 67 C : ℝ) < 12 / 2048 := by
      have hmul : (6 : ℝ) * (2 * Real.exp (-(67 : ℝ) / 6)) < 6 * (2 * (2048 : ℝ)⁻¹) := by
        gcongr
      simpa [gmwRabinOTError, hrounds, Real.coe_toNNReal _
        (by positivity : 0 ≤ 2 * Real.exp (-(67 : ℝ) / 6))] using
        hmul.trans_eq (by norm_num)
    have hr_lt : (gmwRabinOTError 2 1 1 67 C : ℝ) +
        ((3 * 67 * 6 : ℕ) : ℝ) * (1 / 10000 : ℝ) < 1 := by linarith
    have hcoe : (gmwRabinOTError 2 1 1 67 C : ℝ≥0∞) +
        ((3 * 67 * 6 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 10000 : ℝ) =
        ENNReal.ofReal ((gmwRabinOTError 2 1 1 67 C : ℝ) +
          ((3 * 67 * 6 : ℕ) : ℝ) * (1 / 10000 : ℝ)) := by
      rw [ENNReal.ofReal_add (NNReal.coe_nonneg _) (by positivity), ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    rw [hcoe, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hr_lt
  · have h4 := idealHybrid_gmwRabinOT_biased_maliciousSecure 2 1 1 67 4999 10000 C (fun _ => 0)
    have hbias : |((min 4999 10000 : ℕ) : ℝ) / (10000 : ℕ) - 1 / 2| = 1 / 10000 := by norm_num
    rw [hbias] at h4
    simpa [hrounds] using h4
  · exact idealHybrid_gmwRabinOTRandomized_maliciousSecure 2 1 1 1 67 Cr (fun _ => 0)
  · exact idealHybrid_gmwRabinOTRandomized_maliciousSecure 2 1 1 1 67 Cr (fun _ => 0)
      Finset.univ (by decide) ⟨Unit, honestAdversary _ Finset.univ⟩
  · obtain ⟨S, hS⟩ := gmwRabinOT_malicious_indistinguishableWithin 2 1 1 C (fun _ => 0)
      ({0} : Finset (Fin 2)) (fun _ => ⟨Unit, honestAdversary _ ({0} : Finset (Fin 2))⟩)
    exact ⟨S, fun x Within => hS x Within⟩

/-- Witness 4: concrete hybrid `(F_CT, W)` perturbation (`ActiveAdversary.withSampleCoins`) and
`semiHonestAdvantage → CloseTo` variational lift on `twoPartyAndProtocol`. -/
private theorem witness_maliciousGMW_perturbed_and_closeTo :
    (∀ (A : ActiveAdversary twoPartyAndProtocol ({0} : Finset (Fin 2)) Unit)
        (x : Fin 2 → Bool),
      Cslib.Probability.CloseTo
        (realHybridExec { twoPartyAndProtocol with sampleCoins := twoPartyAndProtocol.sampleCoins }
          ot14World ({0} : Finset (Fin 2))
          (A.withSampleCoins twoPartyAndProtocol.sampleCoins) x)
        (realHybridExec twoPartyAndProtocol ot14World ({0} : Finset (Fin 2)) A x) 0) ∧
      (StatisticallyMaliciousSecure .withAbort 2 0
        (idealHybridRealModel { twoPartyAndProtocol with
          sampleCoins := twoPartyAndProtocol.sampleCoins } ot14World)
        twoPartyAndOptFunctionality) ∧
      (∀ (I : Finset (Fin 2)) (x : Fin 2 → Bool),
        CloseTo
          (Cslib.ProbComp.eval (idealJoint twoPartyAndFunctionality I (twoPartyAndSim I) x))
          (twoPartyAndProtocol.realJoint ot14World I x) 0) ∧
      (andToMulPair 0 true = (true, false) ∧
        twoPartyAndQuery 1 (true, ()) = boolPairToFin4 (false, true) ∧
        twoPartyAndSend0 ((true, true), Round.deliverOracle (spec := ot14Spec) (op := ())
          (Function.Embedding.refl (Fin 2))
          (ot14Answer (Fin.cases (fun _ => true)
            (fun _ => boolPairToFin4 (false, false)))) 0) = true ∧
        twoPartyAndSend1 (((false, ()), Round.deliverOracle (spec := ot14Spec) (op := ())
          (Function.Embedding.refl (Fin 2))
          (ot14Answer (Fin.cases (fun _ => true)
            (fun _ => boolPairToFin4 (false, false)))) 1),
          fun _ => false) = true ∧
        twoPartyAndOutput 1 ((((false, ()), Round.deliverOracle (spec := ot14Spec) (op := ())
          (Function.Embedding.refl (Fin 2))
          (ot14Answer (Fin.cases (fun _ => true)
            (fun _ => boolPairToFin4 (false, false)))) 1),
          fun _ => false), fun h => absurd h (by decide)) = true) := by
  refine ⟨fun A x => ?_, ?_, fun I x => ?_, by rfl, by rfl, by rfl, by rfl, by rfl⟩
  · simpa using closeTo_realHybridExec_of_sampleCoins_and_oracle twoPartyAndProtocol
      twoPartyAndProtocol.sampleCoins ot14World ot14World (fun _ => 0) 0
      (fun _ => Cslib.Probability.CloseTo.refl _) (fun _ _ => Cslib.Probability.CloseTo.refl _)
      ({0} : Finset (Fin 2)) A x
  · have hsec := idealHybrid_perturbed_statisticallyMaliciousSecure (k := 2)
      twoPartyAndProtocol twoPartyAndProtocol.sampleCoins ot14World ot14World
      twoPartyAndFunctionality twoPartyAndOptFunctionality
      (optAgreesOnSome_ofTotalFunctionality _ _) twoPartyAndSim
      (fun I _ x => by
        rw [perfectSemiHonestPrivate_twoPartyAnd I x]
        exact Cslib.Probability.CloseTo.refl _)
      (fun _ => Cslib.Probability.CloseTo.refl _)
      (fun _ _ => Cslib.Probability.CloseTo.refl _)
    simpa using hsec
  · refine closeTo_idealJoint_of_forall_semiHonestAdvantage_le _ _ _ _ _ _ fun D => ?_
    rw [perfectSemiHonestPrivate_twoPartyAnd.semiHonestAdvantage_eq_zero]

/-- Witness 5: instantiating `idealHybrid_twoPartyAnd_maliciousSecure`, `noZK_breaks_twoPartyAnd`,
and `noComBeforeCT_breaks_twoPartyMul` on concrete refusing `AbortSimulator`s. -/
private theorem witness_maliciousGMW_noZK_and_noCom_separations :
    (∀ o ∈ (realHybridExecNoZK twoPartyAndProtocol ot14World ({0} : Finset (Fin 2))
        otFlipNoZKAdversary andAttackInput).support,
      o.honestOut 1 (by decide) = some true) ∧
      (∃ o ∈ (realHybridExecNoCom twoPartyMulProtocol ot14World ({0} : Finset (Fin 2))
        coinAdaptiveMulAdversary mulNoComInput).support,
        o.honestOut 1 (by decide) = some true) ∧
      (Game.advantage
        ((realHybridExecNoZK twoPartyAndProtocol ot14World ({0} : Finset (Fin 2))
          otFlipNoZKAdversary andAttackInput).bind andAttackDistinguisher)
        ((idealWithAbort twoPartyAndOptFunctionality ({0} : Finset (Fin 2))
          ⟨Unit, fun _ => PMF.pure (fun _ => none, ()),
            fun _ _ => PMF.pure (fun _ _ => false, ())⟩
          andAttackInput).bind andAttackDistinguisher) = 1) ∧
      ((1 / 2 : ℝ≥0) ≤ Game.advantage
        ((realHybridExecNoCom twoPartyMulProtocol ot14World ({0} : Finset (Fin 2))
          coinAdaptiveMulAdversary mulNoComInput).bind mulNoComDistinguisher)
        ((idealWithAbort twoPartyMulOptFunctionality ({0} : Finset (Fin 2))
          ⟨Unit, fun _ => PMF.pure (fun _ => none, ()),
            fun _ _ => PMF.pure (fun _ _ => false, ())⟩
          mulNoComInput).bind mulNoComDistinguisher)) ∧
      (∃ S, realHybridExec twoPartyAndProtocol ot14World ({0} : Finset (Fin 2))
        otFlipNoZKAdversary andAttackInput =
        idealWithAbort twoPartyAndOptFunctionality ({0} : Finset (Fin 2)) S andAttackInput) := by
  have hzk := noZK_breaks_twoPartyAnd
    ⟨Unit, fun _ => PMF.pure (fun _ => none, ()), fun _ _ => PMF.pure (fun _ _ => false, ())⟩
  have hnc := noComBeforeCT_breaks_twoPartyMul
    ⟨Unit, fun _ => PMF.pure (fun _ => none, ()), fun _ _ => PMF.pure (fun _ _ => false, ())⟩
  obtain ⟨S, hS⟩ := idealHybrid_twoPartyAnd_maliciousSecure ({0} : Finset (Fin 2)) (by decide)
    ⟨Unit, otFlipNoZKAdversary⟩
  refine ⟨fun o ho => ?_, ?_, hzk, hnc, S, hS andAttackInput⟩
  · have h1 : Game.succProbability ((realHybridExecNoZK twoPartyAndProtocol ot14World
        ({0} : Finset (Fin 2)) otFlipNoZKAdversary andAttackInput).bind andAttackDistinguisher) =
        1 := by
      simpa [idealWithAbort, andAttackDistinguisher, Game.advantage_pure_false] using hzk
    have hfail : ((realHybridExecNoZK twoPartyAndProtocol ot14World ({0} : Finset (Fin 2))
        otFlipNoZKAdversary andAttackInput).bind andAttackDistinguisher) false = 0 := by
      have h0 : Game.failProbability ((realHybridExecNoZK twoPartyAndProtocol ot14World
          ({0} : Finset (Fin 2)) otFlipNoZKAdversary andAttackInput).bind
          andAttackDistinguisher) = 0 := by
        rw [Game.failProbability_eq, h1, tsub_self]
      by_contra hne0
      have hpos := ENNReal.toNNReal_pos hne0 (PMF.apply_ne_top _ _)
      change (0 : ℝ≥0) < Game.failProbability _ at hpos
      rw [h0] at hpos
      exact lt_irrefl _ hpos
    rw [PMF.bind_apply, tsum_eq_zero_iff] at hfail
    have hmul := hfail o
    by_contra hne
    simp only [andAttackDistinguisher, hne, decide_false, PMF.pure_apply, ↓reduceIte,
      mul_one] at hmul
    exact ho hmul
  · by_contra hno
    push Not at hno
    have hfalse : (realHybridExecNoCom twoPartyMulProtocol ot14World ({0} : Finset (Fin 2))
        coinAdaptiveMulAdversary mulNoComInput).bind mulNoComDistinguisher = PMF.pure false := by
      refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun o ho => ?_).trans
        (PMF.bind_const _ _)
      simp [mulNoComDistinguisher, hno o ho]
    simp [idealWithAbort, mulNoComDistinguisher, hfalse] at hnc

end CslibFrontierTests.Crypto.MaliciousGMW

end MaliciousGMWSection

/-! ## LowerScheduleCostAndJointLift -/

section LowerScheduleCostAndJointLiftSection

namespace CslibFrontierTests.Crypto.LowerScheduleCostAndJointLift

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Protocols.MPC
open scoped ENNReal NNReal

private inductive ToyOp : Type
  | coin : ToyOp

private def toySpec : MultiOracleSpec where
  Op := ToyOp
  arity := fun _ => 1
  Query := fun _ _ => Unit
  Answer := fun _ _ => Bool

private noncomputable def toyProto :
    Protocol 1 toySpec [.oracle .coin (Function.Embedding.refl (Fin 1))]
      (fun _ => Bool) (fun _ => Bool) (fun _ => Bool) where
  sampleCoins := fun _ => ProbComp.uniform Bool
  steps := Steps.oracle (m := 1) (spec := toySpec) (op := .coin)
    (parties := Function.Embedding.refl (Fin 1)) (sc := [])
    (fun _ _ => ()) (Steps.done fun i ((x_i, c_i), recv) => xor (xor x_i c_i) (recv i rfl))

private def toyEmbed : Fin 1 ↪ Fin 2 := ⟨fun _ => 1, fun a b _ => Subsingleton.elim a b⟩

example :
    let cost : ℕ → ℕ := fun k => k + 1
    OracleComp.IsCostBounded cost
        (ProbComp.uniform (ZMod 7)ˣ >>= fun r => ProbComp.sampleAdditiveShares 3 (r : ZMod 7))
        55 ∧
      OracleComp.IsCostBounded (fun _ => 1)
        (Composition.sampleSlotCoins toyEmbed (fun _ => ProbComp.uniform Bool) 1) 1 ∧
      OracleComp.IsCostBounded (Sum.elim (fun _ => 1) fun _ => 2)
        (toyProto.run fun _ => true) 3 ∧
      Schedule.oracleRounds (m := 2)
        ([.oracle (spec := toySpec) ToyOp.coin toyEmbed] ++ [.message 0 1 Bool]) = 1 := by
  intro cost
  have hcard : Fintype.card (ZMod 7)ˣ = 6 := by
    rw [ZMod.card_units_eq_totient]
    decide
  have hUnif : OracleComp.IsCostBounded (fun _ => 1) (ProbComp.uniform Bool) 1 :=
    (ProbComp.isCostBounded_uniform_iff (fun _ => 1) Bool 1).mpr le_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (ProbComp.isCostBounded_uniform_bind_iff cost (ZMod 7)ˣ
      (fun r => ProbComp.sampleAdditiveShares 3 (r : ZMod 7)) 55).mpr
      ⟨by simp [cost, hcard], fun r =>
        (ProbComp.isCostBounded_sampleAdditiveShares_iff cost 3 (r : ZMod 7) _).mpr
          (by simp [cost, hcard, ZMod.card])⟩
  · exact Composition.isCostBounded_sampleSlotCoins toyEmbed
      (fun _ => ProbComp.uniform Bool) (fun _ => 1) (fun _ => hUnif) 1
  · exact toyProto.isCostBounded_run (fun _ => 1) (fun _ => hUnif) (fun _ => true) (fun _ => 2)
  · rw [Schedule.oracleRounds_eq_oracleCost, Schedule.oracleCost_append]
    decide

example :
    let sc : Schedule 1 toySpec := [.message 0 0 Bool, .oracle .coin (Function.Embedding.refl _)]
    let recv : (i : Composition.subCoalition toyEmbed {1}) → sc.Received i.val :=
      fun _ => (fun _ => true, (fun _ _ => false, ()))
    Composition.pullScheduleReceived toyEmbed sc rfl
        (Composition.pushScheduleReceivedRestrict toyEmbed {1} sc recv ⟨1, by decide⟩) =
      recv ⟨0, Composition.mem_subCoalition.mpr (by decide)⟩ := by
  intro sc recv
  exact Composition.pullScheduleReceived_pushScheduleReceivedRestrict toyEmbed {1} sc recv
    (by decide)

example :
    let sc : ∀ _ : ℕ, Schedule 1 noOracleSpec := fun _ => []
    let f : ∀ _ : ℕ, Functionality 1 (fun _ => Bool) (fun _ => Bool) :=
      fun _ x => pure x
    let proto : ∀ n : ℕ, Protocol 1 noOracleSpec (sc n) (fun _ => Bool) (fun _ => Unit)
        (fun _ => Bool) := fun _ =>
      { sampleCoins := fun _ => pure ()
        steps := Steps.done fun _ (x, _) => x }
    let S : ∀ n : ℕ, CoalitionSimulator (sc n) (fun _ => Bool) (fun _ => Unit) (fun _ => Bool)
        ({0} : Finset (Fin 1)) := fun _ _ _ => pure (fun _ => ⟨true, (), ()⟩)
    let x : ∀ _ : ℕ, Fin 1 → Bool := fun _ _ => true
    Game.IndistinguishableWithin
      (fun (D : ∀ n, JointDistinguisher (sc n) (fun _ => Bool) (fun _ => Unit)
          (fun _ => Bool) {0}) n => jointIdealGame (f n) {0} (S n) (x n) (D n) n)
      (fun (D : ∀ n, JointDistinguisher (sc n) (fun _ => Bool) (fun _ => Unit)
          (fun _ => Bool) {0}) n => jointRealGame (proto n) noOracleWorld {0} (x n) (D n) n)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro sc f proto S x
  refine indistinguishableWithin_of_forall_idealJoint_eq (fun _ => ?_) _
  rw [eval_idealJoint]
  dsimp only [Protocol.realJoint]
  rw [Protocol.evalWith_eq]
  simp only [sc, f, proto, S, x, Steps.evalWith, Steps.run, Steps.outputAt,
    OracleComp.evalWith_pure, ProbComp.eval_pure, ProbComp.eval_pi_pure, Protocol.outputOfView,
    pmf_norm]
  rfl

end CslibFrontierTests.Crypto.LowerScheduleCostAndJointLift

end LowerScheduleCostAndJointLiftSection

/-! ## All-to-All and Broadcast Concrete Security -/

section AllToAllConcreteSection

namespace CslibFrontierTests.Crypto.AllToAllConcrete

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.MPC
open scoped ENNReal NNReal

/-! ### 1. Coalition `{0}` non-interference vs `{1}` separation and broadcast check -/

example (W₁ W₂ : MultiOracleWorld noOracleSpec) :
    let send₁ : (i : Fin 2) → Unit → Fin 2 → ℕ := fun s () r => s.val + 5 * r.val
    let send₂ : (i : Fin 2) → Unit → Fin 2 → ℕ := fun s () _ => s.val
    (((allToAllStepsWith 2 (spec := noOracleSpec) send₁ (fun _ _ _ => ())).evalWith W₁
      (fun _ => ())).map ({(0 : Fin 2)} : Finset (Fin 2)).restrict =
     ((allToAllStepsWith 2 (spec := noOracleSpec) send₂ (fun _ _ _ => ())).evalWith W₂
      (fun _ => ())).map ({(0 : Fin 2)} : Finset (Fin 2)).restrict) ∧
    (((allToAllStepsWith 2 (spec := noOracleSpec) send₁ (fun _ _ _ => ())).evalWith W₁
      (fun _ => ())).map ({(1 : Fin 2)} : Finset (Fin 2)).restrict ≠
     ((allToAllStepsWith 2 (spec := noOracleSpec) send₂ (fun _ _ _ => ())).evalWith W₂
      (fun _ => ())).map ({(1 : Fin 2)} : Finset (Fin 2)).restrict) ∧
    (¬ ∃ payload : (i : Fin 3) → Unit → ZMod 7,
      (allToAllStepsWith 3 (spec := noOracleSpec)
          (fun s () r => (s.val : ZMod 7) + r.val) (fun _ _ _ => ())).evalWith W₁
        (fun _ => ()) =
        (broadcastSteps 3 payload (fun _ _ _ => ())).evalWith W₁ (fun _ => ())) := by
  intro send₁ send₂
  refine ⟨allToAllStepsWith_restrict_evalWith_eq_of_eq_on _ _ _ _ W₁ W₂ _ _ ?_, ?_, ?_⟩
  · intro s r hr
    obtain rfl := Finset.mem_singleton.mp hr
    simp [send₁, send₂]
  · intro heq
    rw [evalWith_allToAllStepsWith, evalWith_allToAllStepsWith, PMF.pure_map, PMF.pure_map] at heq
    have hfun := Set.singleton_eq_singleton_iff.mp
      (by simpa only [PMF.support_pure] using congrArg PMF.support heq)
    have h1 := ((receivedScheduleOfInbox_eq_iff (spec := noOracleSpec) 1 _ _ (allPairs 2)).mp
      (congrFun hfun ⟨1, Finset.mem_singleton.mpr rfl⟩)) (0, 1) (mem_allPairs (0, 1)) rfl
    exact absurd h1 (by decide)
  · intro h
    exact absurd ((exists_broadcastSteps_evalWith_eq_iff _ _ W₁ (fun _ => ())).mp h 1 0 2)
      (by decide)

/-! ### 2. Exact `oracleBroadcastProtocol` oracle-cost threshold -/

example :
    let coinSpec : MultiOracleSpec :=
      { Op := Unit, arity := fun _ => 2, Query := fun _ _ => Unit, Answer := fun _ _ => Fin 2 }
    let proto := oracleBroadcastProtocol (spec := coinSpec) () (fun _ _ => ())
      (fun _ _ a => a) (fun _ msgs _ => msgs 0 + msgs 1)
    let cost : (ℕ ⊕ Σ op' : coinSpec.Op, (s : Fin (coinSpec.arity op')) → coinSpec.Query op' s) →
        ℕ :=
      Sum.elim (fun _ => 1) (fun _ => 5)
    OracleComp.IsCostBounded cost (proto.run (fun _ => ())) 5 ∧
      ¬ OracleComp.IsCostBounded cost (proto.run (fun _ => ())) 4 := by
  intro coinSpec proto cost
  rw [isCostBounded_oracleBroadcastProtocol_run, isCostBounded_oracleBroadcastProtocol_run]
  decide

/-! ### 3. `CloseTo` world stability and tight `1 / 2` `semiHonestAdvantage` bound -/

example :
    let bitSpec : MultiOracleSpec :=
      { Op := Unit, arity := fun _ => 1, Query := fun _ _ => Unit, Answer := fun _ _ => Bool }
    let proto := oracleBroadcastProtocol (spec := bitSpec) () (fun _ _ => ())
      (fun _ _ a => a) (fun _ msgs _ => msgs 0)
    let W₁ : MultiOracleWorld bitSpec := fun _ _ => pure fun _ => false
    let W₂ : MultiOracleWorld bitSpec := fun _ _ => do
      let b ← ProbComp.uniform Bool
      pure fun _ => b
    let f : Functionality 1 (fun _ => Unit) (fun _ => Bool) := fun _ => pure fun _ => false
    let S : CoalitionSimulator _ (fun _ => Unit) (fun _ => Unit) (fun _ => Bool)
        ({(0 : Fin 1)} : Finset (Fin 1)) := fun _ _ =>
      pure fun i => oracleBroadcastView (spec := bitSpec) () i.val () false (fun _ => false)
    CloseTo (proto.evalWith W₁ (fun _ => ())) (proto.evalWith W₂ (fun _ => ()))
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
      semiHonestAdvantage proto W₂ f {0} S (fun _ => ()) (fun r => pure (r.2 0)) ≤
        semiHonestAdvantage proto W₁ f {0} S (fun _ => ()) (fun r => pure (r.2 0)) +
          (1 / 2 : ℝ≥0) ∧
      ¬ (semiHonestAdvantage proto W₂ f {0} S (fun _ => ()) (fun r => pure (r.2 0)) ≤
        (1 / 4 : ℝ≥0)) := by
  intro bitSpec proto W₁ W₂ f S
  have hw : CloseTo (ProbComp.eval (W₁ () fun _ => ())) (ProbComp.eval (W₂ () fun _ => ()))
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    refine CloseTo.symm (closeTo_pure_iff.mpr ?_)
    have hmap : ProbComp.eval (W₂ () fun _ => ()) =
        (ProbComp.eval (ProbComp.uniform Bool)).map (fun b (_ : Fin 1) => b) := by
      simp only [W₂, pmf_norm, PMF.map]
      rfl
    rw [hmap, PMF.toOuterMeasure_map_apply]
    have hpre : ((fun b (_ : Fin 1) => b) ⁻¹' {fun _ => false}ᶜ) = {true} := by
      ext b
      cases b
      · simp
      · simp [funext_iff]
    rw [hpre, PMF.toOuterMeasure_apply_singleton, ProbComp.eval_uniform,
      PMF.uniformOfFintype_apply]
    norm_num
  have hev := oracleBroadcastProtocol_evalWith_closeTo () (fun _ _ => ())
    (fun _ _ a => a) (fun _ msgs _ => msgs 0) W₁ W₂ (fun _ => ()) hw
  have hle := semiHonestAdvantage_le_add_of_closeTo proto W₁ W₂ f {0} S (fun _ => ())
    (fun r => pure (r.2 0)) hev
  refine ⟨hev, hle, ?_⟩
  have hid :
      ProbComp.eval (idealJoint f {0} S (fun _ => ()) >>= fun r => pure (r.2 0)) =
        PMF.pure false := by
    simp [idealJoint, f, S, pmf_norm]
  have hr2 :
      ((proto.realJoint W₂ {0} fun _ => ()).bind fun r => ProbComp.eval (pure (r.2 0))) =
        ProbComp.eval (ProbComp.uniform Bool) := by
    simp [Protocol.realJoint, evalWith_oracleBroadcastProtocol, W₂, proto, pmf_norm]
  have hadv :
      semiHonestAdvantage proto W₂ f {0} S (fun _ => ()) (fun r => pure (r.2 0)) =
        (1 / 2 : ℝ≥0) := by
    rw [semiHonestAdvantage, hid, hr2, Game.advantage]
    rw [Game.succProbability, Game.succProbability, PMF.pure_apply, ProbComp.eval_uniform,
      PMF.uniformOfFintype_apply]
    simp only [Fintype.card_bool, Nat.cast_ofNat, one_div]
    norm_num [ENNReal.toNNReal_ofNat]
  rw [hadv]
  norm_num

end CslibFrontierTests.Crypto.AllToAllConcrete

end AllToAllConcreteSection
