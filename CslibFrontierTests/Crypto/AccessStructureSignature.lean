/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.Threshold.AccessStructureSignature
import CslibFrontier.Computability.Circuit.SpanProgram.Elimination
import Mathlib.Data.Fin.VecNotation

/-!
# Signatures for a monotone access structure: checked instances

Tests for `CslibFrontier.Crypto.Protocols.Threshold.AccessStructureSignature` on the span program
`testMsp F` over parties `Fin 3`, with rows `(1, 1)`, `(0, -1)` and `(1, 0)`. It recognizes the
access structure "`{0, 1}` or `{2}`" over every field (`testMsp_accepts_01`,
`testMsp_accepts_2`, `testMsp_not_accepts_0`, `testMsp_not_accepts_1`); the all-ones row weights
are valid on both minimal coalitions but not on `{0, 1, 2}`.

1. **Executable combination and simulation over `ZMod 11`** (with `G = ZMod 11`): the
   computed recombination weights, combination of shares in the exponent to `x • h` from both
   minimal coalitions, the doubled result of invalid weights, and the simulation identity for the
   corrupted coalition `{0}` with kernel vector `(1, -1)`, including a party outside the kernel
   whose share the key shift does change.
2. **Pairing-level boundary over every `PairingGroupFamily`**: correctness of `lsssScheme` with
   the executable `MonotoneSpanProgram.recombination` weights, rejection of a shifted partial
   signature, the forgery boundary (coalition `{2}` forges with probability `1` against
   `AccessStructure.all (Fin 3)` even when the scheme's combiner table is identically `0`, and with
   probability `0` against the recognized access structure), and Attack Game 22.8 message-level
   freshness (an adversary querying party `0` on `m₀` has probability `0` of forging on `m₀` even
   when `{0}` is unauthorized).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AccessStructureSignature

open Cslib.Circuits Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.Threshold

/-- The span program over parties `Fin 3` with rows `(1, 1)`, `(0, -1)` and `(1, 0)`, recognizing
"`{0, 1}` or `{2}`". -/
private def testMsp (F : Type) [Field F] : MonotoneSpanProgram F (Fin 3) where
  tailDim := 1
  rowDim _ := 1
  matrix
    | 0 => !![1, 1]
    | 1 => !![0, -1]
    | 2 => !![1, 0]

/-- The all-ones row weights. -/
private def ones (F : Type) [Field F] (J : Finset (Fin 3)) (i : J) :
    Fin ((testMsp F).rowDim i) → F :=
  fun _ => 1

variable {F : Type} [Field F]

private theorem ones_valid_01 :
    ∑ i : ({0, 1} : Finset (Fin 3)), Matrix.vecMul (ones F {0, 1} i) ((testMsp F).matrix i) =
      (testMsp F).target := by
  unfold ones
  rw [Finset.sum_coe_sort {0, 1} fun i => Matrix.vecMul (fun _ => 1) ((testMsp F).matrix i),
    Finset.sum_pair (by decide)]
  change Matrix.vecMul (fun _ : Fin 1 => (1 : F)) !![1, 1] +
    Matrix.vecMul (fun _ : Fin 1 => (1 : F)) !![0, -1] = Pi.single 0 1
  ext j
  fin_cases j <;> simp

private theorem ones_valid_2 :
    ∑ i : ({2} : Finset (Fin 3)), Matrix.vecMul (ones F {2} i) ((testMsp F).matrix i) =
      (testMsp F).target := by
  unfold ones
  rw [Finset.sum_coe_sort {2} fun i => Matrix.vecMul (fun _ => 1) ((testMsp F).matrix i),
    Finset.sum_singleton]
  change Matrix.vecMul (fun _ : Fin 1 => (1 : F)) !![1, 0] = Pi.single 0 1
  ext j
  fin_cases j <;> simp [Matrix.vecMul, dotProduct]

private theorem testMsp_accepts_01 : (testMsp F).Accepts {0, 1} :=
  ((testMsp F).accepts_iff_exists_vecMul _).mpr ⟨_, ones_valid_01⟩

private theorem testMsp_accepts_2 : (testMsp F).Accepts {2} :=
  ((testMsp F).accepts_iff_exists_vecMul _).mpr ⟨_, ones_valid_2⟩

private theorem testMsp_not_accepts_0 : ¬ (testMsp F).Accepts {0} := by
  refine (testMsp F).not_accepts_of_exists_nullVector ![1, -1] rfl fun i hi => ?_
  rw [Finset.mem_singleton.mp hi]
  change Matrix.mulVec (!![1, 1] : Matrix (Fin 1) (Fin 2) F) ![1, -1] = 0
  ext r
  simp [Matrix.mulVec, dotProduct]

private theorem testMsp_not_accepts_1 : ¬ (testMsp F).Accepts {1} := by
  refine (testMsp F).not_accepts_of_exists_nullVector ![1, 0] rfl fun i hi => ?_
  rw [Finset.mem_singleton.mp hi]
  change Matrix.mulVec (!![0, -1] : Matrix (Fin 1) (Fin 2) F) ![1, 0] = 0
  ext r
  simp [Matrix.mulVec, dotProduct]

/-- The only row of each party. -/
private def row₀ (F : Type) [Field F] (i : Fin 3) : Fin ((testMsp F).rowDim i) :=
  ⟨0, Nat.one_pos⟩

/-! ### Executable combination and simulation over `ZMod 11` -/

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- The sharing key `k = (3)` and the secret `x = 7`; the base is `h = 5`, so `x • h = 2`. -/
private abbrev k₀ : LinearKey (testMsp (ZMod 11)) := ![3]

-- The computed recombination weights of `{0, 1}` are the all-ones weights.
example : (testMsp (ZMod 11)).recombination {0, 1} 0 (row₀ _ 0) = 1 ∧
    (testMsp (ZMod 11)).recombination {0, 1} 1 (row₀ _ 1) = 1 := by
  decide +kernel

-- Both minimal coalitions combine the shares in the exponent of `7` over `5` to `7 • 5 = 2`.
example :
    combineSmul (testMsp (ZMod 11)) (ones (ZMod 11) {0, 1})
        (fun i => linearShareSmul (testMsp (ZMod 11)) k₀ 7 (5 : ZMod 11) i) = 2 ∧
      combineSmul (testMsp (ZMod 11)) (ones (ZMod 11) {2})
        (fun i => linearShareSmul (testMsp (ZMod 11)) k₀ 7 (5 : ZMod 11) i) = 2 := by
  decide

-- Invalid weights: the all-ones weights on `{0, 1, 2}` sum the rows to `(2, 0)`, so they combine
-- to `2 • (7 • 5) = 4`, not to `7 • 5 = 2`.
example :
    combineSmul (testMsp (ZMod 11)) (ones (ZMod 11) {0, 1, 2})
      (fun i => linearShareSmul (testMsp (ZMod 11)) k₀ 7 (5 : ZMod 11) i) = 4 := by
  decide

/-- The kernel vector of the corrupted coalition `{0}`, and the shifted key `k₀ - 7 • tail v`. -/
private abbrev v₀ : Fin 2 → ZMod 11 := ![1, -1]

-- The shifted key gives party `0` the same share (`10`) for the secret `0` as `k₀` for `7`, and
-- every party's partial signature over `5` is the simulated one from `7 • 5`; party `1`, outside
-- the kernel of `v₀`, gets a different share under the shifted key.
example :
    linearShare (testMsp (ZMod 11)) k₀ 7 0 (row₀ _ 0) = 10 ∧
      linearShare (testMsp (ZMod 11)) (k₀ - 7 • Fin.tail v₀) 0 0 (row₀ _ 0) = 10 ∧
      (∀ i, linearShareSmul (testMsp (ZMod 11)) k₀ 7 (5 : ZMod 11) i (row₀ _ i) =
        simShareSmul (testMsp (ZMod 11)) v₀ (k₀ - 7 • Fin.tail v₀) 5 (7 • 5) i (row₀ _ i)) ∧
      linearShare (testMsp (ZMod 11)) k₀ 7 1 (row₀ _ 1) ≠
        linearShare (testMsp (ZMod 11)) (k₀ - 7 • Fin.tail v₀) 0 1 (row₀ _ 1) := by
  decide

/-! ### Pairing-level boundary over every pairing group family -/

variable (PG : PairingGroupFamily) (d : PG.G₀.Desc) {M : Type} (H : M → PG.G₀.Carrier d)

/-- With the executable recombination weights of `testMsp`, the scheme for the recognized access
structure is correct, and a partial signature of party `2` shifted by the generator of `G₀` fails
partial verification. -/
private theorem lsssScheme_testMsp_correct_and_rejects
    (k : LinearKey (testMsp (ZMod (PG.G₀.order d)))) (x : ZMod (PG.G₀.order d)) (m : M) :
    (lsssScheme PG d (testMsp (ZMod (PG.G₀.order d))).accessStructure
        (testMsp (ZMod (PG.G₀.order d)))
        (fun J i => (testMsp (ZMod (PG.G₀.order d))).recombination J i) H).Correct ∧
      lsssVerifyShare (testMsp (ZMod (PG.G₀.order d))) H
        (lsssPublicKey (testMsp (ZMod (PG.G₀.order d))) k x) 2 m
        (linearShareSmul (testMsp (ZMod (PG.G₀.order d))) k x (H m) 2 +
          fun _ => PG.G₀.generator d) = false := by
  refine ⟨lsssScheme_correct _ _ _ H
    (fun _ hJ => (testMsp (ZMod (PG.G₀.order d))).sum_vecMul_recombination hJ), ?_⟩
  rw [Bool.eq_false_iff]
  intro h
  have hgen := congrFun ((lsssVerifyShare_iff (testMsp (ZMod (PG.G₀.order d))) H k x 2 m
    _).mp h) (row₀ _ 2)
  simp only [Pi.add_apply, add_eq_left] at hgen
  exact PG.G₀.generator_ne_zero d hgen

variable [DecidableEq M]

/-- A class omitting every total forger cannot establish security. -/
private theorem empty_class_rejected :
    ¬ AccessSignatureScheme.Secure
      (fun _ => lsssScheme PG d (AccessStructure.all (Fin 3)) (testMsp (ZMod (PG.G₀.order d)))
        (fun _ _ _ => 0) H) (fun _ => False) := by
  intro h
  obtain ⟨_, hfalse⟩ := h.1
  exact hfalse

/-- **The forgery boundary**: the coalition `{2}`, which `testMsp` accepts via `ones _ {2}`,
forges from its own share with probability `1` against `AccessStructure.all (Fin 3)` (which does
not authorize it) even when the scheme's combiner table `W` is identically `0`, so that scheme is
not secure; against the recognized access structure the same adversary never wins. -/
private theorem combineForger_boundary (m₀ : M) :
    ((lsssScheme PG d (AccessStructure.all (Fin 3)) (testMsp (ZMod (PG.G₀.order d)))
        (fun _ _ _ => 0) H).experiment
        (combineForger (testMsp (ZMod (PG.G₀.order d))) H {2}
          (ones (ZMod (PG.G₀.order d)) {2}) m₀)).succProbability = 1 ∧
      ¬ AccessSignatureScheme.Secure
        (fun _ => lsssScheme PG d (AccessStructure.all (Fin 3)) (testMsp (ZMod (PG.G₀.order d)))
          (fun _ _ _ => 0) H)
        (· = fun _ => combineForger (testMsp (ZMod (PG.G₀.order d))) H {2}
          (ones (ZMod (PG.G₀.order d)) {2}) m₀) ∧
      ((lsssScheme PG d (testMsp (ZMod (PG.G₀.order d))).accessStructure
        (testMsp (ZMod (PG.G₀.order d))) (fun _ _ _ => 0) H).experiment
        (combineForger (testMsp (ZMod (PG.G₀.order d))) H {2}
          (ones (ZMod (PG.G₀.order d)) {2}) m₀)).succProbability = 0 := by
  have hs : ¬ (AccessStructure.all (Fin 3)).authorized {2} := fun h => by simpa using h 0
  exact ⟨succProbability_combineForger _ _ _ H _ m₀ ones_valid_2 hs,
    lsssScheme_not_secure _ _ _ H _ m₀ ones_valid_2 hs rfl,
    AccessSignatureScheme.succProbability_experiment_of_authorized _ _ testMsp_accepts_2⟩

/-- An adversary that corrupts `∅`, queries party `0` on `m₀`, and outputs `(m₀, 0)`. -/
private def queryForger (m₀ : M) :
    AccessSignatureAdversary (Fin 3) (LsssPublicKey PG d (testMsp (ZMod (PG.G₀.order d))))
      (LinearShare (testMsp (ZMod (PG.G₀.order d)))) M
      (fun i => Fin ((testMsp (ZMod (PG.G₀.order d))).rowDim i) → PG.G₀.Carrier d)
      (PG.G₀.Carrier d) where
  corrupt := ∅
  forge _ _ := do
    let _ ← Cslib.ProbOracleComp.query ((0 : Fin 3), m₀)
    pure (m₀, 0)

/-- **Attack Game 22.8 message freshness**: an adversary that corrupts `∅` and queries party `0`
on `m₀` cannot win by outputting a forgery on `m₀`, even though `{0}` is unauthorized. -/
private theorem query_same_message_succProbability_zero (m₀ : M) :
    ((lsssScheme PG d (testMsp (ZMod (PG.G₀.order d))).accessStructure
        (testMsp (ZMod (PG.G₀.order d))) (ones (ZMod (PG.G₀.order d))) H).experiment
        (queryForger PG d m₀)).succProbability = 0 := by
  have heval : Cslib.ProbComp.eval ((lsssScheme PG d
      (testMsp (ZMod (PG.G₀.order d))).accessStructure
      (testMsp (ZMod (PG.G₀.order d))) (ones (ZMod (PG.G₀.order d))) H).experiment
      (queryForger PG d m₀)) = PMF.pure false := by
    rw [AccessSignatureScheme.eval_experiment]
    refine (congrArg (PMF.bind (Cslib.ProbComp.eval (lsssKeyGen PG d
      (testMsp (ZMod (PG.G₀.order d)))))) (funext fun ⟨_, _⟩ => ?_)).trans
      (_root_.PMF.bind_const _ _)
    simp only [queryForger, lsssScheme, Cslib.ProbOracleComp.runLog,
      Cslib.ProbOracleComp.runState_bind, Cslib.ProbOracleComp.runState_query,
      Cslib.ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure,
      Cslib.ProbComp.eval_bind, Cslib.ProbComp.eval_pure]
    dsimp only [StateT.run]
    simp only [List.nil_append, Cslib.ProbComp.eval_map, Cslib.ProbComp.eval_pure, PMF.pure_bind,
      PMF.pure_map]
    simp [AccessSignatureScheme.fresh, AccessSignatureScheme.queriedMessages]
  simp [Experiment.succProbability, Game.succProbability, heval]

end CslibFrontierTests.Crypto.AccessStructureSignature
