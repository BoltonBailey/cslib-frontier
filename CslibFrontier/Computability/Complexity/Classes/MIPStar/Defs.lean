/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.PCP.TwoProverGame.Quantum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Cslib.Probability.PMF
import CslibFrontier.Foundations.Data.List.OfFnGetD

/-!
# Entangled two-prover one-round proofs: the class `MIP*`

A *game verifier* (`Cslib.Complexity.GameVerifier`) on instances `α` plays one round with two
provers. On an instance `a` it draws a uniformly random seed of `p(|enc a|)` bits, computes from
`a` and the seed a pair of questions `(x, y)`, sends `x` to the first prover and `y` to the second,
receives answers of `p(|enc a|)` bits each and accepts by a decision predicate on `a`, the
questions and the answers. The game it plays on `a` is the two-prover one-round game
`Cslib.Complexity.GameVerifier.game` of `Cslib.PCP.TwoProverGame`.

The provers of `MIP*` share an entangled state: their strategies are the finite-dimensional
tensor-product strategies `Cslib.PCP.TwoProverGame.QuantumStrategy`, and the success probability
of the best provers is the entangled value `Cslib.PCP.TwoProverGame.quantumValue`, a supremum over
all finite dimensions ([Ji, Natarajan, Vidick, Wright and Yuen, Definitions 5.1–5.3][JNVWY2020],
[arXiv:2001.04383v4](https://arxiv.org/pdf/2001.04383v4), p. 52). A problem is in
`MIP* = MIP*_{1,1/2}(2,1)` (`Cslib.Complexity.MIPStar`) when a verifier whose sampler and decider
run in polynomial time plays a game of entangled value `1` on every instance in the problem and at
most `1/2` on every other instance
([Ji, Natarajan, Vidick, Wright and Yuen, §5.3, Definition 5.29][JNVWY2020],
[arXiv:2001.04383v4](https://arxiv.org/pdf/2001.04383v4), printed/PDF p. 64).

This is the model in which `MIP* = RE` holds (not proved here; tracked in
[#6105](https://github.com/cslib-community/cslib-frontier/issues/6105) and
[#6149](https://github.com/cslib-community/cslib-frontier/issues/6149)). The classical class
`Cslib.Complexity.MIP` lets the provers interact over several rounds without shared entanglement,
and the commuting-operator model (`Cslib.PCP.TwoProverGame.commutingValue`), in which the provers'
measurements commute on a single algebra of observables, stays distinct.

Every problem in `NP` is in `MIP*` (`Cslib.Complexity.NP_subset_MIPStar`): a polynomial-time
certificate verifier becomes a game verifier that ignores its random seed, asks empty questions and
checks the first prover's answer as a certificate. On members of the problem, a deterministic prover
supplying a valid certificate wins with probability `1`; on non-members, every answer of the
prescribed length is rejected, so the entangled value is `0` against all finite-dimensional
tensor-product strategies.

## Main definitions

* `Cslib.Complexity.GameVerifier`: a sampler, a decider and the polynomial length of seeds and
  answers.
* `Cslib.Complexity.GameVerifier.game`: the game the verifier plays on an instance.
* `Cslib.Complexity.GameVerifier.IsPolyTime`: the sampler and the decider run in polynomial time.
* `Cslib.Complexity.MIPStar`: the class `MIP*_{1,1/2}(2,1)`.

## Main results

* `Cslib.Complexity.NP_subset_MIPStar`: `NP ⊆ MIP*`.
* `Cslib.Complexity.GameVerifier.quantumValue_game_eq_one_of_deterministic`: if some deterministic
  strategy is accepted on every seed, the verifier's game has entangled value `1`.
* `Cslib.Complexity.GameVerifier.quantumValue_game_eq_zero_of_forall`: a verifier that rejects all
  answers of the prescribed length plays a game of entangled value `0`.

## References

* [Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, *MIP* = RE*
  (arXiv:2001.04383v4)][JNVWY2020]
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib.PCP Cslib.Probability Turing.MultiTapeTM

variable {α : Type}

/-- A two-prover one-round verifier on instances `α`: on the instance `a`, seeds and answers have
`length.eval |enc a|` bits, `sample (a, r)` computes the questions from the seed `r`, and
`decide (a, (x, y), (u, v))` accepts the answers `u` and `v` to the questions `x` and `y`
(cf. [Ji, Natarajan, Vidick, Wright and Yuen, §5.3, Definition 5.29][JNVWY2020],
[arXiv:2001.04383v4](https://arxiv.org/pdf/2001.04383v4), printed/PDF p. 64; games and strategies
in Definitions 5.1–5.3, p. 52). -/
structure GameVerifier (α : Type) where
  /-- The length of the seed and of each answer, as a polynomial in the instance length. -/
  length : Polynomial ℕ
  /-- The question pair computed from the instance and the seed. -/
  sample : α × List Bool → List Bool × List Bool
  /-- The decision on the instance, the questions and the answers. -/
  decide : α × (List Bool × List Bool) × (List Bool × List Bool) → Bool

namespace GameVerifier

variable (V : GameVerifier α) (enc : α ↪ List Bool)

/-- The length of seeds and answers on the instance `a`. -/
abbrev bound (a : α) : ℕ := V.length.eval (enc a).length

/-- The game played on the instance `a`: the questions are sampled from a uniform seed of
`V.bound enc a` bits, the answers are words of that length, and the decider accepts. -/
noncomputable def game (a : α) :
    TwoProverGame (List Bool) (List Bool) (Fin (V.bound enc a) → Bool)
      (Fin (V.bound enc a) → Bool) where
  questions := (PMF.uniformOfFintype (Fin (V.bound enc a) → Bool)).map fun r =>
    V.sample (a, List.ofFn r)
  accepts x y u v := V.decide (a, (x, y), (List.ofFn u, List.ofFn v)) = true

/-- The sampler and the decider run in polynomial time, on the instance encoded by `enc`. -/
structure IsPolyTime : Prop where
  sample : ComputableInPolyTime V.sample (encPair enc encBits) (encPair encBits encBits)
  decide : ComputableInPolyTime V.decide
    (encPair enc (encPair (encPair encBits encBits) (encPair encBits encBits))) encBool

/-- If some deterministic strategy is accepted on every seed, the verifier's game has entangled
value `1`. -/
theorem quantumValue_game_eq_one_of_deterministic {a : α}
    (ha : List Bool → Fin (V.bound enc a) → Bool)
    (hb : List Bool → Fin (V.bound enc a) → Bool)
    (h : ∀ r : Fin (V.bound enc a) → Bool,
      let q := V.sample (a, List.ofFn r)
      V.decide (a, q, (List.ofFn (ha q.1), List.ofFn (hb q.2))) = true) :
    (V.game enc a).quantumValue = 1 := by
  classical
  refine le_antisymm (TwoProverGame.quantumValue_le_one _) ?_
  have hwin :=
    (V.game enc a).quantumWinProb_le_quantumValue (QuantumStrategy.ofDeterministic ha hb)
  rw [TwoProverGame.quantumWinProb_ofDeterministic] at hwin
  refine le_trans (le_of_eq ?_) hwin
  simp [TwoProverGame.winProb, game, h]

/-- A verifier that rejects all answers of the prescribed length plays a game of entangled value
`0`. -/
theorem quantumValue_game_eq_zero_of_forall {a : α}
    (h : ∀ q (u v : Fin (V.bound enc a) → Bool),
      V.decide (a, q, (List.ofFn u, List.ofFn v)) = false) :
    (V.game enc a).quantumValue = 0 := by
  refine le_antisymm ((V.game enc a).quantumValue_le le_rfl fun S => ?_)
    (TwoProverGame.quantumValue_nonneg _)
  simp [TwoProverGame.quantumWinProb, TwoProverGame.answersWinProb_eq,
    TwoProverGame.acceptsRound_eq, game, h]

end GameVerifier

/-- **The class `MIP* = MIP*_{1,1/2}(2,1)`**: the problems with a polynomial-time two-prover
one-round verifier whose game has entangled value `1` on the instances in the problem and at most
`1/2` on the others, with respect to the encoding `enc` of instances
([Ji, Natarajan, Vidick, Wright and Yuen, §5.3, Definition 5.29][JNVWY2020],
[arXiv:2001.04383v4](https://arxiv.org/pdf/2001.04383v4), printed/PDF p. 64; games and strategies
in Definitions 5.1–5.3, p. 52).

Questions are `List Bool` values generated from a uniform `length.eval |enc a|`-bit seed (hence
finitely supported), answers are fixed-length bit strings `Fin (V.bound enc a) → Bool`, efficiency
is certified in total input size via `ComputableInPolyTime`, and `TwoProverGame.quantumValue` uses
finite-dimensional tensor-product POVM strategies (`Cslib.PCP.QuantumStrategy`). -/
def MIPStar (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ V : GameVerifier α, V.IsPolyTime enc ∧ ∀ a,
    (a ∈ A → (V.game enc a).quantumValue = 1) ∧ (a ∉ A → (V.game enc a).quantumValue ≤ 1 / 2)}

theorem mem_MIPStar {enc : α ↪ List Bool} {A : Set α} :
    A ∈ MIPStar enc ↔ ∃ V : GameVerifier α, V.IsPolyTime enc ∧ ∀ a,
      (a ∈ A → (V.game enc a).quantumValue = 1) ∧
        (a ∉ A → (V.game enc a).quantumValue ≤ 1 / 2) :=
  Iff.rfl

/-- **`NP ⊆ MIP*`**: a polynomial-time certificate verifier gives a two-prover one-round game
verifier that asks empty questions and runs the certificate verifier on the first prover's answer.
On members, a deterministic prover supplying a valid certificate wins with probability `1`; on
non-members, every answer of the prescribed length is rejected, so the entangled value is `0`. -/
theorem NP_subset_MIPStar {enc : α ↪ List Bool} : NP enc ⊆ MIPStar enc := by
  rintro A ⟨p, V, hV, hA⟩
  let Vg : GameVerifier α :=
    { length := p
      sample := fun _ => ([], [])
      decide := fun (a, _, (u, _)) => V (a, u) }
  refine ⟨Vg, ⟨ComputableInPolyTime.const _, by dsimp [Vg]; fun_prop⟩,
    fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · obtain ⟨w, hw, hVw⟩ := (hA a).1 ha
    exact Vg.quantumValue_game_eq_one_of_deterministic enc
      (fun _ i => w.getD i false) (fun _ _ => false) fun _ => by
        dsimp [Vg]
        rwa [List.ofFn_getD_eq_of_length false hw]
  · rw [Vg.quantumValue_game_eq_zero_of_forall enc fun _ u _ =>
      Bool.eq_false_iff.mpr fun hVu => ha ((hA a).2 ⟨List.ofFn u, List.length_ofFn, hVu⟩)]
    norm_num

/-- The verifier with constant questions and the constant decision `b`. -/
noncomputable def GameVerifier.const (b : Bool) : GameVerifier α where
  length := 0
  sample _ := ([], [])
  decide _ := b

theorem GameVerifier.isPolyTime_const (enc : α ↪ List Bool) (b : Bool) :
    (GameVerifier.const (α := α) b).IsPolyTime enc :=
  ⟨ComputableInPolyTime.const _, ComputableInPolyTime.const _⟩

/-- The empty problem is in `MIP*`. -/
theorem empty_mem_MIPStar (enc : α ↪ List Bool) : (∅ : Set α) ∈ MIPStar enc :=
  ⟨.const false, GameVerifier.isPolyTime_const enc false, fun _ =>
    ⟨fun h => h.elim, fun _ => by
      rw [GameVerifier.quantumValue_game_eq_zero_of_forall _ _ fun _ _ _ => rfl]
      norm_num⟩⟩

/-- The problem of all instances is in `MIP*`. -/
theorem univ_mem_MIPStar (enc : α ↪ List Bool) : (Set.univ : Set α) ∈ MIPStar enc :=
  ⟨.const true, GameVerifier.isPolyTime_const enc true, fun _ =>
    ⟨fun _ => GameVerifier.quantumValue_game_eq_one_of_deterministic _ _
      (fun _ _ => false) (fun _ _ => false) fun _ => rfl,
      fun h => (h trivial).elim⟩⟩

end Cslib.Complexity
