/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.BPP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.ValiantVazirani
public import CslibFrontier.Computability.Complexity.Classes.ZPP
public import CslibFrontier.Computability.Complexity.Problems.SAT

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.BoundedQuery
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.Lowness
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Complexity.Classes.PH.Oracle
import CslibFrontier.Computability.Complexity.Classes.PH.SipserLautemann
import CslibFrontier.Computability.Complexity.Classes.RP.Amplification
import CslibFrontier.Computability.Complexity.Classes.RepeatedTrials
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Combinatorics.Lautemann
import CslibFrontier.Foundations.Combinatorics.MajorityVote
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.Data.List.TakeQuantifiers
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relativized `ZPP`, the Zachos–Heller theorem, and `ZPP` oracle lowness

This module develops relativized zero-error probabilistic polynomial time (`ZPPWithOracle`) and
co-one-sided-error probabilistic polynomial time (`coRPWithOracle`) on the library's native
multi-tape oracle machine model, and proves three structural results:

1. **Relativized zero-error characterization and PH upper bound:** for every oracle language `A`,
   `ZPP^A = RP^A ∩ coRP^A` (`ZPPWithOracle_eq_RPWithOracle_inter_coRPWithOracle`), and whenever
   `A ∈ Σ_k`, `RP^A ⊆ Σ_{k+1}`, `coRP^A ⊆ Π_{k+1}`, and `ZPP^A ⊆ Σ_{k+1} ∩ Π_{k+1}`
   (`ZPPWithOracle_subset_SigmaP_succ_inter_PiP_succ`); in particular `ZPP^A ⊆ Σ₂ ∩ Π₂` for every
   `A ∈ NP` (`ZPPWithOracle_subset_SigmaP_two_inter_PiP_two`).
2. **Zachos–Heller (1986), `BPP ⊆ RP^{SAT} ∩ coRP^{SAT} = ZPP^{SAT} ⊆ Σ₂ ∩ Π₂`**
   [Zachos and Heller][ZachosHeller1986], [Lautemann][Lautemann1983]: for a `BPP` decider `V`, the
   predicate testing whether a Lautemann shift table `u` fails to cover some amplified seed `r`
   under `SipserLautemann.verifier` lies in `NP`, hence reduces via Cook–Levin to `encCNF '' SAT`.
   Querying that single `SAT` instance and negating the reply yields an `RP^{encCNF '' SAT}`
   decider: on a non-member no shift table covers every seed (zero false positives), and on a member
   Lautemann's union bound `card_filter_exists_forall_add_mem_le` together with
   `2 ^ (m + 7) * 8 ^ (6 m + 48) < 9 ^ (6 m + 48)` shows that at least half of all random shift
   tables cover every seed (`BPP_subset_RPWithOracle_image_SAT`). Closure of `BPP` under complement
   gives `BPP ⊆ coRP^{encCNF '' SAT}` and `BPP ⊆ ZPP^{encCNF '' SAT}`.
3. **Oracle lowness of `ZPP` (and its relativization to any base oracle `A`):** every language
   `O ∈ ZPP^A` adds zero power to `RP`, `coRP`, `ZPP`, and `P` over `A`: `RP^O ⊆ RP^A`,
   `coRP^O ⊆ coRP^A`, `ZPP^O ⊆ ZPP^A`, and `P^O ⊆ ZPP^A`
   (`RPWithOracle_subset_RPWithOracle_of_mem_ZPPWithOracle`,
   `coRPWithOracle_subset_coRPWithOracle_of_mem_ZPPWithOracle`,
   `ZPPWithOracle_subset_ZPPWithOracle_of_mem_ZPPWithOracle`,
   `PWithOracle_subset_ZPPWithOracle_of_mem_ZPPWithOracle`) [Gill][Gill1977],
   [Zachos][Zachos1988]. Given an `RP^O` verifier, extract its finite clocked oracle machine via
   `IsOraclePPTOn.exists_fin_run_pure_false` and replace each oracle query by `T(n) + 2`
   independent runs of a zero-error `A`-oracle decider for `O` on a shared coin block, tracking
   whether every queried step received a definitive `some b` answer. Zero-error soundness prevents
   any false positive on non-members, a union bound over at most `T(n)` deterministic true-oracle
   queries gives acceptance probability at least `3 / 8 ≥ 1 / 3` on members, and three independent
   runs (`repeatAny` via `decidesWithOneSidedError_repeatAny_of_inv_bound`) boost acceptance to at
   least `1 / 2`. Specializing `A = ∅` gives `RP^O = RP`, `coRP^O = coRP`, `ZPP^O = ZPP`, and
   `P^O ⊆ ZPP` for `O ∈ ZPP` (`RPWithOracle_eq_RP_of_mem_ZPP`), and conversely any language low for
   `RP`, `ZPP`, or `P ⊆ ZPP` must belong to `ZPP` (`RPWithOracle_eq_RP_iff`,
   `ZPPWithOracle_eq_ZPP_iff`, `PWithOracle_subset_ZPP_iff`).

## Main definitions

* `Cslib.Complexity.coRPWithOracle`: co-one-sided-error probabilistic polynomial time relative to an
  oracle language.
* `Cslib.Complexity.ZPPWithOracle`: zero-error probabilistic polynomial time relative to an oracle
  language.

## Main results

* `Cslib.Complexity.ZPPWithOracle_eq_RPWithOracle_inter_coRPWithOracle`: `ZPP^A = RP^A ∩ coRP^A`.
* `Cslib.Complexity.RPWithOracle_subset_BPPWithOracle`,
  `Cslib.Complexity.ZPPWithOracle_subset_BPPWithOracle`: `ZPP^A ⊆ RP^A ⊆ BPP^A`.
* `Cslib.Complexity.RPWithOracle_subset_SigmaP_succ`,
  `Cslib.Complexity.coRPWithOracle_subset_PiP_succ`,
  `Cslib.Complexity.ZPPWithOracle_subset_SigmaP_succ_inter_PiP_succ`,
  `Cslib.Complexity.ZPPWithOracle_subset_SigmaP_two_inter_PiP_two`: placement of `RP^A`, `coRP^A`,
  and `ZPP^A` inside `Σ_{k+1}` and `Π_{k+1}`.
* `Cslib.Complexity.BPP_subset_RPWithOracle_image_SAT`,
  `Cslib.Complexity.BPP_subset_coRPWithOracle_image_SAT`,
  `Cslib.Complexity.BPP_subset_ZPPWithOracle_image_SAT`: the Zachos–Heller theorem
  `BPP ⊆ RP^{SAT} ∩ coRP^{SAT} = ZPP^{SAT}`.
* `Cslib.Complexity.RPWithOracle_subset_RPWithOracle_of_mem_ZPPWithOracle`,
  `Cslib.Complexity.coRPWithOracle_subset_coRPWithOracle_of_mem_ZPPWithOracle`,
  `Cslib.Complexity.ZPPWithOracle_subset_ZPPWithOracle_of_mem_ZPPWithOracle`,
  `Cslib.Complexity.PWithOracle_subset_ZPPWithOracle_of_mem_ZPPWithOracle`: relativized oracle
  lowness of `ZPP^A` (`RP^{ZPP^A} ⊆ RP^A`, `coRP^{ZPP^A} ⊆ coRP^A`, `ZPP^{ZPP^A} ⊆ ZPP^A`, and
  `P^{ZPP^A} ⊆ ZPP^A`).
* `Cslib.Complexity.RPWithOracle_eq_RP_of_mem_ZPP`,
  `Cslib.Complexity.coRPWithOracle_eq_coRP_of_mem_ZPP`,
  `Cslib.Complexity.ZPPWithOracle_eq_ZPP_of_mem_ZPP`,
  `Cslib.Complexity.PWithOracle_subset_ZPP_of_mem_ZPP`: oracle lowness of `ZPP` for `RP`, `coRP`,
  `ZPP`, and `P`.
* `Cslib.Complexity.RPWithOracle_eq_RP_iff`, `Cslib.Complexity.ZPPWithOracle_eq_ZPP_iff`,
  `Cslib.Complexity.PWithOracle_subset_ZPP_iff`: exact lowness characterizations of `ZPP`.

## References

* [S. Zachos, H. Heller, *A Decisive Characterization of BPP*][ZachosHeller1986]
* [S. Zachos, *Probabilistic Quantifiers and Games*][Zachos1988]
* [C. Lautemann, *BPP and the polynomial hierarchy*][Lautemann1983]
* [J. Gill, *Computational complexity of probabilistic Turing machines*][Gill1977]
* [J.-Y. Cai, *S₂ᵖ ⊆ ZPP^NP*][Cai2007]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Finset Probability _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

variable {α : Type}

/-! ### Part 1: Relativized `coRP` and `ZPP` -/

/-- The problems whose complements lie in `RP` relative to the oracle language `A`: `coRP^A`. -/
@[expose] def coRPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | Lᶜ ∈ RPWithOracle A enc}

/-- The problems decided with zero error by polynomial-time oracle machines with oracle `A` reading
polynomially long random strings: `Cslib.Complexity.ZPP` with `ComputableInPolyTime` replaced by
`ComputableInPolyTimeWithOracle A` [Gill][Gill1977], [Arora and Barak][AroraBarak09]. -/
@[expose] def ZPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (V : α × List Bool → Option Bool),
    ComputableInPolyTimeWithOracle A V (encProd enc encBits) (encOption encBool) ∧
      DecidesWithZeroError enc p V L}

/-- Every problem in `coRP` lies in `coRP` relative to every oracle. -/
theorem coRP_subset_coRPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    coRP enc ⊆ coRPWithOracle A enc := fun _ hL =>
  RP_subset_RPWithOracle A enc hL

/-- Every problem in `ZPP` lies in `ZPP` relative to every oracle. -/
theorem ZPP_subset_ZPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    ZPP enc ⊆ ZPPWithOracle A enc := fun _ ⟨p, V, hV, h⟩ =>
  ⟨p, V, hV.computableInPolyTimeWithOracle A, h⟩

/-- **`P^A ⊆ ZPP^A`**: a deterministic oracle decider always answers `some (f a)` with zero random
bits. -/
theorem PWithOracle_subset_ZPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ ZPPWithOracle A enc := by
  rintro L ⟨f, hf, hL⟩
  refine ⟨0, fun x => some (f x.1),
    (hf.preprocess (ComputableInPolyTime.fst enc encBits)).map
      (ComputableInPolyTime.optionSome encBool),
    fun a => ⟨fun _ b hb => ?_, ?_⟩⟩
  · cases hb
    exact (hL a).symm
  · simp [acceptCount]

/-- **`ZPP^A` is closed under complement**: negate each definitive answer. -/
theorem compl_mem_ZPPWithOracle {A : Set (List Bool)} {enc : α ↪ List Bool} {L : Set α}
    (hL : L ∈ ZPPWithOracle A enc) : Lᶜ ∈ ZPPWithOracle A enc := by
  obtain ⟨p, V, hV, h⟩ := hL
  exact ⟨p, fun x => (V x).map Bool.not,
    hV.map (ComputableInPolyTime.of_finite fun o : Option Bool => o.map Bool.not), h.compl⟩

/-- **`ZPP^A ⊆ RP^A`**: accept exactly on the answer `some true`. -/
theorem ZPPWithOracle_subset_RPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    ZPPWithOracle A enc ⊆ RPWithOracle A enc := fun _ ⟨p, V, hV, h⟩ =>
  ⟨p, fun x => (V x).getD false,
    hV.map (ComputableInPolyTime.of_finite fun o : Option Bool => o.getD false),
    h.decidesWithOneSidedError⟩

/-- **`ZPP^A ⊆ coRP^A`**: `ZPP^A` is closed under complement and contained in `RP^A`. -/
theorem ZPPWithOracle_subset_coRPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    ZPPWithOracle A enc ⊆ coRPWithOracle A enc := fun _ hL =>
  ZPPWithOracle_subset_RPWithOracle A enc (compl_mem_ZPPWithOracle hL)

/-- **`RP^A ⊆ BPP^A`**: two independent runs of a one-sided-error oracle verifier reduce the
false-negative probability from `≤ 1 / 2` to `≤ 1 / 4 < 1 / 3` while keeping zero false
positives. -/
theorem RPWithOracle_subset_BPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    RPWithOracle A enc ⊆ BPPWithOracle A enc := by
  rintro L ⟨p, V, hV, hL⟩
  exact ⟨2 * p, repeatAny enc 2 p V, computableInPolyTimeWithOracle_repeatAny hV 2 p,
    (PromiseProblem.SolvesWithOneSidedError.repeatAny hL
      2).solvesWithErrorExponent.solvesWithBoundedError fun _ => by simp⟩

/-- **`ZPP^A ⊆ BPP^A`** for every oracle language `A` and instance encoding `enc`. -/
theorem ZPPWithOracle_subset_BPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    ZPPWithOracle A enc ⊆ BPPWithOracle A enc :=
  (ZPPWithOracle_subset_RPWithOracle A enc).trans (RPWithOracle_subset_BPPWithOracle A enc)

/-- Combining one-sided-error deciders for `L` and `Lᶜ` on disjoint halves of the random string
yields a zero-error decider for `L`. -/
theorem decidesWithZeroError_combine {enc : α ↪ List Bool} {p₁ p₂ : Polynomial ℕ}
    {V₁ V₂ : α × List Bool → Bool} {L : Set α}
    (h₁ : DecidesWithOneSidedError enc p₁ V₁ L) (h₂ : DecidesWithOneSidedError enc p₂ V₂ Lᶜ) :
    DecidesWithZeroError enc (p₁ + p₂)
      (fun x =>
        if V₁ (x.1, x.2.take (p₁.eval (enc x.1).length)) then some true
        else if V₂ (x.1, x.2.drop (p₁.eval (enc x.1).length)) then some false
        else none) L := by
  intro a
  set m₁ := p₁.eval (enc a).length
  set m₂ := p₂.eval (enc a).length
  have heval : (p₁ + p₂).eval (enc a).length = m₁ + m₂ := Polynomial.eval_add
  have hV₁ (ha : a ∉ L) (r : Fin (m₁ + m₂) → Bool) :
      V₁ (a, (List.ofFn r).take m₁) = false := by
    rw [List.ofFn_add, List.take_left' List.length_ofFn]
    exact (h₁ a).2 ha _
  have hV₂ (ha : a ∈ L) (r : Fin (m₁ + m₂) → Bool) :
      V₂ (a, (List.ofFn r).drop m₁) = false := by
    rw [List.ofFn_add, List.drop_left' List.length_ofFn]
    exact (h₂ a).2 (not_not.mpr ha) _
  rw [heval]
  refine ⟨?_, ?_⟩
  · intro r b hb
    dsimp only at hb
    split_ifs at hb with hacc hrej <;> cases hb
    · exact iff_of_true rfl (by_contra fun ha => Bool.false_ne_true (hV₁ ha r ▸ hacc))
    · exact iff_of_false Bool.false_ne_true fun ha => Bool.false_ne_true (hV₂ ha r ▸ hrej)
  · by_cases ha : a ∈ L
    · have hcount : (univ.filter fun r : Fin (m₁ + m₂) → Bool =>
          V₁ (a, (List.ofFn r).take m₁) = true).card = 2 ^ m₂ * acceptCount V₁ a m₁ := by
        rw [BitString.card_filter_take (Nat.le_add_right m₁ m₂) (fun u => V₁ (a, u) = true),
          Nat.add_sub_cancel_left]
        rfl
      have hge : 2 ^ m₂ * acceptCount V₁ a m₁ ≤
          acceptCount
            (fun x => (if V₁ (x.1, x.2.take (p₁.eval (enc x.1).length)) then some true
              else if V₂ (x.1, x.2.drop (p₁.eval (enc x.1).length)) then some false
              else none).isSome) a (m₁ + m₂) :=
        hcount ▸ card_le_card fun r hr => by
          simp only [mem_filter, mem_univ, true_and] at hr ⊢
          simp [m₁, hr]
      calc 2 ^ (m₁ + m₂) = 2 ^ m₂ * 2 ^ m₁ := by rw [pow_add, mul_comm]
        _ ≤ 2 ^ m₂ * (2 * acceptCount V₁ a m₁) := Nat.mul_le_mul_left _ ((h₁ a).1 ha)
        _ = 2 * (2 ^ m₂ * acceptCount V₁ a m₁) := by ring
        _ ≤ _ := Nat.mul_le_mul_left 2 hge
    · have hcount : (univ.filter fun r : Fin (m₁ + m₂) → Bool =>
          V₂ (a, (List.ofFn r).drop m₁) = true).card = 2 ^ m₁ * acceptCount V₂ a m₂ := by
        have h := BitString.card_filter_take_drop (Nat.le_add_right m₁ m₂)
          (fun _ => True) (fun v => V₂ (a, v) = true)
        rw [Nat.add_sub_cancel_left] at h
        simpa [acceptCount] using h
      have hge : 2 ^ m₁ * acceptCount V₂ a m₂ ≤
          acceptCount
            (fun x => (if V₁ (x.1, x.2.take (p₁.eval (enc x.1).length)) then some true
              else if V₂ (x.1, x.2.drop (p₁.eval (enc x.1).length)) then some false
              else none).isSome) a (m₁ + m₂) :=
        hcount ▸ card_le_card fun r hr => by
          simp only [mem_filter, mem_univ, true_and] at hr ⊢
          simp [m₁, hV₁ ha r, hr]
      calc 2 ^ (m₁ + m₂) = 2 ^ m₁ * 2 ^ m₂ := pow_add 2 m₁ m₂
        _ ≤ 2 ^ m₁ * (2 * acceptCount V₂ a m₂) := Nat.mul_le_mul_left _ ((h₂ a).1 ha)
        _ = 2 * (2 ^ m₁ * acceptCount V₂ a m₂) := by ring
        _ ≤ _ := Nat.mul_le_mul_left 2 hge

/-- **`RP^A ∩ coRP^A ⊆ ZPP^A`**: run the `RP^A` decider on the first block of random bits and the
`coRP^A` decider on the remaining block, returning `some true` if the first accepts, `some false` if
the second accepts, and `none` otherwise. -/
private theorem RPWithOracle_inter_coRPWithOracle_subset_ZPPWithOracle (A : Set (List Bool))
    (enc : α ↪ List Bool) :
    RPWithOracle A enc ∩ coRPWithOracle A enc ⊆ ZPPWithOracle A enc := by
  rintro L ⟨⟨p₁, V₁, hV₁, h₁⟩, ⟨p₂, V₂, hV₂, h₂⟩⟩
  let len (a : α) : ℕ := p₁.eval (enc a).length
  let f₁ : α × List Bool → Bool := fun x => V₁ (x.1, x.2.take (len x.1))
  let f₂ : α × List Bool → Bool := fun x => V₂ (x.1, x.2.drop (len x.1))
  let combine : Bool × Bool → Option Bool :=
    fun b => if b.1 then some true else if b.2 then some false else none
  have hf₁ : ComputableInPolyTimeWithOracle A f₁ (encProd enc encBits) encBool :=
    hV₁.preprocess (g := fun x : α × List Bool => (x.1, x.2.take (len x.1)))
      (by dsimp only [len]; fun_prop)
  have hf₂ : ComputableInPolyTimeWithOracle A f₂ (encProd enc encBits) encBool :=
    hV₂.preprocess (g := fun x : α × List Bool => (x.1, x.2.drop (len x.1)))
      (by dsimp only [len]; fun_prop)
  exact ⟨p₁ + p₂, fun x => combine (f₁ x, f₂ x),
    (hf₁.prod hf₂).map (ComputableInPolyTime.of_finite combine),
    decidesWithZeroError_combine h₁ h₂⟩

/-- **`ZPP^A = RP^A ∩ coRP^A`** for every oracle language `A` and instance encoding `enc`. -/
theorem ZPPWithOracle_eq_RPWithOracle_inter_coRPWithOracle (A : Set (List Bool))
    (enc : α ↪ List Bool) :
    ZPPWithOracle A enc = RPWithOracle A enc ∩ coRPWithOracle A enc :=
  Set.Subset.antisymm
    (Set.subset_inter (ZPPWithOracle_subset_RPWithOracle A enc)
      (ZPPWithOracle_subset_coRPWithOracle A enc))
    (RPWithOracle_inter_coRPWithOracle_subset_ZPPWithOracle A enc)

/-- If `O₁ ∈ P^{O₂}`, then `RP^{O₁} ⊆ RP^{O₂}`. -/
theorem RPWithOracle_subset_of_mem_PWithOracle {O₁ O₂ : Set (List Bool)}
    (hO₁ : O₁ ∈ PWithOracle O₂ encBits) (enc : α ↪ List Bool) :
    RPWithOracle O₁ enc ⊆ RPWithOracle O₂ enc :=
  fun _ ⟨p, V, hV, hL⟩ => ⟨p, V, hV.of_mem_PWithOracle hO₁, hL⟩

/-- If `O₁ ∈ P^{O₂}`, then `coRP^{O₁} ⊆ coRP^{O₂}`. -/
theorem coRPWithOracle_subset_of_mem_PWithOracle {O₁ O₂ : Set (List Bool)}
    (hO₁ : O₁ ∈ PWithOracle O₂ encBits) (enc : α ↪ List Bool) :
    coRPWithOracle O₁ enc ⊆ coRPWithOracle O₂ enc :=
  fun _ hL => RPWithOracle_subset_of_mem_PWithOracle hO₁ enc hL

/-- If `O₁ ∈ P^{O₂}`, then `ZPP^{O₁} ⊆ ZPP^{O₂}`. -/
theorem ZPPWithOracle_subset_of_mem_PWithOracle {O₁ O₂ : Set (List Bool)}
    (hO₁ : O₁ ∈ PWithOracle O₂ encBits) (enc : α ↪ List Bool) :
    ZPPWithOracle O₁ enc ⊆ ZPPWithOracle O₂ enc := by
  rw [ZPPWithOracle_eq_RPWithOracle_inter_coRPWithOracle,
    ZPPWithOracle_eq_RPWithOracle_inter_coRPWithOracle]
  exact Set.inter_subset_inter (RPWithOracle_subset_of_mem_PWithOracle hO₁ enc)
    (coRPWithOracle_subset_of_mem_PWithOracle hO₁ enc)

/-! ### Part 2: Placement of `RP^A`, `coRP^A`, and `ZPP^A` in the polynomial hierarchy -/

/-- For any oracle `A ∈ Σ_k`, `RP^A ⊆ Σ_{k+1}`. -/
theorem RPWithOracle_subset_SigmaP_succ {k : ℕ} {A : Set (List Bool)}
    (hA : A ∈ SigmaP k encBits) (enc : α ↪ List Bool) :
    RPWithOracle A enc ⊆ SigmaP (k + 1) enc :=
  (RPWithOracle_subset_NPWithOracle A enc).trans (NPWithOracle_subset_SigmaP_succ hA)

/-- For any oracle `A ∈ Σ_k`, `coRP^A ⊆ Π_{k+1}`. -/
theorem coRPWithOracle_subset_PiP_succ {k : ℕ} {A : Set (List Bool)}
    (hA : A ∈ SigmaP k encBits) (enc : α ↪ List Bool) :
    coRPWithOracle A enc ⊆ PiP (k + 1) enc := fun _ hL =>
  compl_mem_SigmaP_iff.mp (RPWithOracle_subset_SigmaP_succ hA enc hL)

/-- For any oracle `A ∈ Σ_k`, `ZPP^A ⊆ Σ_{k+1} ∩ Π_{k+1}`. -/
theorem ZPPWithOracle_subset_SigmaP_succ_inter_PiP_succ {k : ℕ} {A : Set (List Bool)}
    (hA : A ∈ SigmaP k encBits) (enc : α ↪ List Bool) :
    ZPPWithOracle A enc ⊆ SigmaP (k + 1) enc ∩ PiP (k + 1) enc :=
  Set.subset_inter
    ((ZPPWithOracle_subset_RPWithOracle A enc).trans (RPWithOracle_subset_SigmaP_succ hA enc))
    ((ZPPWithOracle_subset_coRPWithOracle A enc).trans (coRPWithOracle_subset_PiP_succ hA enc))

/-- **`ZPP^{NP} ⊆ Σ₂ ∩ Π₂`**: for every oracle `A ∈ NP`, `ZPP^A ⊆ Σ₂ ∩ Π₂`. -/
theorem ZPPWithOracle_subset_SigmaP_two_inter_PiP_two {A : Set (List Bool)}
    (hA : A ∈ NP encBits) (enc : α ↪ List Bool) :
    ZPPWithOracle A enc ⊆ SigmaP 2 enc ∩ PiP 2 enc :=
  ZPPWithOracle_subset_SigmaP_succ_inter_PiP_succ (SigmaP_one.symm ▸ hA) enc

/-! ### Part 3: Zachos–Heller (1986), `BPP ⊆ RP^{SAT} ∩ coRP^{SAT} = ZPP^{SAT}` -/

/-- Equivalence between flat shift-table bit strings of length `SipserLautemann.witnessLen m` and
tables `Fin (shifts m) → Seed m`, agreeing with `SipserLautemann.listToShifts`. -/
private def shiftsEquiv (m : ℕ) :
    BitString (SipserLautemann.witnessLen m) ≃
      (Fin (SipserLautemann.shifts m) → SipserLautemann.Seed m) :=
  BitString.blocksEquiv.trans (Equiv.piCongrRight fun _ => BitString.blocksEquiv)

private theorem shiftsEquiv_eq_listToShifts (m : ℕ) (u : BitString (SipserLautemann.witnessLen m)) :
    shiftsEquiv m u = SipserLautemann.listToShifts m (List.ofFn u) := by
  funext i
  have hu : BitString.ofList (SipserLautemann.shifts m * (SipserLautemann.runs m * m))
      (List.ofFn u) = u :=
    BitString.ofList_ofFn u
  change BitString.block (BitString.block u i) =
    BitString.block (BitString.block
      (BitString.ofList (SipserLautemann.shifts m * (SipserLautemann.runs m * m)) (List.ofFn u)) i)
  rw [hu]

/-- Quantitative Lautemann completeness bound for Zachos–Heller: when at least two thirds of the
single-trial `m`-bit seeds satisfy `P`, at most half of all `shifts m`-tuples of amplified seeds
fail to cover `Seed m` under `SipserLautemann.majorityAccepts P`. -/
private theorem two_mul_card_uncovered_shifts_le {m : ℕ} {P : (Fin m → Bool) → Bool}
    (hP : 2 * 2 ^ m ≤ 3 * (univ.filter fun s : Fin m → Bool => P s = true).card) :
    2 * (univ.filter fun u : BitString (SipserLautemann.witnessLen m) =>
        ∃ ω : SipserLautemann.Seed m,
          ∀ i : Fin (SipserLautemann.shifts m),
            ¬ SipserLautemann.majorityAccepts P
              (ω + SipserLautemann.listToShifts m (List.ofFn u) i)).card ≤
      2 ^ SipserLautemann.witnessLen m := by
  classical
  set R := SipserLautemann.halfRuns m
  set T := SipserLautemann.shifts m
  set S : Finset (SipserLautemann.Seed m) :=
    univ.filter fun ω => SipserLautemann.majorityAccepts P ω
  set N := Fintype.card (SipserLautemann.Seed m)
  have hT_pos : 0 < T := by
    change 0 < SipserLautemann.shifts m
    unfold SipserLautemann.shifts SipserLautemann.runs SipserLautemann.halfRuns
    omega
  have hN_eq : N = (2 ^ m) ^ T := by
    simp only [N, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, T, SipserLautemann.shifts]
  have hW_eq : 2 ^ SipserLautemann.witnessLen m = N ^ T := by
    rw [hN_eq, ← pow_mul, ← pow_mul]
    exact congrArg (2 ^ ·) (by
      simp only [SipserLautemann.witnessLen, SipserLautemann.seedLen, T, SipserLautemann.shifts]
      ring)
  have hS : 9 ^ R * #Sᶜ ≤ 8 ^ R * N := by
    have hcard : N = Fintype.card (Fin m → Bool) ^ (2 * R) := by
      change Fintype.card (Fin (2 * R) → BitString m) = _
      rw [Fintype.card_fun, Fintype.card_fin]
    have hmaj := Cslib.card_filter_card_filter_le_le
      (univ.filter fun s : Fin m → Bool => P s = true)
      (by simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using hP) R
    rw [← hcard] at hmaj
    refine (Nat.mul_le_mul_left (9 ^ R) ?_).trans hmaj
    refine Finset.card_le_card_of_injOn
      (fun ω : SipserLautemann.Seed m => fun i : Fin (2 * R) => (ω i : Fin m → Bool)) ?_
      (fun _ _ _ _ h => funext fun i => congrFun h i)
    intro ω hω
    rw [mem_coe, mem_compl, mem_filter] at hω
    simp only [mem_univ, true_and, SipserLautemann.majorityAccepts, not_lt] at hω
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    simp only [mem_filter, mem_univ, true_and]
    exact hω
  have hlt_single : 2 ^ (m + 1) * 8 ^ R < 9 ^ R := by
    have h1 : 2 ^ (m + 1) ≤ 2 ^ (m + 7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (m + 7) * 8 ^ R < 9 ^ R := by
      have hR : R = 6 * (m + 7) + 6 := by
        change SipserLautemann.halfRuns m = _
        unfold SipserLautemann.halfRuns
        omega
      rw [hR]
      exact Cslib.two_pow_mul_eight_pow_lt (m + 7)
    exact (Nat.mul_le_mul_right _ h1).trans_lt h2
  have hpow : 2 * N * (8 ^ R) ^ T ≤ (9 ^ R) ^ T := by
    have h2T : 2 ≤ 2 ^ T := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hT_pos
    calc 2 * N * (8 ^ R) ^ T
        = 2 * (2 ^ m) ^ T * (8 ^ R) ^ T := by rw [hN_eq]
      _ ≤ 2 ^ T * (2 ^ m) ^ T * (8 ^ R) ^ T :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2T)
      _ = (2 ^ (m + 1) * 8 ^ R) ^ T := by
          rw [pow_succ', mul_pow, mul_pow]
      _ ≤ (9 ^ R) ^ T := Nat.pow_le_pow_left hlt_single.le T
  have hcard_eq :
      (univ.filter fun u : BitString (SipserLautemann.witnessLen m) =>
          ∃ ω : SipserLautemann.Seed m,
            ∀ i : Fin T,
              ¬ SipserLautemann.majorityAccepts P
                (ω + SipserLautemann.listToShifts m (List.ofFn u) i)).card =
        (univ.filter fun tests : Fin T → SipserLautemann.Seed m =>
          ∃ ω : SipserLautemann.Seed m, ∀ i : Fin T, ω + tests i ∈ Sᶜ).card := by
    refine card_equiv (shiftsEquiv m) fun u => ?_
    simp only [mem_filter, mem_univ, true_and, mem_compl, S]
    rw [shiftsEquiv_eq_listToShifts]
  rw [hcard_eq, hW_eq]
  have hcov := Cslib.card_filter_exists_forall_add_mem_le Sᶜ T
  refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (9 ^ R) ^ T)
  calc (9 ^ R) ^ T * (2 * (univ.filter fun tests : Fin T → SipserLautemann.Seed m =>
          ∃ ω : SipserLautemann.Seed m, ∀ i : Fin T, ω + tests i ∈ Sᶜ).card)
      ≤ (9 ^ R) ^ T * (2 * (N * #Sᶜ ^ T)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hcov)
    _ = 2 * N * (9 ^ R * #Sᶜ) ^ T := by rw [mul_pow]; ring
    _ ≤ 2 * N * (8 ^ R * N) ^ T := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS T)
    _ = (2 * N * (8 ^ R) ^ T) * N ^ T := by rw [mul_pow]; ring
    _ ≤ (9 ^ R) ^ T * N ^ T := Nat.mul_le_mul_right _ hpow

/-- **Zachos–Heller (1986), one-sided form: `BPP ⊆ RP^{SAT}`**
[Zachos and Heller][ZachosHeller1986], [Lautemann][Lautemann1983]: every problem in `BPP` is
decided with one-sided error in polynomial time using a single query to `encCNF '' SAT`. -/
theorem BPP_subset_RPWithOracle_image_SAT (enc : α ↪ List Bool) :
    BPP enc ⊆ RPWithOracle (encCNF '' SAT) enc := by
  classical
  rintro L ⟨p, V, hV, hL⟩
  let BadCover : Set (α × List Bool) :=
    {x | ∃ r : List Bool, r.length = (SipserLautemann.seedPoly p).eval (enc x.1).length ∧
      SipserLautemann.verifier enc p V (x.1, x.2 ++ r) = false}
  have hBadCover : BadCover ∈ NP (encProd enc encBits) := by
    let W : (α × List Bool) × List Bool → Bool := fun z =>
      !SipserLautemann.verifier enc p V
        (z.1.1, z.1.2 ++ z.2.take ((SipserLautemann.seedPoly p).eval (enc z.1.1).length))
    have hV_sl := SipserLautemann.verifier_polyTime (p := p) hV
    have hW : ComputableInPolyTime W (encProd (encProd enc encBits) encBits) encBool := by
      dsimp only [W]
      exact ComputableInPolyTime.bool_not.comp
        (hV_sl.comp (ComputableInPolyTime.prod (by fun_prop)
          (ComputableInPolyTime.bitsAppend (by fun_prop)
            (ComputableInPolyTime.bitsTakeWithInput (by fun_prop) (by fun_prop)))))
    refine mem_NP.2 ⟨SipserLautemann.seedPoly p, W, hW, fun x => ?_⟩
    have hle : (SipserLautemann.seedPoly p).eval (enc x.1).length ≤
        (SipserLautemann.seedPoly p).eval (encProd enc encBits x).length :=
      Polynomial.monotone_eval (SipserLautemann.seedPoly p) (by enc_len)
    have htake := (List.exists_length_eq_take_iff
      (P := fun w => SipserLautemann.verifier enc p V (x.1, x.2 ++ w) = false) hle).symm
    exact htake.trans (exists_congr fun w => and_congr_right fun _ => by
      simp only [W, Bool.not_eq_true'])
  obtain ⟨f, hf, hf_iff⟩ := CookLevin.SAT_npHard (encProd enc encBits) BadCover hBadCover
  have hreq : ComputableInPolyTime (fun x : α × List Bool => encCNF (f x))
      (encProd enc encBits) encBits :=
    hf.encoding_comp
  let U : α × List Bool → Bool := fun x => !decide (encCNF (f x) ∈ encCNF '' SAT)
  have hU : ComputableInPolyTimeWithOracle (encCNF '' SAT) U (encProd enc encBits) encBool :=
    ((computableInPolyTimeWithOracleQueries_query hreq
      (encCNF '' SAT)).computableInPolyTimeWithOracle).map ComputableInPolyTime.bool_not
  have hU_false_iff (a : α) (u : BitString (SipserLautemann.witnessLen (p.eval (enc a).length))) :
      U (a, List.ofFn u) = false ↔
        ∃ ω : SipserLautemann.Seed (p.eval (enc a).length),
          ∀ i : Fin (SipserLautemann.shifts (p.eval (enc a).length)),
            ¬ SipserLautemann.majorityAccepts (fun s => V (a, List.ofFn s))
              (ω + SipserLautemann.listToShifts (p.eval (enc a).length) (List.ofFn u) i) := by
    simp only [U, Bool.not_eq_false', decide_eq_true_eq, encCNF.injective.mem_set_image,
      ← hf_iff, BadCover, Set.mem_ofPred_eq, SipserLautemann.eval_seedPoly]
    constructor
    · rintro ⟨r, hr, hrej⟩
      refine ⟨SipserLautemann.listToSeed (p.eval (enc a).length) r, fun i hi => ?_⟩
      have hacc := (SipserLautemann.verifier_append_iff
        (enc := enc) (p := p) (V := V) (a := a) List.length_ofFn).2 ⟨i, hi⟩
      exact Bool.false_ne_true (hrej.symm.trans hacc)
    · rintro ⟨ω, hω⟩
      refine ⟨SipserLautemann.seedToList ω, SipserLautemann.length_seedToList ω, ?_⟩
      rw [← Bool.not_eq_true, SipserLautemann.verifier_append_iff List.length_ofFn]
      rintro ⟨i, hi⟩
      rw [SipserLautemann.listToSeed_seedToList] at hi
      exact hω i hi
  refine ⟨SipserLautemann.witnessPoly p, U, hU, fun a => ?_⟩
  rw [SipserLautemann.eval_witnessPoly]
  constructor
  · intro ha
    have hbad := two_mul_card_uncovered_shifts_le ((hL a).1 ha)
    have hbad' :
        2 * (univ.filter fun u : Fin (SipserLautemann.witnessLen (p.eval (enc a).length)) → Bool =>
          U (a, List.ofFn u) = false).card ≤
          2 ^ SipserLautemann.witnessLen (p.eval (enc a).length) := by
      refine hbad.trans_eq' (congrArg (2 * ·) (congrArg Finset.card ?_))
      ext u
      simp only [mem_filter, mem_univ, true_and, hU_false_iff]
    have hsum := acceptCount_add_card_filter_eq_false (V := U) (a := a)
      (n := SipserLautemann.witnessLen (p.eval (enc a).length))
    omega
  · intro ha u
    exact (hU_false_iff a u).2
      (SipserLautemann.exists_seed_not_majorityAccepts ((hL a).2 ha)
        (SipserLautemann.listToShifts (p.eval (enc a).length) (List.ofFn u)))

/-- **Zachos–Heller (1986), co-one-sided form: `BPP ⊆ coRP^{SAT}`**
[Zachos and Heller][ZachosHeller1986]. -/
theorem BPP_subset_coRPWithOracle_image_SAT (enc : α ↪ List Bool) :
    BPP enc ⊆ coRPWithOracle (encCNF '' SAT) enc := fun _ hL =>
  BPP_subset_RPWithOracle_image_SAT enc (compl_mem_BPP hL)

/-- **Zachos–Heller (1986): `BPP ⊆ ZPP^{SAT}`**
[Zachos and Heller][ZachosHeller1986]: every problem in `BPP` is decided with zero error in
polynomial time relative to `encCNF '' SAT`. Combined with
`ZPPWithOracle_subset_SigmaP_two_inter_PiP_two` and `image_SAT_mem_NP`, this refines
Sipser–Gács–Lautemann to `BPP ⊆ RP^{SAT} ∩ coRP^{SAT} = ZPP^{SAT} ⊆ Σ₂ ∩ Π₂`.
Note: this inclusion is also sharpened by Cai's `S₂P ⊆ ZPP^{NP}` [Cai2007]. -/
theorem BPP_subset_ZPPWithOracle_image_SAT (enc : α ↪ List Bool) :
    BPP enc ⊆ ZPPWithOracle (encCNF '' SAT) enc := by
  rw [ZPPWithOracle_eq_RPWithOracle_inter_coRPWithOracle]
  exact Set.subset_inter (BPP_subset_RPWithOracle_image_SAT enc)
    (BPP_subset_coRPWithOracle_image_SAT enc)

/-! ### Part 4: Oracle lowness of `ZPP` (`RP^{ZPP} = RP`, `ZPP^{ZPP} = ZPP`, `BPP^{ZPP} = BPP`) -/

/-- Second random-tape length polynomial for simulating an oracle `O ∈ ZPP` over `Tpoly n` steps:
`(Tpoly n + 2) * pO (Tpoly n)`. -/
private noncomputable def zppSimSpoly (Tpoly pO : Polynomial ℕ) : Polynomial ℕ :=
  (Tpoly + Polynomial.C 2) * pO.comp Tpoly

/-- Amplified zero-error oracle simulation using `Tpoly n + 2` independent rows of width
`pO (Tpoly n)` drawn from the second random string `par.2`. Returns `some true` if any row answers
`some true`, `some false` if any row answers `some false`, and `none` otherwise. -/
private def simZPPOracle (Tpoly pO : Polynomial ℕ) (VO : List Bool × List Bool → Option Bool)
    (par : ℕ × List Bool) (q : List Bool) : Option Bool :=
  let N := Tpoly.eval par.1
  let M := pO.eval N
  let rows := List.range (N + 2)
  if rows.any fun j => VO (q, (BitString.listRow M j par.2).take (pO.eval q.length)) == some true
  then some true
  else if rows.any fun j =>
      VO (q, (BitString.listRow M j par.2).take (pO.eval q.length)) == some false
  then some false
  else none

/-- Parameters `(inputLen, coins)` carried by the simulated ZPP oracle. -/
private structure ZPPOracleParam where
  /-- Unary input length `n`. -/
  inputLen : ℕ
  /-- Packed witness coins `s`. -/
  coins : List Bool

private enc_structure encZPPOracleParam : ZPPOracleParam where
  inputLen : encUnary,
  coins : encBits

/-- Oracle parameters paired with a queried word `q` for `simZPPOracle`. -/
private structure ZPPOracleQuery where
  /-- Input length and packed witness coins. -/
  param : ZPPOracleParam
  /-- Queried bit string `q`. -/
  query : List Bool

private enc_structure encZPPOracleQuery : ZPPOracleQuery where
  param : encZPPOracleParam,
  query : encBits

/-- Step input for `zppSimStep`: oracle parameters, verifier configuration, and validity flag. -/
private structure ZPPSimStepIn (k m : ℕ) where
  /-- Input length and packed witness coins. -/
  param : ZPPOracleParam
  /-- Current verifier finite configuration. -/
  cfg : FiniteConfig k Bool (Fin m) Unit
  /-- Whether all prior oracle answers were definitive. -/
  valid : Bool

noncomputable section

private enc_structure encZPPSimStepIn (k : ℕ) (m : ℕ) : ZPPSimStepIn k m where
  param : encZPPOracleParam,
  cfg : (encFiniteConfig (k := k) (State := Fin m) (Oracle := Unit)),
  valid : encBool

end

attribute [local fun_prop] encZPPSimStepIn_param_polyTime encZPPSimStepIn_cfg_polyTime
  encZPPSimStepIn_valid_polyTime MultiTapePTM.pendingQuery_pt MultiTapePTM.pendingRequest_pt
  MultiTapePTM.receiveBit_pt MultiTapePTM.localStep_pt

/-- One oracle-program trial for `simZPPOracle`: evaluates `progV` on row `st.2` and accumulates
whether any trial returned `some true` or `some false`. -/
private def simZPPOracleStepProg (Tpoly pO : Polynomial ℕ)
    (progV : List Bool × List Bool → WordQueryComp Unit (Option Bool))
    (z : ZPPOracleQuery) (st : (Bool × Bool) × ℕ) :
    WordQueryComp Unit ((Bool × Bool) × ℕ) :=
  (fun o => ((st.1.1 || (o == some true), st.1.2 || (o == some false)), st.2 + 1)) <$>
    progV (z.query, (BitString.listRow (pO.eval (Tpoly.eval z.param.inputLen)) st.2
      z.param.coins).take (pO.eval z.query.length))

private theorem isOraclePolyTimeOn_simZPPOracle {A : Set (List Bool)} (Tpoly pO : Polynomial ℕ)
    {VO : List Bool × List Bool → Option Bool}
    (hVO : ComputableInPolyTimeWithOracle A VO (encProd encBits encBits) (encOption encBool)) :
    ∃ progSim : ZPPOracleQuery → WordQueryComp Unit (Option Bool),
      IsOraclePolyTimeOn encZPPOracleQuery (encOption encBool) progSim ∧
      ∀ z, OracleComp.interpret (m := Id) (languageOracle A) (progSim z) =
        simZPPOracle Tpoly pO VO (z.param.inputLen, z.param.coins) z.query := by
  obtain ⟨progV, hprogV, hVO_eq⟩ := hVO
  have hpre : ComputableInPolyTime
      (fun x : ZPPOracleQuery × ((Bool × Bool) × ℕ) =>
        (x.1.query, (BitString.listRow (pO.eval (Tpoly.eval x.1.param.inputLen)) x.2.2
          x.1.param.coins).take (pO.eval x.1.query.length)))
      (encProd encZPPOracleQuery (encProd (encProd encBool encBool) encUnary))
      (encProd encBits encBits) := by polytime
  have hstep_ppt : IsOraclePPTOn
      (encProd encZPPOracleQuery (encProd (encProd encBool encBool) encUnary))
      (encProd (encProd encBool encBool) encUnary)
      (fun x => OracleComp.interpret ProbOracleComp.query
        (simZPPOracleStepProg Tpoly pO progV x.1 x.2)) := by
    have hcall := hprogV.isOraclePPTOn.preprocess hpre
    have hrew : (fun x : ZPPOracleQuery × ((Bool × Bool) × ℕ) =>
        OracleComp.interpret ProbOracleComp.query (simZPPOracleStepProg Tpoly pO progV x.1 x.2)) =
        fun x => (fun o => ((x.2.1.1 || (o == some true), x.2.1.2 || (o == some false)),
            x.2.2 + 1)) <$>
          OracleComp.interpret ProbOracleComp.query (progV
            (x.1.query, (BitString.listRow (pO.eval (Tpoly.eval x.1.param.inputLen)) x.2.2
              x.1.param.coins).take (pO.eval x.1.query.length))) := by
      funext x; simp [simZPPOracleStepProg, OracleComp.interpret_map]
    rw [hrew]; realize_ppt
  have hcount : ComputableInPolyTime (fun z : ZPPOracleQuery => Tpoly.eval z.param.inputLen + 2)
      encZPPOracleQuery encUnary := by polytime
  have hcount_pb : PolyBounded (fun z : ZPPOracleQuery => (encZPPOracleQuery z).length)
      (fun z => Tpoly.eval z.param.inputLen + 2) := by
    simpa only [encUnary_apply, List.length_replicate] using hcount.polyBounded_length
  have hsz : PolyBounded (fun z : ZPPOracleQuery => (encZPPOracleQuery z).length)
      (fun z => 12 + (Tpoly.eval z.param.inputLen + 2)) := by growth_poly
  have hit := (IsOraclePPTOn.iterateWith_spec
    (step := fun z st => OracleComp.interpret ProbOracleComp.query
      (simZPPOracleStepProg Tpoly pO progV z st))
    (hcount := hcount) (hinitial := .const ((false, false), 0)) (hstep := hstep_ppt)
    (invariant := fun _ i st => st.2 = i) (hbase := fun _ => rfl)
    (hpreserve := fun _ _ _ _ hst _ hnext => by
      dsimp only [simZPPOracleStepProg] at hnext
      rw [OracleComp.interpret_map] at hnext
      obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact congrArg (· + 1) hst)
    (hsize := hsz)
    (hbound := fun _ _ st hi hst => by
      have hle : (encProd (encProd encBool encBool) encUnary st).length ≤ 12 + st.2 := by enc_len
      omega)).1
  refine ⟨fun z => (fun st : (Bool × Bool) × ℕ =>
      if st.1.1 then some true else if st.1.2 then some false else none) <$>
      OracleComp.iterate (Tpoly.eval z.param.inputLen + 2)
        (simZPPOracleStepProg Tpoly pO progV z) ((false, false), 0),
    IsOraclePPTOn.isOraclePolyTimeOn (by
      simp only [OracleComp.interpret_map, OracleComp.interpret_iterate]
      exact hit.map (by fun_prop)), fun z => ?_⟩
  rw [OracleComp.interpret_map, OracleComp.interpret_id_iterate]
  let rowVal (j : ℕ) : Option Bool :=
    VO (z.query, (BitString.listRow (pO.eval (Tpoly.eval z.param.inputLen)) j
      z.param.coins).take (pO.eval z.query.length))
  have hiter : ∀ k,
      ((fun st => OracleComp.interpret (m := Id) (languageOracle A)
        (simZPPOracleStepProg Tpoly pO progV z st))^[k] ((false, false), 0)) =
      (((List.range k).any fun j => rowVal j == some true,
        (List.range k).any fun j => rowVal j == some false), k) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, List.range_succ]
      simp only [simZPPOracleStepProg, OracleComp.interpret_map, hVO_eq, List.any_append,
        List.any_cons, List.any_nil, Bool.or_false, rowVal]
      rfl
  rw [hiter]
  rfl

open Classical in
/-- Zero-error soundness of `simZPPOracle`: on any query `q` of length at most `Tpoly.eval n`,
every definitive answer `some b` equals the true oracle answer `decide (q ∈ O)`. -/
private theorem simZPPOracle_sound {O : Set (List Bool)} {Tpoly pO : Polynomial ℕ}
    {VO : List Bool × List Bool → Option Bool} (hVO_dec : DecidesWithZeroError encBits pO VO O)
    (n : ℕ) (s : List Bool) (q : List Bool) (hq : q.length ≤ Tpoly.eval n) {b : Bool}
    (hb : simZPPOracle Tpoly pO VO (n, s) q = some b) :
    b = decide (q ∈ O) := by
  have hq_le : pO.eval q.length ≤ pO.eval (Tpoly.eval n) := Polynomial.monotone_eval pO hq
  have hrow_sound (j : ℕ) (b' : Bool)
      (hj : VO (q, (BitString.listRow (pO.eval (Tpoly.eval n)) j s).take (pO.eval q.length)) =
        some b') : b' = decide (q ∈ O) := by
    have hlen : ((BitString.listRow (pO.eval (Tpoly.eval n)) j s).take (pO.eval q.length)).length =
        pO.eval q.length := by
      rw [List.length_take, BitString.length_listRow, Nat.min_eq_left hq_le]
    let u : BitString (pO.eval q.length) :=
      BitString.ofList (pO.eval q.length)
        ((BitString.listRow (pO.eval (Tpoly.eval n)) j s).take (pO.eval q.length))
    have hu : List.ofFn u =
        (BitString.listRow (pO.eval (Tpoly.eval n)) j s).take (pO.eval q.length) :=
      BitString.ofFn_ofList hlen
    rw [← hu] at hj
    exact Bool.eq_iff_iff.mpr ((hVO_dec q).1 u b' hj |>.trans decide_eq_true_iff.symm)
  dsimp only [simZPPOracle] at hb
  split_ifs at hb with ht hf
  · cases hb
    rw [List.any_eq_true] at ht
    obtain ⟨j, -, hj⟩ := ht
    exact hrow_sound j true (beq_iff_eq.mp hj)
  · cases hb
    rw [List.any_eq_true] at hf
    obtain ⟨j, -, hj⟩ := hf
    exact hrow_sound j false (beq_iff_eq.mp hj)

/-- Single-query `none`-probability bound for `simZPPOracle`: on any query `q` of length at most
`Tpoly.eval n`, `simZPPOracle` returns `none` on at most a `2 ^ (-(Tpoly.eval n + 2))` fraction of
the second random strings `s`. -/
private theorem simZPPOracle_none_bound {O : Set (List Bool)} {Tpoly pO : Polynomial ℕ}
    {VO : List Bool × List Bool → Option Bool} (hVO_dec : DecidesWithZeroError encBits pO VO O)
    (n : ℕ) (q : List Bool) (hq : q.length ≤ Tpoly.eval n) :
    2 ^ (Tpoly.eval n + 2) *
      (univ.filter fun s : BitString ((zppSimSpoly Tpoly pO).eval n) =>
        simZPPOracle Tpoly pO VO (n, List.ofFn s) q = none).card ≤
      2 ^ (zppSimSpoly Tpoly pO).eval n := by
  set N := Tpoly.eval n
  set M := pO.eval N
  set K := N + 2
  set mq := pO.eval q.length
  have hS : (zppSimSpoly Tpoly pO).eval n = K * M := by
    simp only [zppSimSpoly, K, M, N, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_comp]
  have hq_le : mq ≤ M := Polynomial.monotone_eval pO hq
  have hsingle : 2 * (univ.filter fun u : BitString M =>
      VO (q, (List.ofFn u).take mq) = none).card ≤ 2 ^ M := by
    have htake : (univ.filter fun u : BitString M => VO (q, (List.ofFn u).take mq) = none).card =
        2 ^ (M - mq) * (univ.filter fun v : BitString mq => VO (q, List.ofFn v) = none).card :=
      BitString.card_filter_take hq_le (fun w => VO (q, w) = none)
    have hnone_eq : (univ.filter fun v : BitString mq => VO (q, List.ofFn v) = none).card =
        (univ.filter fun v : Fin mq → Bool => (VO (q, List.ofFn v)).isSome = false).card := by
      refine congrArg Finset.card (Finset.filter_congr fun v _ => ?_)
      cases VO (q, List.ofFn v) <;> simp
    have hsum := acceptCount_add_card_filter_eq_false
      (V := fun x => (VO x).isSome) (a := q) (n := mq)
    have hhalf : 2 ^ mq ≤ 2 * acceptCount (fun x => (VO x).isSome) q mq := (hVO_dec q).2
    have hmq : 2 * (univ.filter fun v : BitString mq => VO (q, List.ofFn v) = none).card ≤
        2 ^ mq := by
      rw [hnone_eq]
      omega
    rw [htake]
    calc 2 * (2 ^ (M - mq) * (univ.filter fun v : BitString mq => VO (q, List.ofFn v) = none).card)
        = 2 ^ (M - mq) * (2 * (univ.filter fun v : BitString mq =>
            VO (q, List.ofFn v) = none).card) := by ring
      _ ≤ 2 ^ (M - mq) * 2 ^ mq := Nat.mul_le_mul_left _ hmq
      _ = 2 ^ M := by rw [← pow_add, Nat.sub_add_cancel hq_le]
  have hblocks := BitString.two_pow_mul_card_filter_forall_block_le (k := K) (m := M)
    (fun u : BitString M => VO (q, (List.ofFn u).take mq) = none) hsingle
  rw [hS]
  refine (Nat.mul_le_mul_left _ (card_le_card fun s hs => ?_)).trans hblocks
  simp only [mem_filter, mem_univ, true_and] at hs ⊢
  intro j
  have hrow : BitString.listRow M j.val (List.ofFn s) = List.ofFn (BitString.block s j) := by
    rw [BitString.listRow_eq_ofFn (count := K) M j (List.ofFn s), BitString.ofList_ofFn]
  dsimp only [simZPPOracle] at hs
  split_ifs at hs with ht hf
  rw [Bool.not_eq_true, List.any_eq_false] at ht hf
  have ht' := ht j.val (List.mem_range.2 j.isLt)
  have hf' := hf j.val (List.mem_range.2 j.isLt)
  rw [hrow] at ht' hf'
  cases hval : VO (q, (List.ofFn (BitString.block s j)).take mq) with
  | none => rfl
  | some b =>
    have hval' : VO (q, (List.ofFn (BitString.block s j)).take (pO.eval q.length)) = some b := hval
    cases b
    · exact absurd (by simp only [hval', beq_self_eq_true]) hf'
    · exact absurd (by simp only [hval', beq_self_eq_true]) ht'

/-- One simulated step of `machine` with `simZPPOracle`, recording in the Boolean flag whether
every oracle query encountered so far produced a definitive `some b` reply. -/
private def zppSimStep {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (Tpoly pO : Polynomial ℕ) (VO : List Bool × List Bool → Option Bool)
    (par : ℕ × List Bool) (st : FiniteConfig k Bool (Fin m) Unit × Bool) :
    FiniteConfig k Bool (Fin m) Unit × Bool :=
  if (machine.pendingQuery st.1).isSome then
    let ans := simZPPOracle Tpoly pO VO par (machine.pendingRequest st.1)
    (machine.receiveBit (st.1, ans.getD false), ans.isSome && st.2)
  else
    (machine.localStep st.1, st.2)

private theorem fst_zppSimStep_eq_answerStep {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (Tpoly pO : Polynomial ℕ) (VO : List Bool × List Bool → Option Bool)
    (par : ℕ × List Bool) (st : FiniteConfig k Bool (Fin m) Unit × Bool) :
    (zppSimStep machine Tpoly pO VO par st).1 =
      machine.answerStep
        (fun q => [(simZPPOracle Tpoly pO VO par q.2).getD false]) st.1 := by
  rw [machine.answerStep_bit (fun w => (simZPPOracle Tpoly pO VO par w).getD false)]
  unfold zppSimStep
  split_ifs with hq <;> rfl

private theorem spaceBound_iterate_zppSimStep {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (Tpoly pO : Polynomial ℕ) (VO : List Bool × List Bool → Option Bool)
    (par : ℕ × List Bool) (input : List Bool) (i : ℕ) :
    FiniteConfig.SpaceBound input.length i 1
      (((zppSimStep machine Tpoly pO VO par)^[i]
        (FiniteConfig.init machine.initial input, true)).1) := by
  induction i with
  | zero => exact FiniteConfig.spaceBound_init _ _ _
  | succ i ih =>
    rw [Function.iterate_succ_apply', fst_zppSimStep_eq_answerStep]
    exact machine.spaceBound_answerStep (fun w => (simZPPOracle Tpoly pO VO par w).getD false) ih

private theorem snd_zppSimStep_imp {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (Tpoly pO : Polynomial ℕ) (VO : List Bool × List Bool → Option Bool)
    (par : ℕ × List Bool) (st : FiniteConfig k Bool (Fin m) Unit × Bool)
    (h : (zppSimStep machine Tpoly pO VO par st).2 = true) : st.2 = true := by
  unfold zppSimStep at h
  split_ifs at h with hq
  · exact (Bool.and_eq_true _ _ |>.mp h).2
  · exact h

open Classical in
/-- Zero-error exactness of `zppSimStep`: if the validity flag stays `true` after `j ≤ Tpoly n`
steps, then the simulated configuration equals the exact configuration against the true oracle `O`.
-/
private theorem iterate_zppSimStep_eq_of_snd {O : Set (List Bool)} {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) {Tpoly pO : Polynomial ℕ}
    {VO : List Bool × List Bool → Option Bool} (hVO_dec : DecidesWithZeroError encBits pO VO O)
    (n : ℕ) (s input : List Bool) :
    ∀ j ≤ Tpoly.eval n,
      ((zppSimStep machine Tpoly pO VO (n, s))^[j]
        (FiniteConfig.init machine.initial input, true)).2 = true →
      ((zppSimStep machine Tpoly pO VO (n, s))^[j]
        (FiniteConfig.init machine.initial input, true)).1 =
      (machine.answerStep (fun q => [decide (q.2 ∈ O)]))^[j]
        (FiniteConfig.init machine.initial input) := by
  intro j
  induction j with
  | zero => intro _ _; rfl
  | succ j ih =>
    intro hj hok
    rw [Function.iterate_succ_apply'] at hok ⊢
    rw [Function.iterate_succ_apply']
    have hprev_ok := snd_zppSimStep_imp machine Tpoly pO VO (n, s) _ hok
    have hprev_eq := ih (Nat.le_of_succ_le hj) hprev_ok
    have hsb := spaceBound_iterate_zppSimStep machine Tpoly pO VO (n, s) input j
    set st := (zppSimStep machine Tpoly pO VO (n, s))^[j]
      (FiniteConfig.init machine.initial input, true)
    rw [machine.answerStep_bit (fun w => decide (w ∈ O)), ← hprev_eq]
    unfold zppSimStep at hok ⊢
    split_ifs at hok ⊢ with hq
    · cases ho : simZPPOracle Tpoly pO VO (n, s) (machine.pendingRequest st.1) with
      | none => simp only [ho, Option.isSome_none, Bool.false_and, Bool.false_eq_true] at hok
      | some b =>
        have hlen : (machine.pendingRequest st.1).length ≤ Tpoly.eval n :=
          (machine.length_pendingRequest_le hsb).trans (Nat.le_of_succ_le hj)
        have hb := simZPPOracle_sound hVO_dec n s (machine.pendingRequest st.1) hlen ho
        simp only [Option.getD_some, hb]
    · rfl

open Classical in
/-- Completeness of `zppSimStep`: if `simZPPOracle` never returns `none` on any of the first `j`
canonical queries of the true `O`-oracle run, then `zppSimStep` reproduces the true configuration
with validity flag `true`. -/
private theorem iterate_zppSimStep_eq_true_of_ne_none {O : Set (List Bool)} {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) {Tpoly pO : Polynomial ℕ}
    {VO : List Bool × List Bool → Option Bool} (hVO_dec : DecidesWithZeroError encBits pO VO O)
    (n : ℕ) (s input : List Bool) :
    ∀ j ≤ Tpoly.eval n,
      (∀ i < j, simZPPOracle Tpoly pO VO (n, s)
        (machine.pendingRequest ((machine.answerStep (fun q => [decide (q.2 ∈ O)]))^[i]
          (FiniteConfig.init machine.initial input))) ≠ none) →
      (zppSimStep machine Tpoly pO VO (n, s))^[j]
        (FiniteConfig.init machine.initial input, true) =
      ((machine.answerStep (fun q => [decide (q.2 ∈ O)]))^[j]
        (FiniteConfig.init machine.initial input), true) := by
  intro j
  induction j with
  | zero => intro _ _; rfl
  | succ j ih =>
    intro hj hne
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hprev := ih (Nat.le_of_succ_le hj) fun i hi => hne i (Nat.lt_succ_of_lt hi)
    rw [hprev]
    have hsb : FiniteConfig.SpaceBound input.length j 1
        ((machine.answerStep (fun q => [decide (q.2 ∈ O)]))^[j]
          (FiniteConfig.init machine.initial input)) := by
      have h := spaceBound_iterate_zppSimStep machine Tpoly pO VO (n, s) input j
      rwa [hprev] at h
    set cfg := (machine.answerStep (fun q => [decide (q.2 ∈ O)]))^[j]
      (FiniteConfig.init machine.initial input)
    rw [machine.answerStep_bit (fun w => decide (w ∈ O))]
    unfold zppSimStep
    split_ifs with hq
    · cases ho : simZPPOracle Tpoly pO VO (n, s) (machine.pendingRequest cfg) with
      | none => exact absurd ho (hne j (Nat.lt_succ_self j))
      | some b =>
        have hlen : (machine.pendingRequest cfg).length ≤ Tpoly.eval n :=
          (machine.length_pendingRequest_le hsb).trans (Nat.le_of_succ_le hj)
        have hb := simZPPOracle_sound hVO_dec n s (machine.pendingRequest cfg) hlen ho
        simp only [Option.getD_some, Option.isSome_some, Bool.true_and, hb]
    · rfl

/-- Simulated one-sided-error verifier obtained by running `machine` for `Tpoly(|enc x.1|)` steps
on `(x.1, x.2.take (p(|enc x.1|)))`, answering every oracle query via `simZPPOracle` using
`x.2.drop (p(|enc x.1|))`, and accepting only when every queried step returned a definitive answer
and the final output bit is `true`. -/
private def zppSimVerifier {k m : ℕ} (enc : α ↪ List Bool)
    (machine : MultiTapePTM k Bool (Fin m) Unit) (p Tpoly pO : Polynomial ℕ)
    (VO : List Bool × List Bool → Option Bool) (x : α × List Bool) : Bool :=
  let n := (enc x.1).length
  let r := x.2.take (p.eval n)
  let s := x.2.drop (p.eval n)
  let init := (FiniteConfig.init machine.initial (encProd enc encBits (x.1, r)), true)
  let final := (zppSimStep machine Tpoly pO VO (n, s))^[Tpoly.eval n] init
  final.2 && final.1.tapes.output.headD false

/-- Oracle-program step realizing `zppSimStep` via a `WordQueryComp` oracle simulation `progSim`. -/
private def zppSimStepProg {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    (progSim : ZPPOracleQuery → WordQueryComp Unit (Option Bool))
    (par : ZPPOracleParam) (st : FiniteConfig k Bool (Fin m) Unit × Bool) :
    WordQueryComp Unit (FiniteConfig k Bool (Fin m) Unit × Bool) :=
  if (machine.pendingQuery st.1).isSome then
    (fun ans => (machine.receiveBit (st.1, ans.getD false), ans.isSome && st.2)) <$>
      progSim ⟨par, machine.pendingRequest st.1⟩
  else pure (machine.localStep st.1, st.2)

private theorem computableInPolyTimeWithOracle_zppSimVerifier {A : Set (List Bool)} {k m : ℕ}
    (enc : α ↪ List Bool) (machine : MultiTapePTM k Bool (Fin m) Unit)
    (p Tpoly pO : Polynomial ℕ) {VO : List Bool × List Bool → Option Bool}
    (hVO : ComputableInPolyTimeWithOracle A VO (encProd encBits encBits) (encOption encBool)) :
    ComputableInPolyTimeWithOracle A (zppSimVerifier enc machine p Tpoly pO VO)
      (encProd enc encBits) encBool := by
  obtain ⟨progSim, hprogSim, hSim_eq⟩ := isOraclePolyTimeOn_simZPPOracle Tpoly pO hVO
  have hstepStruct : IsOraclePPTOn (encZPPSimStepIn k m) (encProd encFiniteConfig encBool)
      (fun u => OracleComp.interpret ProbOracleComp.query
        (zppSimStepProg machine progSim u.param (u.cfg, u.valid))) := by
    have hcall := hprogSim.isOraclePPTOn.preprocess (by polytime : ComputableInPolyTime
      (fun u : ZPPSimStepIn k m => (⟨u.param, machine.pendingRequest u.cfg⟩ : ZPPOracleQuery))
      (encZPPSimStepIn k m) encZPPOracleQuery)
    have hrew : (fun u : ZPPSimStepIn k m => OracleComp.interpret ProbOracleComp.query
        (zppSimStepProg machine progSim u.param (u.cfg, u.valid))) = fun u =>
        if (machine.pendingQuery u.cfg).isSome then
          (fun ans => (machine.receiveBit (u.cfg, ans.getD false), ans.isSome && u.valid)) <$>
            OracleComp.interpret ProbOracleComp.query
              (progSim ⟨u.param, machine.pendingRequest u.cfg⟩)
        else pure (machine.localStep u.cfg, u.valid) := by
      funext u; simp only [zppSimStepProg]; split_ifs <;> simp [OracleComp.interpret_map]
    rw [hrew]; realize_ppt
  let parOf (x : α × List Bool) : ZPPOracleParam :=
    ⟨(enc x.1).length, x.2.drop (p.eval (enc x.1).length)⟩
  let inputWord (x : α × List Bool) : List Bool :=
    encProd enc encBits (x.1, x.2.take (p.eval (enc x.1).length))
  have hstep_ppt : IsOraclePPTOn
      (encProd (encProd enc encBits) (encProd encFiniteConfig encBool))
      (encProd encFiniteConfig encBool)
      (fun u => OracleComp.interpret ProbOracleComp.query
        (zppSimStepProg machine progSim (parOf u.1) u.2)) :=
    hstepStruct.preprocess ((ComputableInPolyTime.of_eq
      (encIn := encProd (encProd encUnary encBits) (encProd encFiniteConfig encBool))
      (f := fun x : (ℕ × List Bool) × (FiniteConfig k Bool (Fin m) Unit × Bool) =>
        ZPPSimStepIn.mk ⟨x.1.1, x.1.2⟩ x.2.1 x.2.2)
      fun _ => rfl).comp (by polytime : ComputableInPolyTime
        (fun u : (α × List Bool) × (FiniteConfig k Bool (Fin m) Unit × Bool) =>
          (((enc u.1.1).length, u.1.2.drop (p.eval (enc u.1.1).length)), u.2))
        (encProd (encProd enc encBits) (encProd encFiniteConfig encBool))
        (encProd (encProd encUnary encBits) (encProd encFiniteConfig encBool))))
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Fin m) (Oracle := Unit)
  have hword : ComputableInPolyTime inputWord (encProd enc encBits) encBits :=
    (show ComputableInPolyTime (fun x : α × List Bool => (x.1, x.2.take (p.eval (enc x.1).length)))
      (encProd enc encBits) (encProd enc encBits) by polytime).of_enc_eq fun _ => rfl
  let Bpoly : Polynomial ℕ :=
    Polynomial.C (2 * cf) * (2 * Polynomial.X + 1 + p + Tpoly + 2) + Polynomial.C 2
  have hB : PolyBounded (fun x : α × List Bool => (encProd enc encBits x).length)
      (fun x => Bpoly.eval (encProd enc encBits x).length) :=
    (show ComputableInPolyTime (fun x : α × List Bool => Bpoly.eval (encProd enc encBits x).length)
      (encProd enc encBits) encUnary by polytime).polyBounded
  have hcount : ComputableInPolyTime (fun x : α × List Bool => Tpoly.eval (enc x.1).length)
      (encProd enc encBits) encUnary := by polytime
  have hit := (IsOraclePPTOn.iterateWith_spec
    (step := fun x st => OracleComp.interpret ProbOracleComp.query
      (zppSimStepProg machine progSim (parOf x) st))
    (hcount := hcount)
    (hinitial := (ComputableInPolyTime.finiteConfig_init hword machine.initial).prod (.const true))
    (hstep := hstep_ppt)
    (invariant := fun x i st => FiniteConfig.SpaceBound (inputWord x).length i 1 st.1)
    (hbase := fun _ => FiniteConfig.spaceBound_init _ _ _)
    (hpreserve := fun _ _ st _ hinv _ hnext => by
      dsimp only [zppSimStepProg] at hnext
      split_ifs at hnext with hq
      · rw [OracleComp.interpret_map] at hnext
        obtain ⟨ans, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
        have hs := machine.spaceBound_answerStep (fun _ => ans.getD false) hinv
        rw [machine.answerStep_bit (fun _ => ans.getD false)] at hs; simpa [hq] using hs
      · rw [OracleComp.eq_of_mem_supportWith_pure hnext]
        have hs := machine.spaceBound_answerStep (fun _ => false) hinv
        rw [machine.answerStep_bit (fun _ => false)] at hs; simpa [hq] using hs)
    (hsize := hB)
    (hbound := fun x i st hi hinv => by
      have hcfg_le := (hcf _ _ _ _ hinv).trans
        (Nat.mul_le_mul_left cf (length_simInputWord_add_step_le p Tpoly x hi))
      calc (encProd encFiniteConfig encBool st).length
          ≤ 2 * (cf * (2 * (encProd enc encBits x).length + 1 +
              p.eval (encProd enc encBits x).length +
              Tpoly.eval (encProd enc encBits x).length + 2)) + 2 := by enc_len at hcfg_le ⊢
        _ = Bpoly.eval (encProd enc encBits x).length := by
            simp only [Bpoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
              Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]; ring)).1
  refine ⟨fun x => (fun st : FiniteConfig k Bool (Fin m) Unit × Bool =>
      st.2 && st.1.tapes.output.headD false) <$>
      OracleComp.iterate (Tpoly.eval (enc x.1).length)
        (zppSimStepProg machine progSim (parOf x))
        (FiniteConfig.init machine.initial (inputWord x), true),
    IsOraclePPTOn.isOraclePolyTimeOn (by
      simp only [OracleComp.interpret_map, OracleComp.interpret_iterate]
      exact hit.map (by fun_prop)), fun x => ?_⟩
  rw [OracleComp.interpret_map, OracleComp.interpret_id_iterate]
  have hstep_eq : (fun st => OracleComp.interpret (m := Id) (languageOracle A)
      (zppSimStepProg machine progSim (parOf x) st)) =
      zppSimStep machine Tpoly pO VO ((enc x.1).length, x.2.drop (p.eval (enc x.1).length)) := by
    funext st; simp only [zppSimStepProg, zppSimStep]
    split_ifs <;>
      simp only [OracleComp.interpret_map, OracleComp.interpret_pure, hSim_eq, parOf] <;> rfl
  exact congrArg (fun f =>
    let final := f^[Tpoly.eval (enc x.1).length]
      (FiniteConfig.init machine.initial (inputWord x), true)
    final.2 && final.1.tapes.output.headD false) hstep_eq

open Classical in
/-- Zero false positives of `zppSimVerifier`: when `V` never accepts a non-member `a ∉ L` and `VO`
decides `O` with zero error, `zppSimVerifier` rejects `a` on every random string. -/
private theorem zppSimVerifier_false_of_notMem {O : Set (List Bool)} {k m : ℕ}
    {enc : α ↪ List Bool} (machine : MultiTapePTM k Bool (Fin m) Unit)
    {p Tpoly pO : Polynomial ℕ} {V : α × List Bool → Bool}
    {VO : List Bool × List Bool → Option Bool} (hVO_dec : DecidesWithZeroError encBits pO VO O)
    {a : α}
    (htrue_out : ∀ r : BitString (p.eval (enc a).length),
      ((machine.answerStep (fun q => [decide (q.2 ∈ O)]))^[Tpoly.eval (enc a).length]
        (FiniteConfig.init machine.initial
          (encProd enc encBits (a, List.ofFn r)))).tapes.output.headD false = V (a, List.ofFn r))
    (hVno : ∀ r : BitString (p.eval (enc a).length), V (a, List.ofFn r) = false)
    (x : BitString ((p + zppSimSpoly Tpoly pO).eval (enc a).length)) :
    zppSimVerifier enc machine p Tpoly pO VO (a, List.ofFn x) = false := by
  set mr := p.eval (enc a).length
  set ms := (zppSimSpoly Tpoly pO).eval (enc a).length
  have hlen : (p + zppSimSpoly Tpoly pO).eval (enc a).length = mr + ms := Polynomial.eval_add
  let x' : Fin (mr + ms) → Bool := fun i => x (i.cast hlen.symm)
  have hx' : List.ofFn x' = List.ofFn x := (List.ofFn_congr hlen x).symm
  let r : Fin mr → Bool := fun i => x' (Fin.castLE (Nat.le_add_right mr ms) i)
  have hr : List.ofFn r = (List.ofFn x').take mr := by
    rw [List.ofFn_add, List.take_left' List.length_ofFn]
  rw [← hx', ← Bool.not_eq_true]
  intro hacc
  dsimp only [zppSimVerifier] at hacc
  rw [Bool.and_eq_true, ← hr] at hacc
  have hcfg := iterate_zppSimStep_eq_of_snd machine hVO_dec (enc a).length
    ((List.ofFn x').drop mr) (encProd enc encBits (a, List.ofFn r))
    (Tpoly.eval (enc a).length) le_rfl hacc.1
  rw [hcfg, htrue_out r, hVno r] at hacc
  exact Bool.false_ne_true hacc.2

open Classical in
/-- Row completeness of `zppSimVerifier`: on any accepting outer random string `r`, `zppSimVerifier`
accepts on at least `3 / 4` of the inner oracle-simulation strings `s`. -/
private theorem three_mul_two_pow_le_four_mul_card_zppSimVerifier {O : Set (List Bool)} {k m : ℕ}
    {enc : α ↪ List Bool} (machine : MultiTapePTM k Bool (Fin m) Unit)
    {p Tpoly pO : Polynomial ℕ} {V : α × List Bool → Bool}
    {VO : List Bool × List Bool → Option Bool} (hVO_dec : DecidesWithZeroError encBits pO VO O)
    {a : α} (r : BitString (p.eval (enc a).length))
    (htrue_out :
      ((machine.answerStep (fun q => [decide (q.2 ∈ O)]))^[Tpoly.eval (enc a).length]
        (FiniteConfig.init machine.initial
          (encProd enc encBits (a, List.ofFn r)))).tapes.output.headD false = V (a, List.ofFn r))
    (hVr : V (a, List.ofFn r) = true) :
    3 * 2 ^ (zppSimSpoly Tpoly pO).eval (enc a).length ≤
      4 * (univ.filter fun s : BitString ((zppSimSpoly Tpoly pO).eval (enc a).length) =>
        zppSimVerifier enc machine p Tpoly pO VO (a, List.ofFn r ++ List.ofFn s) = true).card := by
  let n := (enc a).length
  let N := Tpoly.eval n
  let Spoly := zppSimSpoly Tpoly pO
  let input := encProd enc encBits (a, List.ofFn r)
  let init := FiniteConfig.init (k := k) (Oracle := Unit) machine.initial input
  let qAt (i : Fin N) : List Bool :=
    machine.pendingRequest ((machine.answerStep (fun q => [decide (q.2 ∈ O)]))^[i.val] init)
  have hqAt_len (i : Fin N) : (qAt i).length ≤ N := by
    have hsb : FiniteConfig.SpaceBound input.length i.val 1
        ((machine.answerStep (fun q => [decide (q.2 ∈ O)]))^[i.val] init) := by
      induction i.val with
      | zero => exact FiniteConfig.spaceBound_init _ _ _
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact machine.spaceBound_answerStep (fun w => decide (w ∈ O)) ih
    exact (machine.length_pendingRequest_le hsb).trans i.isLt.le
  have hbad_sub :
      (univ.filter fun s : BitString (Spoly.eval n) =>
          zppSimVerifier enc machine p Tpoly pO VO (a, List.ofFn r ++ List.ofFn s) = false) ⊆
        univ.biUnion fun i : Fin N =>
          univ.filter fun s : BitString (Spoly.eval n) =>
            simZPPOracle Tpoly pO VO (n, List.ofFn s) (qAt i) = none := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    by_contra hall
    simp only [mem_biUnion, mem_univ, mem_filter, true_and, not_exists] at hall
    have hst := iterate_zppSimStep_eq_true_of_ne_none machine hVO_dec n (List.ofFn s) input N
      le_rfl fun i hi => hall ⟨i, hi⟩
    have hWacc :
        zppSimVerifier enc machine p Tpoly pO VO (a, List.ofFn r ++ List.ofFn s) = true := by
      dsimp only [zppSimVerifier]
      rw [List.take_left' (List.length_ofFn (f := r)),
        List.drop_left' (List.length_ofFn (f := r))]
      change ((zppSimStep machine Tpoly pO VO (n, List.ofFn s))^[N] (init, true)).2 &&
        ((zppSimStep machine Tpoly pO VO (n, List.ofFn s))^[N]
          (init, true)).1.tapes.output.headD false = true
      rw [hst, Bool.true_and]
      exact htrue_out.trans hVr
    exact Bool.false_ne_true (hs.symm.trans hWacc)
  have hunion :
      2 ^ (N + 2) * (univ.filter fun s : BitString (Spoly.eval n) =>
          zppSimVerifier enc machine p Tpoly pO VO (a, List.ofFn r ++ List.ofFn s) = false).card ≤
        2 ^ N * 2 ^ Spoly.eval n := by
    calc 2 ^ (N + 2) * (univ.filter fun s : BitString (Spoly.eval n) =>
            zppSimVerifier enc machine p Tpoly pO VO (a, List.ofFn r ++ List.ofFn s) = false).card
        ≤ 2 ^ (N + 2) * ∑ i : Fin N,
            (univ.filter fun s : BitString (Spoly.eval n) =>
              simZPPOracle Tpoly pO VO (n, List.ofFn s) (qAt i) = none).card :=
          Nat.mul_le_mul_left _ ((card_le_card hbad_sub).trans card_biUnion_le)
      _ = ∑ i : Fin N, 2 ^ (N + 2) *
            (univ.filter fun s : BitString (Spoly.eval n) =>
              simZPPOracle Tpoly pO VO (n, List.ofFn s) (qAt i) = none).card := mul_sum ..
      _ ≤ ∑ _i : Fin N, 2 ^ Spoly.eval n :=
          sum_le_sum fun i _ => simZPPOracle_none_bound hVO_dec n (qAt i) (hqAt_len i)
      _ = N * 2 ^ Spoly.eval n := by
          simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ 2 ^ N * 2 ^ Spoly.eval n := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have h4 : 4 * (univ.filter fun s : BitString (Spoly.eval n) =>
      zppSimVerifier enc machine p Tpoly pO VO (a, List.ofFn r ++ List.ofFn s) = false).card ≤
      2 ^ Spoly.eval n := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos N)
    calc 2 ^ N * (4 * (univ.filter fun s : BitString (Spoly.eval n) =>
            zppSimVerifier enc machine p Tpoly pO VO (a, List.ofFn r ++ List.ofFn s) = false).card)
        = 2 ^ (N + 2) * (univ.filter fun s : BitString (Spoly.eval n) =>
            zppSimVerifier enc machine p Tpoly pO VO
              (a, List.ofFn r ++ List.ofFn s) = false).card := by
          rw [pow_add]; ring
      _ ≤ 2 ^ N * 2 ^ Spoly.eval n := hunion
  have hpart := card_filter_add_card_filter_not
    (s := (univ : Finset (BitString (Spoly.eval n))))
    (fun s => zppSimVerifier enc machine p Tpoly pO VO (a, List.ofFn r ++ List.ofFn s) = true)
  have hflip :
      (univ.filter fun s : BitString (Spoly.eval n) =>
        ¬ zppSimVerifier enc machine p Tpoly pO VO (a, List.ofFn r ++ List.ofFn s) = true) =
      univ.filter fun s : BitString (Spoly.eval n) =>
        zppSimVerifier enc machine p Tpoly pO VO (a, List.ofFn r ++ List.ofFn s) = false := by
    ext s; simp only [mem_filter, mem_univ, true_and, Bool.not_eq_true]
  rw [hflip, card_univ, BitString.card] at hpart
  dsimp only [n, Spoly] at hpart h4
  omega

/-- **`RP^{ZPP^A} ⊆ RP^A`** [Gill][Gill1977], [Zachos][Zachos1988]: any oracle in `ZPP^A` adds
zero power to `RP` over `A`, for every instance encoding. -/
theorem RPWithOracle_subset_RPWithOracle_of_mem_ZPPWithOracle {A O : Set (List Bool)}
    (hO : O ∈ ZPPWithOracle A encBits) (enc : α ↪ List Bool) :
    RPWithOracle O enc ⊆ RPWithOracle A enc := by
  classical
  rintro L ⟨p, V, hV, hL⟩
  obtain ⟨pO, VO, hVO, hVO_dec⟩ := hO
  obtain ⟨program, hcert, hprogram⟩ := hV
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  let Tpoly : Polynomial ℕ := Polynomial.C c * (2 * Polynomial.X + 1 + p + 1) ^ d
  let Spoly : Polynomial ℕ := zppSimSpoly Tpoly pO
  let Wsim : α × List Bool → Bool := zppSimVerifier enc machine p Tpoly pO VO
  have hWsim : ComputableInPolyTimeWithOracle A Wsim (encProd enc encBits) encBool :=
    computableInPolyTimeWithOracle_zppSimVerifier enc machine p Tpoly pO hVO
  have htrue_out (a : α) (r : BitString (p.eval (enc a).length)) :
      ((machine.answerStep (fun q => [decide (q.2 ∈ O)]))^[Tpoly.eval (enc a).length]
        (FiniteConfig.init machine.initial
          (encProd enc encBits (a, List.ofFn r)))).tapes.output.headD false =
        V (a, List.ofFn r) := by
    have hclock : c * ((encProd enc encBits (a, List.ofFn r)).length + 1) ^ d =
        Tpoly.eval (enc a).length := by
      simp only [Tpoly, length_encProd, encBits_apply, List.length_ofFn,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    have hr := hrun (a, List.ofFn r) (languageOracle O)
    rw [hprogram (a, List.ofFn r), machine.interpret_run_pure_false, hclock] at hr
    have hlo : languageOracle O = (fun q : Unit × List Bool => [decide (q.2 ∈ O)]) :=
      funext fun _ => rfl
    rw [hlo] at hr
    simpa only [encBool_apply, List.headD_cons] using congrArg (fun w => w.headD false) hr
  refine ⟨3 * (p + Spoly), repeatAny enc 3 (p + Spoly) Wsim,
    computableInPolyTimeWithOracle_repeatAny hWsim 3 (p + Spoly),
    decidesWithOneSidedError_repeatAny_of_inv_bound enc (q := 3) (fun a ha => ?_) (fun a ha =>
      zppSimVerifier_false_of_notMem machine hVO_dec (htrue_out a) ((hL a).2 ha))⟩
  set mr := p.eval (enc a).length
  set ms := Spoly.eval (enc a).length
  have hlen_add : (p + Spoly).eval (enc a).length = mr + ms := Polynomial.eval_add
  rw [hlen_add, Polynomial.eval_ofNat, acceptCount]
  set acc := (univ.filter fun x : Fin (mr + ms) → Bool => Wsim (a, List.ofFn x) = true).card
  have hsum_ge : 3 * 2 ^ ms * acceptCount V a mr ≤ 4 * acc :=
    mul_two_pow_mul_card_filter_le (fun r => V (a, List.ofFn r) = true)
      (fun w => Wsim (a, w) = true) fun r hr =>
        three_mul_two_pow_le_four_mul_card_zppSimVerifier machine hVO_dec r (htrue_out a r) hr
  have h38 : 3 * 2 ^ (mr + ms) ≤ 8 * acc := by
    calc 3 * 2 ^ (mr + ms) = 3 * 2 ^ ms * 2 ^ mr := by
          rw [pow_add, Nat.mul_comm (2 ^ mr), mul_assoc]
      _ ≤ 3 * 2 ^ ms * (2 * acceptCount V a mr) := Nat.mul_le_mul_left _ ((hL a).1 ha)
      _ = 2 * (3 * 2 ^ ms * acceptCount V a mr) := by ring
      _ ≤ 2 * (4 * acc) := Nat.mul_le_mul_left 2 hsum_ge
      _ = 8 * acc := by ring
  omega

/-- **`coRP^{ZPP^A} ⊆ coRP^A`** [Gill][Gill1977], [Zachos][Zachos1988]. -/
theorem coRPWithOracle_subset_coRPWithOracle_of_mem_ZPPWithOracle {A O : Set (List Bool)}
    (hO : O ∈ ZPPWithOracle A encBits) (enc : α ↪ List Bool) :
    coRPWithOracle O enc ⊆ coRPWithOracle A enc := fun _ hL =>
  RPWithOracle_subset_RPWithOracle_of_mem_ZPPWithOracle hO enc hL

/-- **`ZPP^{ZPP^A} ⊆ ZPP^A`** [Gill][Gill1977], [Zachos][Zachos1988]: `ZPP^A` is self-low. -/
theorem ZPPWithOracle_subset_ZPPWithOracle_of_mem_ZPPWithOracle {A O : Set (List Bool)}
    (hO : O ∈ ZPPWithOracle A encBits) (enc : α ↪ List Bool) :
    ZPPWithOracle O enc ⊆ ZPPWithOracle A enc := by
  rw [ZPPWithOracle_eq_RPWithOracle_inter_coRPWithOracle,
    ZPPWithOracle_eq_RPWithOracle_inter_coRPWithOracle]
  exact Set.inter_subset_inter
    (RPWithOracle_subset_RPWithOracle_of_mem_ZPPWithOracle hO enc)
    (coRPWithOracle_subset_coRPWithOracle_of_mem_ZPPWithOracle hO enc)

/-- **`P^{ZPP^A} ⊆ ZPP^A`**: deterministic polynomial time with a `ZPP^A` oracle stays inside
`ZPP^A`. -/
theorem PWithOracle_subset_ZPPWithOracle_of_mem_ZPPWithOracle {A O : Set (List Bool)}
    (hO : O ∈ ZPPWithOracle A encBits) (enc : α ↪ List Bool) :
    PWithOracle O enc ⊆ ZPPWithOracle A enc :=
  (PWithOracle_subset_ZPPWithOracle O enc).trans
    (ZPPWithOracle_subset_ZPPWithOracle_of_mem_ZPPWithOracle hO enc)

/-- **`RP^{ZPP} = RP`** [Gill][Gill1977], [Zachos][Zachos1988]: any oracle in `ZPP` adds zero
power to `RP`, for every instance encoding. -/
theorem RPWithOracle_eq_RP_of_mem_ZPP {O : Set (List Bool)} (hO : O ∈ ZPP encBits)
    (enc : α ↪ List Bool) : RPWithOracle O enc = RP enc :=
  Set.Subset.antisymm
    ((RPWithOracle_subset_RPWithOracle_of_mem_ZPPWithOracle
        (ZPP_subset_ZPPWithOracle ∅ encBits hO) enc).trans
      fun _ ⟨p, V, hV, hL⟩ => ⟨p, V, hV.computableInPolyTime empty_mem_P, hL⟩)
    (RP_subset_RPWithOracle O enc)

/-- **`coRP^{ZPP} = coRP`** [Gill][Gill1977], [Zachos][Zachos1988]. -/
theorem coRPWithOracle_eq_coRP_of_mem_ZPP {O : Set (List Bool)} (hO : O ∈ ZPP encBits)
    (enc : α ↪ List Bool) : coRPWithOracle O enc = coRP enc := by
  ext L
  exact Set.ext_iff.mp (RPWithOracle_eq_RP_of_mem_ZPP hO enc) Lᶜ

/-- **`ZPP^{ZPP} = ZPP`** [Gill][Gill1977], [Zachos][Zachos1988]: `ZPP` is self-low. -/
theorem ZPPWithOracle_eq_ZPP_of_mem_ZPP {O : Set (List Bool)} (hO : O ∈ ZPP encBits)
    (enc : α ↪ List Bool) : ZPPWithOracle O enc = ZPP enc := by
  rw [ZPPWithOracle_eq_RPWithOracle_inter_coRPWithOracle, ZPP_eq_RP_inter_coRP,
    RPWithOracle_eq_RP_of_mem_ZPP hO enc, coRPWithOracle_eq_coRP_of_mem_ZPP hO enc]

/-- **`P^{ZPP} ⊆ ZPP`**: deterministic polynomial time with a `ZPP` oracle stays inside `ZPP`. -/
theorem PWithOracle_subset_ZPP_of_mem_ZPP {O : Set (List Bool)} (hO : O ∈ ZPP encBits)
    (enc : α ↪ List Bool) : PWithOracle O enc ⊆ ZPP enc :=
  (PWithOracle_subset_ZPPWithOracle O enc).trans (ZPPWithOracle_eq_ZPP_of_mem_ZPP hO enc).subset

/-- Exact lowness characterization for `RP`: `RP^O = RP` on bit strings iff `O ∈ ZPP`. -/
theorem RPWithOracle_eq_RP_iff {O : Set (List Bool)} :
    RPWithOracle O encBits = RP encBits ↔ O ∈ ZPP encBits := by
  constructor
  · intro h
    rw [ZPP_eq_RP_inter_coRP]
    refine ⟨?_, ?_⟩
    · rw [← h]
      exact ZPPWithOracle_subset_RPWithOracle O encBits
        (PWithOracle_subset_ZPPWithOracle O encBits (mem_PWithOracle_self O))
    · rw [mem_coRP, ← h]
      exact ZPPWithOracle_subset_RPWithOracle O encBits
        (PWithOracle_subset_ZPPWithOracle O encBits (mem_PWithOracle_compl_self O))
  · intro hO
    exact RPWithOracle_eq_RP_of_mem_ZPP hO encBits

/-- Exact lowness characterization for `ZPP`: `ZPP^O = ZPP` on bit strings iff `O ∈ ZPP`. -/
theorem ZPPWithOracle_eq_ZPP_iff {O : Set (List Bool)} :
    ZPPWithOracle O encBits = ZPP encBits ↔ O ∈ ZPP encBits :=
  ⟨fun h => h ▸ PWithOracle_subset_ZPPWithOracle O encBits (mem_PWithOracle_self O),
    fun hO => ZPPWithOracle_eq_ZPP_of_mem_ZPP hO encBits⟩

/-- Exact lowness characterization for `P^O ⊆ ZPP`: `P^O ⊆ ZPP` on bit strings iff `O ∈ ZPP`. -/
theorem PWithOracle_subset_ZPP_iff {O : Set (List Bool)} :
    PWithOracle O encBits ⊆ ZPP encBits ↔ O ∈ ZPP encBits :=
  ⟨fun h => h (mem_PWithOracle_self O), fun hO => PWithOracle_subset_ZPP_of_mem_ZPP hO encBits⟩

end Cslib.Complexity
