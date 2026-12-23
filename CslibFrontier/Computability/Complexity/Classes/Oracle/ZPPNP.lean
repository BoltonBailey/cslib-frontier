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
3. **Oracle lowness of `ZPP` for `RP`, `coRP`, and `ZPP`, and closure of `ZPP` under
   polynomial-time Turing reductions (relativized to any base oracle `A`):** every language
   `O ∈ ZPP^A` adds zero power to `RP`, `coRP`, and `ZPP` over `A` (`RP^O ⊆ RP^A`,
   `coRP^O ⊆ coRP^A`, `ZPP^O ⊆ ZPP^A`), and deterministic polynomial time with oracle `O` stays
   inside `ZPP^A` (`P^O ⊆ ZPP^A`, closure of `ZPP^A` under polynomial-time Turing reductions)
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
   least `1 / 2`. Specializing `A = ∅` gives oracle lowness `RP^O = RP`, `coRP^O = coRP`, and
   `ZPP^O = ZPP`, together with closure under polynomial-time Turing reductions `P^O ⊆ ZPP`, for
   `O ∈ ZPP` (`RPWithOracle_eq_RP_of_mem_ZPP`, `coRPWithOracle_eq_coRP_of_mem_ZPP`,
   `ZPPWithOracle_eq_ZPP_of_mem_ZPP`, `PWithOracle_subset_ZPP_of_mem_ZPP`), and conversely any
   oracle satisfying `RP^O = RP`, `ZPP^O = ZPP`, or `P^O ⊆ ZPP` on `encBits` must belong to `ZPP`
   (`RPWithOracle_eq_RP_iff`, `ZPPWithOracle_eq_ZPP_iff`, `PWithOracle_subset_ZPP_iff`).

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
  `Cslib.Complexity.ZPPWithOracle_subset_ZPPWithOracle_of_mem_ZPPWithOracle`: relativized oracle
  lowness of `ZPP^A` for `RP^A`, `coRP^A`, and `ZPP^A` (`RP^{ZPP^A} ⊆ RP^A`,
  `coRP^{ZPP^A} ⊆ coRP^A`, `ZPP^{ZPP^A} ⊆ ZPP^A`).
* `Cslib.Complexity.PWithOracle_subset_ZPPWithOracle_of_mem_ZPPWithOracle`: closure of `ZPP^A`
  under polynomial-time Turing reductions (`P^{ZPP^A} ⊆ ZPP^A`).
* `Cslib.Complexity.RPWithOracle_eq_RP_of_mem_ZPP`,
  `Cslib.Complexity.coRPWithOracle_eq_coRP_of_mem_ZPP`,
  `Cslib.Complexity.ZPPWithOracle_eq_ZPP_of_mem_ZPP`: oracle lowness of `ZPP` for `RP`, `coRP`,
  and `ZPP`.
* `Cslib.Complexity.PWithOracle_subset_ZPP_of_mem_ZPP`: closure of `ZPP` under polynomial-time
  Turing reductions (`P^{ZPP} ⊆ ZPP`).
* `Cslib.Complexity.RPWithOracle_eq_RP_iff`, `Cslib.Complexity.ZPPWithOracle_eq_ZPP_iff`,
  `Cslib.Complexity.PWithOracle_subset_ZPP_iff`: exact characterizations of `O ∈ ZPP` via
  `RP^O = RP`, `ZPP^O = ZPP`, and `P^O ⊆ ZPP` on `encBits`.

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
    PWithOracle A enc ⊆ ZPPWithOracle A enc := fun _ ⟨f, hf, hL⟩ =>
  ⟨0, fun x => some (f x.1),
    (hf.preprocess (ComputableInPolyTime.fst enc encBits)).map
      (ComputableInPolyTime.optionSome encBool),
    fun a => ⟨fun _ _ hb => Option.some.inj hb ▸ (hL a).symm, by simp [acceptCount]⟩⟩

/-- **`ZPP^A` is closed under complement**: negate each definitive answer. -/
theorem compl_mem_ZPPWithOracle {A : Set (List Bool)} {enc : α ↪ List Bool} {L : Set α}
    (hL : L ∈ ZPPWithOracle A enc) : Lᶜ ∈ ZPPWithOracle A enc :=
  let ⟨p, V, hV, h⟩ := hL
  ⟨p, fun x => (V x).map Bool.not,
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
    RPWithOracle A enc ⊆ BPPWithOracle A enc := fun _ ⟨p, V, hV, hL⟩ =>
  ⟨2 * p, repeatAny enc 2 p V, computableInPolyTimeWithOracle_repeatAny hV 2 p,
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
  have hV₁ (ha : a ∉ L) (r : Fin (m₁ + m₂) → Bool) : V₁ (a, (List.ofFn r).take m₁) = false := by
    rw [List.ofFn_add, List.take_left' List.length_ofFn]
    exact (h₁ a).2 ha _
  rw [Polynomial.eval_add]
  refine ⟨fun r b hb => ?_, ?_⟩
  · dsimp only at hb
    split_ifs at hb with hacc hrej <;> cases hb
    · exact iff_of_true rfl (by_contra fun ha => Bool.false_ne_true (hV₁ ha r ▸ hacc))
    · refine iff_of_false Bool.false_ne_true fun ha => Bool.false_ne_true ?_
      rw [List.ofFn_add, List.drop_left' List.length_ofFn] at hrej
      exact ((h₂ a).2 (not_not.mpr ha) _).symm.trans hrej
  · set V : α × List Bool → Bool := fun x =>
      (if V₁ (x.1, x.2.take (p₁.eval (enc x.1).length)) then some true
        else if V₂ (x.1, x.2.drop (p₁.eval (enc x.1).length)) then some false
        else none).isSome
    rw [pow_add]
    by_cases ha : a ∈ L
    · have h1 := Nat.mul_le_mul_left (2 ^ m₂) ((h₁ a).1 ha)
      have h2 := Nat.mul_le_mul_left 2
        (show 2 ^ m₂ * acceptCount V₁ a m₁ ≤ acceptCount V a (m₁ + m₂) by
        simpa only [Nat.add_sub_cancel_left, acceptCount] using
          (BitString.card_filter_take (Nat.le_add_right m₁ m₂)
            (fun u => V₁ (a, u) = true)).symm.le.trans
            (card_le_card fun r hr => by simp_all [V, m₁]))
      grind
    · have h1 := Nat.mul_le_mul_left (2 ^ m₁) ((h₂ a).1 ha)
      have h2 := Nat.mul_le_mul_left 2
        (show 2 ^ m₁ * acceptCount V₂ a m₂ ≤ acceptCount V a (m₁ + m₂) by
        have h := BitString.card_filter_take_drop (Nat.le_add_right m₁ m₂)
          (fun _ => True) (fun v => V₂ (a, v) = true)
        rw [Nat.add_sub_cancel_left] at h
        simpa [acceptCount] using h.symm.le.trans (card_le_card fun r hr => by simp_all [V, m₁]))
      grind

/-- **`ZPP^A = RP^A ∩ coRP^A`** for every oracle language `A` and instance encoding `enc`. -/
theorem ZPPWithOracle_eq_RPWithOracle_inter_coRPWithOracle (A : Set (List Bool))
    (enc : α ↪ List Bool) :
    ZPPWithOracle A enc = RPWithOracle A enc ∩ coRPWithOracle A enc := by
  refine Set.Subset.antisymm
    (Set.subset_inter (ZPPWithOracle_subset_RPWithOracle A enc)
      (ZPPWithOracle_subset_coRPWithOracle A enc)) ?_
  rintro L ⟨⟨p₁, V₁, hV₁, h₁⟩, ⟨p₂, V₂, hV₂, h₂⟩⟩
  exact ⟨p₁ + p₂, _,
    ((hV₁.preprocess (g := fun x : α × List Bool => (x.1, x.2.take (p₁.eval (enc x.1).length)))
        (by fun_prop)).prod
      (hV₂.preprocess (g := fun x : α × List Bool => (x.1, x.2.drop (p₁.eval (enc x.1).length)))
        (by fun_prop))).map
      (ComputableInPolyTime.of_finite fun b : Bool × Bool =>
        if b.1 then some true else if b.2 then some false else none),
    decidesWithZeroError_combine h₁ h₂⟩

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
  simp only [ZPPWithOracle_eq_RPWithOracle_inter_coRPWithOracle]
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
  have hN_eq : N = (2 ^ m) ^ T := by simp [N, T, SipserLautemann.shifts]
  have hW_eq : 2 ^ SipserLautemann.witnessLen m = N ^ T := by
    rw [hN_eq, ← pow_mul, ← pow_mul, SipserLautemann.witnessLen, SipserLautemann.seedLen]
    exact congrArg (2 ^ ·) (by dsimp only [T, SipserLautemann.shifts]; ring)
  have hS : 9 ^ R * #Sᶜ ≤ 8 ^ R * N := by
    rw [show N = Fintype.card (Fin m → Bool) ^ (2 * R) by
      change Fintype.card (Fin (2 * R) → BitString m) = _
      rw [Fintype.card_fun, Fintype.card_fin]]
    convert Cslib.card_filter_card_filter_le_le (univ.filter fun s : Fin m → Bool => P s = true)
      (by simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using hP) R using 2
    rw [compl_filter]
    refine congrArg Finset.card ?_
    change (univ.filter fun ω : SipserLautemann.Seed m => _) =
      (univ.filter fun ω : SipserLautemann.Seed m => _)
    ext ω
    simp only [mem_filter, mem_univ, true_and, SipserLautemann.majorityAccepts, not_lt, R]
    rfl
  have h2T : 2 ≤ 2 ^ T := (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by decide) (by
    dsimp only [T, SipserLautemann.shifts, SipserLautemann.runs, SipserLautemann.halfRuns]; omega))
  have hlt : 2 ^ (m + 1) * 8 ^ R ≤ 9 ^ R :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega : m + 1 ≤ m + 7))).trans
      (by rw [show R = 6 * (m + 7) + 6 by dsimp only [R, SipserLautemann.halfRuns]; omega]
          exact (Cslib.two_pow_mul_eight_pow_lt (m + 7)).le)
  rw [hW_eq, show (univ.filter _).card =
      #{tests : Fin T → SipserLautemann.Seed m | ∃ ω, ∀ i, ω + tests i ∈ Sᶜ} from
    card_equiv (shiftsEquiv m) fun u => by
      have hu : shiftsEquiv m u = SipserLautemann.listToShifts m (List.ofFn u) :=
        funext fun i => congrArg (fun v => BitString.block (BitString.block v i))
          (BitString.ofList_ofFn (n := SipserLautemann.witnessLen m) u).symm
      simp only [mem_filter, mem_univ, true_and, mem_compl, S, hu]
      rfl]
  refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (9 ^ R) ^ T)
  calc (9 ^ R) ^ T * (2 * #{tests : Fin T → SipserLautemann.Seed m | ∃ ω, ∀ i, ω + tests i ∈ Sᶜ})
      ≤ (9 ^ R) ^ T * (2 * (N * #Sᶜ ^ T)) :=
        Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left 2 (Cslib.card_filter_exists_forall_add_mem_le Sᶜ T))
    _ = 2 * N * (9 ^ R * #Sᶜ) ^ T := by ring
    _ ≤ 2 * N * (8 ^ R * N) ^ T := by gcongr
    _ = 2 * (2 ^ m) ^ T * (8 ^ R) ^ T * N ^ T := by rw [hN_eq]; ring
    _ ≤ 2 ^ T * (2 ^ m) ^ T * (8 ^ R) ^ T * N ^ T := by gcongr
    _ = (2 ^ (m + 1) * 8 ^ R) ^ T * N ^ T := by ring
    _ ≤ (9 ^ R) ^ T * N ^ T := by gcongr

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
    have hV_sl := SipserLautemann.verifier_polyTime (p := p) hV
    refine mem_NP.2 ⟨SipserLautemann.seedPoly p, fun z =>
      !SipserLautemann.verifier enc p V
        (z.1.1, z.1.2 ++ z.2.take ((SipserLautemann.seedPoly p).eval (enc z.1.1).length)),
      by polytime, fun x => ?_⟩
    simpa only [BadCover, Set.mem_ofPred_eq, Bool.not_eq_true'] using
      (List.exists_length_eq_take_iff
        (P := fun w => SipserLautemann.verifier enc p V (x.1, x.2 ++ w) = false)
        (Polynomial.monotone_eval (SipserLautemann.seedPoly p) (by enc_len))).symm
  obtain ⟨f, hf, hf_iff⟩ := CookLevin.SAT_npHard (encProd enc encBits) BadCover hBadCover
  let U : α × List Bool → Bool := fun x => !decide (encCNF (f x) ∈ encCNF '' SAT)
  have hU_false_iff (a : α) (u : BitString (SipserLautemann.witnessLen (p.eval (enc a).length))) :
      U (a, List.ofFn u) = false ↔
        ∃ ω : SipserLautemann.Seed (p.eval (enc a).length),
          ∀ i : Fin (SipserLautemann.shifts (p.eval (enc a).length)),
            ¬ SipserLautemann.majorityAccepts (fun s => V (a, List.ofFn s))
              (ω + SipserLautemann.listToShifts (p.eval (enc a).length) (List.ofFn u) i) := by
    simp only [U, Bool.not_eq_false', decide_eq_true_eq, encCNF.injective.mem_set_image,
      ← hf_iff, BadCover, Set.mem_ofPred_eq, SipserLautemann.eval_seedPoly]
    simp only [← Bool.not_eq_true, SipserLautemann.verifier_append_iff List.length_ofFn, not_exists]
    exact ⟨fun ⟨r, _, h⟩ => ⟨SipserLautemann.listToSeed _ r, h⟩, fun ⟨ω, h⟩ =>
      ⟨SipserLautemann.seedToList ω, SipserLautemann.length_seedToList ω, by
        simpa only [SipserLautemann.listToSeed_seedToList] using h⟩⟩
  refine ⟨SipserLautemann.witnessPoly p, U,
    ((computableInPolyTimeWithOracleQueries_query hf.encoding_comp
      (encCNF '' SAT)).computableInPolyTimeWithOracle).map ComputableInPolyTime.bool_not,
    fun a => ?_⟩
  rw [SipserLautemann.eval_witnessPoly]
  refine ⟨fun ha => ?_, fun ha u => (hU_false_iff a u).2
    (SipserLautemann.exists_seed_not_majorityAccepts ((hL a).2 ha) _)⟩
  have hbad : 2 * #{u : Fin (SipserLautemann.witnessLen (p.eval (enc a).length)) → Bool |
      U (a, List.ofFn u) = false} ≤ 2 ^ SipserLautemann.witnessLen (p.eval (enc a).length) := by
    convert two_mul_card_uncovered_shifts_le ((hL a).1 ha) using 3
    ext u
    simp only [mem_filter, mem_univ, true_and, hU_false_iff]
  have hsum := acceptCount_add_card_filter_eq_false (V := U) (a := a)
    (n := SipserLautemann.witnessLen (p.eval (enc a).length))
  omega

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
`pO (Tpoly n)` drawn from the second random string `par.2`, returning the first definitive answer
`some b` across the rows or `none` if every row returns `none`. -/
private def simZPPOracle (Tpoly pO : Polynomial ℕ) (VO : List Bool × List Bool → Option Bool)
    (par : ℕ × List Bool) (q : List Bool) : Option Bool :=
  (List.range (Tpoly.eval par.1 + 2)).findSome? fun j =>
    VO (q, (BitString.listRow (pO.eval (Tpoly.eval par.1)) j par.2).take (pO.eval q.length))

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

attribute [local fun_prop] MultiTapePTM.pendingQuery_pt MultiTapePTM.pendingRequest_pt
  MultiTapePTM.receiveBit_pt MultiTapePTM.localStep_pt

/-- One oracle-program trial for `simZPPOracle`: evaluates `progV` on row `st.2` and keeps the first
definitive answer. -/
private def simZPPOracleStepProg (Tpoly pO : Polynomial ℕ)
    (progV : List Bool × List Bool → WordQueryComp Unit (Option Bool))
    (z : ZPPOracleQuery) (st : Option Bool × ℕ) :
    WordQueryComp Unit (Option Bool × ℕ) :=
  (fun o => (if st.1.isSome then st.1 else o, st.2 + 1)) <$>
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
  have hit := IsOraclePPTOn.iterateWith_of_bounded_growth
    (stateEncoding := encProd (encOption encBool) encUnary)
    (step := fun z st => OracleComp.interpret ProbOracleComp.query
      (simZPPOracleStepProg Tpoly pO progV z st))
    (by polytime : ComputableInPolyTime (fun z : ZPPOracleQuery => Tpoly.eval z.param.inputLen + 2)
      encZPPOracleQuery encUnary)
    (.const (none, 0))
    (by
      have _ := hprogV.isOraclePPTOn
      simp only [simZPPOracleStepProg, OracleComp.interpret_map]
      realize_ppt)
    (.const 5) fun _ st _ hnext => by
      simp only [simZPPOracleStepProg, OracleComp.interpret_map,
        OracleComp.mem_supportWith_map_iff] at hnext
      obtain ⟨o, -, rfl⟩ := hnext
      rcases st with ⟨a, k⟩
      cases a <;> cases o <;>
        simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte] <;>
        enc_len
  refine ⟨fun z => Prod.fst <$> OracleComp.iterate (Tpoly.eval z.param.inputLen + 2)
      (simZPPOracleStepProg Tpoly pO progV z) (none, 0),
    IsOraclePPTOn.isOraclePolyTimeOn (by
      simp only [OracleComp.interpret_map, OracleComp.interpret_iterate]
      exact hit.map (.fst _ _)), fun z => ?_⟩
  rw [OracleComp.interpret_map, OracleComp.interpret_id_iterate]
  exact congrArg Prod.fst (Nat.rec (motive := fun k =>
    ((fun st => OracleComp.interpret (m := Id) (languageOracle A)
      (simZPPOracleStepProg Tpoly pO progV z st))^[k] (none, 0)) =
    ((List.range k).findSome? fun j => VO (z.query, (BitString.listRow
      (pO.eval (Tpoly.eval z.param.inputLen)) j z.param.coins).take (pO.eval z.query.length)), k))
    rfl (fun k ih => by
      rw [Function.iterate_succ_apply', ih, List.range_succ, List.findSome?_append,
        List.findSome?_singleton]
      simp only [simZPPOracleStepProg, OracleComp.interpret_map, hVO_eq]
      cases (List.range k).findSome? fun j => VO (z.query, (BitString.listRow
        (pO.eval (Tpoly.eval z.param.inputLen)) j z.param.coins).take (pO.eval z.query.length)) <;>
        rfl) _)

/-- Zero-error soundness of `simZPPOracle`: on any query `q` of length at most `Tpoly.eval n`,
every definitive answer `some b` equals the true oracle answer `decide (q ∈ O)`. -/
private theorem simZPPOracle_sound {O : Set (List Bool)} [DecidablePred (· ∈ O)]
    {Tpoly pO : Polynomial ℕ} {VO : List Bool × List Bool → Option Bool}
    (hVO_dec : DecidesWithZeroError encBits pO VO O)
    (n : ℕ) (s : List Bool) (q : List Bool) (hq : q.length ≤ Tpoly.eval n) {b : Bool}
    (hb : simZPPOracle Tpoly pO VO (n, s) q = some b) :
    b = decide (q ∈ O) := by
  obtain ⟨j, -, hj⟩ := List.exists_of_findSome?_eq_some hb
  have hlen : ((BitString.listRow (pO.eval (Tpoly.eval n)) j s).take (pO.eval q.length)).length =
      pO.eval q.length := by
    simp [BitString.length_listRow, Nat.min_eq_left (Polynomial.monotone_eval pO hq)]
  rw [← BitString.ofFn_ofList hlen] at hj
  exact Bool.eq_iff_iff.mpr (((hVO_dec q).1 _ b hj).trans decide_eq_true_iff.symm)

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
  have hq_le : mq ≤ M := Polynomial.monotone_eval pO hq
  have hsingle : 2 * #{u : BitString M | VO (q, (List.ofFn u).take mq) = none} ≤ 2 ^ M := by
    rw [BitString.card_filter_take hq_le (fun w => VO (q, w) = none)]
    have hnone_eq : #{v : BitString mq | VO (q, List.ofFn v) = none} =
        #{v : Fin mq → Bool | (VO (q, List.ofFn v)).isSome = false} :=
      congrArg Finset.card (Finset.filter_congr fun v _ => by cases VO (q, List.ofFn v) <;> simp)
    have hsum := acceptCount_add_card_filter_eq_false
      (V := fun x => (VO x).isSome) (a := q) (n := mq)
    have hhalf : 2 ^ mq ≤ 2 * acceptCount (fun x => (VO x).isSome) q mq := (hVO_dec q).2
    exact (Nat.mul_left_comm ..).trans_le ((Nat.mul_le_mul_left _
      (show 2 * #{v : BitString mq | VO (q, List.ofFn v) = none} ≤ 2 ^ mq by omega)).trans_eq
      (by rw [← pow_add, Nat.sub_add_cancel hq_le]))
  rw [show (zppSimSpoly Tpoly pO).eval n = K * M by simp [zppSimSpoly, K, M, N]]
  refine (Nat.mul_le_mul_left _ (card_le_card fun s hs => ?_)).trans
    (BitString.two_pow_mul_card_filter_forall_block_le (k := K) (m := M)
      (fun u : BitString M => VO (q, (List.ofFn u).take mq) = none) hsingle)
  simp only [mem_filter, mem_univ, true_and, simZPPOracle, List.findSome?_eq_none_iff] at hs ⊢
  intro j
  have h := hs j.val (List.mem_range.2 j.isLt)
  rwa [show pO.eval (Tpoly.eval n) = M from rfl, BitString.listRow_eq_ofFn (count := K) M j
    (List.ofFn s), BitString.ofList_ofFn] at h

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

/-- Exactness and completeness of `zppSimStep`: if the validity flag stays `true` after
`j ≤ Tpoly n` steps then the simulated configuration equals the exact `O`-oracle configuration, and
if `simZPPOracle` never returns `none` on the first `j` canonical queries then the validity flag
stays `true`. -/
private theorem iterate_zppSimStep_spec {O : Set (List Bool)} [DecidablePred (· ∈ O)]
    {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit) {Tpoly pO : Polynomial ℕ}
    {VO : List Bool × List Bool → Option Bool} (hVO_dec : DecidesWithZeroError encBits pO VO O)
    (n : ℕ) (s input : List Bool) :
    ∀ j ≤ Tpoly.eval n,
      let st := (zppSimStep machine Tpoly pO VO (n, s))^[j]
        (FiniteConfig.init machine.initial input, true)
      let cfg := (machine.answerStep (fun q => [decide (q.2 ∈ O)]))^[j]
        (FiniteConfig.init machine.initial input)
      (st.2 = true → st.1 = cfg) ∧
      ((∀ i < j, simZPPOracle Tpoly pO VO (n, s)
        (machine.pendingRequest ((machine.answerStep (fun q => [decide (q.2 ∈ O)]))^[i]
          (FiniteConfig.init machine.initial input))) ≠ none) → st.2 = true) := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨ih_eq, ih_ok⟩ := ih (Nat.le_of_succ_le hj)
    dsimp only
    rw [Function.iterate_succ_apply' (zppSimStep machine Tpoly pO VO (n, s))]
    set st := (zppSimStep machine Tpoly pO VO (n, s))^[j]
      (FiniteConfig.init machine.initial input, true)
    unfold zppSimStep
    refine ⟨fun hok => ?_, fun hne => ?_⟩
    · rw [Function.iterate_succ_apply', machine.answerStep_bit (fun w => decide (w ∈ O))]
      split_ifs at hok with hq
      · rw [Bool.and_eq_true] at hok
        have hprev := ih_eq hok.2
        have hsb := hprev.symm ▸
          machine.spaceBound_iterate_answerStep (fun w => decide (w ∈ O)) input j
        cases ho : simZPPOracle Tpoly pO VO (n, s) (machine.pendingRequest st.1) with
        | none => simp [ho] at hok
        | some b =>
          simp [← hprev, hq, simZPPOracle_sound hVO_dec n s _
            ((machine.length_pendingRequest_le hsb).trans (Nat.le_of_succ_le hj)) ho]
      · simp [← ih_eq hok, hq]
    · have hst2 := ih_ok fun i hi => hne i (Nat.lt_succ_of_lt hi)
      split_ifs with hq
      · simp [hst2, ih_eq hst2, Option.isSome_iff_ne_none, hne j (Nat.lt_succ_self j)]
      · exact hst2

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
  let parOf (x : α × List Bool) : ZPPOracleParam :=
    ⟨(enc x.1).length, x.2.drop (p.eval (enc x.1).length)⟩
  let inputWord (x : α × List Bool) : List Bool :=
    encProd enc encBits (x.1, x.2.take (p.eval (enc x.1).length))
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Fin m) (Oracle := Unit)
  have hit := (IsOraclePPTOn.iterateWith_spec
    (step := fun x st => OracleComp.interpret ProbOracleComp.query
      (zppSimStepProg machine progSim (parOf x) st))
    (hcount := (by polytime : ComputableInPolyTime (fun x : α × List Bool =>
      Tpoly.eval (enc x.1).length) (encProd enc encBits) encUnary))
    (hinitial := (ComputableInPolyTime.finiteConfig_init
      (by polytime : ComputableInPolyTime (fun x : α × List Bool =>
        (x.1, x.2.take (p.eval (enc x.1).length))) (encProd enc encBits)
        (encProd enc encBits)).encoding_comp machine.initial).prod (.const true))
    (hstep := by
      have _ := hprogSim.isOraclePPTOn
      simp only [zppSimStepProg, parOf, apply_ite (OracleComp.interpret ProbOracleComp.query),
        OracleComp.interpret_map, OracleComp.interpret_pure]
      realize_ppt)
    (invariant := fun x i st => FiniteConfig.SpaceBound (inputWord x).length i 1 st.1)
    (hbase := fun _ => FiniteConfig.spaceBound_init _ _ _)
    (hpreserve := fun _ _ st _ hinv _ hnext => by
      dsimp only [zppSimStepProg] at hnext
      split_ifs at hnext with hq
      · rw [OracleComp.interpret_map, OracleComp.mem_supportWith_map_iff] at hnext
        obtain ⟨ans, -, rfl⟩ := hnext
        simpa only [machine.answerStep_bit (fun _ => ans.getD false), hq, ite_true] using
          machine.spaceBound_answerStep (fun _ => ans.getD false) hinv
      · rw [OracleComp.eq_of_mem_supportWith_pure hnext]
        simpa only [machine.answerStep_bit (fun _ => false), hq, Bool.false_eq_true, ite_false]
          using machine.spaceBound_answerStep (fun _ => false) hinv)
    (size := fun x => 2 * (cf * (2 * (encProd enc encBits x).length + 1 +
      p.eval (encProd enc encBits x).length + Tpoly.eval (encProd enc encBits x).length + 2)) + 2)
    (hsize := by
      have _ := ((ComputableInPolyTime.unary_eval p).comp
        (.encoding_length (encProd enc encBits))).polyBounded
      have _ := ((ComputableInPolyTime.unary_eval Tpoly).comp
        (.encoding_length (encProd enc encBits))).polyBounded
      growth_poly)
    (hbound := fun x i st hi hinv => by
      have hcfg_le := (hcf _ _ _ _ hinv).trans
        (Nat.mul_le_mul_left cf (length_simInputWord_add_step_le p Tpoly x hi))
      enc_len at hcfg_le ⊢)).1
  refine ⟨fun x => (fun st : FiniteConfig k Bool (Fin m) Unit × Bool =>
      st.2 && st.1.tapes.output.headD false) <$> OracleComp.iterate (Tpoly.eval (enc x.1).length)
        (zppSimStepProg machine progSim (parOf x))
        (FiniteConfig.init machine.initial (inputWord x), true),
    IsOraclePPTOn.isOraclePolyTimeOn (by
      simp only [OracleComp.interpret_map, OracleComp.interpret_iterate]
      exact hit.map (by fun_prop)), fun x => ?_⟩
  rw [OracleComp.interpret_map, OracleComp.interpret_id_iterate]
  exact congrArg (fun f =>
    let final := f^[Tpoly.eval (enc x.1).length]
      (FiniteConfig.init machine.initial (inputWord x), true)
    final.2 && final.1.tapes.output.headD false)
    (funext fun st => by
      simp only [zppSimStepProg, zppSimStep,
        apply_ite (OracleComp.interpret (m := Id) (languageOracle A)),
        OracleComp.interpret_map, OracleComp.interpret_pure, hSim_eq, parOf]
      rfl)

/-- Zero false positives of `zppSimVerifier`: when `V` never accepts a non-member `a ∉ L` and `VO`
decides `O` with zero error, `zppSimVerifier` rejects `a` on every random string. -/
private theorem zppSimVerifier_false_of_notMem {O : Set (List Bool)} [DecidablePred (· ∈ O)]
    {k m : ℕ} {enc : α ↪ List Bool} (machine : MultiTapePTM k Bool (Fin m) Unit)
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
  have hlen : (p + zppSimSpoly Tpoly pO).eval (enc a).length =
      mr + (zppSimSpoly Tpoly pO).eval (enc a).length := Polynomial.eval_add
  rw [List.ofFn_congr hlen x, ← Bool.not_eq_true]
  intro hacc
  simp only [zppSimVerifier, Bool.and_eq_true, List.ofFn_add,
    List.take_left' List.length_ofFn] at hacc
  have hcfg := (iterate_zppSimStep_spec machine hVO_dec (enc a).length _ _ _ le_rfl).1 hacc.1
  rw [hcfg, htrue_out, hVno] at hacc
  exact Bool.false_ne_true hacc.2

/-- Row completeness of `zppSimVerifier`: on any accepting outer random string `r`, `zppSimVerifier`
accepts on at least `3 / 4` of the inner oracle-simulation strings `s`. -/
private theorem three_mul_two_pow_le_four_mul_card_zppSimVerifier {O : Set (List Bool)}
    [DecidablePred (· ∈ O)] {k m : ℕ}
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
  let qAt (i : Fin N) : List Bool :=
    machine.pendingRequest ((machine.answerStep (fun q => [decide (q.2 ∈ O)]))^[i.val]
      (FiniteConfig.init machine.initial input))
  let bad := univ.filter fun s : BitString (Spoly.eval n) =>
    zppSimVerifier enc machine p Tpoly pO VO (a, List.ofFn r ++ List.ofFn s) = false
  have hbad_sub : bad ⊆ univ.biUnion fun i : Fin N =>
      univ.filter fun s : BitString (Spoly.eval n) =>
        simZPPOracle Tpoly pO VO (n, List.ofFn s) (qAt i) = none := by
    intro s hs
    simp only [bad, mem_filter, mem_univ, true_and] at hs
    by_contra hall
    simp only [mem_biUnion, mem_univ, mem_filter, true_and, not_exists] at hall
    obtain ⟨hst_eq, hst_ok⟩ :=
      iterate_zppSimStep_spec machine hVO_dec n (List.ofFn s) input N le_rfl
    have h2 := hst_ok fun i hi => hall ⟨i, hi⟩
    have h1 := hst_eq h2
    dsimp only [n, N, input] at h1 h2
    simp only [zppSimVerifier, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
      h1, h2, Bool.true_and, htrue_out, hVr, Bool.true_eq_false] at hs
  have h4 : 4 * bad.card ≤ 2 ^ Spoly.eval n := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos N)
    calc 2 ^ N * (4 * bad.card) = 2 ^ (N + 2) * bad.card := by ring
      _ ≤ ∑ i : Fin N, 2 ^ (N + 2) * #{s : BitString (Spoly.eval n) |
            simZPPOracle Tpoly pO VO (n, List.ofFn s) (qAt i) = none} := by
          rw [← mul_sum]
          exact Nat.mul_le_mul_left _ ((card_le_card hbad_sub).trans card_biUnion_le)
      _ ≤ ∑ _i : Fin N, 2 ^ Spoly.eval n := sum_le_sum fun i _ =>
          simZPPOracle_none_bound hVO_dec n (qAt i) ((machine.length_pendingRequest_le
            (machine.spaceBound_iterate_answerStep (fun w => decide (w ∈ O)) input i.val)).trans
            i.isLt.le)
      _ ≤ 2 ^ N * 2 ^ Spoly.eval n := by
          simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
            Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have hpart := acceptCount_add_card_filter_eq_false
    (V := fun x : α × List Bool =>
      zppSimVerifier enc machine p Tpoly pO VO (x.1, List.ofFn r ++ x.2))
    (a := a) (n := Spoly.eval n)
  simp only [acceptCount, n, Spoly, bad, BitString] at hpart h4 ⊢
  omega

/-- **`RP^{ZPP^A} ⊆ RP^A`** [Gill][Gill1977], [Zachos][Zachos1988]: any oracle in `ZPP^A` adds
zero power to `RP` over `A`, for every instance encoding. -/
theorem RPWithOracle_subset_RPWithOracle_of_mem_ZPPWithOracle {A O : Set (List Bool)}
    (hO : O ∈ ZPPWithOracle A encBits) (enc : α ↪ List Bool) :
    RPWithOracle O enc ⊆ RPWithOracle A enc := by
  classical
  rintro L ⟨p, V, ⟨program, hcert, hprogram⟩, hL⟩
  obtain ⟨pO, VO, hVO, hVO_dec⟩ := hO
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  let Tpoly : Polynomial ℕ := Polynomial.C c * (2 * Polynomial.X + 1 + p + 1) ^ d
  let Spoly : Polynomial ℕ := zppSimSpoly Tpoly pO
  let Wsim : α × List Bool → Bool := zppSimVerifier enc machine p Tpoly pO VO
  have htrue_out (a : α) (r : BitString (p.eval (enc a).length)) :
      ((machine.answerStep (fun q => [decide (q.2 ∈ O)]))^[Tpoly.eval (enc a).length]
        (FiniteConfig.init machine.initial
          (encProd enc encBits (a, List.ofFn r)))).tapes.output.headD false =
        V (a, List.ofFn r) := by
    have hr := congrArg (fun w => w.headD false) (hrun (a, List.ofFn r) (languageOracle O))
    rw [hprogram] at hr
    simpa only [machine.interpret_run_pure_false, encBool_apply, List.headD_cons,
      show languageOracle O = (fun q : Unit × List Bool => [decide (q.2 ∈ O)]) from
        funext fun _ => rfl,
      show c * ((encProd enc encBits (a, List.ofFn r)).length + 1) ^ d =
        Tpoly.eval (enc a).length by simp [Tpoly]] using hr
  refine ⟨3 * (p + Spoly), repeatAny enc 3 (p + Spoly) Wsim,
    computableInPolyTimeWithOracle_repeatAny
      (computableInPolyTimeWithOracle_zppSimVerifier enc machine p Tpoly pO hVO) 3 (p + Spoly),
    decidesWithOneSidedError_repeatAny_of_inv_bound enc (q := 3) (fun a ha => ?_) (fun a ha =>
      zppSimVerifier_false_of_notMem machine hVO_dec (htrue_out a) ((hL a).2 ha))⟩
  set mr := p.eval (enc a).length
  set ms := Spoly.eval (enc a).length
  rw [show (p + Spoly).eval (enc a).length = mr + ms from Polynomial.eval_add,
    Polynomial.eval_ofNat,
    acceptCount]
  set acc := #{x : Fin (mr + ms) → Bool | Wsim (a, List.ofFn x) = true}
  have hsum_ge : 3 * 2 ^ ms * acceptCount V a mr ≤ 4 * acc :=
    mul_two_pow_mul_card_filter_le (fun r : Fin mr → Bool => V (a, List.ofFn r) = true)
      (fun w => Wsim (a, w) = true) fun r hr =>
        three_mul_two_pow_le_four_mul_card_zppSimVerifier machine hVO_dec r (htrue_out a r) hr
  have := Nat.mul_le_mul_left (3 * 2 ^ ms) ((hL a).1 ha)
  rw [pow_add]
  grind

/-- **`coRP^{ZPP^A} ⊆ coRP^A`** [Gill][Gill1977], [Zachos][Zachos1988]. -/
theorem coRPWithOracle_subset_coRPWithOracle_of_mem_ZPPWithOracle {A O : Set (List Bool)}
    (hO : O ∈ ZPPWithOracle A encBits) (enc : α ↪ List Bool) :
    coRPWithOracle O enc ⊆ coRPWithOracle A enc := fun _ hL =>
  RPWithOracle_subset_RPWithOracle_of_mem_ZPPWithOracle hO enc hL

/-- **`ZPP^{ZPP^A} ⊆ ZPP^A`** [Gill][Gill1977], [Zachos][Zachos1988]: `ZPP^A` is self-low. -/
theorem ZPPWithOracle_subset_ZPPWithOracle_of_mem_ZPPWithOracle {A O : Set (List Bool)}
    (hO : O ∈ ZPPWithOracle A encBits) (enc : α ↪ List Bool) :
    ZPPWithOracle O enc ⊆ ZPPWithOracle A enc := by
  simp only [ZPPWithOracle_eq_RPWithOracle_inter_coRPWithOracle]
  exact Set.inter_subset_inter
    (RPWithOracle_subset_RPWithOracle_of_mem_ZPPWithOracle hO enc)
    (coRPWithOracle_subset_coRPWithOracle_of_mem_ZPPWithOracle hO enc)

/-- **`P^{ZPP^A} ⊆ ZPP^A`**: closure of `ZPP^A` under polynomial-time Turing reductions
(deterministic polynomial time with a `ZPP^A` oracle stays inside `ZPP^A`). -/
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

/-- **`P^{ZPP} ⊆ ZPP`**: closure of `ZPP` under polynomial-time Turing reductions (deterministic
polynomial time with a `ZPP` oracle stays inside `ZPP`). -/
theorem PWithOracle_subset_ZPP_of_mem_ZPP {O : Set (List Bool)} (hO : O ∈ ZPP encBits)
    (enc : α ↪ List Bool) : PWithOracle O enc ⊆ ZPP enc :=
  (PWithOracle_subset_ZPPWithOracle O enc).trans (ZPPWithOracle_eq_ZPP_of_mem_ZPP hO enc).subset

/-- Exact lowness characterization for `RP`: `RP^O = RP` on bit strings iff `O ∈ ZPP`. -/
theorem RPWithOracle_eq_RP_iff {O : Set (List Bool)} :
    RPWithOracle O encBits = RP encBits ↔ O ∈ ZPP encBits :=
  ⟨fun h => ZPP_eq_RP_inter_coRP (enc := encBits) ▸
      ⟨h ▸ ZPPWithOracle_subset_RPWithOracle O encBits
          (PWithOracle_subset_ZPPWithOracle O encBits (mem_PWithOracle_self O)),
       mem_coRP.mpr (h ▸ ZPPWithOracle_subset_RPWithOracle O encBits
          (PWithOracle_subset_ZPPWithOracle O encBits (mem_PWithOracle_compl_self O)))⟩,
    fun hO => RPWithOracle_eq_RP_of_mem_ZPP hO encBits⟩

/-- Exact lowness characterization for `ZPP`: `ZPP^O = ZPP` on bit strings iff `O ∈ ZPP`. -/
theorem ZPPWithOracle_eq_ZPP_iff {O : Set (List Bool)} :
    ZPPWithOracle O encBits = ZPP encBits ↔ O ∈ ZPP encBits :=
  ⟨fun h => h ▸ PWithOracle_subset_ZPPWithOracle O encBits (mem_PWithOracle_self O),
    fun hO => ZPPWithOracle_eq_ZPP_of_mem_ZPP hO encBits⟩

/-- Exact characterization of `ZPP` via closure under polynomial-time Turing reductions:
`P^O ⊆ ZPP` on bit strings iff `O ∈ ZPP`. -/
theorem PWithOracle_subset_ZPP_iff {O : Set (List Bool)} :
    PWithOracle O encBits ⊆ ZPP encBits ↔ O ∈ ZPP encBits :=
  ⟨fun h => h (mem_PWithOracle_self O), fun hO => PWithOracle_subset_ZPP_of_mem_ZPP hO encBits⟩

end Cslib.Complexity
