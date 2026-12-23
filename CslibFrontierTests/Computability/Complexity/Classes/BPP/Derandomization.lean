/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.BPP.HardnessTradeoffs
import CslibFrontier.Computability.Complexity.Classes.BPP.PolyDesignNW
import CslibFrontier.Computability.Complexity.Classes.BPP.TargetedHSGRefutation
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.DelimitedInput

/-!
# BPP Derandomization, NW Designs, and Targeted HSG Witnesses

Consolidated concrete boundary witnesses for hardness tradeoffs, NW polynomial designs, and
targeted HSGs.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.Classes.BPP.HardnessTradeoffs

open Filter Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

/-- Necessity of `hsurj`: `∅ ∈ BPP encBool`, yet `encBool` encodes every input to length `1`, so
`hsurj` fails and `∅ ∉ InfinitelyOften encBool (P encBool)`. -/
example :
    (∅ : Set Bool) ∈ BPP encBool ∧
    ¬ (∀ᶠ N : ℕ in atTop, ∃ b : Bool, (encBool b).length = N) ∧
    (∅ : Set Bool) ∉ InfinitelyOften encBool (P encBool) := by
  have hBPP : (∅ : Set Bool) ∈ BPP encBool :=
    P_subset_BPP ⟨fun _ => false, ComputableInPolyTime.const false, fun _ => by simp⟩
  refine ⟨hBPP, ?_, ?_⟩
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    obtain ⟨b, hb⟩ := hN (max N 2) (le_max_left _ _)
    have hlen : (encBool b).length = 1 := rfl
    omega
  · rintro ⟨B, -, hio⟩
    obtain ⟨n, hn, ⟨b, hb⟩, -⟩ := (frequently_atTop.mp hio) 2
    have hlen : (encBool b).length = 1 := rfl
    omega

/-- A genuinely partial promise problem (`[] ∉ Q.yes ∪ Q.no`) that is in `PromiseBPP encBits` and
inhabits every slice of length `N ≥ 1`. -/
example {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits)
    (hard : ∃ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((1 / 4 : ℝ) * n) ≤ complexity interpretation (single (L.slice n))) :
    let Q : PromiseProblem (List Bool) :=
      { yes := {x | x ≠ [] ∧ x.headD false = true}
        no := {x | x ≠ [] ∧ x.headD false = false}
        disjoint := by
          rw [Set.disjoint_left]
          intro x ⟨_, h1⟩ ⟨_, h2⟩
          rw [h1] at h2
          exact Bool.noConfusion h2 }
    ([] ∉ Q.yes ∧ [] ∉ Q.no) ∧ Q ∈ InfinitelyOftenPromise encBits (P encBits) := by
  intro Q
  have hQ : Q ∈ PromiseBPP encBits := by
    refine ⟨0, fun p => p.1.headD false, by fun_prop, fun x => ?_⟩
    constructor
    · rintro ⟨_, hhead⟩
      simp only [BoundedErrorAt, Polynomial.eval_zero, pow_zero, mul_one, hhead, Finset.filter_true,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      omega
    · rintro ⟨_, hhead⟩
      simp only [BoundedErrorAt, Polynomial.eval_zero, pow_zero, mul_one, hhead, Finset.filter_true,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      omega
  have hinh : ∀ᶠ N : ℕ in atTop,
      ∃ a : List Bool, (a ∈ Q.yes ∨ a ∈ Q.no) ∧ (encBits a).length = N := by
    refine eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    refine ⟨List.replicate N true, Or.inl ⟨?_, ?_⟩, by simp⟩
    · intro h
      have := congrArg List.length h
      simp at this
      omega
    · cases N with
      | zero => omega
      | succ m => simp [List.replicate_succ]
  exact ⟨⟨by simp [Q], by simp [Q]⟩,
    PromiseBPP_subset_ioPromiseP_of_frequently_two_pow_le_complexity hL (by norm_num) hard
      encBits Q hQ hinh⟩

end CslibFrontierTests.Computability.Complexity.Classes.BPP.HardnessTradeoffs

namespace CslibFrontierTests.Computability.Complexity.Classes.BPP.PolyDesignNW

open Cslib Cslib.Complexity Cslib.Crypto.PRG.NisanWigderson
open Turing Turing.MultiTapeTM

/-! ### Concrete evaluation of `evalPolyMod`, `polyRestrict`, `polyNWGen` -/

example : evalPolyMod 0 2 5 1 = 0 := rfl

-- Over `ZMod 3`, `j = 5 = 2 + 1 * 3` represents `2 + x (mod 3)`.
example : evalPolyMod 3 1 5 0 = 2 := rfl
example : evalPolyMod 3 1 5 1 = 0 := rfl
example : evalPolyMod 3 1 5 2 = 1 := rfl

-- Seed with true bits at positions 2 and 7; block `j = 5` reads positions 2, 3, 7.
example :
    let parity : List Bool → Bool := fun w => w.foldl xor false
    let z : List Bool := [false, false, true, false, false, false, false, true, false]
    polyRestrict 3 3 1 5 z = [true, false, true] ∧
      polyNWGen 3 3 1 4 parity z = [false, true, true, false] := ⟨rfl, rfl⟩

/-! ### Agreement between executable primitives and abstract Nisan–Wigderson definitions -/

example (z : Fin 9 → Bool) :
    List.ofFn ((polyNWDesign Nat.prime_three (le_refl 3) (by decide : 6 ≤ 3 ^ (1 + 1))).restrict
      ⟨5, by decide⟩ z) = polyRestrict 3 3 1 5 (List.ofFn z) :=
  ofFn_restrict_polyNWDesign Nat.prime_three (le_refl 3) (by decide) ⟨5, by decide⟩ z

example (z : Fin 9 → Bool) :
    let parity : List Bool → Bool := fun w => w.foldl xor false
    List.ofFn (generator (polyNWDesign Nat.prime_three (le_refl 3) (by decide : 4 ≤ 3 ^ (1 + 1)))
      (fun u => parity (List.ofFn u)) z) =
      polyNWGen 3 3 1 4 parity (List.ofFn z) :=
  ofFn_generator_polyNWDesign Nat.prime_three (le_refl 3) (by decide) _ z

/-! ### Polynomial-time certificate instantiations -/

example :
    ComputableInPolyTime (fun z : List Bool => polyRestrict 3 3 1 5 z) encBits encBits :=
  computableInPolyTime_polyRestrict (.const 3) (.const 3) (.const 1) (.const 5) .id'

example :
    ComputableInPolyTime (fun p : ℕ => evalPolyMod p 1 5 2) encUnary encUnary :=
  computableInPolyTime_evalPolyMod .id' (.const 1) (.const 5) (.const 2)

example :
    ComputableInPolyTime (fun z : List Bool => polyNWGen 3 3 1 4 (fun _ => true) z)
      encBits encBits :=
  computableInPolyTime_polyNWGen (.const 3) (.const 3) (.const 1) (.const 4) (.const true) .id'

end CslibFrontierTests.Computability.Complexity.Classes.BPP.PolyDesignNW

namespace CslibFrontierTests.Computability.Complexity.Classes.BPP.TargetedHSGRefutation

open Cslib.Complexity Filter Turing Turing.MultiTapeTM

/-! ### Concrete class-uniform targeted-HSG, witness-refuter, and non-witness checks -/

/-- The 1-bit distinguisher `D₀ (x, r) = r.headD false` lies in `DTIME (· ^ 1)`, and so does its
negation `D₁ (x, r) = !(r.headD false)`. -/
private theorem mem_DTIME_headD_and_not :
    let D₀ : List Bool × List Bool → Bool := fun p => p.2.headD false
    let D₁ : List Bool × List Bool → Bool := fun p => !(p.2.headD false)
    {q | D₀ q = true} ∈ DTIME (encProd encBits encBits) (· ^ 1) ∧
      {q | D₁ q = true} ∈ DTIME (encProd encBits encBits) (· ^ 1) := by
  intro D₀ D₁
  have hD₀ : {q | D₀ q = true} ∈ DTIME (encProd encBits encBits) (· ^ 1) := by
    refine ⟨1, 1, decidableInTimeAndSpace_iff.2
      ⟨D₀, ⟨0, FirstBitAfterFrameState, inferInstance, firstBitAfterFrameTM, fun q => ?_⟩,
        fun _ => Iff.rfl⟩⟩
    have hrun := firstBitAfterFrameTM_computesInTimeAndSpace q.1 q.2
    have hlen : 2 * (q.1.length + 1) ≤ 1 * (encProd encBits encBits q).length ^ 1 + 1 := by
      simp only [encProd_apply, encBits_apply, List.length_append, length_delimit, pow_one, one_mul]
      omega
    exact ⟨hrun.1, hrun.2.1.mono hlen, hrun.2.2.mono (Nat.zero_le _)⟩
  have hD₁_eq : {q | D₁ q = true} = {q | D₀ q = true}ᶜ := by
    ext q
    simp [D₀, D₁]
  exact ⟨hD₀, hD₁_eq ▸ compl_mem_DTIME hD₀⟩

/-- Class-uniform positive and negative witnesses for `IsTargetedHSG` and `IsFrequentlyTargetedHSG`:
on coin polynomial `Polynomial.C 1` and time exponent `1`, the 2-element generator
`[[true], [false]]` is a valid class-uniform targeted HSG (and hence frequently targeted),
simultaneously hitting both `D₀ (x, r) = r.headD false` and `D₁ (x, r) = !(r.headD false)`,
whereas the singleton generator `[[true]]` hits `D₀` yet fails `IsTargetedHSG` and
`IsFrequentlyTargetedHSG` because it misses `D₁ ∈ DTIME (· ^ 1)` at every length `N`. -/
example :
    let D₀ : List Bool × List Bool → Bool := fun p => p.2.headD false
    let D₁ : List Bool × List Bool → Bool := fun p => !(p.2.headD false)
    IsTargetedHSG (Polynomial.C 1) 1 (fun _ => [[true], [false]]) ∧
      IsFrequentlyTargetedHSG (Polynomial.C 1) 1 (fun _ => [[true], [false]]) ∧
      (∀ x, (∃ r ∈ ([[true], [false]] : List (List Bool)), D₀ (x, r) = true) ∧
        (∃ r ∈ ([[true], [false]] : List (List Bool)), D₁ (x, r) = true)) ∧
      ¬ IsTargetedHSG (Polynomial.C 1) 1 (fun _ => [[true]]) ∧
      ¬ IsFrequentlyTargetedHSG (Polynomial.C 1) 1 (fun _ => [[true]]) := by
  intro D₀ D₁
  have hhit : IsTargetedHSG (Polynomial.C 1) 1 (fun _ => [[true], [false]]) := by
    refine ⟨ComputableInPolyTime.const [[true], [false]], fun _ r hr => by
      rcases List.mem_cons.1 hr with rfl | hr <;> simp_all,
      fun D _ => Filter.Eventually.of_forall fun _ x _ hdens => ?_⟩
    simp only [Polynomial.eval_C, pow_one] at hdens
    have hpos : 0 < acceptCount D x 1 := by omega
    obtain ⟨r, hr⟩ := Finset.card_pos.1 hpos
    have hD : D (x, List.ofFn r) = true := (Finset.mem_filter.1 hr).2
    refine ⟨List.ofFn r, ?_, hD⟩
    cases hb : r 0 <;> simp [List.ofFn_succ, hb]
  have hnot_freq : ¬ IsFrequentlyTargetedHSG (Polynomial.C 1) 1 (fun _ => [[true]]) := by
    rintro ⟨_, _, S, hS_freq, hS_hit⟩
    have hD₁ : {q | D₁ q = true} ∈ DTIME (encProd encBits encBits) (· ^ 1) :=
      mem_DTIME_headD_and_not.2
    obtain ⟨N, hNS, hN⟩ := (hS_freq.and_eventually (hS_hit D₁ hD₁)).exists
    have hacc : acceptCount D₁ (List.replicate N false) 1 = 1 := by
      change acceptCount D₁ [] 1 = 1
      decide
    obtain ⟨r, hr, htrue⟩ := hN hNS (List.replicate N false) List.length_replicate
      (by simp [hacc])
    simp only [List.mem_singleton] at hr
    subst hr
    simp [D₁] at htrue
  refine ⟨hhit, hhit.isFrequentlyTargetedHSG,
    fun _ => ⟨⟨[true], by simp, rfl⟩, ⟨[false], by simp, rfl⟩⟩,
    fun h => hnot_freq h.isFrequentlyTargetedHSG, hnot_freq⟩

/-- On the 1-random-bit predicate `D₀ (x, r) = r.headD false`, outputting `[true]` is a valid
single-witness refuter, whereas outputting `[false]` fails to refute. -/
example :
    let V : List Bool × List Bool → Bool := fun p => p.2.headD false
    IsWitnessRefuter (Polynomial.C 1) V (fun _ => [true]) ∧
      ¬ IsWitnessRefuter (Polynomial.C 1) V (fun _ => [false]) := by
  intro V
  refine ⟨⟨ComputableInPolyTime.const [true], fun _ _ => ⟨by simp, rfl⟩⟩, ?_⟩
  rintro ⟨_, href⟩
  have hacc : acceptCount V [] 1 = 1 := by decide
  obtain ⟨_, hV⟩ := href [] (by simp [hacc])
  simp [V] at hV

end CslibFrontierTests.Computability.Complexity.Classes.BPP.TargetedHSGRefutation
