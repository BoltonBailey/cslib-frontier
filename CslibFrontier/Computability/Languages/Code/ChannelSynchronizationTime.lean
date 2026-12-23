/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelSynchronization

/-!
# Remark 4.1 over channels that depend on time

[JurgensenKonstantinidis1997, Remark 4.1, p. 538] states that, under the hypotheses of
Definition 4.4, a right `(γ, *)`-decodable code makes `(x)(w')` `γ`-admissible for `(u)(w)`.
The module ChannelSynchronization proves this for channels that ignore the times of instances
(`Channel.IsRightDecodable.isAdmissibleFor`). This file shows that the hypothesis on times
cannot simply be dropped: stationarity, acceptance of every input, `𝒫₀` and `𝒫₃` do not
suffice.

The channel `Channel.delayedOn z` outputs every input unchanged at its own time and, when the
input is `z`, also one time unit late. Over `Bool` with `z = 0^{d+2}`, the code `{0}` is
`(γ, *)`-correcting and right `(γ, *)`-decodable with every delay. With delay `d`, `v = 0^d`
and `u = u' = x = 0`, `y = 0^d`, `w = w' = 0^{d+1}`, all finite-word and admissibility premises
of `Channel.IsRightDecodable.isAdmissibleFor` hold, with `Channel.IgnoresTime` omitted. But
`0^{d+2}` may be received one time unit late for the input `0 · 0^{d+1}`, and then `(0)(0^{d+1})`
is not admissible, since a single `0` is never delayed. The source's Definition 4.4 takes
`d ∈ ℕ`, the positive integers (p. 516); `Channel.IsRightDecodable` also admits `d = 0`, and the
counterexample covers every `d`.

This channel violates `𝒫₁` and `𝒫₂`, two of the P-channel conditions that the source assumes
throughout §4, so the hypotheses of the printed Remark 4.1 are not met, and this file does not
refute Remark 4.1 for P-channels; whether the remark holds for P-channels whose relation depends on
time remains open here.

## Main definitions

* `Channel.delayedOn z`: identical transmission, and transmission of `z` one time unit late.

## Main results

* `Channel.exists_not_isAdmissibleFor_of_isRightDecodable`: for every delay `d`, a stationary
  channel that accepts every input and satisfies `𝒫₀` and `𝒫₃`, a `(γ, *)`-correcting code that
  is right `(γ, *)`-decodable with every delay, and data at delay `d` satisfying the premises of
  `Channel.IsRightDecodable.isAdmissibleFor` other than `Channel.IgnoresTime`, for which its
  conclusion fails.
* `Channel.not_hasAdmissibleFactorizations_delayedOn`,
  `Channel.not_isContextIndependent_delayedOn`: the channel violates `𝒫₁` and `𝒫₂`.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §4.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory

namespace Channel

variable {α : Type*}

/-- The channel that outputs every input unchanged at the time it was sent and, when the input
is `z`, also unchanged one time unit later. -/
def delayedOn (z : List α) : Channel α := fun y' y =>
  y'.schema = y.schema ∧ (y'.pos = y.pos ∨ (y'.pos = y.pos + 1 ∧ y.schema = .fin z))

theorem delayedOn_atTime_iff {z : List α} {y y' : WordSchema α} {n n' : ℤ} :
    delayedOn z (y'.atTime n') (y.atTime n) ↔
      y' = y ∧ (y = .fin [] ∨ n' = n ∨ (n' = n + 1 ∧ y = .fin z)) := by
  rcases y with ((_ | ⟨a, w⟩) | s) <;> rcases y' with ((_ | ⟨b, w'⟩) | s') <;>
    simp [delayedOn, WordSchema.atTime]

@[simp]
theorem outputs_delayedOn (z : List α) (y : WordSchema α) : (delayedOn z).outputs y = {y} := by
  ext y'
  refine ⟨fun ⟨n, n', h⟩ => (delayedOn_atTime_iff.mp h).1, fun h => ⟨0, 0, ?_⟩⟩
  exact delayedOn_atTime_iff.mpr ⟨h, .inr (.inl rfl)⟩

theorem isStationary_delayedOn (z : List α) : (delayedOn z).IsStationary := by
  intro y y' n n'
  simp only [delayedOn_atTime_iff]
  grind

theorem preservesFiniteness_delayedOn (z : List α) : (delayedOn z).PreservesFiniteness := by
  intro y y' h
  simp_all

theorem emptyToEmpty_delayedOn (z : List α) : (delayedOn z).EmptyToEmpty :=
  fun _ _ => delayedOn_atTime_iff.mpr ⟨rfl, .inl rfl⟩

theorem isCorrecting_delayedOn_iff {z : List α} {K : Set (List α)} :
    (delayedOn z).IsCorrecting K ↔ IsUniquelyDecodable K := by
  simp [IsCorrecting]

/-- `delayedOn (a :: t)` with `t ≠ λ` violates `𝒫₁`: the output `a t` received one time unit
late for the input `a t` has no factorization that is admissible for `(a)(t)`, as `a` alone is
never delayed. -/
theorem not_hasAdmissibleFactorizations_delayedOn [Inhabited α] {a : α} {t : List α}
    (ht : t ≠ []) : ¬(delayedOn (a :: t)).HasAdmissibleFactorizations := by
  intro h
  obtain ⟨φ', -, -, -, hb⟩ := h (.fin (a :: t)) (.fin (a :: t)) (by simp) {[a], t}
    (by simp [Ne.symm ht]) (.fin [[a], t]) (by simp [WordSchema.Forall]) (by simp)
    (by simp [WordSchema.flatten])
  have := hb 0 1 (delayedOn_atTime_iff.mpr ⟨rfl, .inr (.inr ⟨rfl, rfl⟩)⟩) 0 (some 1)
    ⟨Nat.one_pos, by simp⟩
  simp [WordSchema.segment, WordSchema.flatten, delayedOn_atTime_iff, ht] at this

/-- Every `delayedOn z` violates `𝒫₂`: with `𝒫₃`, it would transmit the nonempty word `z b` one
time unit late (`IsContextIndependent.atTime_self`), but only `z` may be delayed. -/
theorem not_isContextIndependent_delayedOn [Nonempty α] (z : List α) :
    ¬(delayedOn z).IsContextIndependent := by
  intro h
  have := h.atTime_self (emptyToEmpty_delayedOn z) (.fin (z ++ [Classical.arbitrary α])) 0 1
  simp [delayedOn_atTime_iff] at this

/-- Over every `delayedOn z`, the code `{0}` is right `(γ, *)`-decodable with every delay. -/
theorem isRightDecodable_delayedOn (z : List Bool) (d : ℕ) :
    (delayedOn z).IsRightDecodable {[false]} d := by
  intro w _ w' x y u hu u' hu' v _ _ hxw _ hA
  obtain rfl : u = [false] := hu
  obtain rfl : u' = [false] := hu'
  have hx : WordSchema.fin x ∈ (delayedOn z).outputs (.fin [false]) := by
    simpa using hA.mem_outputs_segment (s := 0) Nat.one_pos (by simp)
  obtain rfl : x = [false] := by simpa using hx
  refine ⟨rfl, ?_⟩
  simpa using hxw

/-- **Remark 4.1 needs more than stationarity, `𝒫₀` and `𝒫₃`.** For every delay `d` there are a
stationary channel `γ` over `Bool` that accepts every input and satisfies `𝒫₀` and `𝒫₃`, a
`(γ, *)`-correcting code `K` that is right `(γ, *)`-decodable with every delay, and data with
delay `d` satisfying all finite-word and admissibility premises of
`IsRightDecodable.isAdmissibleFor` except `IgnoresTime`, for which `(x)(w')` is not
`γ`-admissible for `(u)(w)` (cf. [JurgensenKonstantinidis1997, Remark 4.1, p. 538]). The
source's Definition 4.4 takes `d ∈ ℕ`, the positive integers (p. 516), so every positive delay is
covered; `d = 0` is included as well.

The channel is `delayedOn 0^{d+2}`, which violates `𝒫₁` and `𝒫₂`
(`not_hasAdmissibleFactorizations_delayedOn`, `not_isContextIndependent_delayedOn`), so it is
not a P-channel, and this does not refute Remark 4.1 for P-channels. The code is `{0}`, with
`v = 0^d` (as `d` codewords), `u = u' = x = 0`, `y = 0^d` and `w = w' = 0^{d+1}`. -/
theorem exists_not_isAdmissibleFor_of_isRightDecodable (d : ℕ) :
    ∃ γ : Channel Bool, γ.IsStationary ∧ (∀ i, ∃ i', γ i' i) ∧ γ.PreservesFiniteness ∧
      γ.EmptyToEmpty ∧ ∃ K : Set (List Bool), γ.IsCorrecting K ∧
        (∀ d', γ.IsRightDecodable K d') ∧
        ∃ (w w' x y u u' : List Bool) (v : List (List Bool)), .fin w ∈ finMessages K ∧
          u ∈ K ∧ u' ∈ K ∧ v.length = d ∧ (∀ z ∈ v, z ∈ K) ∧
            .fin (x ++ w') ∈ γ.outputs (.fin (u' ++ w)) ∧ y <+: w' ∧
              γ.IsAdmissibleFor [x, y] [u, v.flatten] ∧ ¬γ.IsAdmissibleFor [x, w'] [u, w] := by
  refine ⟨delayedOn (false :: (List.replicate d false ++ [false])), isStationary_delayedOn _,
    fun i => ⟨i, rfl, .inl rfl⟩, preservesFiniteness_delayedOn _, emptyToEmpty_delayedOn _,
    {[false]}, isCorrecting_delayedOn_iff.mpr (IsUniquelyDecodable.singleton (by decide)),
    isRightDecodable_delayedOn _, List.replicate d false ++ [false],
    List.replicate d false ++ [false], [false], List.replicate d false, [false], [false],
    List.replicate d [false], ⟨List.replicate d [false] ++ [[false]], ?_, by simp⟩,
    rfl, rfl, by simp, fun z hz => List.eq_of_mem_replicate hz, by simp, List.prefix_append _ _,
    ⟨by simp, rfl, fun n n' h _ _ _ => ?_⟩, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact List.eq_of_mem_replicate hc
    · exact List.mem_singleton.mp hc
  · obtain rfl : n' = n := by simpa [delayedOn_atTime_iff] using h
    exact delayedOn_atTime_iff.mpr ⟨by simp, .inr (.inl rfl)⟩
  · rintro ⟨-, -, hb⟩
    have := hb 0 1 (delayedOn_atTime_iff.mpr ⟨rfl, .inr (.inr ⟨rfl, by simp⟩)⟩) 0 (some 1)
      ⟨Nat.one_pos, by simp⟩
    simp [WordSchema.segment, WordSchema.flatten, delayedOn_atTime_iff] at this

end Channel

end Cslib.Language
