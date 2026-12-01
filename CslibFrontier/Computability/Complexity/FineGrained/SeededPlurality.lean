/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.AcceptCount
public import CslibFrontier.Computability.Complexity.Classes.RepeatedTrials
public import CslibFrontier.Computability.Complexity.FineGrained.PowerTime
public import CslibFrontier.Languages.Probabilistic.Plurality
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Complexity.AcceptCount.Majority
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.PolyTime.Plurality

/-!
# Multitape amplification of seeded outputs by plurality

## Main results

* `Cslib.Complexity.computableInO_amplifySeededPlurality` bounds the verifier clock and error
  count of exact-output amplification. The length bound charges framing for every output.
* `Cslib.Complexity.computableInPowerExpTime_amplifySeededPlurality` preserves the
  exponent power when the input, setup clocks, and per-run time fit the rounded budget.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- Take the plurality of `2 * r a` independent runs, with the original seed width `ℓ a`.
The verifier clock charges the encoded output length of each run using its time bound `R a`.
The time certificate covers any supplied tape, and the error bound is for a uniform tape of the
prescribed total width. -/
theorem computableInO_amplifySeededPlurality {α β : Type} [DecidableEq β]
    {enc : α ↪ List Bool} {encOut : β ↪ List Bool}
    {ℓ r : α → ℕ} {V : α × List Bool → β} {Tv Sv Ttr Str Tw Sw : α × List Bool → ℕ}
    {R : α → ℕ} (fallback : β)
    (hV : ComputableInO V (encPair enc encBits) encOut Tv Sv)
    (htr : ComputableInO (fun p => 2 * r p.1) (encPair enc encBits) encUnary Ttr Str)
    (hw : ComputableInO (fun p => ℓ p.1) (encPair enc encBits) encUnary Tw Sw)
    (hR : ∀ a w, w.length = ℓ a → Tv (a, w) ≤ R a) :
    let amplified (p : α × List Bool) :=
      Cslib.ProbComp.plurality fallback (repeatVotes (2 * r p.1) (ℓ p.1) V p)
    ∃ c d e S,
      let outputBits (p : α × List Bool) := (2 * r p.1) * (2 * (c * (R p.1 + 1)) + 1)
      ComputableInO amplified (encPair enc encBits) encOut
        (fun p => (2 * r p.1 + 1) *
          (((encPair enc encBits p).length + Ttr p + Tw p + 1) ^ d + outputBits p + R p.1) +
          (outputBits p + 1) ^ e) S ∧
      ∀ a truth {ε : ℝ}, 0 ≤ ε → ε < 1 / 2 →
        (acceptCount (fun p => V p != truth) a (ℓ a) : ℝ) ≤ ε * (2 : ℝ) ^ ℓ a →
        (acceptCount (fun p => amplified p != truth) a ((2 * r a) * ℓ a) : ℝ) ≤
          (4 * ε * (1 - ε)) ^ r a * (2 : ℝ) ^ ((2 * r a) * ℓ a) := by
  obtain ⟨c, hlen⟩ := hV.length_le_time
  obtain ⟨d, _, houtputs⟩ := computableInO_repeatOutputs hV htr hw (fun p w => hR p.1 w)
  obtain ⟨e, _, hselect⟩ := (ComputableInPolyTime.plurality encOut fallback).exists_degree
  have hcert := hselect.inO.comp houtputs
  refine ⟨c, d, e, _, hcert.mono_time 1 (fun p => ?_), ?_⟩
  · let votes := repeatVotes (2 * r p.1) (ℓ p.1) V p
    have hbits : (encList encOut votes).length ≤ (2 * r p.1) * (2 * (c * (R p.1 + 1)) + 1) := by
      rw [← length_repeatVotes (2 * r p.1) (ℓ p.1) V p]
      apply length_encList_le
      intro x hx
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hx
      exact (hlen (p.1, row)).trans
        (Nat.mul_le_mul_left c (Nat.add_le_add_right
          (hR p.1 row (Cslib.BitString.length_of_mem_listRows hrow)) 1))
    let setup := ((encPair enc encBits p).length + Ttr p + Tw p + 1) ^ d
    have hrun := Nat.mul_le_mul_left (2 * r p.1 + 1)
      (Nat.add_le_add_right (Nat.add_le_add_left hbits setup) (R p.1))
    have hpost := Nat.pow_le_pow_left (Nat.add_le_add_right hbits 1) e
    simp only [Nat.one_mul]
    exact (Nat.add_le_add hrun hpost).trans (Nat.le_succ _)
  · intro a truth ε hε0 hε1 herr
    exact acceptCount_plurality_ne_le V a (ℓ a) (r a) fallback truth hε0 hε1 herr

/-- Plurality amplification keeps the power `q` if the framed input length, the two
setup clocks, and the original verifier's clock on legal seed blocks are polynomial in the
rounded power-exponential budget. The collection and selection clock holds on every supplied
tape, while the error bound uses a uniform tape of the prescribed width. -/
theorem computableInPowerExpTime_amplifySeededPlurality {α β : Type} [DecidableEq β]
    {enc : α ↪ List Bool} {encOut : β ↪ List Bool} {μ : α → ℕ} {q : ℝ} {C E : ℕ}
    {ℓ r : α → ℕ} {V : α × List Bool → β} {Tv Sv Ttr Str Tw Sw : α × List Bool → ℕ}
    {R : α → ℕ} (fallback : β)
    (hV : ComputableInO V (encPair enc encBits) encOut Tv Sv)
    (htr : ComputableInO (fun p => 2 * r p.1) (encPair enc encBits) encUnary Ttr Str)
    (hw : ComputableInO (fun p => ℓ p.1) (encPair enc encBits) encUnary Tw Sw)
    (hR : ∀ a w, w.length = ℓ a → Tv (a, w) ≤ R a)
    (hbudget : PolyBounded (fun p : α × List Bool =>
        ⌈(2 : ℝ) ^ (C * (μ p.1 + 1 : ℝ) ^ q) * ((encPair enc encBits p).length + 1 : ℝ) ^ E⌉₊)
      (fun p => (encPair enc encBits p).length + Ttr p + Tw p + R p.1)) :
    let amplified (p : α × List Bool) :=
      Cslib.ProbComp.plurality fallback (repeatVotes (2 * r p.1) (ℓ p.1) V p)
    ComputableInPowerExpTime amplified (encPair enc encBits) encOut (μ ∘ Prod.fst) q ∧
      ∀ a truth {ε : ℝ}, 0 ≤ ε → ε < 1 / 2 →
        (acceptCount (fun p => V p != truth) a (ℓ a) : ℝ) ≤ ε * (2 : ℝ) ^ ℓ a →
        (acceptCount (fun p => amplified p != truth) a ((2 * r a) * ℓ a) : ℝ) ≤
          (4 * ε * (1 - ε)) ^ r a * (2 : ℝ) ^ ((2 * r a) * ℓ a) := by
  obtain ⟨c, d, e, _, hverify, herror⟩ :=
    computableInO_amplifySeededPlurality fallback hV htr hw hR
  refine ⟨ComputableInPowerExpTime.of_polyBounded_time (C := C) (e := E) hverify ?_, herror⟩
  let budget (p : α × List Bool) :=
    ⌈(2 : ℝ) ^ (C * (μ p.1 + 1 : ℝ) ^ q) * ((encPair enc encBits p).length + 1 : ℝ) ^ E⌉₊
  have hsetup : PolyBounded budget (fun p => (encPair enc encBits p).length + Ttr p + Tw p + 1) :=
    (hbudget.add (.const 1)).mono fun p => by omega
  have hTtr : PolyBounded budget Ttr := hbudget.mono fun p => by omega
  have hrun : PolyBounded budget (R ∘ Prod.fst) :=
    hbudget.mono fun p => Nat.le_add_left _ _
  obtain ⟨k, hlen⟩ := htr.length_le_time
  have htrials : PolyBounded budget (fun p => 2 * r p.1) :=
    ((PolyBounded.const k).mul (hTtr.add (.const 1))).mono fun p => by
      simpa only [encUnary_apply, List.length_replicate] using hlen p
  have hframe := ((PolyBounded.const 2).mul ((PolyBounded.const c).mul
    (hrun.add (.const 1)))).add (.const 1)
  have hbits := htrials.mul hframe
  exact ((htrials.add (.const 1)).mul (((hsetup.pow d).add hbits).add hrun)).add
    ((hbits.add (.const 1)).pow e)

end Cslib.Complexity
