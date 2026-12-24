/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Computability.Probabilistic.Sampling
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Probabilistic.PPT.Capture

/-!
# Sampling bounded indices in strict polynomial time

Each sampler uses a fixed number of fair bits. `sampleBinaryNat` takes a unary bit width and
returns the sampled value in binary. The bounded-index samplers instead saturate binary decoding
at a computed cap, so both their intermediate states and their unary outputs remain polynomially
bounded. The dyadic range is at most `2 * (bound + 1)`, including zero. No unbounded rejection
loop is used. Public sampler premises use plain deterministic certificates.

The scalar dyadic-size, logarithm, numeric-decoding and modulus helpers used in these proofs
remain legacy-backed. The plain sampler interface does not establish their direct-machine
internalization.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.unary_dyadicSize`: efficient unary range size.
* `Cslib.Probability.isPPTOn_sampleBinaryNat`: uniform sampling with binary output.
* `Turing.MultiTapeTM.ComputableInPolyTime.sampleBinaryNat`: sample a computed bit width.
* `Cslib.Probability.isPPTOn_sampleModNat`: approximately uniform residues, for a computed bit width
  and modulus.
* `Cslib.Probability.computableInPolyTime_natCast_zmod`: reducing a polytime binary natural number
  modulo a fixed `q` into any `ZMod q` encoding.
* `Cslib.Probability.isPPTOn_sampleDyadicIndex`: exact uniform sampling in the dyadic range.
* `Cslib.Probability.isPPTOn_sampleBoundedIndex`: capped sampling with a rejection sentinel.
* `Cslib.Probability.isPPTOn_sampleDyadicCoin`: exact capped dyadic probabilities.

## References

Adapted from Computability/Probabilistic/UniformNat.lean on the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`, using the tidy machine calculus and shared bit folds.
-/

public section

/-- Compute the linearly capped dyadic range from a unary bound in plain polynomial time.
Its exponential expression does not authorize exponential output: the proved linear cap supplies
the implementation. -/
@[fun_prop]
theorem Turing.MultiTapeTM.ComputableInPolyTime.unary_dyadicSize :
    Turing.MultiTapeTM.ComputableInPolyTime Cslib.Probability.dyadicSize
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  change Turing.MultiTapeTM.ComputableInPolyTime (fun n => Cslib.Probability.dyadicSize n)
    Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary
  simp only [Cslib.Probability.dyadicSize_eq_boundedBinaryValue]
  fun_prop

namespace Cslib.Probability

open ProbComp Turing.MultiTapeTM

/-- A unary bit width gives a uniformly strict PPT sampler with binary natural output. -/
theorem isPPTOn_sampleBinaryNat : IsPPTOn encUnary encNat sampleBinaryNat :=
  isPPTOn_sampleList.map ComputableInPolyTime.bitsBinaryValue

/-- An efficiently supplied unary bound gives a strict PPT exact dyadic sampler. -/
@[program_certificate]
theorem isPPTOn_sampleDyadicIndex {α : Type} {input : α ↪ List Bool} {bound : α → ℕ}
    (hbound : ComputableInPolyTime bound input encUnary) :
    IsPPTOn input encUnary (fun a => sampleDyadicIndex (bound a)) := by
  have hlog : ComputableInPolyTime (Nat.log 2) encUnary encUnary :=
    .(ComputableInPolyTime.binary_log_two.comp ComputableInPolyTime.unary_to_binary)
  have hwidth := ComputableInPolyTime.unary_succ.comp
    (hlog.comp hbound)
  have hsample := isPPTOn_sampleList.preprocess hwidth
  have hcap := ComputableInPolyTime.unary_dyadicSize.comp hbound
  have hcallback := ComputableInPolyTime.bitsBoundedBinaryValue.comp
    ((hcap.comp (ComputableInPolyTime.fst input encBits)).prod
      (ComputableInPolyTime.snd input encBits))
  simpa only [sampleDyadicIndex, Function.comp_def] using hsample.map_with hcallback

/-- Efficient unary parameters give a strict PPT coin with the specified dyadic law. -/
@[program_certificate]
theorem isPPTOn_sampleDyadicCoin {α : Type} {input : α ↪ List Bool}
    {bound numerator : α → ℕ}
    (hbound : ComputableInPolyTime bound input encUnary)
    (hnumerator : ComputableInPolyTime numerator input encUnary) :
    IsPPTOn input encBool (fun a => sampleDyadicCoin (bound a) (numerator a)) := by
  have hcallback : ComputableInPolyTime
      (fun p : α × ℕ => decide (p.2 < numerator p.1)) (encProd input encUnary) encBool := by
    exact ComputableInPolyTime.unary_lt.comp
      ((ComputableInPolyTime.snd input encUnary).prod
        (hnumerator.comp (ComputableInPolyTime.fst input encUnary)))
  simpa only [sampleDyadicCoin, bind_pure_comp] using
    (isPPTOn_sampleDyadicIndex hbound).map_with hcallback

/-- An efficiently supplied unary bound gives a strict PPT capped index sampler. -/
@[program_certificate]
theorem isPPTOn_sampleBoundedIndex {α : Type} {input : α ↪ List Bool} {bound : α → ℕ}
    (hbound : ComputableInPolyTime bound input encUnary) :
    IsPPTOn input encUnary (fun a => sampleBoundedIndex (bound a)) := by
  have hlog : ComputableInPolyTime (Nat.log 2) encUnary encUnary :=
    .(ComputableInPolyTime.binary_log_two.comp ComputableInPolyTime.unary_to_binary)
  have hwidth := ComputableInPolyTime.unary_succ.comp
    (hlog.comp hbound)
  have hsample := isPPTOn_sampleList.preprocess hwidth
  have hcallback := ComputableInPolyTime.bitsBoundedBinaryValue.comp
    ((hbound.comp (ComputableInPolyTime.fst input encBits)).prod
      (ComputableInPolyTime.snd input encBits))
  simpa only [sampleBoundedIndex, Function.comp_def] using hsample.map_with hcallback

end Cslib.Probability

/-- Sample a binary natural using an efficiently computed unary bit width. -/
@[fun_prop]
theorem Turing.MultiTapeTM.ComputableInPolyTime.sampleBinaryNat {α : Type}
    {input : α ↪ List Bool} {width : α → ℕ}
    (hwidth : ComputableInPolyTime width input encUnary) :
    Cslib.Probability.IsPPTOn input encNat
      (fun a => Cslib.ProbComp.sampleBinaryNat (width a)) :=
  Cslib.Probability.isPPTOn_sampleBinaryNat.preprocess hwidth

namespace Cslib.Probability

open ProbComp Turing.MultiTapeTM

/-- Approximately uniform residues: reducing a computed number of fair bits modulo a computed
modulus is uniformly strict PPT, with binary output. -/
theorem isPPTOn_sampleModNat {α : Type} {input : α ↪ List Bool} {width modulus : α → ℕ}
    (hwidth : ComputableInPolyTime width input encUnary)
    (hmodulus : ComputableInPolyTime modulus input encNat) :
    IsPPTOn input encNat (fun a => sampleModNat (width a) (modulus a)) := by
  unfold sampleModNat
  exact (ComputableInPolyTime.sampleBinaryNat hwidth).map_with
    (ComputableInPolyTime.binary_mod' (by fun_prop) (by fun_prop))

/-- Reducing a polynomial-time binary natural number modulo a fixed modulus `q` and encoding in
`encZ` is computable in polynomial time (binary division modulo `q`, then finite lookup on
`Fin q`). -/
@[fun_prop] theorem computableInPolyTime_natCast_zmod {α : Type} {encIn : α ↪ List Bool}
    {q : ℕ} [NeZero q] (encZ : ZMod q ↪ List Bool) {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun a => (f a : ZMod q)) encIn encZ := by
  let encFinNat : Fin q ↪ List Bool :=
    ⟨fun i => encNat i.val, fun _ _ h => Fin.ext (encNat.injective h)⟩
  have hmodNat : ComputableInPolyTime (fun a => f a % q) encIn encNat :=
    ComputableInPolyTime.binary_mod' hf (ComputableInPolyTime.const q)
  have hmodFin : ComputableInPolyTime
      (fun a => (⟨f a % q, Nat.mod_lt (f a) (NeZero.pos q)⟩ : Fin q)) encIn encFinNat :=
    ⟨hmodNat.exists_bounds⟩
  have hcast : ComputableInPolyTime (fun i : Fin q => (i.val : ZMod q)) encFinNat encZ :=
    ComputableInPolyTime.of_finite _
  have hcomp := hcast.comp hmodFin
  have heq : (fun a => (f a : ZMod q)) =
      (fun i : Fin q => (i.val : ZMod q)) ∘
        fun a => (⟨f a % q, Nat.mod_lt (f a) (NeZero.pos q)⟩ : Fin q) :=
    funext fun a => (ZMod.natCast_mod (f a) q).symm
  rwa [heq]

end Cslib.Probability
