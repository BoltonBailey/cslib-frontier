/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SublinearPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators

/-!
# Evaluating functions that depend only on a bounded suffix prefix

If `f : α × List Bool → β` is computable in polynomial time on `encPair encA encBits`,
`cap : α → ℕ` is unary polynomial-time on `encA`, and `f (a, raw) = f (a, raw.take (cap a + 1))`
for all `a` and `raw`, then `f` is computed by a single deterministic multi-tape Turing machine
whose worst-case time and space on `(a, raw)` are bounded by polynomials in `(encA a).length`
alone, completely independent of `raw.length`.

This eliminates arbitrary raw-input length dependence for bounded-length verifiers (for example,
cryptographic verifiers that reject oversized prover strings before parsing them).

The machine is the composition of `f` with the projections of
`Turing.MultiTapeTM.ComputableInO.fstAfterFrame` and
`Turing.MultiTapeTM.ComputableInO.takeAfterFrame`.

## Main results

* `Turing.MultiTapeTM.computableInTimeAndSpace_boundedPrefix`: the statement above.
-/

public section

namespace Turing.MultiTapeTM

open Cslib

/-- Any polynomial-time function `f : α × List Bool → β` whose value on `(a, raw)` depends only on
`raw.take (cap a + 1)` — where `cap : α → ℕ` is unary polynomial-time — can be computed by one
multi-tape Turing machine whose worst-case time and space on `(a, raw)` are bounded by polynomials
in `(encA a).length` alone, independent of `raw.length`. -/
theorem computableInTimeAndSpace_boundedPrefix
    {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {cap : α → ℕ} {f : α × List Bool → β}
    (hcap : ComputableInPolyTime cap encA encUnary)
    (hf : ComputableInPolyTime f (encPair encA encBits) encB)
    (hagree : ∀ a (raw : List Bool), f (a, raw) = f (a, raw.take (cap a + 1))) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State)
      (t s : ℕ → ℕ),
      PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
      tm.ComputesFunInTimeAndSpace (encPair encA encBits) encB f
        (fun p => t (encA p.1).length) (fun p => s (encA p.1).length) := by
  have hcap' := ComputableInPolyTime.unary_add' hcap (ComputableInPolyTime.const 1)
  obtain ⟨Tc, Sc, hTc, hSc, hc⟩ := hcap'.exists_computableInO
  obtain ⟨Tf, Sf, hTf, hSf, hv⟩ := hf.exists_computableInO
  obtain ⟨c, ⟨k, State, hfin, tm, htm⟩, -⟩ :=
    hv.comp ((ComputableInO.fstAfterFrame encA encBits).prod (ComputableInO.takeAfterFrame hc))
  let size (p : α × List Bool) := (encA p.1).length
  have hsize : PolyBounded size size := .self
  have hN : PolyBounded size fun p => cap p.1 + 1 := by
    simpa using hcap'.polyBounded_length.comp (g := Prod.fst) hsize
  have hmid : PolyBounded size fun p =>
      (encPair encA encBits (p.1, p.2.take (cap p.1 + 1))).length :=
    ((hsize.add hsize).add (hN.add (.const 1))).mono fun p => by
      have := List.length_take_le (cap p.1 + 1) p.2
      simp only [size, length_encPair, encBits_apply]
      omega
  obtain ⟨t, ht, htle⟩ := ((PolyBounded.const c).mul (((hsize.add (hsize.add
    (hTc.comp (g := Prod.fst) hsize))).add (hTf.comp hmid)).add (.const 1)))
  obtain ⟨s, hs, hsle⟩ := ((PolyBounded.const c).mul (((hsize.add (hsize.add
    (hSc.comp (g := Prod.fst) hsize))).add (hSf.comp hmid)).add (.const 1)))
  refine ⟨k, State, hfin, tm, t, s, ht, hs, fun p => ?_⟩
  have h := htm p
  simp only [Function.comp_apply, ← hagree] at h
  exact ⟨h.1, h.2.1.mono (htle p), h.2.2.mono (hsle p)⟩

end Turing.MultiTapeTM
