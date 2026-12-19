/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Signature.Scheme

/-!
# Hash-and-Sign Signature Scheme Adapter

Pre-composes any target-space `Cslib.Crypto.Signature.Scheme PK SK Target Sig` with a
deterministic hash or tag map `H : M → Target` to produce a `Signature.Scheme PK SK M Sig`,
preserving `Scheme.Correct`.

## Main definitions

* `Cslib.Crypto.Signature.hashAndSignScheme`: pre-composition of a target-space signature scheme
  with a deterministic hash or tag map `H : M → Target`.

## Main results

* `Cslib.Crypto.Signature.hashAndSignScheme_correct`: `hashAndSignScheme` preserves
  `Signature.Scheme.Correct`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 13.1.
-/

public section

namespace Cslib.Crypto.Signature

open Cslib.Probability

/-- Pre-compose any target-space `Signature.Scheme` with a deterministic hash/tag function
`H : M → Target` to obtain a hash-and-sign `Signature.Scheme` on `M`. -/
@[expose] def hashAndSignScheme {PK SK M Target Sig : Type}
    (H : M → Target) (raw : Scheme PK SK Target Sig) :
    Scheme PK SK M Sig where
  keyGen := raw.keyGen
  sign sk m := raw.sign sk (H m)
  verify pk m sig := raw.verify pk (H m) sig

/-- `hashAndSignScheme` preserves `Signature.Scheme.Correct`. -/
theorem hashAndSignScheme_correct {PK SK M Target Sig : Type}
    (H : M → Target) {raw : Scheme PK SK Target Sig} (h : raw.Correct) :
    (hashAndSignScheme H raw).Correct :=
  fun keys hkeys m σ hσ => h keys hkeys (H m) σ hσ

/-! ### Non-vacuity and boundary witness -/

private example :
    let okScheme : Scheme Unit Unit Bool Unit :=
      ⟨pure ((), ()), fun _ _ => pure (), fun _ _ _ => true⟩
    let badScheme : Scheme Unit Unit Bool Unit :=
      ⟨pure ((), ()), fun _ _ => pure (), fun _ _ _ => false⟩
    (hashAndSignScheme (fun n : ℕ => decide (n = 0)) okScheme).Correct ∧
    ¬ (hashAndSignScheme (fun n : ℕ => decide (n = 0)) badScheme).Correct := by
  intro okScheme badScheme
  refine ⟨hashAndSignScheme_correct _ fun _ _ _ _ _ => rfl, fun h => ?_⟩
  have hbad := h ((), ()) (by simp only [hashAndSignScheme, badScheme, ProbComp.eval_pure,
    PMF.support_pure, Set.mem_singleton_iff]) 0 () (by simp only [hashAndSignScheme, badScheme,
    ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff])
  simp only [hashAndSignScheme, badScheme, Bool.false_eq_true] at hbad

end Cslib.Crypto.Signature
