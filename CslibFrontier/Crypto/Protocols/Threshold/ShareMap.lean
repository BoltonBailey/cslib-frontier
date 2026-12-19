/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Lattice.Basic

/-!
# Partial share maps

Threshold decryption and threshold signatures use the same representation of a submission.
`submittedParties` gives its domain and `restrictShares` keeps just one coalition's entries.
-/

public section

namespace Cslib.Crypto.Protocols.Threshold

variable {Party Share : Type}

/-- Parties whose entry in `shares` is `some _`. -/
@[expose] def submittedParties [Fintype Party]
    (shares : Party → Option Share) : Finset Party :=
  Finset.univ.filter fun i => (shares i).isSome

@[simp] theorem mem_submittedParties [Fintype Party]
    (shares : Party → Option Share) (i : Party) :
    i ∈ submittedParties shares ↔ (shares i).isSome := by
  simp [submittedParties]

/-- Restrict a partial share map `shares` to the subset `J`. -/
@[expose] def restrictShares [DecidableEq Party] (J : Finset Party)
    (shares : Party → Option Share) : Party → Option Share :=
  fun i => if i ∈ J then shares i else none

@[simp] theorem restrictShares_apply_mem [DecidableEq Party] {J : Finset Party}
    {shares : Party → Option Share} {i : Party} (hi : i ∈ J) :
    restrictShares J shares i = shares i := by
  simp [restrictShares, hi]

@[simp] theorem restrictShares_apply_not_mem [DecidableEq Party] {J : Finset Party}
    {shares : Party → Option Share} {i : Party} (hi : i ∉ J) :
    restrictShares J shares i = none := by
  simp [restrictShares, hi]

@[simp] theorem restrictShares_univ [Fintype Party] [DecidableEq Party]
    (shares : Party → Option Share) :
    restrictShares (Finset.univ : Finset Party) shares = shares := by
  ext i
  simp [restrictShares]

@[simp] theorem submittedParties_restrictShares [Fintype Party] [DecidableEq Party]
    (J : Finset Party) (shares : Party → Option Share) :
    submittedParties (restrictShares J shares) = submittedParties shares ∩ J := by
  ext i
  by_cases hi : i ∈ J <;> simp [hi]

end Cslib.Crypto.Protocols.Threshold
