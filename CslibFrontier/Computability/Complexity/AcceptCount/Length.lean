/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.AcceptCount

/-!
# Verifiers that agree on the certificates of one length

Two verifiers that give the same answer on every certificate of length `n`, for instances `a` and
`b`, accept as many of the certificates of length `n`
(`Cslib.Complexity.acceptCount_congr_of_length`). It is the form of locality that the counting
classes with an oracle use: the answers of the verifiers on longer certificates do not matter.
-/

public section

namespace Cslib.Complexity

variable {α β : Type*}

/-- Verifiers that agree on the certificates of length `n` accept as many of them. -/
theorem acceptCount_congr_of_length {V : α × List Bool → Bool} {W : β × List Bool → Bool}
    {a : α} {b : β} {n : ℕ}
    (h : ∀ w : List Bool, w.length = n → V (a, w) = W (b, w)) :
    acceptCount V a n = acceptCount W b n := by
  simp only [acceptCount]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h (List.ofFn w) List.length_ofFn]

end Cslib.Complexity
