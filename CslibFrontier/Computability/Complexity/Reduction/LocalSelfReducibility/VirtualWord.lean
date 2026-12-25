/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Reduction.LocalSelfReducibility
public import CslibFrontier.Computability.Machines.ReadMachine.VirtualWord

/-!
# Native access to local self-reduction queries

Definitions 3.1-3.2 of [GlasserNguyenReitwiessnerSelmanWitek2013], expanded ECCC TR13-047,
printed page 6, fix the original prefix before the last $\lceil\log_2 n\rceil$ bits.
`localQueryAccessData` packages the cut position, stored suffix, and query address as
`Turing.VirtualWord.Data`; `LocalSelfReductionQuery.access_output` connects exact word
reconstruction to the fixed-data one-bit accessor `Turing.VirtualWord.machine`, whose state stores
the suffix rather than the reconstructed query word; `LocalSelfReductionQuery.access_state_bound`
supplies a uniform logarithmic storage bound.

Because `Turing.VirtualWord.machine d` fixes the stored data `d` inside the machine control, this
module provides only the data packaging, exact output/length identities, and state-size bound. For
the uniform single-machine logspace certificate over runtime parameters, use
`CslibFrontier.Computability.Complexity.Reduction.LocalSelfReducibility.RuntimeAccess`
(`LocalSelfReductionQuery.runtime_admissible`, `LocalSelfReductionQuery.runtime_output`) together
with `Turing.VirtualWord.Runtime.access_inOriginalLogSpace`. Live evaluation, frame generation,
and the Lemma 3.3 logspace autoreducibility transfer are proved in `RuntimeEvaluator`,
`RuntimeGenerate`, and
`CslibFrontier.Computability.Complexity.Reduction.LocalSelfReducibility.Transfer`.
-/

public section

namespace Cslib.Complexity

open Turing

/-- Data stored for one address of a local query. No reconstructed word is stored. -/
@[expose] def localQueryAccessData (n : ℕ) (suffix : List Bool) (i : ℕ) : VirtualWord.Data :=
  ⟨n - Nat.clog 2 n, suffix, i⟩

/-- The native accessor emits the exact query bit, including its false out-of-range default. -/
theorem LocalSelfReductionQuery.access_output {x y : List Bool}
    (h : LocalSelfReductionQuery x y) (i : ℕ) :
    (VirtualWord.machine (localQueryAccessData x.length
      (y.drop (x.length - Nat.clog 2 x.length)) i)).output x 1 = [y.getD i false] := by
  rw [VirtualWord.output_one]
  have hr := VirtualWord.answer_eq_getD x (x.length - Nat.clog 2 x.length)
    (y.drop (x.length - Nat.clog 2 x.length)) i (Nat.sub_le _ _)
  unfold VirtualWord.word at hr
  rw [← h.reconstruct] at hr
  exact congrArg (fun b => [b]) hr

/-- The exact reconstructed length is the original encoded length. -/
theorem LocalSelfReductionQuery.access_length {x y : List Bool}
    (h : LocalSelfReductionQuery x y) :
    (VirtualWord.word x (x.length - Nat.clog 2 x.length)
      (y.drop (x.length - Nat.clog 2 x.length))).length = x.length := by
  unfold VirtualWord.word
  rw [← h.reconstruct]
  exact h.1

/-- Both the initial and halted states have logarithmic storage. The prefix is excluded. -/
theorem LocalSelfReductionQuery.access_state_bound {x y : List Bool}
    (h : LocalSelfReductionQuery x y) {i : ℕ} (hi : i ≤ x.length) (halt : Bool) :
    (VirtualWord.encState ⟨localQueryAccessData x.length
      (y.drop (x.length - Nat.clog 2 x.length)) i, halt⟩).length ≤
      16 * (Nat.log2 x.length + 1) :=
  VirtualWord.length_encState_le_log halt (Nat.sub_le _ _) hi h.suffix_length

end Cslib.Complexity
