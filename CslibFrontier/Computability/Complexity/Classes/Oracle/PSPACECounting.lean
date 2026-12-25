/-
Copyright (c) 2026 Samuel Schlesinger, Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.PSPACE
public import CslibFrontier.Computability.Complexity.Classes.PP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.SharpP.Lowness
import CslibFrontier.Computability.Complexity.Classes.Oracle.PSPACECounting.Counting
import CslibFrontier.Computability.Complexity.Classes.Oracle.PSPACECounting.Transitivity
import CslibFrontier.Tactic.PolyTime

/-!
# Relativized counting classes inside `PSPACE^A`

Library formulations over the oracle Turing machine setup of [AroraBarak09, Section 3.4]: whenever
an oracle language `B` lies in `PSPACE^A` (`B ∈ PSPACEWithOracle A encBits`), deterministic
polynomial space, majority polynomial time, and parity polynomial time relative to `B` all lie
inside `PSPACE^A`:

1. `PSPACE^B ⊆ PSPACE^A` (`Cslib.Complexity.PSPACEWithOracle_subset_PSPACEWithOracle`), proved by
   two-level configuration simulation in
   `CslibFrontier.Computability.Complexity.Classes.Oracle.PSPACECounting.Transitivity`.
2. `PP^B ⊆ PSPACE^A` (`Cslib.Complexity.PPWithOracle_subset_PSPACEWithOracle`), proved by lifting
   the `P^B` majority verifier into `PSPACE^A` and streaming all `2 ^ p(|enc a|)` witnesses via
   `CslibFrontier.Computability.Complexity.Classes.Oracle.PSPACECounting.Counting`.
3. `⊕P^B ⊆ PSPACE^A` (`Cslib.Complexity.ParityPWithOracle_subset_PSPACEWithOracle`), proved by
   lifting the `P^B` parity verifier into `PSPACE^A` and reading bit `0` of the streamed count.

These general `B ∈ PSPACE^A` theorems are library formulations rather than verbatim statements from
[AroraBarak09] or [Fortnow2026Oracle]. They generalize the empty-base-oracle bound
`Cslib.Complexity.PPWithOracle_subset_PSPACE`, the `PP` containment relative to a `PSPACE^A` oracle
and the `⊕P^A` bound in [Fortnow2026Oracle, Section 4.1, p. 19], and the relativized inclusion used
for the composed `⊕P^{PP^A}` bound in [Fortnow2026Oracle, Lemma 4.3, p. 20]. Together with
`Cslib.Complexity.exists_oracle_parityPWithPPOracle_not_subset` in
`CslibFrontier.Computability.Complexity.Classes.Oracle.PPParityP`, they supply the
`PP^{⊕P^A} ⊆ PSPACE^A` and `⊕P^{PP^A} ⊆ PSPACE^A` combinators used in
[Fortnow2026Oracle, Section 4.1, p. 19; Lemma 4.3, p. 20].

## Main results

* `Cslib.Complexity.PSPACEWithOracle_subset_PSPACEWithOracle`: `PSPACE^B ⊆ PSPACE^A` for
  `B ∈ PSPACE^A`.
* `Cslib.Complexity.PPWithOracle_subset_PSPACEWithOracle`: `PP^B ⊆ PSPACE^A` for `B ∈ PSPACE^A`.
* `Cslib.Complexity.ParityPWithOracle_subset_PSPACEWithOracle`: `⊕P^B ⊆ PSPACE^A` for
  `B ∈ PSPACE^A`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 3.4][AroraBarak09]
  (oracle Turing machine setup)
* [L. Fortnow, *Resolving the Open Oracle Questions of Worlds to Die Harder For*, Section 4.1,
  p. 19, and Lemma 4.3, p. 20][Fortnow2026Oracle] (`PP` containment relative to a `PSPACE^A` oracle,
  `⊕P^A` bound, and composed `⊕P^{PP^A}` bound)
-/

public section

namespace Cslib.Complexity

open _root_.Turing.MultiTapeTM

/-- **`PSPACE^B ⊆ PSPACE^A` for `B ∈ PSPACE^A`** (library formulation over the oracle Turing
machine setup of [AroraBarak09, Section 3.4]): simulating each query of a `PSPACE^B` machine with
the `PSPACE^A` decider for `B` remains within polynomial space relative to `A`. -/
theorem PSPACEWithOracle_subset_PSPACEWithOracle {α : Type} {A B : Set (List Bool)}
    (hB : B ∈ PSPACEWithOracle A encBits) (enc : α ↪ List Bool) :
    PSPACEWithOracle B enc ⊆ PSPACEWithOracle A enc := fun _ ⟨f, hf, hL⟩ =>
  ⟨f, hf.of_mem_PSPACEWithOracle hB, hL⟩

/-- **`PP^B ⊆ PSPACE^A` for `B ∈ PSPACE^A`** (library formulation; generalizes the `PP` containment
relative to a `PSPACE^A` oracle in [Fortnow2026Oracle, Section 4.1, p. 19] and the empty-base-oracle
bound `PPWithOracle_subset_PSPACE`): the `P^B` majority verifier embeds into `PSPACE^A` via `hB`,
and streaming its `2 ^ p(|enc a|)` witnesses compares twice the acceptance count against
`2 ^ p(|enc a|)` in `PSPACE^A`. -/
theorem PPWithOracle_subset_PSPACEWithOracle {α : Type} {A B : Set (List Bool)}
    (hB : B ∈ PSPACEWithOracle A encBits) (enc : α ↪ List Bool) :
    PPWithOracle B enc ⊆ PSPACEWithOracle A enc := by
  rintro L ⟨p, V, hV, hL⟩
  let r : α → ℕ := fun a => p.eval (enc a).length
  have hr : ComputableInPolyTime r enc encUnary := by polytime
  have hpost : ComputableInPolyTime (fun x : α × ℕ => decide (2 ^ r x.1 < x.2 + x.2))
      (encProd enc encNat) encBool := by polytime
  refine ⟨fun a => decide (2 ^ r a < acceptCount V a (r a) + acceptCount V a (r a)),
    computableInPolySpaceWithOracle_acceptCount_map
      (ComputableInPolySpaceWithOracle.of_mem_PSPACEWithOracle hB
        hV.computableInPolySpaceWithOracle) hr hpost,
    fun a => ?_⟩
  simp only [hL a, r, decide_eq_true_eq, Nat.two_mul]

/-- **`⊕P^B ⊆ PSPACE^A` for `B ∈ PSPACE^A`** (library formulation; generalizes the `⊕P^A` bound in
[Fortnow2026Oracle, Section 4.1, p. 19] and supplies the relativized inclusion used for the composed
`⊕P^{PP^A}` bound in [Fortnow2026Oracle, Lemma 4.3, p. 20]): the `P^B` counting verifier embeds into
`PSPACE^A` via `hB`, and streaming its `2 ^ p(|enc a|)` witnesses reads bit `0` of the acceptance
count in `PSPACE^A`. -/
theorem ParityPWithOracle_subset_PSPACEWithOracle {α : Type} {A B : Set (List Bool)}
    (hB : B ∈ PSPACEWithOracle A encBits) (enc : α ↪ List Bool) :
    ParityPWithOracle B enc ⊆ PSPACEWithOracle A enc := by
  rintro L ⟨f, ⟨p, V, hV, hf⟩, hL⟩
  have hr : ComputableInPolyTime (fun a : α => p.eval (enc a).length) enc encUnary := by
    fun_prop
  have hpost : ComputableInPolyTime (fun x : α × ℕ => x.2.testBit 0)
      (encProd enc encNat) encBool :=
    ComputableInPolyTime.binary_testBit (.snd enc encNat) (.const 0)
  refine ⟨fun a => (acceptCount V a (p.eval (enc a).length)).testBit 0,
    computableInPolySpaceWithOracle_acceptCount_map
      (ComputableInPolySpaceWithOracle.of_mem_PSPACEWithOracle hB
        hV.computableInPolySpaceWithOracle) hr hpost,
    fun a => ?_⟩
  simp only [hL a, hf a, Nat.testBit_zero, decide_eq_true_eq, Nat.odd_iff]

/-! ### Non-vacuity and boundary witnesses -/

/-- Non-vacuity witness: the hypothesis `B ∈ PSPACEWithOracle A encBits` is satisfied by the empty
oracle for every `A`. -/
private example (A : Set (List Bool)) : (∅ : Set (List Bool)) ∈ PSPACEWithOracle A encBits :=
  PSPACE_subset_PSPACEWithOracle A encBits (P_subset_PSPACE empty_mem_P)

/-- Non-vacuity witness: every oracle `A` satisfies `A ∈ PSPACEWithOracle A encBits`, so the
inclusions specialize non-trivially to `B = A` (giving `PP^A ⊆ PSPACE^A` and `⊕P^A ⊆ PSPACE^A`)
for every oracle `A`, including non-trivial input-reading languages. -/
private example (A : Set (List Bool)) : A ∈ PSPACEWithOracle A encBits :=
  PWithOracle_subset_PSPACEWithOracle A encBits (mem_PWithOracle_self A)

end Cslib.Complexity
