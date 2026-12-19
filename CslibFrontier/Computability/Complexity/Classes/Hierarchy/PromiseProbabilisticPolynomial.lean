/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.PromiseProbabilisticTime
import CslibFrontier.Computability.Complexity.Classes.Padding.PromiseBPTIME
import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Native total-halting `PromiseBPTIME` hierarchy at integer polynomial degrees

For natural-number degrees `1 ≤ a < b`, native total-halting bounded-error probabilistic promise
time `PromiseBPTIME (n ^ a)` is strictly contained in `PromiseBPTIME (n ^ b)` on bit strings
(`Cslib.Complexity.PromiseBPTIME_pow_ssubset_PromiseBPTIME_pow`), and therefore every fixed
positive integer polynomial degree is strictly contained in `PromiseBPP`
(`Cslib.Complexity.PromiseBPTIME_pow_ssubset_PromiseBPP`).

## Scope and model boundary

* **Integer-degree scope:** The separations proved here hold for natural-number polynomial degrees
  `1 ≤ a < b` (not arbitrary real exponents or general time-constructible gaps
  `f (n + 1) = o(g n)`).
* **Pinned related source versions:** In S. He's ECCC TR25-004 [He2025], the related
  polynomial-degree hierarchy and strict containment in `PromiseBPP` appear as **Corollary 5
  (p. 5)** and **Corollary 4 (p. 4)** of the January 2025 initial posting
  (`https://eccc.weizmann.ac.il/report/2025/004/download/`) and as **Corollaries 6 and 5 (p. 5)**
  of **Revision 1** (`https://eccc.weizmann.ac.il/report/2025/004/revision/1/download/`).
* **Native total-halting model vs. source model (correspondence open):** Lean's `PromiseBPTIME`
  (`Turing.MultiTapePTM.SolvesPromiseWithBoundedErrorInTime`) requires every probabilistic branch
  of the fair-coin multitape machine to halt within `c₁ * T n + c₂` steps on **all** inputs
  (including instances outside the promise), while requiring error probability at most `1 / 3`
  only on promised yes- and no-instances. By contrast, ECCC TR25-004 Revision 1, Definition 1
  (p. 3) leaves machine behavior (including halting and runtime) outside the promise unrestricted.
  Consequently, our upper bound (`∈ PromiseBPTIME`) is at least as strong as the source model,
  while the lower bound (`∉ PromiseBPTIME`) excludes total-halting solvers in this native model
  and does not by itself exclude a Revision 1 solver that fails to halt or exceeds the time bound
  outside the promise. Establishing correspondence with He's broader source model (for example via
  a checked degree-preserving clock-truncation bridge) remains open.
* **Language hierarchy not claimed:** The advice-free hierarchy for **languages**,
  `BPTIME (n ^ a) ⊊ BPTIME (n ^ b)`, remains open and is not claimed here.

## Proof outline

The proof amplifies a hypothetical collapse
`PromiseBPTIME ((n + 1) ^ b) ⊆ PromiseBPTIME ((n + 1) ^ a)` via degree-preserving polynomial
padding (`Cslib.Complexity.PromiseBPTIME_pow_mul_subset_of_subset`), which propagates it without
degree loss to `PromiseBPTIME ((n + 1) ^ (b * k)) ⊆ PromiseBPTIME ((n + 1) ^ (a * k))` for every
`k ≥ 1`. Once `a ≤ k`, we have `a * (k + 1) ≤ (a + 1) * k ≤ b * k`, so each degree `a * (k + 1)`
collapses to `a * k`, and by induction every degree `a * j` with `j ≥ a` collapses to `D = a * a`.
At `j = 6 * a + 14`, we have `6 * D + 14 ≤ a * (6 * a + 14)`, contradicting the coarse delayed
diagonalization hierarchy
(`Cslib.Complexity.PromiseBPTIME_succ_pow_ssubset_PromiseBPTIME_succ_pow_of_le`), combining
delayed diagonalization [Žák][Zak1983] with translational padding
[Fortnow and Santhanam, §3.3, Lemma 5][FortnowSanthanam2006].

## Main results

* `Cslib.Complexity.PromiseBPTIME_succ_pow_ssubset_PromiseBPTIME_succ_pow`: strictness for
  `(n + 1)` powers.
* `Cslib.Complexity.PromiseBPTIME_pow_ssubset_PromiseBPTIME_pow`: strictness for the conventional
  `n` powers (`PromiseBPTIME (n ^ a) ⊊ PromiseBPTIME (n ^ b)` for `1 ≤ a < b`).
* `Cslib.Complexity.PromiseBPTIME_pow_ssubset_PromiseBPP`: every fixed polynomial degree is
  strictly contained in `PromiseBPP`.

## References

* [S. He, *A note on a hierarchy theorem for promise-BPTIME*][He2025]
* [S. Žák, *A Turing machine time hierarchy*][Zak1983]
* [L. Fortnow and R. Santhanam, §3.3, Lemma 5][FortnowSanthanam2006]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- **Every two distinct positive integer polynomial degrees give distinct `PromiseBPTIME`
classes.** Degree-preserving padding propagates a hypothetical collapse to overlapping intervals of
exponents, so all classes above degree `a * a` collapse to it, contradicting the coarse promise
lazy-diagonal hierarchy (`PromiseBPTIME_succ_pow_ssubset_PromiseBPTIME_succ_pow_of_le`). -/
theorem PromiseBPTIME_succ_pow_ssubset_PromiseBPTIME_succ_pow {a b : ℕ} (ha : 1 ≤ a)
    (hab : a < b) :
    PromiseBPTIME encBits (fun n => (n + 1) ^ a) ⊂
      PromiseBPTIME encBits fun n => (n + 1) ^ b := by
  have hsub {d e : ℕ} (h : d ≤ e) :
      PromiseBPTIME encBits (fun n => (n + 1) ^ d) ⊆
        PromiseBPTIME encBits fun n => (n + 1) ^ e :=
    PromiseBPTIME_mono fun n => Nat.pow_le_pow_right (by omega) h
  refine ⟨hsub hab.le, fun hcollapse => ?_⟩
  have hstep (k : ℕ) (hk : a ≤ k) :
      PromiseBPTIME encBits (fun n => (n + 1) ^ (a * (k + 1))) ⊆
        PromiseBPTIME encBits fun n => (n + 1) ^ (a * k) :=
    (hsub (by nlinarith)).trans
      (PromiseBPTIME_pow_mul_subset_of_subset ha hab.le (by omega) hcollapse)
  have htail (j : ℕ) (hj : a ≤ j) :
      PromiseBPTIME encBits (fun n => (n + 1) ^ (a * j)) ⊆
        PromiseBPTIME encBits fun n => (n + 1) ^ (a * a) := by
    induction j, hj using Nat.le_induction with
    | base => exact Set.Subset.refl _
    | succ j hj ih => exact (hstep j hj).trans ih
  exact (PromiseBPTIME_succ_pow_ssubset_PromiseBPTIME_succ_pow_of_le (d := a * a)
    (e := a * (6 * a + 14)) (by nlinarith)).2 (htail (6 * a + 14) (by omega))

/-- **Native total-halting `PromiseBPTIME` hierarchy at every positive integer degree**: for
natural numbers `1 ≤ a < b`, some bit-string promise problem is solvable in native total-halting
`PromiseBPTIME (n ^ b)` (`SolvesPromiseWithBoundedErrorInTime`, halting on all encoded inputs)
but not in native total-halting `PromiseBPTIME (n ^ a)`. Related result: ECCC TR25-004 [He2025],
January 2025 Corollary 5 (p. 5) and Revision 1 Corollary 6 (p. 5), whose Definition 1 (p. 3)
leaves outside-promise runtime unrestricted; correspondence with that broader source model
remains open. -/
theorem PromiseBPTIME_pow_ssubset_PromiseBPTIME_pow {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    PromiseBPTIME encBits (fun n => n ^ a) ⊂ PromiseBPTIME encBits fun n => n ^ b := by
  simpa only [PromiseBPTIME_succ_pow_eq] using
    PromiseBPTIME_succ_pow_ssubset_PromiseBPTIME_succ_pow ha hab

/-- **Native total-halting strict containment of fixed positive integer degrees in `PromiseBPP`**:
for every `a ≥ 1`, `PromiseBPTIME (n ^ a) ⊊ PromiseBPP` on bit strings in the native total-halting
model (`SolvesPromiseWithBoundedErrorInTime`, halting on all encoded inputs). Related result:
ECCC TR25-004 [He2025], January 2025 Corollary 4 (p. 4) and Revision 1 Corollary 5 (p. 5), whose
Definition 1 (p. 3) leaves outside-promise runtime unrestricted; correspondence with that broader
source model remains open. -/
theorem PromiseBPTIME_pow_ssubset_PromiseBPP {a : ℕ} (ha : 1 ≤ a) :
    PromiseBPTIME encBits (fun n => n ^ a) ⊂ PromiseBPP encBits :=
  (PromiseBPTIME_pow_ssubset_PromiseBPTIME_pow ha (Nat.lt_succ_self a)).trans_subset
    (PromiseBPTIME_pow_subset_PromiseBPP encBits (a + 1))

private example :
    PromiseBPTIME encBits (fun n => n ^ 1) ⊂ PromiseBPTIME encBits fun n => n ^ 2 :=
  PromiseBPTIME_pow_ssubset_PromiseBPTIME_pow (by omega) (by omega)

private example :
    PromiseBPTIME encBits (fun n => n ^ 2) ⊂ PromiseBPTIME encBits fun n => n ^ 3 :=
  PromiseBPTIME_pow_ssubset_PromiseBPTIME_pow (by omega) (by omega)

private example : PromiseBPTIME encBits (fun n => n ^ 3) ⊂ PromiseBPP encBits :=
  PromiseBPTIME_pow_ssubset_PromiseBPP (by omega)

end Cslib.Complexity
