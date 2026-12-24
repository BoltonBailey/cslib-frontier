/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Clique
public import CslibFrontier.Computability.Circuit.Boolean.MonotoneTest
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Computability.Circuit.Boolean.CliqueMatchings
import CslibFrontier.Computability.Circuit.Boolean.CliquePacking
import CslibFrontier.Computability.Circuit.Boolean.PackedSize
import CslibFrontier.Foundations.Data.Nat.Choose.Lower

/-!
# Conditional HALF-CLIQUE negation transfer from a local-certificate seed

For `m` vertices the input has `N = m.choose 2` bits, one per unordered pair of distinct vertices,
and the same packing fits whether half the vertex count is rounded down or up. This module
formalizes a conditional negation-transfer step after [Sheshadri2026Sunflowers] and [Nunley2026]
from two separate ingredients:

* [Sheshadri2026Sunflowers] (arXiv:2608.07611v2): Section 10, Theorem 17 (p. 30) supplies the
  charging and freezing argument (adapted via finite circuit sampling in `PackedNegations` and
  `asymptotic_of_packed`), and Section 11, Lemma 18 (p. 31) supplies the packing comparator
  (formalized via the induced matchings and cubic `(l + 1) ^ 3` part budget of
  `CliqueMatchings.parameters` together with `packs_clique`).
* [Nunley2026] (v1, Section 11, p. 18): treats adaptive branch transcript ranks; this library's
  `SignedTranscript` (`exists_signed_decomposition`) adapts those rank cuts to Boolean NOT gates.

Whereas [Sheshadri2026Sunflowers] proves a square-root-exponent `2 ^ Ω(√l)` monotone circuit lower
bound, `halfClique_of_seed` is a conditional step assuming a seed family `g` that satisfies for all
sufficiently large `l`:
1. `hard`: the linear-exponent zero-NOT De Morgan circuit size lower bound `2 ^ (l / c)`
   (`2 ^ Ω(l)`, `¬ IsTest (2 ^ (l / c)) (g l)`); and
2. `cert`: a `LocalMonotoneCert ((l + 1) ^ 3) C (g l)` monotone 2-CSP certificate on at most
   `(l + 1) ^ 3` parts (originating from `CliqueMatchings.parameters`) over an alphabet of size at
   most `C`.

Both seed hypotheses are nontrivial together only for `c ≥ 2` and `C ≥ 2` (under universal
quantification over `c > 0` and `C`, the `c = 1` and `C ≤ 1` slices hold vacuously). A native
in-library seed family is tracked in
[issue #19505](https://github.com/cslib-community/cslib-frontier/issues/19505) (an external
Walsh-span instantiation is checked separately in `comparisons/HalfClique`).

## Main definitions

* `Cslib.Circuits.Boolean.Signed.LocalMonotoneCert`: bounded-part, bounded-alphabet monotone 2-CSP
  certificate for an `l`-bit Boolean function.

## Main results

* `Cslib.Circuits.Boolean.Signed.LocalMonotoneCert.monotone`: every Boolean function admitting a
  `LocalMonotoneCert` is monotone.
* `Cslib.Circuits.Boolean.Signed.halfClique_of_seed`: conditional transfer step after
  [Sheshadri2026Sunflowers] and [Nunley2026] (native seed tracked in `#19505`) from linear-exponent
  `2 ^ (l / c)` zero-NOT hardness with `LocalMonotoneCert ((l + 1) ^ 3) C` certificates to a
  `⌊log₂ N⌋ - ⌊log₂ ⌊log₂ N⌋⌋ - O(1)` negation lower bound for randomized HALF-CLIQUE.

## References

* [J. Nunley, *Monotone clique circuits, oracle wires and limited negations*][Nunley2026],
  Hexagon 2612.04373v1, Section 11, p. 18 (adaptive branch transcript ranks, adapted to Boolean NOT
  gates by this library's `SignedTranscript`).
* [K. Sheshadri, *Derandomized sunflowers with sharp independence and a square-root
  exponent for monotone circuits*][Sheshadri2026Sunflowers], arXiv:2608.07611v2, Section 10,
  Theorem 17, p. 30 (charging and freezing argument) and Section 11, Lemma 18, p. 31 (packing
  comparator, after which this module formalizes a conditional transfer step).
-/

namespace Cslib.Circuits.Boolean.Signed

open Cslib.BitString.Graph Convexity Filter CliqueMatchings

-- One flag and one certificate part fit exactly at both vertex bounds.
-- The resulting projection distinguishes the two values of the input bit.
private example : Packs (clique 13 6) 1 (fun x : BitString 1 => x 0) := by
  let endpoint (_ : Unit) (_ : Fin 1) := ()
  simpa only [Fintype.card_unit, Nat.mul_one] using packs_clique
    (m := 13) (k := 6) (a := 1) (g := fun x : BitString 1 => x 0)
    (by decide) endpoint endpoint
    (Function.injective_of_subsingleton _)
    (fun _ _ _ h => (h (Subsingleton.elim _ _)).elim)
    (fun (_ _ _ _ : Unit) => True) (fun _ _ _ => True) (by
      intro x
      simp [Fin.forall_fin_succ]) (by simp) (by simp)

/-- A bounded-part, bounded-alphabet monotone 2-CSP certificate for an `l`-bit Boolean function
`f`: finitely many certificate parts `Part` (`Fintype.card Part ≤ maxParts`, instantiated at the
cubic budget `(l + 1) ^ 3` of `CliqueMatchings.parameters` in `halfClique_of_seed`) over an
alphabet `Alphabet` (`Fintype.card Alphabet ≤ maxAlphabet`), a pairwise symbol-compatibility
relation `pair`, and an input-bit requirement relation `need` such that `f x = true` iff some
assignment `w : Part → Alphabet` satisfies every `pair` constraint and every `need`-selected bit of
`x` is `true`. -/
public structure LocalMonotoneCert {l : ℕ} (maxParts maxAlphabet : ℕ)
    (f : BooleanFunction l) : Type 1 where
  /-- Certificate part index type. -/
  Part : Type
  /-- Certificate symbol alphabet. -/
  Alphabet : Type
  /-- Finiteness of `Part`. -/
  [instPart : Fintype Part]
  /-- Finiteness of `Alphabet`. -/
  [instAlphabet : Fintype Alphabet]
  /-- Upper bound on the number of certificate parts. -/
  card_part_le : @Fintype.card Part instPart ≤ maxParts
  /-- Upper bound on the symbol alphabet size. -/
  card_alphabet_le : @Fintype.card Alphabet instAlphabet ≤ maxAlphabet
  /-- Pairwise symbol-compatibility relation between certificate parts. -/
  pair : Part → Alphabet → Part → Alphabet → Prop
  /-- Input-bit requirement relation (`need i a u` requires `x u = true` when part `i` gets `a`). -/
  need : Part → Alphabet → Fin l → Prop
  /-- Exact characterization of `f x = true` by a locally valid, input-supported assignment. -/
  accepts_iff : ∀ x, f x = true ↔ ∃ w : Part → Alphabet,
    (∀ i j, pair i (w i) j (w j)) ∧ ∀ i u, need i (w i) u → x u = true

attribute [instance] LocalMonotoneCert.instPart LocalMonotoneCert.instAlphabet

/-- Every Boolean function admitting a `LocalMonotoneCert` is monotone. -/
public theorem LocalMonotoneCert.monotone {l maxParts maxAlphabet : ℕ} {f : BooleanFunction l}
    (cert : LocalMonotoneCert maxParts maxAlphabet f) : Monotone f := by
  intro x y hxy
  rw [Bool.le_iff_imp, cert.accepts_iff x, cert.accepts_iff y]
  exact fun ⟨w, hpair, hneed⟩ =>
    ⟨w, hpair, fun i u req => Bool.eq_true_of_true_le ((hneed i u req) ▸ hxy u)⟩

-- Non-degenerate finite-`l` witness (`l = 2`, `C = 2`): 2-bit disjunction `x 0 || x 1` admits a
-- 1-part, 2-symbol `LocalMonotoneCert`, admits no `LocalMonotoneCert` with alphabet bound `C = 1`
-- at any part budget, and is not a 0-gate zero-NOT test (`¬ IsTest 0`), whereas non-monotone
-- 1-bit negation `!(x 0)` admits no `LocalMonotoneCert` at any part or alphabet budget.
private example :
    Nonempty (LocalMonotoneCert 1 2 (fun x : BitString 2 => x 0 || x 1)) ∧
    (∀ M, IsEmpty (LocalMonotoneCert M 1 (fun x : BitString 2 => x 0 || x 1))) ∧
    ¬ IsTest 0 (fun x : BitString 2 => x 0 || x 1) ∧
    ∀ M C, IsEmpty (LocalMonotoneCert M C (fun x : BitString 1 => !(x 0))) := by
  refine ⟨⟨{ Part := Unit
             Alphabet := Fin 2
             card_part_le := by decide
             card_alphabet_le := by decide
             pair := fun _ _ _ _ => True
             need := fun _ b u => u = b
             accepts_iff := fun x => by
               constructor
               · intro hx
                 rcases Bool.or_eq_true_iff.mp hx with h0 | h1
                 · exact ⟨fun _ => 0, fun _ _ => trivial, fun _ u hu => hu ▸ h0⟩
                 · exact ⟨fun _ => 1, fun _ _ => trivial, fun _ u hu => hu ▸ h1⟩
               · rintro ⟨w, -, hneed⟩
                 have hw := hneed () (w ()) rfl
                 rcases Fin.exists_fin_two.mp ⟨w (), rfl⟩ with hw0 | hw1
                 · rw [hw0] at hw; simp [hw]
                 · rw [hw1] at hw; simp [hw] }⟩,
    fun M => ⟨fun cert => ?_⟩, ?_, fun M C => ⟨fun cert => ?_⟩⟩
  · have hsub : Subsingleton cert.Alphabet :=
      Fintype.card_le_one_iff_subsingleton.mp cert.card_alphabet_le
    obtain ⟨w₁, hp₁, hn₁⟩ := (cert.accepts_iff ![true, false]).mp rfl
    obtain ⟨w₂, -, hn₂⟩ := (cert.accepts_iff ![false, true]).mp rfl
    have h0 : (fun x : BitString 2 => x 0 || x 1) ![false, false] = true :=
      (cert.accepts_iff ![false, false]).mpr ⟨w₁, hp₁, fun i u req => by
        rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl
        · exact False.elim (Bool.false_ne_true (hn₂ i 0 (Subsingleton.elim (w₁ i) (w₂ i) ▸ req)))
        · exact False.elim (Bool.false_ne_true (hn₁ i 1 req))⟩
    exact Bool.false_ne_true h0
  · rintro ⟨c, hsize, -, heval⟩
    cases hout : c.outputs 0 with
    | gate g => exact Nat.not_lt_zero g.val (g.isLt.trans_le hsize)
    | input u =>
      rcases Fin.exists_fin_two.mp ⟨u, rfl⟩ with rfl | rfl
      · have h := heval ![false, true]
        simp [Circuit.eval, Program.trace, hout] at h
      · have h := heval ![true, false]
        simp [Circuit.eval, Program.trace, hout] at h
  · have hmono := cert.monotone (a := ![false]) (b := ![true])
      (fun i => by rcases Fin.exists_fin_one.mp ⟨i, rfl⟩ with rfl; decide)
    exact absurd hmono (by decide)

/-- Conditional HALF-CLIQUE negation-transfer step after [Sheshadri2026Sunflowers] and
[Nunley2026], falling short of an unconditional HALF-CLIQUE negation lower bound because the seed
family `g` is taken as a hypothesis rather than constructed in the library. A native seed family is
tracked in [issue #19505](https://github.com/cslib-community/cslib-frontier/issues/19505) (an
external Walsh-span instantiation is checked in `comparisons/HalfClique`).

The proof combines the charging and freezing argument of [Sheshadri2026Sunflowers]
(arXiv:2608.07611v2, Section 10, Theorem 17, p. 30) and packing comparator of
[Sheshadri2026Sunflowers] (Section 11, Lemma 18, p. 31) with this library's `SignedTranscript`
Boolean-NOT adaptation of the adaptive branch transcript-rank cuts of [Nunley2026] (v1, Section 11,
p. 18).

Hypothesis `hard` requires the linear-exponent bound `2 ^ (l / c)` (`2 ^ Ω(l)`) on zero-NOT De
Morgan circuit size (`¬ IsTest (2 ^ (l / c)) (g l)`) for all sufficiently large `l` (stronger than
the square-root-exponent `2 ^ Ω(√l)` monotone lower bound of [Sheshadri2026Sunflowers]), and `cert`
requires a `LocalMonotoneCert ((l + 1) ^ 3) C (g l)` certificate on at most `(l + 1) ^ 3` parts
(from `CliqueMatchings.parameters`) over an alphabet of size at most `C` (nontrivial together only
for `c ≥ 2` and `C ≥ 2`; the `c = 1` and `C ≤ 1` slices hold vacuously under universal
quantification).

For every polynomial size budget, randomized circuits with pointwise success probability at least
two thirds eventually need at least `⌊log₂ N⌋ - ⌊log₂ ⌊log₂ N⌋⌋ - D` negations in their worst coin
fixing. Size counts constant gates. Both budgets apply to every coin outcome, including outcomes of
probability zero. -/
public theorem halfClique_of_seed (k : ℕ → ℕ) (hk : ∀ m, k m = m / 2 ∨ k m = (m + 1) / 2)
    (g : ∀ l, BooleanFunction l) {c : ℕ} (hc : 0 < c) (C : ℕ)
    (hard : ∀ᶠ l in atTop, ¬ IsTest (2 ^ (l / c)) (g l))
    (cert : ∀ᶠ l in atTop, Nonempty (LocalMonotoneCert ((l + 1) ^ 3) C (g l)))
    (A : ℕ) :
    ∃ D : ℕ, ∀ᶠ m in atTop, ∀ {ι : Type*} [Fintype ι] (p : StdSimplex ℝ ι)
      (cir : ι → Circuit signature (edgeCount m) 1) (q : ℕ),
      (∀ i, (cir i).size ≤ (edgeCount m) ^ A) →
      (∀ i, (cir i).program.cost notCost ≤ q) →
      (∀ x, (2 : ℝ) / 3 ≤ ∑ j, p.weights j *
        ((decide ((cir j).eval interpretation x 0 = clique m (k m) x)).toNat : ℝ)) →
      Nat.log 2 (edgeCount m) ≤ q + Nat.log 2 (Nat.log 2 (edgeCount m)) + D := by
  have grows : Tendsto edgeCount atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_gt_atTop 2] with m hm
    rw [edgeCount_eq_choose]
    exact ForMathlib.Nat.le_choose_of_pos_of_lt Nat.two_pos hm
  have hard_zero : ∀ᶠ l in atTop, g l 0 = false ∧ ¬ IsTest (2 ^ (l / c)) (g l) := by
    filter_upwards [hard, cert] with l hl ⟨hcert⟩
    refine ⟨Bool.eq_false_iff.mpr fun hz => hl ?_, hl⟩
    have hall : g l = fun _ => true :=
      funext fun x => Bool.eq_true_of_true_le (hz ▸ hcert.monotone fun _ => Bool.false_le _)
    exact hall ▸ (IsTest.const true).mono (Nat.two_pow_pos _)
  refine asymptotic_of_packed (fun m => clique m (k m)) g hc hard_zero ?_ A
  intro d hd
  obtain ⟨K, hK⟩ := parameters d (C + 1) hd
  obtain ⟨L, hL⟩ := eventually_atTop.mp cert
  refine ⟨K, ?_⟩
  filter_upwards [hK, grows.eventually_ge_atTop (2 ^ L)] with m h hm
  rw [← edgeCount_eq_choose] at h
  obtain ⟨a, hl, _, target, space, count⟩ := h
  let l := d * (Nat.log 2 (edgeCount m) + 1)
  have large : L ≤ l :=
    (Nat.le_log_of_pow_le Nat.one_lt_two hm).trans
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hd))
  obtain ⟨certL⟩ := hL l large
  have parts := certL.card_part_le
  have alphabet := certL.card_alphabet_le
  have half := hk m
  refine ⟨_, count, packs_clique (Nat.zero_lt_of_lt hl) left right
    edge_injective crossed certL.pair certL.need certL.accepts_iff ?_ ?_⟩
  · have size := parts.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos C))
    exact le_trans (by gcongr) (target.trans (by omega))
  · apply Nat.add_le_of_le_sub (by omega)
    exact le_trans (by gcongr; omega) (space.trans (by omega))

end Cslib.Circuits.Boolean.Signed
