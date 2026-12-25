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
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Foundations.Data.Nat.Choose.Lower
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Conditional CLIQUE negation transfer from a local-certificate seed

For `m` vertices the input has `N = m.choose 2` bits, one per unordered pair of distinct vertices.
The packing fits every clique size `k m` between a large multiple of a power of `log m` and
`(m + 1) / 2`, so HALF-CLIQUE is one case. This module formalizes a conditional negation-transfer
step after [Sheshadri2026Sunflowers] and [Nunley2026] from two separate ingredients:

* [Sheshadri2026Sunflowers] (arXiv:2608.07611v2): Section 10, Theorem 17 (p. 30) supplies the
  charging and freezing argument (adapted via finite circuit sampling in `PackedNegations` and
  `asymptotic_of_packed`), and Section 11, Lemma 18 (p. 31) supplies the packing comparator
  (formalized via the coloured induced matchings of `CliqueMatchings.parameters` together with
  `packs_clique`; the colours and the separate control panels per matching follow
  [Nunley2026], v1, Section 13).
* [Nunley2026] (v1, Section 11, p. 18): treats adaptive branch transcript ranks; this library's
  `SignedTranscript` (`exists_signed_decomposition`) adapts those rank cuts to Boolean NOT gates.

Whereas [Sheshadri2026Sunflowers] proves a square-root-exponent `2 ^ Ω(√l)` monotone circuit lower
bound, `clique_of_seed` is a conditional step assuming a seed family `g` that satisfies for all
sufficiently large `l`:
1. `hard`: the linear-exponent zero-NOT De Morgan circuit size lower bound `2 ^ (l / c)`
   (`2 ^ Ω(l)`, `¬ IsTest (2 ^ (l / c)) (g l)`); and
2. `cert`: a `LocalMonotoneCert ((l + 1) ^ e) C (g l)` monotone 2-CSP certificate on at most
   `(l + 1) ^ e` parts over an alphabet of size at most `C`.

The clique size must eventually exceed every multiple of `(log₂ m) ^ e`, since the target clique
holds the parts. `halfClique_of_seed` is the case `k m = m / 2` with `e = 3`.

Both seed hypotheses are nontrivial together only for `c ≥ 2` and `C ≥ 2` (under universal
quantification over `c > 0` and `C`, the `c = 1` and `C ≤ 1` slices hold vacuously).
`Cslib.Circuits.Boolean.Signed.clique_negations` supplies a seed, perfect matching on hosts of
degree at most three, with `e = 1`, and proves the bound unconditionally when `k m / log₂ m → ∞`
and `k m ≤ ⌈m / 2⌉` eventually (an external Walsh-span instantiation of `halfClique_of_seed` is
checked separately in `comparisons/HalfClique`).

## Main definitions

* `Cslib.Circuits.Boolean.Signed.LocalMonotoneCert`: bounded-part, bounded-alphabet monotone 2-CSP
  certificate for an `l`-bit Boolean function.

## Main results

* `Cslib.Circuits.Boolean.Signed.LocalMonotoneCert.monotone`: every Boolean function admitting a
  `LocalMonotoneCert` is monotone.
* `Cslib.Circuits.Boolean.Signed.clique_of_seed`: conditional transfer step after
  [Sheshadri2026Sunflowers] and [Nunley2026] (instantiated by `clique_negations`) from
  linear-exponent `2 ^ (l / c)` zero-NOT hardness with `LocalMonotoneCert ((l + 1) ^ e) C`
  certificates to a `⌊log₂ N⌋ - ⌊log₂ ⌊log₂ N⌋⌋ - O(1)` negation lower bound for randomized
  CLIQUE at every clique size from `ω(log^e m)` up to `(m + 1) / 2`.
* `Cslib.Circuits.Boolean.Signed.halfClique_of_seed`: the HALF-CLIQUE case with cubic part
  budget.

## References

* [J. Nunley, *Monotone clique circuits, oracle wires and limited negations*][Nunley2026],
  Hexagon 2612.04373v1, Section 11, p. 18 (adaptive branch transcript ranks, adapted to Boolean NOT
  gates by this library's `SignedTranscript`) and Section 13 (keeping the clique small).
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
    id (fun _ => Function.injective_of_subsingleton _)
    (fun _ => Function.injective_of_subsingleton _)
    (fun (_ _ _ _ : Unit) => True) (fun _ _ _ => True) (by
      intro x
      simp [Fin.forall_fin_succ]) (by simp) (by simp)

/-- A bounded-part, bounded-alphabet monotone 2-CSP certificate for an `l`-bit Boolean function
`f`: finitely many certificate parts `Part` (`Fintype.card Part ≤ maxParts`, instantiated at the
polynomial budget `(l + 1) ^ e` in `clique_of_seed`) over an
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

/-- Conditional CLIQUE negation-transfer step after [Sheshadri2026Sunflowers] and [Nunley2026]
for any clique size `k m` with `k m / log^e m → ∞` and `k m ≤ (m + 1) / 2`: the seed family `g`
is a hypothesis. `clique_negations` instantiates it with perfect matching on hosts of degree at
most three.

The proof combines the charging and freezing argument of [Sheshadri2026Sunflowers]
(arXiv:2608.07611v2, Section 10, Theorem 17, p. 30) and packing comparator of
[Sheshadri2026Sunflowers] (Section 11, Lemma 18, p. 31) with this library's `SignedTranscript`
Boolean-NOT adaptation of the adaptive branch transcript-rank cuts of [Nunley2026] (v1, Section 11,
p. 18). Separate control panels per matching and coloured positions after [Nunley2026] (v1,
Section 13) keep the target clique of size `O((l + 1) ^ e)`.

Hypothesis `hard` requires the linear-exponent bound `2 ^ (l / c)` on zero-NOT De Morgan circuit
size for all sufficiently large `l`, and `cert` requires a `LocalMonotoneCert ((l + 1) ^ e) C (g l)`
certificate on at most `(l + 1) ^ e` parts over an alphabet of size at most `C`.

For every polynomial size budget, randomized circuits with pointwise success probability at least
two thirds eventually need at least `⌊log₂ N⌋ - ⌊log₂ ⌊log₂ N⌋⌋ - D` negations in their worst coin
fixing. Size counts constant gates. Both budgets apply to every coin outcome, including outcomes of
probability zero. -/
public theorem clique_of_seed (k : ℕ → ℕ) {e : ℕ} (he : e ≠ 0)
    (large : ∀ c : ℕ, ∀ᶠ m in atTop, c * Nat.log 2 m ^ e ≤ k m)
    (small : ∀ᶠ m in atTop, 2 * k m ≤ m + 1)
    (g : ∀ l, BooleanFunction l) {c : ℕ} (hc : 0 < c) (C : ℕ)
    (hard : ∀ᶠ l in atTop, ¬ IsTest (2 ^ (l / c)) (g l))
    (cert : ∀ᶠ l in atTop, Nonempty (LocalMonotoneCert ((l + 1) ^ e) C (g l)))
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
  obtain ⟨K, hK⟩ := parameters d e C hd
  obtain ⟨L, hL⟩ := eventually_atTop.mp cert
  refine ⟨K, ?_⟩
  filter_upwards [hK, grows.eventually_ge_atTop (2 ^ L), large (7 * (6 * d) ^ e), small,
    eventually_ge_atTop 2] with m h hm big half two
  rw [← edgeCount_eq_choose] at h
  obtain ⟨a, hl, _, colors, space, count⟩ := h
  set l := d * (Nat.log 2 (edgeCount m) + 1)
  have enough : L ≤ l :=
    (Nat.le_log_of_pow_le Nat.one_lt_two hm).trans
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hd))
  obtain ⟨certL⟩ := hL l enough
  have parts := certL.card_part_le
  have alphabet := certL.card_alphabet_le
  refine ⟨_, count, packs_clique (Nat.zero_lt_of_lt hl) left right edge_injective crossed
    Position.color left_colors right_colors certL.pair certL.need certL.accepts_iff ?_ ?_⟩
  · -- The target clique has size `O((l + 1) ^ e)`, and `l = O(log m)`.
    have edges : edgeCount m < 2 ^ (2 * (Nat.log 2 m + 1)) := by
      rw [edgeCount_eq_choose, pow_mul']
      calc
        m.choose 2 ≤ m ^ 2 := Nat.choose_le_pow m 2
        _ < (2 ^ (Nat.log 2 m + 1)) ^ 2 :=
          Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self Nat.one_lt_two m) two_ne_zero
    have nonzero : edgeCount m ≠ 0 := by
      rw [edgeCount_eq_choose]
      exact (Nat.choose_pos two).ne'
    have hlog := Nat.log_lt_of_lt_pow nonzero edges
    have one : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le Nat.one_lt_two (by simpa using two)
    have pos : 1 ≤ d * Nat.log 2 m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hd.ne' (by omega))
    have bound : l + 1 ≤ 6 * d * Nat.log 2 m := by
      calc
        l + 1 ≤ d * (4 * Nat.log 2 m) + d * Nat.log 2 m :=
          Nat.add_le_add (Nat.mul_le_mul_left d (by omega)) pos
        _ ≤ 6 * d * Nat.log 2 m := by
          rw [Nat.mul_left_comm, Nat.mul_assoc 6]
          omega
    have self : l + 1 ≤ (l + 1) ^ e := Nat.le_self_pow he _
    refine le_trans ?_ big
    calc
      _ ≤ 7 * (l + 1) ^ e := by omega
      _ ≤ 7 * (6 * d * Nat.log 2 m) ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound e)
      _ = 7 * (6 * d) ^ e * Nat.log 2 m ^ e := by rw [mul_pow, Nat.mul_assoc]
  · apply Nat.add_le_of_le_sub (by omega)
    exact le_trans (by gcongr) (space.trans (by omega))

/-- Conditional HALF-CLIQUE negation-transfer step: `clique_of_seed` at `k m = m / 2` (or its
upward rounding), with a cubic part budget. `halfClique_negations` instantiates it with perfect
matching on hosts of degree at most three (an external Walsh-span instantiation is checked in
`comparisons/HalfClique`).

Hypothesis `hard` requires the linear-exponent bound `2 ^ (l / c)` (`2 ^ Ω(l)`) on zero-NOT De
Morgan circuit size (`¬ IsTest (2 ^ (l / c)) (g l)`) for all sufficiently large `l` (stronger than
the square-root-exponent `2 ^ Ω(√l)` monotone lower bound of [Sheshadri2026Sunflowers]), and `cert`
requires a `LocalMonotoneCert ((l + 1) ^ 3) C (g l)` certificate on at most `(l + 1) ^ 3` parts
over an alphabet of size at most `C` (nontrivial together only for `c ≥ 2` and `C ≥ 2`; the
`c = 1` and `C ≤ 1` slices hold vacuously under universal quantification). -/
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
  refine clique_of_seed k (by decide) (fun b => ?_)
    (.of_forall fun m => by rcases hk m with h | h <;> omega) g hc C hard cert A
  filter_upwards [Nat.eventually_mul_pow_clog_le (2 * b) 3 Nat.one_lt_two] with m h
  have := Nat.mul_le_mul_left b (Nat.pow_le_pow_left (Nat.log_le_clog 2 m) 3)
  rw [Nat.mul_assoc] at h
  rcases hk m with h' | h' <;> omega

end Cslib.Circuits.Boolean.Signed
