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
import CslibFrontier.Computability.Circuit.Boolean.HalfCliqueNegations
import CslibFrontier.Computability.Circuit.Boolean.NegationTransfer.Monotone
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Circuits.OfCircuit
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Graph.Bipartite
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.LowerBound
import CslibFrontier.Foundations.Analysis.Asymptotics.Exponential

/-!
# Polynomial-size CLIQUE circuits need `log N - log log N - O(1)` negations

`Cslib.Circuits.Boolean.Signed.clique_of_seed` turns a seed family with a linear-exponent
zero-NOT lower bound and local monotone certificates into a negation lower bound for randomized
CLIQUE circuits. When the certificates have linearly many parts, it covers every clique size `k m`
with `k m / log₂ m → ∞` and `k m ≤ ⌈m / 2⌉` eventually. This module supplies the seed: perfect
matching on the subgraphs of the bipartite hosts of degree at most three from
`Cslib.CryptoNotes.MonotoneMatching.degreeThree_lower_bound`
[AnthropicCryptoNotes2026MonotoneMatching].

On `l` bits the seed uses the host with `n = l / 3` vertices on each side. Bit `(u, a)` says whether
the `a`-th edge of the left vertex `u` is present; the remaining bits are ignored.

* *Hardness.* A zero-NOT test for the seed is a monotone circuit of the same size
  (`Cslib.Circuits.Boolean.NegationTransfer.exists_monotone_of_isTest`). Its gate graph, with each
  input reading its edge, decides perfect matching on the subgraphs of the host
  (`Cslib.CryptoNotes.MonotoneMatching.MonotoneCircuit.accepts_ofCircuit`), so it has `2 ^ Ω(n)`
  gates, that is `2 ^ Ω(l)`.
* *Certificates.* Each left vertex names one of its at most three edges, and distinct left vertices
  name distinct partners. A one-to-one partner map is a permutation, so these assignments are the
  perfect matchings: `n` parts over an alphabet of three symbols.

The hosts are chosen, not constructed; `clique_of_seed` asks nothing about uniformity.

## Main results

* `Cslib.Circuits.Boolean.Signed.clique_negations`: randomized circuits of polynomial size for
  CLIQUE need `log₂ N - log₂ log₂ N - O(1)` NOT gates when `k m / log₂ m → ∞` and
  `k m ≤ ⌈m / 2⌉` eventually. For binary AND and OR gates with NOT gates and `k m ≤ ⌊m / 2⌋`,
  this improves the coefficient of `log log N` from two to one: [Nunley, Theorem 4][Nunley2026]
  proves `log N - 2 log log N - O(1)` in a richer model, with monotone real gates of fan-in up to
  `C log m`, adaptive threshold branches and no special wires.
* `Cslib.Circuits.Boolean.Signed.halfClique_negations`: the HALF-CLIQUE case, with either rounding
  of `m / 2`.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching], Theorem 1.1
  (the degree-three hosts, through `degreeThree_lower_bound`, a nonuniform variant of the second
  half of Theorem 1.1)
* [K. Sheshadri, *Derandomized sunflowers with sharp independence and a square-root
  exponent for monotone circuits*][Sheshadri2026Sunflowers] and
  [J. Nunley, *Monotone clique circuits, oracle wires and limited negations*][Nunley2026], through
  `Cslib.Circuits.Boolean.Signed.clique_of_seed`; Theorem 4 of the latter is the comparison point
-/

namespace Cslib.Circuits.Boolean.Signed

open Cslib.BitString.Graph Cslib.CryptoNotes.MonotoneMatching Convexity Filter

/-- The hosts of degree at most three on which perfect matching is hard. -/
private noncomputable def host (n : ℕ) : BipartiteGraph (Fin n) :=
  degreeThree_lower_bound.choose n

private theorem host_spec : (∀ n, DegreeAtMost (host n) 3) ∧
    NeedsExponentialSize fun n C => C.DecidesWithin (host n) HasPerfectMatching :=
  degreeThree_lower_bound.choose_spec

open Classical in
/-- The right neighbors of the left vertex `u`. -/
private noncomputable def neighbors (n : ℕ) (u : Fin n) : Finset (Fin n) := {w | (u, w) ∈ host n}

private theorem card_neighbors_le (n : ℕ) (u : Fin n) : (neighbors n u).card ≤ 3 := by
  have := (degreeAtMost_iff.1 (host_spec.1 n)).1 u
  rwa [show {w | (u, w) ∈ host n} = ↑(neighbors n u) by ext; simp [neighbors],
    Set.ncard_coe_finset] at this

/-- The `a`-th right neighbor of the left vertex `u`, if it has one. -/
private noncomputable def slot (n : ℕ) (u : Fin n) (a : Fin 3) : Option (Fin n) :=
  if h : (a : ℕ) < (neighbors n u).card then some ((neighbors n u).equivFin.symm ⟨a, h⟩) else none

private theorem exists_slot {n : ℕ} {u w : Fin n} (h : (u, w) ∈ host n) :
    ∃ a, slot n u a = some w := by
  have hw : w ∈ neighbors n u := by simp [neighbors, h]
  set i := (neighbors n u).equivFin ⟨w, hw⟩
  refine ⟨⟨i, i.isLt.trans_le (card_neighbors_le n u)⟩, ?_⟩
  simp [slot, i.isLt, i]

/-- The input bit of the `a`-th edge of the left vertex `u`. -/
private def bit (l : ℕ) (u : Fin (l / 3)) (a : Fin 3) : Fin l :=
  Fin.castLE (Nat.div_mul_le_self l 3) (finProdFinEquiv (u, a))

private theorem bit_injective (l : ℕ) : Function.Injective fun p : Fin (l / 3) × Fin 3 =>
    bit l p.1 p.2 :=
  (Fin.castLE_injective _).comp finProdFinEquiv.injective

/-- The edges of the host whose bits are set. -/
private def present (l : ℕ) (x : BitString l) : BipartiteGraph (Fin (l / 3)) :=
  {e | ∃ a, slot (l / 3) e.1 a = some e.2 ∧ x (bit l e.1 a) = true}

open Classical in
/-- The seed: the edges whose bits are set contain a perfect matching. -/
private noncomputable def matchingSeed (l : ℕ) : BooleanFunction l :=
  fun x => decide (HasPerfectMatching (present l x))

/-- A zero-NOT test for the seed decides perfect matching on the subgraphs of the host, so it has
`2 ^ Ω(l)` gates. -/
private theorem matchingSeed_hard :
    ∃ c, 0 < c ∧ ∀ᶠ l in atTop, ¬IsTest (2 ^ (l / c)) (matchingSeed l) := by
  obtain ⟨-, κ, hκ, n₀, bound⟩ := host_spec
  obtain ⟨k, hk, small⟩ := ForMathlib.eventually_two_pow_div_lt hκ
  refine ⟨3 * k, by positivity, ?_⟩
  have grows := Nat.tendsto_div_const_atTop (by decide : (3 : ℕ) ≠ 0)
  filter_upwards [grows.eventually small, grows.eventually_ge_atTop (max n₀ 4)]
    with l hsmall hl test
  obtain ⟨C, hC, size⟩ := NegationTransfer.exists_monotone_of_isTest test
  have : Nonempty (Fin (l / 3)) := ⟨⟨0, by omega⟩⟩
  -- Input `(u, a)` reads the `a`-th edge of `u`; the other inputs are never read.
  let var : Fin l → Fin (l / 3) × Fin (l / 3) :=
    Function.extend (fun p : Fin (l / 3) × Fin 3 => bit l p.1 p.2)
      (fun p => (p.1, (slot (l / 3) p.1 p.2).getD p.1)) fun _ => Classical.arbitrary _
  have reads (u a) : var (bit l u a) = (u, (slot (l / 3) u a).getD u) :=
    (bit_injective l).extend_apply _ _ (u, a)
  have decides : (MonotoneCircuit.ofCircuit C var).DecidesWithin (host (l / 3))
      HasPerfectMatching := by
    classical
    intro X hX
    rw [MonotoneCircuit.accepts_ofCircuit, hC]
    simp only [single, matchingSeed, decide_eq_true_eq]
    refine iff_of_eq (congrArg _ (Set.ext fun e => ⟨fun ⟨a, hs, hx⟩ => ?_, fun he => ?_⟩))
    · simpa [reads, hs] using hx
    · obtain ⟨a, hs⟩ := exists_slot (hX he)
      exact ⟨a, hs, by simpa [reads, hs] using he⟩
  have big := bound (l / 3) (le_of_max_le_left hl) _ decides
  rw [MonotoneCircuit.size_ofCircuit] at big
  have room : l ≤ l / 3 * (l / 3) := by
    have := Nat.lt_div_mul_add (a := l) (b := 3) (by decide)
    have := le_of_max_le_right hl
    nlinarith
  have lt := hsmall C.size (big.trans (by exact_mod_cast Nat.add_le_add_right room _))
  rw [Nat.div_div_eq_div_mul] at lt
  exact (lt.trans_le size).false

/-- A perfect matching of the set edges is certified by naming one edge at each left vertex. -/
private noncomputable def certificate (l e : ℕ) (he : e ≠ 0) :
    LocalMonotoneCert ((l + 1) ^ e) 3 (matchingSeed l) where
  Part := Fin (l / 3)
  Alphabet := Fin 3
  card_part_le := by
    simpa using (Nat.div_le_self l 3).trans ((Nat.le_succ l).trans (Nat.le_self_pow he _))
  card_alphabet_le := by simp
  pair u a v b := (slot (l / 3) u a).isSome ∧ (u ≠ v → slot (l / 3) u a ≠ slot (l / 3) v b)
  need u a i := i = bit l u a
  accepts_iff x := by
    classical
    simp only [matchingSeed, decide_eq_true_eq, hasPerfectMatching_iff, present, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨σ, hσ⟩
      choose a ha hx using hσ
      refine ⟨a, fun u v => ⟨by simp [ha u], fun ne => ?_⟩, fun u i hi => hi ▸ hx u⟩
      simpa [ha u, ha v] using σ.injective.ne ne
    · rintro ⟨a, valid, needed⟩
      have named (u) : ∃ w, slot (l / 3) u (a u) = some w :=
        Option.isSome_iff_exists.1 (valid u u).1
      choose τ hτ using named
      have injective : Function.Injective τ := fun u v same =>
        by_contra fun ne => (valid u v).2 ne (by rw [hτ, hτ, same])
      exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.1 injective),
        fun u => ⟨a u, hτ u, needed u _ rfl⟩⟩

/-- **Polynomial-size CLIQUE circuits need almost `log₂ N` negations when `k m / log₂ m → ∞` and
`k m ≤ ⌈m / 2⌉` eventually.** Here `large` says that `k m` eventually exceeds every multiple of
`log₂ m`, and `small` says that eventually `2 * k m ≤ m + 1`. On graphs with `m` vertices and `N`
unordered edge bits, for every polynomial size budget `N ^ A` and all large `m`, a randomized
circuit for `clique m (k m)` with pointwise success at least two thirds has at least
`⌊log₂ N⌋ - ⌊log₂ ⌊log₂ N⌋⌋ - D` NOT gates in its worst coin outcome. Size counts constant gates.
Both budgets apply to every coin outcome, including outcomes of probability zero.

Some upper limit on `k m` is needed: at `k m = m`, an AND of the edge bits decides the clique with
no NOT gates.

For binary AND and OR gates with NOT gates and `k m ≤ ⌊m / 2⌋`, this improves the coefficient of
`log log N` from two to one: [Nunley, Theorem 4][Nunley2026] proves `log N - 2 log log N - O(1)`
there, in a richer model with monotone real gates of fan-in up to `C log m`, adaptive threshold
branches and no special wires. The proof here is independent of that theorem; the colouring and
the control panels follow [Nunley, §13][Nunley2026]. -/
public theorem clique_negations (k : ℕ → ℕ)
    (large : ∀ c : ℕ, ∀ᶠ m in atTop, c * Nat.log 2 m ≤ k m)
    (small : ∀ᶠ m in atTop, 2 * k m ≤ m + 1) (A : ℕ) :
    ∃ D : ℕ, ∀ᶠ m in atTop, ∀ {ι : Type*} [Fintype ι] (p : StdSimplex ℝ ι)
      (cir : ι → Circuit signature (edgeCount m) 1) (q : ℕ),
      (∀ i, (cir i).size ≤ (edgeCount m) ^ A) →
      (∀ i, (cir i).program.cost notCost ≤ q) →
      (∀ x, (2 : ℝ) / 3 ≤ ∑ j, p.weights j *
        ((decide ((cir j).eval interpretation x 0 = clique m (k m) x)).toNat : ℝ)) →
      Nat.log 2 (edgeCount m) ≤ q + Nat.log 2 (Nat.log 2 (edgeCount m)) + D := by
  obtain ⟨c, hc, hard⟩ := matchingSeed_hard
  exact clique_of_seed k one_ne_zero (by simpa only [pow_one] using large) small matchingSeed hc 3
    hard (.of_forall fun l => ⟨certificate l 1 one_ne_zero⟩) A

/-- **Polynomial-size HALF-CLIQUE circuits need almost `log₂ N` negations.** On graphs with `m`
vertices and `N` unordered edge bits, for every polynomial size budget `N ^ A` and all large `m`,
a randomized circuit with pointwise success at least two thirds has at least
`⌊log₂ N⌋ - ⌊log₂ ⌊log₂ N⌋⌋ - D` NOT gates in its worst coin outcome. Size counts constant
gates. Both budgets apply to every coin outcome, including outcomes of probability zero. Either
rounding of `m / 2` is allowed. -/
public theorem halfClique_negations (k : ℕ → ℕ) (hk : ∀ m, k m = m / 2 ∨ k m = (m + 1) / 2)
    (A : ℕ) :
    ∃ D : ℕ, ∀ᶠ m in atTop, ∀ {ι : Type*} [Fintype ι] (p : StdSimplex ℝ ι)
      (cir : ι → Circuit signature (edgeCount m) 1) (q : ℕ),
      (∀ i, (cir i).size ≤ (edgeCount m) ^ A) →
      (∀ i, (cir i).program.cost notCost ≤ q) →
      (∀ x, (2 : ℝ) / 3 ≤ ∑ j, p.weights j *
        ((decide ((cir j).eval interpretation x 0 = clique m (k m) x)).toNat : ℝ)) →
      Nat.log 2 (edgeCount m) ≤ q + Nat.log 2 (Nat.log 2 (edgeCount m)) + D := by
  obtain ⟨c, hc, hard⟩ := matchingSeed_hard
  exact halfClique_of_seed k hk matchingSeed hc 3 hard
    (.of_forall fun l => ⟨certificate l 3 (by decide)⟩) A

end Cslib.Circuits.Boolean.Signed
