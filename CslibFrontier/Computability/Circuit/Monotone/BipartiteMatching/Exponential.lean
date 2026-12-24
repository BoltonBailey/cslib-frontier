/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.BipartiteMatching
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import Cslib.Computability.Circuit.Complexity
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Circuits.OfCircuit
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Graph.Bipartite
import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.LowerBound
import CslibFrontier.Tactic.LinarithCast

/-!
# Monotone circuits for perfect matching need exponential size

Every monotone circuit that decides whether a subgraph of `K_{n,n}` has a perfect matching has
`2 ^ Ω(n)` gates. This improves Razborov's `n ^ Ω(log n)`
(`Cslib.Circuits.Monotone.two_pow_sq_lt_size_of_computes_bipartitePerfectMatching`) and is
optimal up to the constant in the exponent, since `O(n 2ⁿ)` gates suffice.

The proof is that of note 000153 of crypto-notes, ported in
`CslibFrontier/Computability/Circuit/Monotone/MatchingExponential`. The note bounds the size of
the gate graph of a circuit, which counts the `n * n` inputs as nodes
(`MonotoneMatching.matching_lower_bound`); a library circuit gives such a graph
(`MonotoneMatching.MonotoneCircuit.ofCircuit`), and the inputs are absorbed by halving the
exponent.

## Main results

* `Cslib.Circuits.Monotone.two_pow_div_lt_size_of_computes_bipartitePerfectMatching`: for some
  `k > 0` and all large `n`, a monotone circuit computing perfect matching on `K_{n,n}` has more
  than `2 ^ (n / k)` gates.
* `Cslib.Circuits.Monotone.two_pow_div_lt_ecomplexity_bipartitePerfectMatching`: the same bound
  for the monotone complexity of perfect matching.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching],
  Theorem 1.1
-/

public section

namespace Cslib.Circuits.Monotone

open Filter Cslib.CryptoNotes.MonotoneMatching

/-- A gate-graph bound that is exponential in `n`, minus the `n * n` input nodes, is still
exponential: `2 ^ (c n) ≤ n² + s` gives `2 ^ (n / k) < s` for large `n`, where `k = ⌈2 / c⌉`. -/
private theorem eventually_two_pow_div_lt {c : ℝ} (hc : 0 < c) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, (2 : ℝ) ^ (c * n) ≤ n * n + s →
      2 ^ (n / k) < s := by
  refine ⟨⌈2 / c⌉₊, Nat.ceil_pos.2 (by positivity), ?_⟩
  have r1 : (1 : ℝ) < 2 ^ (c / 2) := Real.one_lt_rpow (by norm_num) (by positivity)
  have small := (tendsto_pow_const_div_const_pow_of_one_lt 2 r1).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  filter_upwards [small, eventually_ge_atTop 1] with n hn hn1 s hs
  set t : ℝ := ((2 : ℝ) ^ (c / 2)) ^ n with ht
  have tpos : 0 < t := by positivity
  have tval : t = (2 : ℝ) ^ (c / 2 * n) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have tsq : (2 : ℝ) ^ (c * n) = t * t := by
    rw [tval, ← Real.rpow_add (by norm_num)]
    ring_nf
  have nsq : (n : ℝ) ^ 2 < t / 2 := by
    rw [div_lt_iff₀ tpos] at hn
    linarith
  have t2 : 2 ≤ t := by cast_linarith [Nat.one_le_pow 2 n hn1]
  -- `2 ^ (n / k) ≤ t`, because `n / k ≤ n c / 2`.
  have lower : ((2 ^ (n / ⌈2 / c⌉₊ : ℕ) : ℕ) : ℝ) ≤ t := by
    rw [tval, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hk : (2 / c : ℝ) ≤ ⌈2 / c⌉₊ := Nat.le_ceil _
    have kpos : (0 : ℝ) < ⌈2 / c⌉₊ := by exact_mod_cast Nat.ceil_pos.2 (by positivity)
    calc ((n / ⌈2 / c⌉₊ : ℕ) : ℝ) ≤ n / ⌈2 / c⌉₊ := Nat.cast_div_le
      _ ≤ n / (2 / c) := div_le_div_of_nonneg_left (by positivity) (by positivity) hk
      _ = c / 2 * n := by field_simp
  have : t < (s : ℝ) := by nlinarith
  exact_mod_cast lower.trans_lt this

/-- The gate graph of a circuit that computes perfect matching, whose input `i` reads the pair
numbered `i`, decides perfect matching. -/
private theorem decides_ofCircuit {n : ℕ} {C : Circuit signature (n * n) 1}
    (hC : C.Computes interpretation (single (bipartitePerfectMatching n))) :
    (MonotoneCircuit.ofCircuit C finProdFinEquiv.symm).Decides HasPerfectMatching := by
  classical
  intro X
  rw [MonotoneCircuit.accepts_ofCircuit, hC, single, bipartitePerfectMatching_eq_true_iff,
    hasPerfectMatching_iff]
  simp [BipartiteMatching.HasPerfectMatching, BipartiteMatching.graph]

/-- A boundary check of the transfer on the diagonal host of `K_{2,2}`. The gate graph of every
circuit that computes perfect matching accepts both diagonal edges, and rejects either one of them
alone, which leaves a right vertex unmatched. -/
private example (C : Circuit signature (2 * 2) 1)
    (hC : C.Computes interpretation (single (bipartitePerfectMatching 2))) :
    (MonotoneCircuit.ofCircuit C finProdFinEquiv.symm).Accepts {e | e.1 = e.2} ∧
      ∀ i : Fin 2,
        ¬(MonotoneCircuit.ofCircuit C finProdFinEquiv.symm).Accepts {e | e.1 = e.2 ∧ e.1 ≠ i} := by
  refine ⟨(decides_ofCircuit hC _).2 (hasPerfectMatching_iff.2 ⟨1, fun u => rfl⟩), fun i h => ?_⟩
  refine HasSurplus.not_hasPerfectMatching ⟨∅, {i}, fun e he => ?_, rfl⟩
    ((decides_ofCircuit hC _).1 h)
  obtain ⟨same, ne⟩ := he
  simp [← same, ne]

/-- **Monotone circuits for perfect matching need exponential size** [Anthropic, Theorem
1.1][AnthropicCryptoNotes2026MonotoneMatching]. For some `k > 0` and all large `n`, every
monotone circuit computing whether a subgraph of `K_{n,n}` has a perfect matching has more than
`2 ^ (n / k)` gates. -/
theorem two_pow_div_lt_size_of_computes_bipartitePerfectMatching :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop, ∀ C : Circuit signature (n * n) 1,
      C.Computes interpretation (single (bipartitePerfectMatching n)) → 2 ^ (n / k) < C.size := by
  obtain ⟨c, hc, n₀, bound⟩ := matching_lower_bound
  obtain ⟨k, hk, eventually⟩ := eventually_two_pow_div_lt hc
  refine ⟨k, hk, ?_⟩
  filter_upwards [eventually, eventually_ge_atTop n₀] with n hn hn₀ C hC
  have := bound n hn₀ _ (decides_ofCircuit hC)
  rw [MonotoneCircuit.size_ofCircuit] at this
  exact hn C.size (by exact_mod_cast this)

/-- The monotone complexity of perfect matching on `K_{n,n}` is `2 ^ Ω(n)`
[Anthropic, Theorem 1.1][AnthropicCryptoNotes2026MonotoneMatching]. -/
theorem two_pow_div_lt_ecomplexity_bipartitePerfectMatching :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n : ℕ in atTop, ((2 ^ (n / k) : ℕ) : ℕ∞) <
      ecomplexity interpretation (single (bipartitePerfectMatching n)) := by
  obtain ⟨k, hk, bound⟩ := two_pow_div_lt_size_of_computes_bipartitePerfectMatching
  refine ⟨k, hk, bound.mono fun n hn => ?_⟩
  rw [← ENat.add_one_le_iff (ENat.natCast_ne_top _), le_ecomplexity_iff]
  intro C hC
  exact_mod_cast hn C hC

end Cslib.Circuits.Monotone
