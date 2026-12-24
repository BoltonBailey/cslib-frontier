/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

-- upstream: local-only (external comparison clients)

import CslibFrontier.Computability.Circuit.Boolean.HalfCliqueNegations
import HalfClique.WalshCertificate
import Lean.Util.CollectAxioms

/-!
# HALF-CLIQUE at a logarithmic negation deficit

The Walsh construction supplies both hypotheses of the native transfer. The
seed, alphabet and certificate representation disappear from the conclusion.
-/

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString.Graph Convexity Filter

namespace Cslib.Circuits.Boolean.Signed

/-- On graphs with m vertices and N unordered edge bits, at every sufficiently large
length a circuit of size at most N^A with pointwise success at least two thirds
needs at least log₂ N minus log₂ log₂ N minus an additive constant negations.
Size counts constant gates. Both resources are bounded at every coin outcome,
including outcomes of probability zero. Either rounding is allowed. -/
theorem halfClique_negations (k : ℕ → ℕ) (hk : ∀ m, k m = m / 2 ∨ k m = (m + 1) / 2)
    (A : ℕ) :
    ∃ D : ℕ, ∀ᶠ m in atTop, ∀ {ι : Type*} [Fintype ι] (p : StdSimplex ℝ ι)
      (cir : ι → Circuit signature (edgeCount m) 1) (q : ℕ),
      (∀ i, (cir i).size ≤ (edgeCount m) ^ A) →
      (∀ i, (cir i).program.cost notCost ≤ q) →
      (∀ x, (2 : ℝ) / 3 ≤ ∑ j, p.weights j *
        ((decide ((cir j).eval interpretation x 0 = clique m (k m) x)).toNat : ℝ)) →
      Nat.log 2 (edgeCount m) ≤ q + Nat.log 2 (Nat.log 2 (edgeCount m)) + D := by
  obtain ⟨r, hr, _, size⟩ := WalshSeed.exponential
  refine halfClique_of_seed k hk (WalshSeed.seed r) (c := 4 * r ^ 16) (by positivity)
    (2 ^ (r ^ 16)) ?_ ?_ A
  · filter_upwards [eventually_ge_atTop ((384 + 4 * r ^ 16) * (4 * r ^ 16))] with l hl
    exact fun test => (lt_irrefl _ (size l hl _ test))
  · filter_upwards [eventually_ge_atTop (r ^ 16)] with l hl
    obtain ⟨P, B, ip, ib, hp, hb, pair, need, ok⟩ := WalshSeed.linear_certificate hr hl
    exact ⟨{ Part := P
             Alphabet := B
             instPart := ip
             instAlphabet := ib
             card_part_le := hp.trans ((Nat.le_succ _).trans (Nat.le_self_pow (by decide) _))
             card_alphabet_le := hb
             pair := pair
             need := need
             accepts_iff := ok }⟩

open Lean in
run_cmd do
  let axioms ← collectAxioms ``halfClique_negations
  logInfo m!"halfClique_negations depends on {axioms}"
  for ax in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end Cslib.Circuits.Boolean.Signed
