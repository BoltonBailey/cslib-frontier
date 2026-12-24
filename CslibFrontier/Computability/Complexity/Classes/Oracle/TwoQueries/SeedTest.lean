/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.HardTable
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Sampling
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.CircuitPRG
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Tactic.PolyTime

/-!
# Replacing the random strings by the outputs of a generator

[Fortnow2026, Section 6]. A verifier `V (q (x, ρ), z)` accepts at least `3/8` of the random
strings `ρ` of `r` bits when `z` is satisfiable, and none when it is not. As a circuit of size at
most `N` on `N` inputs it is fooled by a generator `F (z*, ·)` of `N` bits with seeds of `m` bits:
some seed is accepted exactly when `z` is satisfiable. Enumerating the seeds takes time
`2 ^ m`.

## Main definitions

* `Cslib.Complexity.TwoQueries.seedTest`: `V* (z)`, whether some seed is accepted.

## Main results

* `Cslib.Complexity.TwoQueries.seedTest_eq_true_iff`: `V*` decides satisfiability.
* `Cslib.Complexity.TwoQueries.exists_complexity_requestTest_le`: the circuit for `V (q (x, ρ), z)`
  has size polynomial in `|x| + |z|`.
* `Cslib.Complexity.TwoQueries.seedTest_eq_true_iff_of_sampling`: `V*` decides the satisfiability
  of the requests that the sampling of Corollary 9 covers.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM
  Turing.MultiTapeTM.ComputableInPolyTime Finset

/-- **The test `V*`** of [Fortnow2026, Section 6]: some seed of `m` bits, run through the generator
`F (zs, ·)`, gives a random string whose first `r` bits make the verifier `V` accept the request
`q (x, ·)` and the string `z`. -/
def seedTest (F : Str × Str → Str) (V : Str × Str → Bool) (q : Str × Str → Str) (m r : ℕ)
    (x zs z : Str) : Bool :=
  (BitString.enumList m).any fun σ => V (q (x, (F (zs, σ)).take r), z)

/-- **`V*` decides satisfiability** [Fortnow2026, Section 6]. Let the generator output `2 ^ k ≥ r`
bits on seeds of `m` bits and fool, up to `1 / 2 ^ k`, the test that `V` induces on the first `r`
bits (a circuit of size at most `2 ^ k`, by `exists_complexity_requestTest_le`). If `V` accepts
only satisfiable `z`, and a satisfiable `z` is accepted for at least `3/8` of the random strings of
`r` bits, then `V* (z)` holds exactly when `z` is satisfiable. -/
theorem seedTest_eq_true_iff {F : Str × Str → Str} {V : Str × Str → Bool} {q : Str × Str → Str}
    {m r k : ℕ} {x zs z : Str} {C : BooleanFunction (2 ^ k)}
    (hC : ∀ y, C y = V (q (x, (List.ofFn y).take r), z)) (hk : 3 ≤ k) (hrk : r ≤ 2 ^ k)
    (hlen : ∀ σ : Str, σ.length = m → (F (zs, σ)).length = 2 ^ k)
    (hfool : |(#{σ : Fin m → Bool | C (fun i => (F (zs, List.ofFn σ)).getD i false) = true} : ℝ) /
        2 ^ m - (#{y : BitString (2 ^ k) | C y = true} : ℝ) / 2 ^ (2 ^ k)| ≤ 1 / 2 ^ k)
    (hVs : ∀ u, V (u, z) = true → z ∈ (encCNF '' SAT : Set Str))
    (hacc : z ∈ (encCNF '' SAT : Set Str) →
      3 * 2 ^ r ≤ 8 * acceptCount (fun y => V (q y, z)) x r) :
    seedTest F V q m r x zs z = true ↔ z ∈ (encCNF '' SAT : Set Str) := by
  unfold seedTest
  rw [List.any_eq_true]
  constructor
  · rintro ⟨σ, -, hσ⟩
    exact hVs _ hσ
  · intro hz
    have hcount : #{y : BitString (2 ^ k) | C y = true} =
        2 ^ (2 ^ k - r) * acceptCount (fun y => V (q y, z)) x r := by
      simp only [hC]
      exact BitString.card_filter_take hrk (fun w => V (q (x, w), z) = true)
    have h8 : 8 ≤ 2 ^ k := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hacc' : 3 * 2 ^ (2 ^ k) ≤ 8 * #{y : BitString (2 ^ k) | C y = true} := by
      rw [hcount]
      have h := Nat.mul_le_mul_left (2 ^ (2 ^ k - r)) (hacc hz)
      calc 3 * 2 ^ (2 ^ k) = 3 * (2 ^ r * 2 ^ (2 ^ k - r)) := by
            rw [← pow_add, Nat.add_sub_cancel' hrk]
        _ = 2 ^ (2 ^ k - r) * (3 * 2 ^ r) := by ring
        _ ≤ 2 ^ (2 ^ k - r) * (8 * acceptCount (fun y => V (q y, z)) x r) := h
        _ = 8 * (2 ^ (2 ^ k - r) * acceptCount (fun y => V (q y, z)) x r) := by ring
    obtain ⟨σ, hσ⟩ := exists_seed_of_fooling (k := k) (m := m)
      (G := fun σ => F (zs, σ)) (C := C) h8 hfool hacc'
    refine ⟨List.ofFn σ, BitString.mem_enumList.mpr List.length_ofFn, ?_⟩
    have hl : (F (zs, List.ofFn σ)).length = 2 ^ k := hlen _ List.length_ofFn
    rw [hC] at hσ
    simpa only [List.ofFn_getD_eq_of_length false hl] using hσ

/-- **The test is a small circuit.** For polynomial-time `V` and `q` and a polynomial `rl`, the test
`y ↦ V (q (x, first rl (|x|) bits of y), z)` on `L` inputs has circuits of size polynomial in
`|x| + |z|`, as soon as `L ≥ rl (2 |x| + 1 + |z|)`. -/
theorem exists_complexity_requestTest_le (rl : Polynomial ℕ) {V : Str × Str → Bool}
    {q : Str × Str → Str} (hV : ComputableInPolyTime V (encProd encBits encBits) encBool)
    (hq : ComputableInPolyTime q (encProd encBits encBits) encBits) :
    ∃ c a : ℕ, ∀ (x z : Str) (L : ℕ), rl.eval (2 * x.length + 1 + z.length) ≤ L →
      complexity interpretation (single fun y : BitString L =>
        V (q (x, (List.ofFn y).take (rl.eval x.length)), z)) ≤
          c * (2 * x.length + 1 + z.length + 1) ^ a := by
  have _ := unary_eval rl
  have hV' : ComputableInPolyTime
      (fun t : (Str × Str) × List Bool =>
        V (q (t.1.1, t.2.take (rl.eval t.1.1.length)), t.1.2))
      (encProd (encProd encBits encBits) encBits) encBool := by
    polytime
  obtain ⟨c, a, h⟩ := exists_complexity_verifierTest_le (enc := encProd encBits encBits) rl hV'
  refine ⟨c, a, fun x z L hL => ?_⟩
  have hlen : (encProd encBits encBits (x, z)).length = 2 * x.length + 1 + z.length := by
    simp
  have hmono : rl.eval x.length ≤ rl.eval (2 * x.length + 1 + z.length) :=
    Polynomial.eval_mono rl (by omega)
  have := (h (x, z)).2 L (hlen ▸ hL)
  rw [hlen] at this
  convert this using 3
  funext y
  dsimp only
  rw [List.take_take, Nat.min_eq_left hmono]

open Classical in
/-- **`V*` decides the satisfiability of a short request** [Fortnow2026, Section 6]. Let `V` and `q`
be as in `sampling_decode` at an `x` with at least `3/8` gaps among the requests of `rl (|x|)` bits,
let `z` be a request of length at most `mm`, and let `k ≥ 3` with `2 ^ k` at least the number of
random bits and the size, by `exists_complexity_requestTest_le`, of the circuit that tests `V` on
`z`. If the generator `F (zs, ·)` has outputs of `2 ^ k` bits and fools the circuits of size at most
`2 ^ k`, then `V* (z)` holds exactly when `z` is satisfiable. -/
theorem seedTest_eq_true_iff_of_sampling {F : Str × Str → Str} {V : Str × Str → Bool}
    {q : Str × Str → Str} {E : Set Str} {rl : Polynomial ℕ} {c a mm k m : ℕ} {x zs z : Str}
    (hVs : ∀ u z, V (u, z) = true → z ∈ (encCNF '' SAT : Set Str))
    (hVc : ∀ u z, u ∉ (encCNF '' SAT : Set Str) → u ∉ E → z.length ≤ u.length →
      (V (u, z) = true ↔ z ∈ (encCNF '' SAT : Set Str)))
    (hq : ∀ r, mm ≤ (q (x, r)).length)
    (hgap : 3 * 2 ^ rl.eval x.length ≤ 8 * acceptCount
      (fun y => decide (q y ∉ (encCNF '' SAT : Set Str) ∧ q y ∉ E)) x (rl.eval x.length))
    (hc : ∀ L : ℕ, rl.eval (2 * x.length + 1 + z.length) ≤ L →
      complexity interpretation (single fun y : BitString L =>
        V (q (x, (List.ofFn y).take (rl.eval x.length)), z)) ≤
          c * (2 * x.length + 1 + z.length + 1) ^ a)
    (hz : z.length ≤ mm) (hk : 3 ≤ k) (hrl : rl.eval (2 * x.length + 1 + mm) ≤ 2 ^ k)
    (hcirc : c * (2 * x.length + 1 + mm + 1) ^ a ≤ 2 ^ k)
    (hlen : ∀ σ : Str, σ.length = m → (F (zs, σ)).length = 2 ^ k)
    (hfool : ∀ C : BooleanFunction (2 ^ k), complexity interpretation (single C) ≤ 2 ^ k →
      |(#{σ : Fin m → Bool | C (fun i => (F (zs, List.ofFn σ)).getD i false) = true} : ℝ) /
        2 ^ m - (#{y : BitString (2 ^ k) | C y = true} : ℝ) / 2 ^ (2 ^ k)| ≤ 1 / 2 ^ k) :
    seedTest F V q m (rl.eval x.length) x zs z = true ↔ z ∈ (encCNF '' SAT : Set Str) := by
  have hr : rl.eval (2 * x.length + 1 + z.length) ≤ 2 ^ k :=
    (Polynomial.eval_mono rl (by omega)).trans hrl
  have hrk : rl.eval x.length ≤ 2 ^ k := (Polynomial.eval_mono rl (by omega)).trans hr
  have hsize : c * (2 * x.length + 1 + z.length + 1) ^ a ≤ 2 ^ k :=
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) a)).trans hcirc
  have hdec := sampling_decode hVs hVc hq hgap hz
  exact seedTest_eq_true_iff (C := fun y => V (q (x, (List.ofFn y).take (rl.eval x.length)), z))
    (fun _ => rfl) hk hrk hlen
    (hfool (fun y => V (q (x, (List.ofFn y).take (rl.eval x.length)), z))
      ((hc _ hr).trans hsize))
    (fun u h => hVs _ _ h) hdec.2

end Cslib.Complexity.TwoQueries
