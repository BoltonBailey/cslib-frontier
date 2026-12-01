/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof
public import CslibFrontier.Computability.Circuit.Boolean.Smolensky.RankProperty
import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.ConstDepth
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-!
# Largeness and Usefulness of the $\mathbb{F}_p$-Rank Property Against AC⁰[p]

Packages the finite largeness and size–depth tradeoffs of
`CslibFrontier.Computability.Circuit.Boolean.Smolensky.RankProperty` into the `NaturalProof`
predicates `IsLarge` and `IsUseful (AC0Mod p)` for every prime `p`. Kept separate from
`Smolensky.RankProperty` so clients of the finite lower bounds alone (such as
`CslibFrontier.Computability.Circuit.Boolean.Razborov.MiddleSlice` and
`CslibFrontier.Computability.Circuit.Boolean.Smolensky.Majority`) do not import `NaturalProof` and
its polynomial-time Turing machine, MCSP, and PRG dependencies.

**Scope and open gap.** This module proves only **largeness** (`isLarge_rankPropertyMod`) and
**usefulness** against `AC0Mod p` (`isUseful_AC0Mod_rankPropertyMod`); it does **not** prove
constructivity (`truthTableLanguage (rankPropertyMod p) ∈ P/poly`) or `IsNatural` for odd primes
`p`. At `p = 2`, `Cslib.Circuits.Boolean.Razborov.isUseful_AC0Mod_two_rankProperty` specializes
`isUseful_AC0Mod_rankPropertyMod 2`, and `P/poly`-naturalness is in
`CslibFrontier.Computability.Circuit.Boolean.Razborov.Natural`; odd-prime constructivity,
naturalness, and CIKK learning remain open under
[#798](https://github.com/cslib-community/cslib-frontier/issues/798).

## Main results

* `Cslib.Circuits.Boolean.Smolensky.isLarge_rankPropertyMod`: `IsLarge (rankPropertyMod p)`.
* `Cslib.Circuits.Boolean.Smolensky.isUseful_AC0Mod_rankPropertyMod`:
  `IsUseful (AC0Mod p) (rankPropertyMod p)`.

## References

* [A. A. Razborov, *Lower bounds on the size of bounded depth circuits over a complete basis with
  logical addition*][Razborov1987]
* [R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*][Smolensky1987]
* [A. A. Razborov, S. Rudich, *Natural proofs*, §3.2][RazborovRudich1997]
* [M. L. Carmosino, R. Impagliazzo, V. Kabanets, A. Kolokolova, *Learning algorithms from natural
  proofs*, Theorem 5.3 (p. 10:19) and p. 10:20][CarmosinoImpagliazzoKabanetsKolokolova2016]
-/

public section

namespace Cslib.Circuits.Boolean.Smolensky

open Cslib.Circuits.Boolean.NaturalProof Filter

/-- **Largeness**: at least half of all `n`-bit Boolean functions belong to `rankPropertyMod p`, so
`rankPropertyMod p` is large (with exponent `c = 1`). -/
theorem isLarge_rankPropertyMod (p : ℕ) [Fact p.Prime] : IsLarge (rankPropertyMod p) := by
  refine ⟨1, (eventually_ge_atTop 1).mono fun n hn => ?_⟩
  have h2 : 2 ≤ 2 ^ (1 * n) := by
    rw [one_mul]
    exact Nat.le_self_pow (by omega) 2
  rw [rankPropertyMod_apply]
  exact (two_pow_two_pow_le_two_mul_ncard_rankTestMod p n _).trans (Nat.mul_le_mul_right _ h2)

/-- **Usefulness against `AC0Mod p`**: for every prime `p`, the slices of every language in
`AC0Mod p` eventually fail `rankPropertyMod p` [Razborov1987] [Smolensky1987]
[RazborovRudich1997] [CarmosinoImpagliazzoKabanetsKolokolova2016]. Constructivity for odd `p`
remains open under [#798](https://github.com/cslib-community/cslib-frontier/issues/798). -/
theorem isUseful_AC0Mod_rankPropertyMod (p : ℕ) [Fact p.Prime] :
    IsUseful (AC0Mod p) (rankPropertyMod p) := by
  refine IsUseful.of_eventually_constDepth (I := Unbounded.extInterpretation (modGate p))
    fun d s hs => ?_
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨c, k, hsk⟩ := polynomiallyBounded_iff_le.mp hs
  have hpoly : PolynomiallyBounded fun ℓ =>
      5 * (100 * (((p - 1) * (ℓ + 1)) ^ (d + 1) + 1) ^ 2 + 1) *
        (c * (100 * (((p - 1) * (ℓ + 1)) ^ (d + 1) + 1) ^ 2 + 1) ^ k) := by
    fun_prop
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hpoly.eventually_lt_two_pow.and (eventually_ge_atTop 1))
  filter_upwards [eventually_ge_atTop (100 * (((p - 1) * L) ^ (d + 1) + 1) ^ 2 + L)] with
    m hm Cm hCd hCs f hf hCc
  set j := Nat.findGreatest (fun ℓ => 100 * (((p - 1) * ℓ) ^ (d + 1) + 1) ^ 2 ≤ m + 1) m with hj
  have hPL : 100 * (((p - 1) * L) ^ (d + 1) + 1) ^ 2 ≤ m + 1 := by omega
  have hLj : L ≤ j := Nat.le_findGreatest (by omega) hPL
  have hjm : 100 * (((p - 1) * j) ^ (d + 1) + 1) ^ 2 ≤ m + 1 := by
    rw [hj]
    exact Nat.findGreatest_spec (P := fun ℓ => 100 * (((p - 1) * ℓ) ^ (d + 1) + 1) ^ 2 ≤ m + 1)
      (show L ≤ m by omega) hPL
  have hQ : m + 1 ≤ 100 * (((p - 1) * (j + 1)) ^ (d + 1) + 1) ^ 2 + 1 := by
    rcases Nat.lt_or_ge j m with hlt | hge
    · have := Nat.findGreatest_is_greatest (P :=
      fun ℓ => 100 * (((p - 1) * ℓ) ^ (d + 1) + 1) ^ 2 ≤ m + 1)
        (n := m) (k := j + 1) (by rw [← hj]; omega) (by omega)
      simp only [not_le] at this; omega
    · have h1 : j + 1 ≤ (p - 1) * (j + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : (p - 1) * (j + 1) ≤ ((p - 1) * (j + 1)) ^ (d + 1) := Nat.le_self_pow (by omega) _
      have h3 : ((p - 1) * (j + 1)) ^ (d + 1) + 1 ≤ (((p - 1) * (j + 1)) ^ (d + 1) + 1) ^ 2 :=
        Nat.le_self_pow (by omega) _
      omega
  obtain ⟨hlt, hj1⟩ := hL j hLj
  have htrade := two_mul_two_pow_le_size_of_mem_rankPropertyMod hj1 hjm hf hCc
    (hCd.trans (Nat.le_succ d))
  have hsize : Cm.size ≤ c * (100 * (((p - 1) * (j + 1)) ^ (d + 1) + 1) ^ 2 + 1) ^ k :=
    hCs.trans ((hsk m).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hQ k)))
  have : 5 * (m + 1) * Cm.size ≤
      5 * (100 * (((p - 1) * (j + 1)) ^ (d + 1) + 1) ^ 2 + 1) *
        (c * (100 * (((p - 1) * (j + 1)) ^ (d + 1) + 1) ^ 2 + 1) ^ k) := by gcongr
  omega

end Cslib.Circuits.Boolean.Smolensky
