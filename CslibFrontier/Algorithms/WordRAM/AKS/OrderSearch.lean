/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.NatGcd
import Mathlib.Tactic.Linarith

import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# The search for `r` in the AKS algorithm on the word RAM

Step 2 of the AKS algorithm [Agrawal, Kayal, Saxena, Section 4][AKS2004] finds the least `r` such
that the multiplicative order of `n` modulo `r` exceeds a bound `L`. As in the proof of their
Theorem 5.1, the program tries `r = 2, 3, …` in turn. It accepts `r` when `gcd(n, r) = 1` and
`n^k mod r ≠ 1` for every `1 ≤ k ≤ L`; for `r ≥ 2` this is the order condition
(`Cslib.AKS.lt_orderOf_iff`). The powers are computed by one multiplication modulo `r` each, and
the gcd by Euclid's algorithm (`Cslib.WordRAM.NatGcd.program`). Given any `r₀ ≥ 2`
satisfying the condition, the search stops at some `2 ≤ r ≤ r₀` satisfying it, within a number of
instructions polynomial in `r₀` and `L`.

## Main definitions

* `Cslib.Algorithms.WordRAM.AKS.OrderSearch.Good`: the condition tested for one `r`.
* `Cslib.Algorithms.WordRAM.AKS.OrderSearch.program`: the search.
* `Cslib.Algorithms.WordRAM.AKS.OrderSearch.time`: its instruction bound.

## Main results

* `Cslib.Algorithms.WordRAM.AKS.OrderSearch.exec`: the search stops at an `r ≤ r₀` satisfying the
  condition, within `time L r₀` instructions.

## References

* [M. Agrawal, N. Kayal, N. Saxena, *PRIMES is in P*][AKS2004]
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.AKS.OrderSearch

open Cslib.WordRAM

/-- The condition tested for `r`: `n` is coprime to `r` and no `n^k` with `1 ≤ k ≤ L` is `1`
modulo `r`. -/
def Good (n L r : ℕ) : Prop := n.Coprime r ∧ ∀ k, 1 ≤ k → k ≤ L → n ^ k % r ≠ 1

/-- The number `n`, preserved. -/
abbrev n : Fin 13 := 0
/-- The bound `L` on the order, preserved. -/
abbrev L : Fin 13 := 1
/-- The candidate `r`, and the output. -/
abbrev r : Fin 13 := 2
/-- `1` once a candidate is accepted. -/
abbrev found : Fin 13 := 3
/-- Constant one. -/
abbrev one : Fin 13 := 4
/-- `n mod r`. -/
abbrev nr : Fin 13 := 5
/-- The power `n^k mod r`. -/
abbrev p : Fin 13 := 6
/-- The exponent `k`. -/
abbrev k : Fin 13 := 7
/-- `1` while no power `n^j` with `1 ≤ j ≤ k` is `1` modulo `r`. -/
abbrev ok : Fin 13 := 8
/-- First argument of the gcd, and its result. -/
abbrev ga : Fin 13 := 9
/-- Second argument of the gcd. -/
abbrev gb : Fin 13 := 10

/-- Euclid's algorithm runs on `ga`, `gb` and two scratch registers. -/
def gcdMap : Fin 4 → Fin 13 := ![ga, gb, 11, 12]

theorem gcdMap_injective : gcdMap.Injective := by decide

@[local wram_simps] private theorem gcdMap_regs :
    gcdMap NatGcd.a = ga ∧ gcdMap NatGcd.b = gb := ⟨rfl, rfl⟩

/-- One more power: `p := p · (n mod r) mod r`, and record whether it is `1`. -/
def powBody : Code .standard 13 := ram[
  p ← p * nr; p ← p % r; k ← k + one; if p = one then [ ok ← #0 ] else [ ok ← ok ] ]

/-- Test the powers `n^k mod r` for `1 ≤ k ≤ L`. -/
def powers : Code .standard 13 :=
  .seq (ram[ nr ← n % r; p ← one; k ← #0; ok ← #1 ]) (.loop (.lt k L) powBody)

/-- Accept `r` if `gcd(n, r) = 1` and no small power is `1`; otherwise try `r + 1`. -/
def accept : Code .standard 13 := ram[
  if ga = one then [ if ok = one then [ found ← #1 ] else [ r ← r + one ] ] else [ r ← r + one ] ]

/-- Test one candidate. -/
def body : Code .standard 13 :=
  .seq powers (.seq (ram[ ga ← n; gb ← r ]) (.seq (NatGcd.program.rename gcdMap) accept))

/-- Try `r = 2, 3, …` until one is accepted. -/
def program : Code .standard 13 :=
  .seq (ram[ one ← #1; r ← #2; found ← #0 ]) (.loop (.lt found one) body)

/-- The instruction bound of `program`. -/
def time (L r₀ : ℕ) : ℕ := (2 * r₀ + 1) * (8 * L + 5 * r₀ + 20) + 5

private theorem powers_exec {w : ℕ} (x : Data 13) {N L₀ R : ℕ} (hn : x.regs n = N)
    (hL : x.regs L = L₀) (hr : x.regs r = R) (h1 : x.regs one = 1) (hR : 2 ≤ R)
    (hfN : Fits w N) (hfR : Fits w (R * R)) (hfL : Fits w (L₀ + 1)) :
    ∃ y, ExecWithin w powers x y (8 * L₀ + 6) ∧ y.regs ok ≤ 1 ∧
      (y.regs ok = 1 ↔ ∀ j, 1 ≤ j → j ≤ L₀ → N ^ j % R ≠ 1) := by
  have hR0 : 0 < R := by omega
  let J (j : ℕ) (y : Data 13) : Prop :=
    y.regs p = N ^ j % R ∧ y.regs ok ≤ 1 ∧ (y.regs ok = 1 ↔ ∀ b, 1 ≤ b → b ≤ j → N ^ b % R ≠ 1)
  have hNR_le : N % R ≤ N := Nat.mod_le N R
  wram_exec [powers, hn, hr, h1]
  wram_loop_count J limit L₀ cost 6 [hL]
  · exact ⟨by rw [pow_zero, Nat.mod_eq_of_lt (by omega : 1 < R)], by simp⟩
  · intro j hlt v m hj ⟨hyp, hyok, hyiff⟩
    have hPR : N ^ j % R < R := Nat.mod_lt _ hR0
    have hNR : N % R < R := Nat.mod_lt _ hR0
    have hmul : N ^ j % R * (N % R) < R * R := Nat.mul_lt_mul'' hPR hNR
    have hmod : N ^ j % R * (N % R) % R = N ^ (j + 1) % R := by
      rw [← Nat.mul_mod, pow_succ]
    have hmod_lt : N ^ (j + 1) % R < R := Nat.mod_lt _ hR0
    have hR_le : R ≤ R * R := Nat.le_mul_self R
    have hiff : (∀ b, 1 ≤ b → b ≤ j + 1 → N ^ b % R ≠ 1) ↔
        (∀ b, 1 ≤ b → b ≤ j → N ^ b % R ≠ 1) ∧ N ^ (j + 1) % R ≠ 1 := by
      constructor
      · intro h; exact ⟨fun b hb hbK => h b hb (by omega), h (j + 1) (by omega) le_rfl⟩
      · rintro ⟨h, hK1⟩ b hb hbK
        rcases Nat.lt_or_ge b (j + 1) with hlt' | hge
        · exact h b hb (by omega)
        · rw [show b = j + 1 by omega]; exact hK1
    wram_exec [powBody, hj, hyp, hr, h1, hmod] <;>
      { wram_simp [hj, hyok, hyiff, hiff]; simp [hc] }
  · rintro v m - ⟨-, hyok, hyiff⟩
    exact ⟨by omega, hyok, hyiff⟩

/-- **The search for `r`.** If some `r₀ ≥ 2` satisfies `Good n L r₀`, and the word size holds
`n`, `r₀²` and `L + 1`, the search stops within `time L r₀` instructions at some `2 ≤ r ≤ r₀`
satisfying `Good n L r`, preserving `n` and `L`. -/
theorem exec {w : ℕ} (x : Data 13) {N L₀ r₀ : ℕ} (hn : x.regs n = N) (hL : x.regs L = L₀)
    (hr₀ : 2 ≤ r₀) (hgood : Good N L₀ r₀) (hfN : Fits w N) (hfR : Fits w (r₀ * r₀))
    (hfL : Fits w (L₀ + 1)) :
    ∃ y, ExecWithin w program x y (time L₀ r₀) ∧ 2 ≤ y.regs r ∧ y.regs r ≤ r₀ ∧
      Good N L₀ (y.regs r) ∧ y.regs n = N ∧ y.regs L = L₀ := by
  have hfr₁ : Fits w (r₀ + 1) := hfR.of_le (by nlinarith)
  let I (y : Data 13) : Prop := 2 ≤ y.regs r ∧ y.regs r ≤ r₀ ∧ y.regs found ≤ 1 ∧
    (y.regs found = 1 → Good N L₀ (y.regs r))
  wram_exec [program]
  wram_loop_invariant I measure (fun y => 2 * (r₀ - y.regs r) + (1 - y.regs found))
    cost (8 * L₀ + 5 * r₀ + 16)
  · rintro v m ⟨hr2, hrr₀, hyf, -⟩ hlt_f
    obtain ⟨R, hR⟩ : ∃ R, v r = R := ⟨_, rfl⟩
    rw [hR] at hr2 hrr₀
    have hf0 : v found = 0 := by omega
    unfold body
    wram_call (powers_exec (w := w) _ (by wram_simp [hn]) (by wram_simp [hL])
      (by wram_simp [hR]) (by wram_simp) hr2 hfN (hfR.of_le (Nat.mul_le_mul hrr₀ hrr₀)) hfL)
      with y₁ ⟨hok1, hokiff⟩
    have hy₁n : y₁.regs n = N := by regs_frame
    have hy₁r : y₁.regs r = R := by regs_frame
    wram_exec [hy₁n, hy₁r]
    wram_call (NatGcd.exec (w := w)) renamed
      [hfN, hfR.of_le (hrr₀.trans (Nat.le_mul_self r₀))] with y₃ ⟨⟨hg, -⟩, hout₃⟩
    wram_simp at hg
    have hy₃n : y₃.regs n = N := by regs_frame
    have hy₃L : y₃.regs L = L₀ := by regs_frame
    have hy₃r : y₃.regs r = R := by regs_frame
    have hy₃f : y₃.regs found = 0 := by regs_frame
    have hy₃1 : y₃.regs one = 1 := by regs_frame
    have hy₃ok : y₃.regs ok = y₁.regs ok := by regs_frame
    have hgood' : Good N L₀ R ↔ Nat.gcd N R = 1 ∧ y₁.regs ok = 1 := by rw [hokiff]; rfl
    unfold accept
    by_cases hg1 : Nat.gcd N R = 1
    · by_cases ho1 : y₁.regs ok = 1
      · have hG : Good N L₀ R := hgood'.mpr ⟨hg1, ho1⟩
        wram_exec [hg, hg1, hy₃1, hy₃ok, ho1]
        wram_simp [hy₃r, hy₃f, hR, hf0, hr2, hrr₀, eq_true hG]
        simp
      · have hne : R ≠ r₀ := fun h => ho1 (hgood'.mp (h ▸ hgood)).2
        wram_exec [hg, hg1, hy₃1, hy₃ok, ho1, hy₃r]
        wram_simp [hy₃r, hy₃f, hR, hf0]
        exact ⟨⟨by omega, by omega, nofun⟩, by omega⟩
    · have hne : R ≠ r₀ := fun h => hg1 (hgood'.mp (h ▸ hgood)).1
      wram_exec [hg, hg1, hy₃1, hy₃r]
      wram_simp [hy₃r, hy₃f, hR, hf0]
      exact ⟨⟨by omega, by omega, nofun⟩, by omega⟩
  · rintro v m ⟨hr2, hrr₀, _, hgoody⟩ hc
    have hf1 : v found = 1 := by omega
    refine ⟨?_, hr2, hrr₀, hgoody hf1, by wram_simp [hn], by wram_simp [hL]⟩
    have hμ : 2 * (r₀ - 2) + 1 ≤ 2 * r₀ + 1 := by omega
    have := Nat.mul_le_mul hμ (show 8 * L₀ + 5 * r₀ + 16 + 2 ≤ 8 * L₀ + 5 * r₀ + 20 by omega)
    unfold time; omega

end Cslib.Algorithms.WordRAM.AKS.OrderSearch
