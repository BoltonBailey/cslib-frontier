/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Search
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Tactic.PolyTime

/-!
# The lexicographically least witness, found with a `SAT` oracle

The search of `Cslib.Complexity.TwoQueries.srch` puts `false` first: it appends `false` to the
prefix found so far whenever the prefix with `false` still has an extension to a witness. With
answers that are right on the questions it asks, the result is therefore not only a witness
(`Cslib.Complexity.TwoQueries.srch_mem`) but the smallest one, in the sense that every prefix of it
is at most the prefix of the same length of any other witness, as binary numbers
(`Cslib.Complexity.TwoQueries.srch_lexmin`). The algorithm of [Fortnow2026, Section 5.4] finds the
last step `i*` of a chain that has an accepting certificate by a binary search followed by a prefix
search; the next layers of the formalization use this one search instead, for the smallest
complement of `i`, which gives the largest `i` and a certificate for it at once.

With the oracle `encCNF '' SAT` the search is polynomial time, and the oracle also decides whether
a witness exists (`Cslib.Complexity.TwoQueries.exists_lexmin_search`).

## Main results

* `Cslib.Complexity.TwoQueries.srch_lexmin`: the search finds the least witness.
* `Cslib.Complexity.TwoQueries.exists_lexmin_search`: for a polynomial-time relation with witnesses
  of polynomial length, a polynomial-time algorithm with requests to `SAT` finds out whether there
  is a witness, and finds the least one.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Cslib.BitString Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

section Lexmin

/-- The first `m` bits of the prefix built by `k ≥ m` steps are the prefix built by `m` steps. -/
private theorem take_iterate_snoc (d : Str → Bool) {k m : ℕ} (hm : m ≤ k) :
    ((fun s : Str => s ++ [!d s])^[k] []).take m = (fun s : Str => s ++ [!d s])^[m] [] := by
  induction k with
  | zero =>
    obtain rfl : m = 0 := by omega
    rfl
  | succ k ih =>
    rcases Nat.lt_or_ge m (k + 1) with h | h
    · rw [Function.iterate_succ_apply']
      rw [List.take_append_of_le_length (by rw [length_iterate_snoc]; omega), ih (by omega)]
    · obtain rfl : m = k + 1 := by omega
      exact List.take_of_length_le (by rw [length_iterate_snoc])

/-- The prefix search, with answers `d s = true` whenever `s ++ [false]` is a prefix of `y`, is at
most `y` at every length. -/
private theorem lexmin_key (d : Str → Bool) {y : Str}
    (hd : ∀ s : Str, s.length < y.length → s ++ [false] <+: y → d s = true) :
    ∀ k ≤ y.length,
      binaryValue ((fun s : Str => s ++ [!d s])^[k] []) ≤ binaryValue (y.take k) := by
  intro k
  induction k with
  | zero => intro _; simp [binaryValue]
  | succ k ih =>
    intro hk
    have hk' : k < y.length := by omega
    have h1 := ih hk'.le
    have hsl := length_iterate_snoc d k
    have htk : y.take (k + 1) = y.take k ++ [y[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk']
      rfl
    rw [Function.iterate_succ_apply', htk, binaryValue_snoc, binaryValue_snoc]
    generalize (fun s : Str => s ++ [!d s])^[k] [] = s at h1 hsl ⊢
    rcases h1.lt_or_eq with hlt | heq
    · have := Bool.toNat_le (!d s)
      omega
    · have hst : s = y.take k :=
        binaryValue_injective_of_length_eq (by rw [hsl, List.length_take_of_le hk'.le]) heq
      have hpre : s ++ [y[k]] <+: y := by
        rw [hst, ← htk]
        exact List.take_prefix _ _
      cases hds : d s
      · have hb : y[k] = true := by
          by_contra hb
          have hbf : y[k] = false := by simpa using hb
          have := hd s (by omega) (hbf ▸ hpre)
          simp [hds] at this
        simp only [Bool.not_false, Bool.toNat_true, hb]
        omega
      · simp only [Bool.not_true, Bool.toNat_false]
        omega

variable {α : Type} {ℓ : Polynomial ℕ} {f : Str × Str → Str}

/-- **The search finds the least witness**: when the decision procedure answers `true` on the
questions `s ++ [false]` that are prefixes of a witness `y` of the length of the search, every
prefix of the result has a value at most that of the prefix of the same length of `y`. -/
theorem srch_lexmin {D : α → Str → Bool} {xof : α → Str} {a : α} {y : Str}
    (hy : y.length = ℓ.eval (xof a).length)
    (hD : ∀ s : Str, s.length < y.length → s ++ [false] <+: y →
      D a (f (xof a, s ++ [false])) = true) (m : ℕ) :
    binaryValue ((srch ℓ f D xof a).take m) ≤ binaryValue (y.take m) := by
  obtain ⟨d, hdd⟩ : ∃ d : Str → Bool, ∀ s, d s = D a (f (xof a, s ++ [false])) :=
    ⟨_, fun _ => rfl⟩
  have hd : ∀ s : Str, s.length < y.length → s ++ [false] <+: y → d s = true :=
    fun s h1 h2 => by rw [hdd]; exact hD s h1 h2
  have hs : srch ℓ f D xof a = (fun s : Str => s ++ [!d s])^[y.length] [] := by
    rw [hy, srch]
    simp only [hdd]
  rcases Nat.lt_or_ge y.length m with hm | hm
  · rw [hs, List.take_of_length_le (by rw [length_iterate_snoc]; omega),
      List.take_of_length_le hm.le]
    have := lexmin_key d hd y.length le_rfl
    rwa [List.take_length] at this
  · rw [hs, take_iterate_snoc d hm]
    exact lexmin_key d hd m hm

end Lexmin

section Oracle

local notation "𝒮" => (encCNF '' SAT : Set Str)

/-- **The least witness of a polynomial-time relation, with a `SAT` oracle.** If `W` is in `P` and
its witnesses have the length of a polynomial, a polynomial-time algorithm with requests to `SAT`
decides whether `x` has a witness, and another finds the least witness of `x` when there is one. -/
theorem exists_lexmin_search {W : Set (Str × Str)} {ℓ : Polynomial ℕ}
    (hW : W ∈ P (encProd encBits encBits))
    (hℓ : ∀ x y, (x, y) ∈ W → y.length = ℓ.eval x.length) :
    ∃ (has : Str → Bool) (find : Str → Str),
      ComputableInPolyTimeWithOracle 𝒮 has encBits encBool ∧
      ComputableInPolyTimeWithOracle 𝒮 find encBits encBits ∧
      (∀ x, has x = true ↔ ∃ y, (x, y) ∈ W) ∧
      ∀ x, (∃ y, (x, y) ∈ W) → (x, find x) ∈ W ∧
        ∀ y, (x, y) ∈ W → ∀ m, binaryValue ((find x).take m) ≤ binaryValue (y.take m) := by
  classical
  obtain ⟨f, N, hf, hfiff, -⟩ := exists_reduction hW hℓ
  refine ⟨fun x => decide (f (x, []) ∈ 𝒮),
    srch ℓ f (fun _ z => decide (z ∈ 𝒮)) (fun x : Str => x), ?_, ?_, fun x => ?_, fun x hex => ?_⟩
  · refine (computableInPolyTimeWithOracle_mem 𝒮).preprocess (g := fun x : Str => f (x, [])) ?_
    have := hf
    polytime
  · exact srch_cipt hf ComputableInPolyTime.id'
      ((computableInPolyTimeWithOracle_mem 𝒮).preprocess
        (ComputableInPolyTime.snd encBits encBits))
  · rw [decide_eq_true_iff, hfiff]
    change (∃ t, (x, [] ++ t) ∈ W) ↔ _
    simp only [List.nil_append]
  · have hD : ∀ s : Str, s.length < ℓ.eval (id x).length →
        ((fun (_ : Str) (z : Str) => decide (z ∈ 𝒮)) x (f (id x, s ++ [false])) = true ↔
          f (id x, s ++ [false]) ∈ 𝒮) := fun _ _ => decide_eq_true_iff
    refine ⟨srch_mem hℓ hfiff (D := fun _ z => decide (z ∈ 𝒮)) (xof := fun x : Str => x)
      (a := x) hD hex, fun y hy m => srch_lexmin (hℓ x y hy) ?_ m⟩
    rintro s hs ⟨rest, hrest⟩
    refine decide_eq_true ((hfiff _ _).mpr ⟨rest, ?_⟩)
    rw [hrest]
    exact hy

end Oracle

end Cslib.Complexity.TwoQueries
