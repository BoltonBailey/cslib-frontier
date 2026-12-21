/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.NCodes
public import Mathlib.Computability.DFA
import Mathlib.GroupTheory.OrderOfElement

/-!
# Regular 2-codes are thin

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §10, p. 582] call a language `L`
*dense* if every word is a factor of some word of `L`, and *thin* if it is not dense.
Theorem 10.2 (p. 583) states that a regular language contained in a cross section of the
relation `~√` (two nonempty words are related if they have the same primitive root, p. 520) is
thin, and Corollary 10.1 (p. 583) that every regular `2`-code is thin. The languages contained in
a cross section of `~√` are exactly the `2`-codes: both conditions say that the language has no
empty word and contains at most one power of each primitive word (`isNCode_two_iff_primitive`).

The proof uses a DFA `M` accepting `L`. For a word `w`, let `δ_w` be the map sending a state `q`
to the state `M` reaches from `q` on `w`. Choose a nonempty word `w` for which the image of `δ_w`
has the fewest elements. If `L` were dense, it would contain a word `t = p w q`. The image of `δ_t`
lies in the image of `δ_{wq}`, which has at most as many elements as the image of `δ_w`. By
minimality, `δ_t` and `δ_{tt}` both have images of that size, so `δ_t` permutes its own image.
A permutation of a finite set has finite order `k ≥ 1`, hence `δ_{t^(k+1)} = δ_t` and `t^(k+1)`
lies in `L` along with `t`. These two words are distinct and commute, so `L` is not a `2`-code.

The chapter assumes a finite alphabet with at least two letters (p. 522). The proof needs
neither assumption, only a finite automaton.

Thinness is stated unfolded: some word is a factor of no word of the language.

## Main results

* `Cslib.Language.IsNCode.exists_forall_not_isInfix_of_isRegular`: Theorem 10.2 and
  Corollary 10.1, every regular `2`-code is thin.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open Cslib.Combinatorics.Words

variable {α : Type*}

/-- A map on a finite type whose image is no larger than the image of its square has an
iterate `g^[k + 1]` equal to `g` with `k ≠ 0`: `g` permutes its own image. -/
private theorem exists_iterate_succ_eq {σ : Type*} [Finite σ] {g : σ → σ}
    (hg : (Set.range g).ncard ≤ (Set.range (g ∘ g)).ncard) : ∃ k ≠ 0, g^[k + 1] = g := by
  set S := Set.range g
  have himg : g '' S = S := by
    rw [← Set.range_comp]
    exact Set.eq_of_subset_of_ncard_le (Set.range_comp_subset_range g g) hg
  have hinj : S.InjOn g :=
    Set.injOn_of_ncard_image_eq (by rw [himg])
  have hbij : Set.BijOn g S S :=
    ⟨fun x hx => himg ▸ Set.mem_image_of_mem g hx, hinj, himg.symm.subset⟩
  let e : Equiv.Perm S := hbij.equiv g
  have hsemi : Function.Semiconj Subtype.val e g := fun _ => rfl
  refine ⟨orderOf e, (isOfFinOrder_of_finite e).orderOf_pos.ne', funext fun q => ?_⟩
  have h := congrArg (fun f : Equiv.Perm S => ((f ⟨g q, q, rfl⟩ : S) : σ)) (pow_orderOf_eq_one e)
  simp only [Equiv.Perm.coe_pow, Equiv.Perm.coe_one, id_eq] at h
  rw [Function.iterate_succ_apply]
  exact (hsemi.iterate_right (orderOf e) ⟨g q, q, rfl⟩).symm.trans h

/-- A dense language accepted by a finite DFA contains a nonempty word `t` together with a
proper power `t ^ (k + 1)`. -/
private theorem exists_wordPow_mem_of_dense [Nonempty α] {σ : Type*} [Finite σ]
    {M : DFA α σ} (hd : ∀ w : List α, ∃ v ∈ M.accepts, w <:+: v) :
    ∃ t ∈ M.accepts, t ≠ [] ∧ ∃ k ≠ 0, wordPow t (k + 1) ∈ M.accepts := by
  classical
  let δ : List α → σ → σ := fun w q => M.evalFrom q w
  have hδ (x y : List α) : δ (x ++ y) = δ y ∘ δ x := funext fun q => M.evalFrom_of_append q x y
  have hδpow (t : List α) (n : ℕ) : δ (wordPow t n) = (δ t)^[n] := by
    induction n with
    | zero => exact funext fun q => M.evalFrom_nil q
    | succ n ih => rw [wordPow_succ, hδ, ih, Function.iterate_succ']
  let rank : List α → ℕ := fun w => (Set.range (δ w)).ncard
  have hex : ∃ n, ∃ w ≠ [], rank w = n := ⟨_, [Classical.arbitrary α], by simp, rfl⟩
  obtain ⟨w, hw, hwr⟩ := Nat.find_spec hex
  have hmin (v : List α) (hv : v ≠ []) : rank w ≤ rank v :=
    hwr ▸ Nat.find_min' hex ⟨v, hv, rfl⟩
  obtain ⟨t, ht, p, q, rfl⟩ := hd w
  set t := p ++ w ++ q
  have htne : t ≠ [] := by simp [t, hw]
  have hrank : rank t ≤ rank w := by
    have hsub : Set.range (δ t) ⊆ δ q '' Set.range (δ w) := by
      rw [← Set.range_comp, ← hδ, show t = p ++ (w ++ q) by simp [t], hδ]
      exact Set.range_comp_subset_range _ _
    exact (Set.ncard_le_ncard hsub).trans (Set.ncard_image_le (Set.toFinite _))
  obtain ⟨k, hk, hkt⟩ := exists_iterate_succ_eq (g := δ t) <| by
    rw [← hδ]
    exact hrank.trans (hmin _ (by simp [htne]))
  refine ⟨t, ht, htne, k, hk, ?_⟩
  have hacc : M.eval (wordPow t (k + 1)) = M.eval t := by
    simp only [DFA.eval]
    exact congrFun ((hδpow t (k + 1)).trans hkt) M.start
  rw [DFA.mem_accepts, hacc]
  exact ht

/-- **Theorem 10.2 and Corollary 10.1** [JurgensenKonstantinidis1997, p. 583]: every regular
`2`-code is thin: some word is a factor of no word of the language. The `2`-codes are exactly
the languages contained in a cross section of the relation "same primitive root"
(`isNCode_two_iff_primitive`), so this is also Theorem 10.2. -/
theorem IsNCode.exists_forall_not_isInfix_of_isRegular {L : _root_.Language α}
    (hK : IsNCode 2 (L : Set (List α))) (hL : L.IsRegular) :
    ∃ w : List α, ∀ v ∈ L, ¬ w <:+: v := by
  by_contra hd
  push Not at hd
  obtain ⟨hε, hcomm⟩ := isNCode_two_iff.mp hK
  obtain ⟨v, hv, -⟩ := hd []
  obtain ⟨a, -⟩ := List.exists_cons_of_ne_nil (ne_of_mem_of_not_mem hv hε)
  have : Nonempty α := ⟨a⟩
  obtain ⟨σ, _, M, rfl⟩ := hL
  obtain ⟨t, ht, htne, k, hk, htk⟩ := exists_wordPow_mem_of_dense hd
  refine hcomm t ht _ htk (fun h => ?_) ?_
  · have := congrArg List.length h
    rw [wordPow_length, Nat.succ_mul] at this
    have : 0 < t.length := List.length_pos_of_ne_nil htne
    have : k * t.length ≠ 0 := Nat.mul_ne_zero hk (by omega)
    omega
  · rw [← wordPow_succ', ← wordPow_succ]

end Cslib.Language
