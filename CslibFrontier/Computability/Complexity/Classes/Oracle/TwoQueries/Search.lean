/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.Loop
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Tree
public import CslibFrontier.Computability.Complexity.Problems.SAT
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Searching for a witness by prefixes

A polynomial-time relation `W (x, y)` whose witnesses have the length `ℓ (|x|)` of a polynomial is
searched bit by bit. A prefix `s` of a witness of `x` is a question to `NP` (`Extends W`), which
a polynomial-time reduction `f` turns into a formula (`exists_reduction`). The search
(`Cslib.Complexity.TwoQueries.srch`) appends `false` to `s` when a decision procedure `D` says that
`s ++ [false]` has an extension, and `true` otherwise. If `D` is right on the questions that the
search asks, the result is a witness whenever there is one (`srch_mem`). If `D` is the oracle
`encCNF '' SAT`, the search is polynomial time relative to it (`srch_cipt`).

This is the self-reduction of [Fortnow2026, Theorem 19], with the oracle replaced by the gap
decoder `Cslib.Complexity.TwoQueries.gap_decoding`, which is only right where it has a gap.

## Main results

* `Cslib.Complexity.TwoQueries.exists_reduction`: the prefixes of witnesses reduce to `SAT`, with
  formulas of polynomial size.
* `Cslib.Complexity.TwoQueries.srch_mem`: the search finds a witness if the decision procedure is
  right on its questions.
* `Cslib.Complexity.TwoQueries.srch_cipt`: the search is polynomial time relative to an oracle
  that answers the questions.
* `Cslib.Complexity.TwoQueries.srch_polyTime`: the search is polynomial time when the decision
  procedure is.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- The prefixes `s` of a string that continues to a pair `(x, s ++ t)` of the relation `W`. -/
def Extends (W : Set (Str × Str)) : Set (Str × Str) :=
  {p | ∃ t, (p.1, p.2 ++ t) ∈ W}

section Reduction

variable {W : Set (Str × Str)} {ℓ : Polynomial ℕ}

/-- The prefixes of witnesses of a polynomial-time relation with witnesses of polynomial length
are in `NP`. -/
private theorem extends_mem_NP (hW : W ∈ P (encProd encBits encBits))
    (hℓ : ∀ x y, (x, y) ∈ W → y.length = ℓ.eval x.length) :
    Extends W ∈ NP (encProd encBits encBits) := by
  obtain ⟨c, hc, hcW⟩ := mem_P.mp hW
  have hcheck : ComputableInPolyTime
      (fun q : (Str × Str) × Str => c (q.1.1, q.1.2 ++ q.2))
      (encProd (encProd encBits encBits) encBits) encBool := by
    have := hc
    polytime
  exact mem_NP_of_witness (p := ℓ) (R := fun a t => (a.1, a.2 ++ t) ∈ W) Decoder.bits hcheck
    (fun a t => (hcW _).symm) fun a t ht =>
      ⟨t, ht, by
        have h1 := hℓ _ _ ht
        simp only [List.length_append] at h1
        have h2 := length_le_encProd_left encBits encBits a
        simp only [encBits_apply] at h2 ⊢
        exact (by omega : t.length ≤ ℓ.eval a.1.length).trans (ℓ.eval_mono h2)⟩

/-- **The prefixes of witnesses reduce to `SAT` with formulas of polynomial size.** The formula for
`(x, s)` has size at most `N (|x|)` when `s` is no longer than the witnesses of `x`. -/
theorem exists_reduction (hW : W ∈ P (encProd encBits encBits))
    (hℓ : ∀ x y, (x, y) ∈ W → y.length = ℓ.eval x.length) :
    ∃ (f : Str × Str → Str) (N : Polynomial ℕ),
      ComputableInPolyTime f (encProd encBits encBits) encBits ∧
      (∀ x s, f (x, s) ∈ encCNF '' SAT ↔ (x, s) ∈ Extends W) ∧
      ∀ x s, s.length ≤ ℓ.eval x.length → (f (x, s)).length ≤ N.eval x.length := by
  obtain ⟨g, hg, hgE⟩ := CookLevin.SAT_npHard _ _ (extends_mem_NP hW hℓ)
  have henc : ComputableInPolyTime (fun φ : CNF ℕ => encCNF φ) encCNF encBits :=
    .of_eq fun _ => rfl
  have hf := henc.comp hg
  obtain ⟨c, d, hcd⟩ := hf.polyBounded_length.exists_le
  refine ⟨fun p => encCNF (g p), Polynomial.C c * (2 * Polynomial.X + Polynomial.C 2 + ℓ) ^ d,
    hf, fun x s => ?_, fun x s hs => ?_⟩
  · change encCNF (g (x, s)) ∈ encCNF '' SAT ↔ _
    rw [hgE (x, s)]
    exact ⟨fun ⟨φ, h, he⟩ => encCNF.injective he ▸ h, fun h => ⟨_, h, rfl⟩⟩
  · refine (hcd (x, s)).trans ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    refine Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d)
    enc_len

end Reduction

section Search

variable {α : Type}

/-- **The search for a witness by prefixes.** The state is the prefix found so far; it grows by
`false` if the decision procedure `D a` says that the question for `s ++ [false]` has an answer
yes, and by `true` otherwise. There is one step for each bit of the witnesses of `xof a`. -/
def srch (ℓ : Polynomial ℕ) (f : Str × Str → Str) (D : α → Str → Bool) (xof : α → Str)
    (a : α) : Str :=
  (fun s : Str => s ++ [!D a (f (xof a, s ++ [false]))])^[ℓ.eval (xof a).length] []

/-- The prefix built by `k` steps of a search, which appends the negation of the answer, has
length `k`. -/
theorem length_iterate_snoc (d : Str → Bool) (k : ℕ) :
    ((fun s : Str => s ++ [!d s])^[k] []).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', List.length_append, ih]; rfl

/-- The result of the search has the length of a witness. -/
theorem length_srch (ℓ : Polynomial ℕ) (f : Str × Str → Str) (D : α → Str → Bool)
    (xof : α → Str) (a : α) : (srch ℓ f D xof a).length = ℓ.eval (xof a).length :=
  length_iterate_snoc (fun s => D a (f (xof a, s ++ [false]))) _

variable {W : Set (Str × Str)} {ℓ : Polynomial ℕ} {f : Str × Str → Str}

/-- **The search finds a witness** when the decision procedure answers the questions it asks as
the satisfiability of the formulas of the reduction `f` does, and there is a witness. -/
theorem srch_mem (hℓ : ∀ x y, (x, y) ∈ W → y.length = ℓ.eval x.length)
    (hf : ∀ x s, f (x, s) ∈ encCNF '' SAT ↔ (x, s) ∈ Extends W)
    {D : α → Str → Bool} {xof : α → Str} {a : α}
    (hD : ∀ s : Str, s.length < ℓ.eval (xof a).length →
      (D a (f (xof a, s ++ [false])) = true ↔ f (xof a, s ++ [false]) ∈ encCNF '' SAT))
    (hex : ∃ y, (xof a, y) ∈ W) : (xof a, srch ℓ f D xof a) ∈ W := by
  obtain ⟨y₀, hy₀⟩ := hex
  set n := ℓ.eval (xof a).length with hn
  let step : Str → Str := fun s => s ++ [!D a (f (xof a, s ++ [false]))]
  have key : ∀ i ≤ n, (step^[i] []).length = i ∧ (xof a, step^[i] []) ∈ Extends W := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨rfl, y₀, by simpa using hy₀⟩
    | succ i ih =>
      intro hi
      obtain ⟨hlen, t, ht⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      generalize step^[i] [] = s at hlen ht ⊢
      have hlt : s.length < n := by omega
      have hcases : t ≠ [] := by
        rintro rfl
        have := hℓ _ _ ht
        simp only [List.append_nil] at this
        omega
      obtain ⟨b, t', rfl⟩ := List.exists_cons_of_ne_nil hcases
      refine ⟨by simp only [step, List.length_append, List.length_singleton, hlen], ?_⟩
      by_cases hd : D a (f (xof a, s ++ [false])) = true
      · have hext : (xof a, s ++ [false]) ∈ Extends W :=
          (hf _ _).mp ((hD s hlt).mp hd)
        simpa [step, hd] using hext
      · have hnot : (xof a, s ++ [false]) ∉ Extends W := fun h =>
          hd ((hD s hlt).mpr ((hf _ _).mpr h))
        cases b
        · exact absurd ⟨t', by simpa using ht⟩ hnot
        · refine ⟨t', ?_⟩
          simpa [step, hd] using ht
  obtain ⟨hlen, t, ht⟩ := key n le_rfl
  have hlen' := hℓ _ _ ht
  have ht0 : t = [] := by
    have : t.length = 0 := by simp only [List.length_append] at hlen'; omega
    exact List.length_eq_zero_iff.mp this
  subst ht0
  simpa [srch, hn] using ht

variable {input : α ↪ List Bool}

/-- **The search is polynomial time relative to an oracle that answers its questions.** -/
theorem srch_cipt {A : Set (List Bool)} {D : α → Str → Bool} {xof : α → Str}
    (hf : ComputableInPolyTime f (encProd encBits encBits) encBits)
    (hxof : ComputableInPolyTime xof input encBits)
    (hD : ComputableInPolyTimeWithOracle A (fun p : α × Str => D p.1 p.2)
      (encProd input encBits) encBool) :
    ComputableInPolyTimeWithOracle A (srch ℓ f D xof) input encBits := by
  have hn : ComputableInPolyTime (fun a => ℓ.eval (xof a).length) input encUnary :=
    (unary_eval ℓ).comp ((encoding_length encBits).comp hxof)
  have hreq : ComputableInPolyTime (fun q : α × Str => (q.1, f (xof q.1, q.2 ++ [false])))
      (encProd input encBits) (encProd input encBits) := by
    have := hf
    have := hxof
    polytime
  have hupd : ComputableInPolyTime (fun p : (α × Str) × Bool => p.1.2 ++ [!p.2])
      (encProd (encProd input encBits) encBool) encBits := by
    polytime
  exact ComputableInPolyTimeWithOracle.iterate (encβ := encProd input encBits)
    (encγ := encBool) (encσ := encBits) (g := fun p : α × Str => D p.1 p.2)
    (req := fun q : α × Str => (q.1, f (xof q.1, q.2 ++ [false])))
    (upd := fun p : (α × Str) × Bool => p.1.2 ++ [!p.2]) (init := fun _ => [])
    (n := fun a => ℓ.eval (xof a).length) hD hreq hupd (ComputableInPolyTime.const []) hn
    (fun _ i s => s.length = i) (fun _ => rfl) (fun a i s b _ hs => by simp [hs])
    hn.polyBounded_length (fun a i s hi hs => by simpa [encUnary_apply, hs] using hi)

/-- **The search is polynomial time** when the decision procedure is. -/
theorem srch_polyTime {D : α → Str → Bool} {xof : α → Str}
    (hf : ComputableInPolyTime f (encProd encBits encBits) encBits)
    (hxof : ComputableInPolyTime xof input encBits)
    (hD : ComputableInPolyTime (fun p : α × Str => D p.1 p.2) (encProd input encBits) encBool) :
    ComputableInPolyTime (srch ℓ f D xof) input encBits := by
  have hn : ComputableInPolyTime (fun a => ℓ.eval (xof a).length) input encUnary :=
    (unary_eval ℓ).comp ((encoding_length encBits).comp hxof)
  have hstep : ComputableInPolyTime
      (fun p : α × Str => p.2 ++ [!D p.1 (f (xof p.1, p.2 ++ [false]))])
      (encProd input encBits) encBits := by
    have := hf
    have := hxof
    have := hD
    polytime
  exact iterateWithInput_of_bounded_growth
    (step := fun a s => s ++ [!D a (f (xof a, s ++ [false]))]) hn
    (ComputableInPolyTime.const []) hstep (growth := fun _ => 1)
    ⟨PolyBounded.of_forall_le 1 0 fun _ => by simp, fun a s => by simp⟩

end Search

end Cslib.Complexity.TwoQueries
