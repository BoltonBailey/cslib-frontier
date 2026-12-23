/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Advice
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Tree
public import CslibFrontier.Computability.Complexity.Problems.SAT
import Cslib.Foundations.Data.Polynomial.Monotone
import Mathlib.Data.Set.Finite.List
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Projection
import CslibFrontier.Computability.Complexity.Classes.P.Closure
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Complexity.Classes.PH.Complete
import CslibFrontier.Tactic.PolyTime

/-!
# A SAT search algorithm and a scaled proof system that cannot both fail

[Fortnow2026, Section 7] characterizes `P^NP[1] = P^NP[2]` by a pair of a SAT search algorithm `D`
and a scaled proof system `P` such that at every scale `n`, either `D` finds a satisfying
assignment for every satisfiable formula of size at most `n`, or `P` proves the unsatisfiability of
every unsatisfiable formula of size at most `n` (`Cslib.Complexity.TwoQueries.Dichotomy`). This
file formalizes the pair and its consequences that need nothing else of the hypothesis:
`coNP = NP ∪ P/1` in the sense of [Fortnow2026, Corollary 16], the tally obstruction of
[Fortnow2026, Theorem 17] and its robustness corollary [Fortnow2026, Theorem 18].

The search algorithm is taken in decision form: `search (n, z)` says that the algorithm returns an
assignment, and it may only do so for satisfiable `z`. The paper's algorithm, which returns an
assignment that is checked, gives this, so the statements here are the ones of the paper.

## Main results

* `Cslib.Complexity.TwoQueries.Dichotomy`: the pair `(D, P)`.
* `Cslib.Complexity.TwoQueries.Dichotomy.missScales_mem_NP`: the scales where `D` misses form a
  tally problem in `NP`.
* `Cslib.Complexity.TwoQueries.Dichotomy.coNP_eq_union`: [Fortnow2026, Corollary 16].
* `Cslib.Complexity.TwoQueries.Dichotomy.NP_eq_coNP_iff_missScales_mem_coNP`:
  [Fortnow2026, Theorem 17].
* `Cslib.Complexity.TwoQueries.Dichotomy.frequently_missScales`,
  `Cslib.Complexity.TwoQueries.Dichotomy.frequently_not_missScales`,
  `Cslib.Complexity.TwoQueries.Dichotomy.robustly_often`: [Fortnow2026, Theorem 18].

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- **`encCNF '' SAT` is `NP`-complete** on bit strings, where strings that do not encode a formula
are unsatisfiable. -/
theorem npComplete_image_SAT : NPComplete encBits (encCNF '' SAT : Set Str) := by
  refine ⟨image_SAT_mem_NP, ?_⟩
  intro α enc A hA
  obtain ⟨g, hg, hgA⟩ := CookLevin.SAT_npHard enc A hA
  have henc : ComputableInPolyTime (fun φ : CNF ℕ => encCNF φ) encCNF encBits :=
    .of_eq fun _ => rfl
  refine ⟨fun a => encCNF (g a), henc.comp hg, fun a => ?_⟩
  change _ ↔ encCNF (g a) ∈ encCNF '' SAT
  rw [hgA a]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨φ, h, he⟩ => encCNF.injective he ▸ h⟩

/-- **The complement of `encCNF '' SAT` in `NP` collapses `NP` and `coNP`** at every encoding. -/
theorem NP_eq_coNP_of_compl_image_SAT_mem_NP
    (h : (encCNF '' SAT : Set Str)ᶜ ∈ NP encBits) {α : Type} (enc : α ↪ List Bool) :
    NP enc = coNP enc :=
  NP_eq_coNP_iff_coNP_subset_NP.mpr
    (fun _ => npComplete_image_SAT.coNP_subset_NP_of_compl_mem_NP h) enc

/-- **A SAT search algorithm and a scaled proof system.** `search (n, z)` says that the
polynomial-time algorithm `D(1ⁿ, z)` returns an assignment, and `verify (n, z, w)` that `w` is a
proof of unsatisfiability of `z` at scale `n`, of length polynomial in `n`. Both are sound. At every
scale `n` one of them is complete for the formulas of size at most `n`
([Fortnow2026, Theorem 15 (b)]): `D` does not miss, or `P` proves every unsatisfiable formula.
Strings that do not encode a formula count as unsatisfiable. -/
structure Dichotomy where
  /-- The search algorithm, at scale `n`, finds an assignment of `z`. -/
  search : ℕ × Str → Bool
  /-- The proof system, at scale `n`, accepts the proof `w` for `z`. -/
  verify : ℕ × Str × Str → Bool
  /-- The polynomial bounding the length of proofs in the scale. -/
  proofBound : Polynomial ℕ
  isPolyTime_search : ComputableInPolyTime search (encProd encUnary encBits) encBool
  isPolyTime_verify :
    ComputableInPolyTime verify (encProd encUnary (encProd encBits encBits)) encBool
  search_sound : ∀ n z, search (n, z) = true → z ∈ (encCNF '' SAT : Set Str)
  verify_sound : ∀ n z w, verify (n, z, w) = true → z ∉ (encCNF '' SAT : Set Str)
  length_verify : ∀ n z w, verify (n, z, w) = true → w.length ≤ proofBound.eval n
  dichotomy : ∀ n, (∀ z ∈ (encCNF '' SAT : Set Str), z.length ≤ n → search (n, z) = true) ∨
    ∀ z, z ∉ (encCNF '' SAT : Set Str) → z.length ≤ n → ∃ w, verify (n, z, w) = true

namespace Dichotomy

variable (d : Dichotomy)

/-- The algorithm **misses at scale `n`** if it returns nothing for a satisfiable formula of size at
most `n`. -/
def Misses (n : ℕ) : Prop :=
  ∃ z ∈ (encCNF '' SAT : Set Str), z.length ≤ n ∧ d.search (n, z) = false

/-- The scales at which the algorithm misses ([Fortnow2026, Section 7.2] writes the set of `1ⁿ`
with this property `F`). -/
def missScales : Set ℕ := {n | d.Misses n}

variable {d}

/-- Where the algorithm misses, the proof system is complete. -/
theorem complete_of_misses {n : ℕ} (h : d.Misses n) :
    ∀ z, z ∉ (encCNF '' SAT : Set Str) → z.length ≤ n → ∃ w, d.verify (n, z, w) = true := by
  rcases d.dichotomy n with hD | hP
  · obtain ⟨z, hz, hl, hf⟩ := h
    simp [hD z hz hl] at hf
  · exact hP

/-- Where the algorithm does not miss, it decides satisfiability of the short formulas. -/
theorem D_iff_of_not_misses {n : ℕ} (h : ¬d.Misses n) {z : Str} (hz : z.length ≤ n) :
    d.search (n, z) = true ↔ z ∈ (encCNF '' SAT : Set Str) := by
  refine ⟨d.search_sound n z, fun hS => ?_⟩
  by_contra hf
  exact h ⟨z, hS, hz, Bool.eq_false_iff.mpr hf⟩

/-- The proofs at scale `n` form a problem in `NP` on pairs of a scale and a formula. -/
theorem proofs_mem_NP :
    {t : ℕ × Str | ∃ w, d.verify (t.1, t.2, w) = true} ∈ NP (encProd encUnary encBits) := by
  have := d.isPolyTime_verify
  refine mem_NP_of_witness (enc := encProd encUnary encBits) (encW := encBits)
    (p := d.proofBound) (check := fun x : (ℕ × Str) × Str => d.verify (x.1.1, x.1.2, x.2))
    Decoder.bits (by polytime) (fun a b => Iff.rfl) fun a b hb => ⟨b, hb, ?_⟩
  have h1 := length_le_encProd_left encUnary encBits a
  simp only [encBits_apply] at h1 ⊢
  exact (d.length_verify _ _ _ hb).trans (d.proofBound.eval_mono (by simpa using h1))

/-- **The scales where the algorithm misses are in `NP`** ([Fortnow2026, Section 7.2]): a witness
is a satisfiable formula of size at most `n` with an assignment, which the algorithm does not
find. -/
theorem missScales_mem_NP : d.missScales ∈ NP encUnary := by
  have := d.isPolyTime_search
  have hS : {t : ℕ × Str | t.2 ∈ (encCNF '' SAT : Set Str)} ∈ NP (encProd encUnary encBits) :=
    PolyTimeReducible.mem_NP ⟨fun t => t.2, by polytime, fun _ => Iff.rfl⟩ image_SAT_mem_NP
  have hD : {t : ℕ × Str | t.2.length ≤ t.1 ∧ d.search t = false} ∈
      Cslib.Complexity.P (encProd encUnary encBits) :=
    ⟨fun t => decide (t.2.length ≤ t.1) && !d.search t, by polytime, fun t => by simp⟩
  have hQ := inter_mem_NP hS (P_subset_NP hD)
  have hex := mem_NP_setOf_exists_mem (enc := encUnary) Decoder.bits hQ Polynomial.X
  convert hex using 1
  ext n
  simp only [missScales, Misses, Set.mem_ofPred_eq, Set.mem_inter_iff, encBits_apply,
    Polynomial.eval_X]
  refine ⟨fun ⟨z, hz, hl, hf⟩ => ⟨z, ?_, hz, hl, hf⟩, fun ⟨z, hl, hz, hl', hf⟩ =>
    ⟨z, hz, hl', hf⟩⟩
  simpa using hl

/-- **`NP = coNP` from the scales where the algorithm misses** ([Fortnow2026, Theorem 17], one
direction): if they form a problem in `coNP`, every unsatisfiable formula has a certificate that
is a proof at its own scale if the algorithm misses there, and that the algorithm does not miss
there otherwise. -/
theorem compl_image_SAT_mem_NP (hF : d.missScales ∈ coNP encUnary) :
    (encCNF '' SAT : Set Str)ᶜ ∈ NP encBits := by
  have := d.isPolyTime_search
  have hFc : d.missScalesᶜ ∈ NP encUnary := hF
  have hfst : ∀ {B : Set ℕ}, B ∈ NP encUnary →
      {t : ℕ × Str | t.1 ∈ B} ∈ NP (encProd encUnary encBits) := fun hB =>
    PolyTimeReducible.mem_NP ⟨fun t => t.1, by polytime, fun _ => Iff.rfl⟩ hB
  have hU1 : {t : ℕ × Str | t.1 ∈ d.missScales ∧ ∃ w, d.verify (t.1, t.2, w) = true} ∈
      NP (encProd encUnary encBits) := inter_mem_NP (hfst missScales_mem_NP) proofs_mem_NP
  have hD2 : {t : ℕ × Str | d.search t = false} ∈ P (encProd encUnary encBits) :=
    ⟨fun t => !d.search t, by polytime, fun t => by simp⟩
  have hU2 : {t : ℕ × Str | t.1 ∉ d.missScales ∧ d.search t = false} ∈
      NP (encProd encUnary encBits) := inter_mem_NP (hfst hFc) (P_subset_NP hD2)
  have hU := union_mem_NP hU1 hU2
  refine PolyTimeReducible.mem_NP ⟨fun z => (z.length, z), by polytime, fun z => ?_⟩ hU
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · intro hz
    by_cases hm : d.Misses z.length
    · exact Or.inl ⟨hm, complete_of_misses hm z hz le_rfl⟩
    · refine Or.inr ⟨hm, ?_⟩
      by_contra hne
      exact hz ((D_iff_of_not_misses hm le_rfl).mp (by simpa using hne))
  · rintro (⟨-, w, hw⟩ | ⟨hm, hf⟩) hz
    · exact d.verify_sound _ _ _ hw hz
    · exact hm ⟨z, hz, le_rfl, hf⟩

variable (d) in
/-- **The tally obstruction** ([Fortnow2026, Theorem 17]): `NP = coNP` exactly when the scales
where the algorithm misses, which form a problem in `NP`, form a problem in `coNP`. -/
theorem NP_eq_coNP_iff_missScales_mem_coNP :
    NP encBits = coNP encBits ↔ d.missScales ∈ coNP encUnary := by
  refine ⟨fun h => ?_, fun hF => NP_eq_coNP_of_compl_image_SAT_mem_NP
    (compl_image_SAT_mem_NP hF) encBits⟩
  have hc : (encCNF '' SAT : Set Str)ᶜ ∈ NP encBits := mem_coNP.mp (h.subset image_SAT_mem_NP)
  exact (NP_eq_coNP_of_compl_image_SAT_mem_NP hc encUnary).subset missScales_mem_NP

/-- **`coNP` is `NP` together with one bit of advice** ([Fortnow2026, Corollary 16], Question 3
of Buhrman and Fortnow's *Two queries*): every `A ∈ coNP` is the union of `B ∈ NP` and
`C ∈ P/1`, where at every input length `A` agrees with `B` or with `C`. The advice bit tells
whether the algorithm misses at the scale of the reduction of `A` to unsatisfiability, and `C` is
decided in polynomial time on either value of the bit. -/
theorem coNP_eq_union (d : Dichotomy) {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ coNP enc) :
    ∃ B ∈ NP enc, ∃ C ∈ WithAdvice P enc (fun _ => 1), A = B ∪ C ∧
      ∀ n, (∀ a, (enc a).length = n → (a ∈ A ↔ a ∈ B)) ∨
        ∀ a, (enc a).length = n → (a ∈ A ↔ a ∈ C) := by
  classical
  obtain ⟨f, hf, hfA⟩ := npComplete_image_SAT.2 enc Aᶜ hA
  obtain ⟨c, e, hce⟩ := hf.polyBounded_length.exists_le
  set r : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ e with hr
  have hlen : ∀ a, (f a).length ≤ r.eval (enc a).length := fun a => by
    simpa [hr] using hce a
  have hscale : ComputableInPolyTime (fun a => r.eval (enc a).length) enc encUnary :=
    (unary_eval r).comp (encoding_length enc)
  have hfa : ∀ a, a ∈ A ↔ f a ∉ (encCNF '' SAT : Set Str) := fun a => by
    simpa using not_congr (hfA a)
  have hB : {a | ∃ w, d.verify (r.eval (enc a).length, f a, w) = true} ∈ NP enc :=
    PolyTimeReducible.mem_NP ⟨fun a => (r.eval (enc a).length, f a), hscale.prod hf,
      fun _ => Iff.rfl⟩ proofs_mem_NP
  have := d.isPolyTime_search
  have hC : {p : List Bool × α | p.1.getD 0 false = true ∧
      d.search (r.eval (enc p.2).length, f p.2) = false} ∈ P (encProd encBits enc) := by
    refine ⟨fun p => p.1.getD 0 false && !d.search (r.eval (enc p.2).length, f p.2), ?_,
      fun p => by simp⟩
    have h2 := ComputableInPolyTime.snd encBits enc
    have h3 := (hscale.comp h2).prod (hf.comp h2)
    polytime
  have hB_sub : ∀ a, (∃ w, d.verify (r.eval (enc a).length, f a, w) = true) → a ∈ A :=
    fun a ⟨w, hw⟩ => (hfa a).mpr (d.verify_sound _ _ _ hw)
  have hC_sub : ∀ a, ¬d.Misses (r.eval (enc a).length) →
      d.search (r.eval (enc a).length, f a) = false → a ∈ A := fun a hm hf =>
    (hfa a).mpr fun hS => by
      have := (D_iff_of_not_misses hm (hlen a)).mpr hS
      simp [hf] at this
  have hA_B : ∀ a, d.Misses (r.eval (enc a).length) → a ∈ A →
      ∃ w, d.verify (r.eval (enc a).length, f a, w) = true := fun a hm ha =>
    complete_of_misses hm (f a) ((hfa a).mp ha) (hlen a)
  have hA_C : ∀ a, ¬d.Misses (r.eval (enc a).length) → a ∈ A →
      d.search (r.eval (enc a).length, f a) = false := fun a hm ha => by
    by_contra hne
    exact (hfa a).mp ha (d.search_sound _ _ (by simpa using hne))
  refine ⟨_, hB, {a | ¬d.Misses (r.eval (enc a).length) ∧
      d.search (r.eval (enc a).length, f a) = false}, ⟨fun n => [decide (¬d.Misses (r.eval n))],
      fun _ => rfl, _, hC, fun a => by simp⟩, Set.ext fun a => ⟨fun ha => ?_, fun h => ?_⟩,
      fun n => ?_⟩
  · by_cases hm : d.Misses (r.eval (enc a).length)
    · exact Or.inl (hA_B a hm ha)
    · exact Or.inr ⟨hm, hA_C a hm ha⟩
  · exact h.elim (hB_sub a) fun hc => hC_sub a hc.1 hc.2
  · by_cases hm : d.Misses (r.eval n)
    · exact Or.inl fun a han => ⟨hA_B a (by rwa [han]) , hB_sub a⟩
    · exact Or.inr fun a han => ⟨fun ha => ⟨by rwa [han], hA_C a (by rwa [han]) ha⟩,
        fun hc => hC_sub a hc.1 hc.2⟩

variable (d) in
/-- **Robustness, the side where the algorithm is perfect** ([Fortnow2026, Theorem 18]): if
`NP ≠ coNP`, then for every `k` there are infinitely many `n` such that the algorithm misses at
no scale in `[n, nᵏ]`. Otherwise all but finitely many such intervals contain a scale where it
misses and `P` is complete, so every unsatisfiable formula has a proof at some scale in
`[|z|, |z|ᵏ]` and `NP = coNP`. -/
theorem frequently_not_missScales (hne : NP encBits ≠ coNP encBits) (k : ℕ) :
    ∃ᶠ n in Filter.atTop, ∀ m, n ≤ m → m ≤ n ^ k → m ∉ d.missScales := by
  by_contra hfreq
  rw [Filter.not_frequently, Filter.eventually_atTop] at hfreq
  obtain ⟨n0, hn0⟩ := hfreq
  have hn0' : ∀ n, n0 ≤ n → ∃ m, n ≤ m ∧ m ≤ n ^ k ∧ m ∈ d.missScales := fun n hn => by
    by_contra hcon
    exact hn0 n hn fun m h1 h2 hm => hcon ⟨m, h1, h2, hm⟩
  have := d.isPolyTime_verify
  have hbig : {z : Str | z ∉ (encCNF '' SAT : Set Str) ∧ n0 ≤ z.length} ∈ NP encBits := by
    refine mem_NP_of_check (encW := encProd encUnary encBits)
      (Decoder.pair Decoder.unary Decoder.bits)
      (check := fun x : Str × (ℕ × Str) => decide (n0 ≤ x.1.length) &&
        decide (x.1.length ≤ x.2.1) && decide (x.2.1 ≤ x.1.length ^ k) &&
        d.verify (x.2.1, x.1, x.2.2))
      (p := 2 * Polynomial.X ^ k + 1 + d.proofBound.comp (Polynomial.X ^ k)) (by polytime) ?_ ?_
    · rintro z ⟨m, w⟩ h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨d.verify_sound _ _ _ h.2, h.1.1.1⟩
    · rintro z ⟨hz, hl⟩
      obtain ⟨m, h1, h2, hm⟩ := hn0' z.length hl
      obtain ⟨w, hw⟩ := complete_of_misses hm z hz h1
      refine ⟨(m, w), by simp [h1, h2, hl, hw], ?_⟩
      have hw' := (d.length_verify _ _ _ hw).trans (d.proofBound.eval_mono h2)
      simp only [length_encProd, encBits_apply, encUnary_apply, List.length_replicate,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_comp, Polynomial.eval_one, Polynomial.eval_ofNat]
      omega
  have hfin : {z : Str | z ∉ (encCNF '' SAT : Set Str) ∧ z.length < n0}.Finite :=
    (List.finite_length_lt Bool n0).subset fun z hz => hz.2
  have hcompl : (encCNF '' SAT : Set Str)ᶜ ∈ NP encBits := by
    have h := union_mem_NP hbig (P_subset_NP (hfin.mem_P (enc := encBits)))
    convert h using 1
    ext z
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun hz => ?_, fun h => h.elim (fun h => h.1) fun h => h.1⟩
    by_cases hl : n0 ≤ z.length
    · exact Or.inl ⟨hz, hl⟩
    · exact Or.inr ⟨hz, by omega⟩
  exact hne (NP_eq_coNP_of_compl_image_SAT_mem_NP hcompl encBits)

variable (d) in
/-- **Robustness, the side where the algorithm fails** ([Fortnow2026, Theorem 18]): if
`P ≠ NP` (which `NP ≠ coNP`, the hypothesis of the paper, implies), then for every `k` there are
infinitely many `n` such that the algorithm misses at every scale in `[n, nᵏ]`. Otherwise all but
finitely many such intervals contain a scale where it does not miss, and trying the algorithm at
all scales in `[|z|, |z|ᵏ]` decides satisfiability in polynomial time, so `P = NP`. -/
theorem frequently_missScales (hne : P encBits ≠ NP encBits) (k : ℕ) :
    ∃ᶠ n in Filter.atTop, ∀ m, n ≤ m → m ≤ n ^ k → m ∈ d.missScales := by
  by_contra hfreq
  rw [Filter.not_frequently, Filter.eventually_atTop] at hfreq
  obtain ⟨n0, hn0⟩ := hfreq
  have hn0' : ∀ n, n0 ≤ n → ∃ m, n ≤ m ∧ m ≤ n ^ k ∧ m ∉ d.missScales := fun n hn => by
    by_contra hcon
    exact hn0 n hn fun m h1 h2 => by_contra fun hm => hcon ⟨m, h1, h2, hm⟩
  have := d.isPolyTime_search
  have hbig : {z : Str | z ∈ (encCNF '' SAT : Set Str) ∧ n0 ≤ z.length} ∈ P encBits := by
    refine ⟨fun z => decide (n0 ≤ z.length) &&
      (List.range (z.length ^ k + 1)).any fun m => decide (z.length ≤ m) && d.search (m, z),
      ?_, fun z => ?_⟩
    · have hn : ComputableInPolyTime (fun z : Str => z.length ^ k + 1) encBits encUnary := by
        polytime
      have hlist : ComputableInPolyTime (fun z : Str => List.range (z.length ^ k + 1)) encBits
          (encList encUnary) := range.comp hn
      have htest : ComputableInPolyTime
          (fun p : Str × ℕ => decide (p.1.length ≤ p.2) && d.search (p.2, p.1))
          (encProd encBits encUnary) encBool := by
        polytime
      have hany := anyWithInput
        (test := fun (z : Str) (m : ℕ) => decide (z.length ≤ m) && d.search (m, z)) hlist htest
      polytime
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hz, hl⟩
        obtain ⟨m, h1, h2, hm⟩ := hn0' z.length hl
        exact ⟨hl, m, by omega, h1, (D_iff_of_not_misses hm h1).mpr hz⟩
      · rintro ⟨hl, m, -, -, hm⟩
        exact ⟨d.search_sound _ _ hm, hl⟩
  have hfin : {z : Str | z ∈ (encCNF '' SAT : Set Str) ∧ z.length < n0}.Finite :=
    (List.finite_length_lt Bool n0).subset fun z hz => hz.2
  have hS : (encCNF '' SAT : Set Str) ∈ P encBits := by
    have h := union_mem_P hbig (hfin.mem_P (enc := encBits))
    convert h using 1
    ext z
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun hz => ?_, fun h => h.elim (fun h => h.1) fun h => h.1⟩
    by_cases hl : n0 ≤ z.length
    · exact Or.inl ⟨hz, hl⟩
    · exact Or.inr ⟨hz, by omega⟩
  exact hne (npComplete_image_SAT.P_eq_NP_of_mem_P hS encBits)

variable (d) in
/-- **The algorithm solves SAT robustly often** ([Fortnow2026, Theorem 18], "in particular"; the
notion is the robust simulation of Fortnow and Santhanam, which the paper cites as FS17): if
`NP ≠ coNP`, then for every `k` there are infinitely many `n` such that the algorithm, run at the
scale of the length of its input, is correct on all inputs of all lengths in `[n, nᵏ]`. -/
theorem robustly_often (hne : NP encBits ≠ coNP encBits) (k : ℕ) :
    ∃ᶠ n in Filter.atTop, ∀ z : Str, n ≤ z.length → z.length ≤ n ^ k →
      (d.search (z.length, z) = true ↔ z ∈ (encCNF '' SAT : Set Str)) :=
  (frequently_not_missScales d hne k).mono fun _ hn _ h1 h2 =>
    D_iff_of_not_misses (hn _ h1 h2) le_rfl

end Dichotomy

end Cslib.Complexity.TwoQueries
