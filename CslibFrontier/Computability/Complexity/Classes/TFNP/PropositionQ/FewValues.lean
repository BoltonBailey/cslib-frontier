/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.PropositionQ.Refinement
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Loop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Foundations.Data.List.Lex
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.FinsetCard

/-!
# One bit versus many bits

Fenner, Fortnow, Naik and Rogers [FennerFortnowNaikRogers2003] show that Q′ already gives
polynomial-time refinements of every total multivalued function in `NP` with a bounded number of
values: if every total `NPbV` function has a refinement in `PF`, then so does every total `NPkV`
function (`Cslib.Complexity.PropositionQ'.polyTimeSelectable_of_NPkV`,
[FennerFortnowNaikRogers2003], 1995 version, Theorem 7), relative to every oracle language `A`.

The proof removes one value at a time. The values of `x` are compared by the lexicographic order
of fixed-length codes, and a *binary search with a multivalued oracle* finds a word `c x` between
the least and the greatest code: in round `i`, the total single-bit function answering whether
some value lies above the word `π ++ 0 :: 1 ^ r`, or some value lies at or below it, has a
refinement in `PF` under Q′, and its answer extends the prefix `π`. Keeping `c x` and every value
below some value above `c x` gives a total refinement with at most `k - 1` values, which drops the
greatest value unless `c x` is the only value left. After `k - 1` rounds of this, the function is
single-valued, and Lemma 8 (`Cslib.Complexity.PropositionQ'.polyTimeSelectable_of_NPSV`) applies.

Theorem, lemma and proposition numbers cited here are those of the 6 Nov 1995 preliminary version of
[FennerFortnowNaikRogers2003], *On Inverting Onto Functions*; in the 2003 journal version, Theorems
1 and 3 are Theorems 2 and 4.

## Main definitions

* `Cslib.Complexity.NPkVWithOracle`: the functions in `NPMV` relative to `A` with at most `k`
  values at every instance.

## Main results

* `Cslib.Complexity.PropositionQ'.polyTimeSelectable_of_NPkV`.
* `Cslib.Complexity.propositionQ'_iff_NPkV`: for `k ≥ 2`, Q′ holds exactly when total `NPkV`
  functions have refinements in `PF` ([FennerFortnowNaikRogers2003], 1995 version, Theorem 7). The
  source states this for all `k ≥ 0`; for `k ≤ 1` only the implication from Q′ is known.

## References

* [S. Fenner, L. Fortnow, A. Naik, J. Rogers, *Inverting onto
  functions*][FennerFortnowNaikRogers2003]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.BitString (padWord length_padWord word_eq_of_padWord_eq)
open Cslib.ForMathlib.List (replicate_false_le le_replicate_true)

variable {α : Type} {A : Set (List Bool)}

/-- The class `NPkV` relative to `A`: the functions in `NPMV` relative to `A` with at most `k`
values at every instance. -/
def NPkVWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) (k : ℕ) :
    Set (α → List Bool → Prop) :=
  {R | R ∈ NPMVWithOracle A enc ∧
    ∀ a, ∃ s : Finset (List Bool), s.card ≤ k ∧ ∀ w, R a w → w ∈ s}

/-! ### The lexicographic order on words of one length -/

/-- A word of the length of `π ++ 0 :: 1 ^ r` above it is at least `π ++ 1 :: 0 ^ r`. -/
private theorem le_of_lt_append {r : ℕ} :
    ∀ (π z : List Bool), z.length = π.length + 1 + r →
      π ++ false :: List.replicate r true < z → π ++ true :: List.replicate r false ≤ z
  | [], b :: z, hz, h => by
    simp only [List.length_nil, List.length_cons] at hz
    have hzr : z.length = r := by omega
    simp only [List.nil_append] at h ⊢
    cases h with
    | cons h => exact absurd (le_replicate_true (w := z)) (hzr ▸ not_le.2 h)
    | rel h =>
      cases b
      · exact absurd h (by decide)
      · exact List.cons_le_cons _ (hzr ▸ replicate_false_le)
  | a :: π, b :: z, hz, h => by
    simp only [List.length_cons] at hz
    simp only [List.cons_append] at h ⊢
    cases h with
    | cons h => exact List.cons_le_cons _ (le_of_lt_append π z (by omega) h)
    | rel h => exact le_of_lt (show a :: _ < b :: z from List.Lex.rel h)
  | _, [], hz, _ => by simp only [List.length_nil] at hz; omega

/-- Comparing computed words lexicographically is polynomial time. -/
@[local fun_prop]
private theorem ComputableInPolyTime.lex_le' {β : Type} {encβ : β ↪ List Bool}
    {u w : β → List Bool} (hu : ComputableInPolyTime u encβ encBits)
    (hw : ComputableInPolyTime w encβ encBits) :
    ComputableInPolyTime (fun b => decide (u b ≤ w b)) encβ encBool :=
  ComputableInPolyTime.bits_lex_le.comp' (hu.prod hw)

/-! ### Removing a value

The values `w` of `x`, of length at most `p (|x|)`, are compared by their codes
`Cslib.BitString.padWord (p (|x|)) w`, which all have length `2 p (|x|) + 1`. -/

/-- **Binary search with a multivalued oracle.** Under Q′, for a total `NPMV` function whose
values have length at most `p`, some function computable in polynomial time returns a word between
the least and the greatest code of a value ([FennerFortnowNaikRogers2003], 1995 version, proof of
Theorem 7). In round `i` it asks whether some value has a code above `π ++ 0 :: 1 ^ r`
(`Cslib.Complexity.PropositionQ'.exists_bit`), and appends the answer to the prefix `π`. -/
private theorem PropositionQ'.exists_between (hQ : PropositionQ' A)
    {R : List Bool → List Bool → Prop} (hRM : R ∈ NPMVWithOracle A encBits) {p : Polynomial ℕ}
    (hp : ∀ x w, R x w → w.length ≤ p.eval (encBits x).length) (htot : IsTotalSearch R) :
    ∃ c : List Bool → List Bool, ComputableInPolyTimeWithOracle A c encBits encBits ∧
      ∀ x, (∃ v, R x v ∧ c x ≤ padWord (p.eval x.length) v) ∧
        ∃ v, R x v ∧ padWord (p.eval x.length) v ≤ c x := by
  -- The length of the codes.
  let m : List Bool → ℕ := fun x => 2 * p.eval x.length + 1
  have hm : ComputableInPolyTime m encBits encUnary := by unfold m; fun_prop
  have hlen (x w : List Bool) (h : R x w) : (padWord (p.eval x.length) w).length = m x :=
    length_padWord (hp x w h)
  -- At `delimit x ++ t`: does some value of `x` have a code above `t`?
  obtain ⟨up, hup, hupR⟩ := hQ.exists_bit hRM htot (φ := fun yw =>
    !decide (padWord (p.eval (undelimit yw.1).length) yw.2 ≤ dropDelimited yw.1))
    (by fun_prop)
  let ask : List Bool × List Bool → List Bool := fun xπ =>
    delimit xπ.1 ++ (xπ.2 ++ false :: List.replicate (m xπ.1 - xπ.2.length - 1) true)
  let round : List Bool → List Bool → List Bool := fun x π => π ++ [up (ask (x, π))]
  refine ⟨fun x => (round x)^[m x] [], ComputableInPolyTimeWithOracle.iterate
    (input := encBits) (encσ := encBits) hup (req := ask) (by unfold ask; fun_prop)
    (upd := fun p : (List Bool × List Bool) × Bool => p.1.2 ++ [p.2]) (by fun_prop)
    (init := fun _ => []) (ComputableInPolyTime.const []) hm
    (fun _ i π => π.length = i) (fun _ => rfl) (fun a i π b _ h => by simp [h])
    hm.polyBounded_length (fun a i π hi h => by simpa [encUnary_apply, h] using hi), fun x => ?_⟩
  -- After `i` rounds, the prefix lies between the codes of two values.
  have hsearch (i : ℕ) (hi : i ≤ m x) : ((round x)^[i] []).length = i ∧
      (∃ v, R x v ∧ (round x)^[i] [] ++ List.replicate (m x - i) false ≤
        padWord (p.eval x.length) v) ∧
      (∃ v, R x v ∧ padWord (p.eval x.length) v ≤
        (round x)^[i] [] ++ List.replicate (m x - i) true) := by
    induction i with
    | zero =>
      obtain ⟨v, hv⟩ := htot x
      refine ⟨rfl, ⟨v, hv, ?_⟩, ⟨v, hv, ?_⟩⟩
      · simpa [hlen x v hv] using replicate_false_le (w := padWord (p.eval x.length) v)
      · simpa [hlen x v hv] using le_replicate_true (w := padWord (p.eval x.length) v)
    | succ i ih =>
      obtain ⟨hπlen, ⟨v, hv, hlo⟩, ⟨v', hv', hhi⟩⟩ := ih (by omega)
      set π := (round x)^[i] [] with hπ
      obtain ⟨z, hz, hus⟩ := hupR (ask (x, π))
      simp only [ask, undelimit_delimit_append, dropDelimited_delimit_append, hπlen] at hz hus
      rw [Function.iterate_succ_apply', ← hπ]
      simp only [round, ask, hπlen, hus]
      rw [show m x - i = m x - (i + 1) + 1 by omega, List.replicate_succ] at hlo hhi
      refine ⟨by simp [hπlen], ?_⟩
      cases hbit : decide (padWord (p.eval x.length) z ≤
          π ++ false :: List.replicate (m x - i - 1) true)
      · -- Some value lies above `π ++ 0 :: 1 ^ r`.
        have := le_of_lt_append π _ (by rw [hlen x z hz, hπlen]; omega)
          (not_le.1 (of_decide_eq_false hbit))
        refine ⟨⟨_, hz, ?_⟩, ⟨v', hv', ?_⟩⟩
        · simpa [List.append_assoc, show m x - i - 1 = m x - (i + 1) by omega] using this
        · simpa [List.append_assoc] using hhi
      · -- Some value lies at or below `π ++ 0 :: 1 ^ r`.
        refine ⟨⟨v, hv, ?_⟩, ⟨_, hz, ?_⟩⟩
        · simpa [List.append_assoc] using hlo
        · simpa [List.append_assoc, show m x - i - 1 = m x - (i + 1) by omega]
            using of_decide_eq_true hbit
  obtain ⟨-, ⟨v, hv, hlo⟩, ⟨v', hv', hhi⟩⟩ := hsearch (m x) le_rfl
  simp only [Nat.sub_self, List.replicate_zero, List.append_nil] at hlo hhi
  exact ⟨⟨v, hv, hlo⟩, ⟨v', hv', hhi⟩⟩

/-- Input bundle `(word, value, cert)` for the `NPMVWithOracle` verifier in
`mem_NPMVWithOracle_below`. -/
private structure BelowVerifyIn where
  /-- Input word `x`. -/
  word : List Bool
  /-- Candidate output value `y`. -/
  value : List Bool
  /-- Combined certificate witness encoding both value and upper-bound witnesses. -/
  cert : List Bool

/-- Private right-nested `encProd` framing for `BelowVerifyIn`: `word`, `value`, and `cert`
(`encBits`) in field order. Purely private flattened helper replacing
`(List Bool × List Bool) × List Bool` inside `mem_NPMVWithOracle_below`; does not affect any
public encoding. -/
private enc_structure encBelowVerifyIn : BelowVerifyIn where
  word : encBits, value : encBits, cert : encBits

/-- Keeping the values equal to `c x` or below some value above `c x` gives a function in `NPMV`,
when `c` is computable in polynomial time: a certificate consists of certificates for the value and
for a larger value. -/
private theorem mem_NPMVWithOracle_below {R : List Bool → List Bool → Prop}
    (hRM : R ∈ NPMVWithOracle A encBits) {p : Polynomial ℕ}
    (hp : ∀ x w, R x w → w.length ≤ p.eval (encBits x).length) {c : List Bool → List Bool}
    (hc : ComputableInPolyTimeWithOracle A c encBits encBits) :
    (fun x y => R x y ∧ (padWord (p.eval x.length) y = c x ∨ ∃ z, R x z ∧
      c x < padWord (p.eval x.length) z ∧
        padWord (p.eval x.length) y < padWord (p.eval x.length) z)) ∈
      NPMVWithOracle A encBits := by
  obtain ⟨T, hT, hTR, hRT⟩ := NPMVWithOracle.exists_FNPWithOracle hRM
  obtain ⟨⟨q, hq⟩, VT, hVT, hTV⟩ := mem_FNPWithOracle.1 hT
  let m : List Bool → ℕ := fun x => p.eval x.length
  have h3q (n : ℕ) : (3 * q + 1).eval n = 3 * q.eval n + 1 := by simp
  refine mem_NPMVWithOracle.2 ⟨⟨p, fun x y h => hp x y h.1⟩, ?_⟩
  let G : List Bool × List Bool → List Bool → Prop := fun xy cert =>
    cert.length ≤ (3 * q + 1).eval xy.1.length ∧ T xy.1 (undelimit cert) ∧
      undelimit (undelimit cert) = xy.2 ∧ (padWord (m xy.1) xy.2 = c xy.1 ∨
        T xy.1 (dropDelimited cert) ∧
          c xy.1 < padWord (m xy.1) (undelimit (dropDelimited cert)) ∧
          padWord (m xy.1) xy.2 < padWord (m xy.1) (undelimit (dropDelimited cert)))
  let checkBelow (inp : BelowVerifyIn) (leftOk rightOk : Bool) (code : List Bool) : Bool :=
    decide (inp.cert.length ≤ (3 * q + 1).eval inp.word.length) &&
      leftOk && decide (undelimit (undelimit inp.cert) = inp.value) &&
      (decide (padWord (m inp.word) inp.value = code) ||
        rightOk &&
          !decide (padWord (m inp.word) (undelimit (dropDelimited inp.cert)) ≤ code) &&
          !decide (padWord (m inp.word) (undelimit (dropDelimited inp.cert)) ≤
            padWord (m inp.word) inp.value))
  have hG : G ∈ FNPWithOracle A (encProd encBits encBits) := by
    refine mem_FNPWithOracle.2 ⟨⟨3 * q + 1, fun xy cert h => h.1.trans (Polynomial.eval_mono _ ?_)⟩,
      fun ((x, y), cert) =>
        checkBelow ⟨x, y, cert⟩ (VT (x, undelimit cert)) (VT (x, dropDelimited cert)) (c x),
      ?_, fun xy cert => ?_⟩
    · enc_len
    · have h1 := hVT.preprocess (input := encBelowVerifyIn)
        (g := fun inp : BelowVerifyIn => (inp.word, undelimit inp.cert)) (by fun_prop)
      have h2 := hVT.preprocess (input := encBelowVerifyIn)
        (g := fun inp : BelowVerifyIn => (inp.word, dropDelimited inp.cert)) (by fun_prop)
      have h3 := hc.preprocess (input := encBelowVerifyIn)
        (g := fun inp : BelowVerifyIn => inp.word) (by fun_prop)
      refine (((h1.prod h2).prod h3).map_with (output := encBool)
          (g := fun inp ((leftOk, rightOk), code) => checkBelow inp leftOk rightOk code)
          ?_).preprocess (input := encProd (encProd encBits encBits) encBits)
        (g := fun ((x, y), cert) => (⟨x, y, cert⟩ : BelowVerifyIn)) (by fun_prop)
      dsimp only [checkBelow]
      fun_prop
    · simp only [G, checkBelow, hTV, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not, not_le, and_assoc]
  convert searchDomain_mem_NPWithOracle hG using 1
  ext ⟨x, y⟩
  simp only [mem_searchDomain, mem_searchGraph, G]
  symm
  constructor
  · rintro ⟨cert, -, h1, rfl, h2 | ⟨h2, h3, h4⟩⟩
    · exact ⟨hTR _ _ h1, .inl h2⟩
    · exact ⟨hTR _ _ h1, .inr ⟨_, hTR _ _ h2, h3, h4⟩⟩
  · rintro ⟨hy, h⟩
    obtain ⟨t₁, ht₁, rfl⟩ := hRT _ _ hy
    have hq₁ : t₁.length ≤ q.eval x.length := hq _ _ ht₁
    rcases h with h | ⟨z, hz, h1, h2⟩
    · refine ⟨delimit t₁, ?_, by simpa using ht₁, by simp, .inl h⟩
      enc_len [h3q]
    · obtain ⟨t₂, ht₂, rfl⟩ := hRT _ _ hz
      have hq₂ : t₂.length ≤ q.eval x.length := hq _ _ ht₂
      refine ⟨delimit t₁ ++ t₂, ?_, by simpa [undelimit_delimit_append] using ht₁,
        by simp [undelimit_delimit_append], .inr ⟨by simpa [dropDelimited_delimit_append]
          using ht₂, by simpa [dropDelimited_delimit_append] using h1,
          by simpa [dropDelimited_delimit_append] using h2⟩⟩
      enc_len [h3q]

/-- **One value fewer.** Under Q′, a total function in `NPkV` with at most `k + 2` values has a
total refinement in `NPkV` with at most `k + 1` values. -/
private theorem PropositionQ'.exists_refinement_succ (hQ : PropositionQ' A) {k : ℕ}
    {R : List Bool → List Bool → Prop} (hR : R ∈ NPkVWithOracle A encBits (k + 2))
    (htot : IsTotalSearch R) :
    ∃ R' ∈ NPkVWithOracle A encBits (k + 1), IsTotalSearch R' ∧ ∀ x w, R' x w → R x w := by
  classical
  obtain ⟨hRM, hfin⟩ := hR
  obtain ⟨p, hp⟩ := (mem_NPMVWithOracle.1 hRM).1
  obtain ⟨c, hc, hcbound⟩ := hQ.exists_between hRM hp htot
  -- Keep `c x` and every value below some value above `c x`.
  refine ⟨_, ⟨mem_NPMVWithOracle_below hRM hp hc, fun x => ?_⟩, fun x => ?_, fun x y h => h.1⟩
  · -- At most `k + 1` values.
    obtain ⟨s, hs, hRs⟩ := hfin x
    by_cases habove : ∃ z, R x z ∧ c x < padWord (p.eval x.length) z
    · obtain ⟨z₀, hz₀, hcz₀⟩ := habove
      obtain ⟨vmax, hvmax, hmax⟩ := (s.filter (R x)).exists_max_image (padWord (p.eval x.length))
        ⟨z₀, Finset.mem_filter.2 ⟨hRs _ hz₀, hz₀⟩⟩
      refine ⟨(s.filter (R x)).erase vmax, by finset_card, fun y hy => ?_⟩
      · refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨hRs _ hy.1, hy.1⟩⟩
        rintro rfl
        rcases hy.2 with h | ⟨z, hz, -, h⟩
        · have := hmax z₀ (Finset.mem_filter.2 ⟨hRs _ hz₀, hz₀⟩)
          exact absurd (h ▸ hcz₀) (not_lt.2 this)
        · exact absurd (hmax z (Finset.mem_filter.2 ⟨hRs _ hz, hz⟩)) (not_le.2 h)
    · push Not at habove
      refine ⟨s.filter fun y => R x y ∧ padWord (p.eval x.length) y = c x, ?_, fun y hy => ?_⟩
      · refine (Finset.card_le_one.2 fun y hy y' hy' => ?_).trans (by omega)
        obtain ⟨-, hy, h⟩ := Finset.mem_filter.1 hy
        obtain ⟨-, hy', h'⟩ := Finset.mem_filter.1 hy'
        exact word_eq_of_padWord_eq (h.trans h'.symm)
      · rcases hy.2 with h | ⟨z, hz, h, -⟩
        · exact Finset.mem_filter.2 ⟨hRs _ hy.1, hy.1, h⟩
        · exact absurd (habove z hz) (not_le.2 h)
  · -- Totality.
    obtain ⟨⟨v, hv, hcv⟩, ⟨v', hv', hv'c⟩⟩ := hcbound x
    by_cases habove : ∃ z, R x z ∧ c x < padWord (p.eval x.length) z
    · obtain ⟨z, hz, hcz⟩ := habove
      exact ⟨v', hv', .inr ⟨z, hz, hcz, lt_of_le_of_lt hv'c hcz⟩⟩
    · push Not at habove
      exact ⟨v, hv, .inl (le_antisymm (habove v hv) hcv)⟩

/-- **Under Q′, total functions with a bounded number of values have refinements in `PF`**,
relative to every oracle ([FennerFortnowNaikRogers2003], 1995 version, Theorem 7, the implication
from `NPbV_t ⊆c PF`, which is Q′ by `Cslib.Complexity.propositionQ'_iff_NPbV`). -/
theorem PropositionQ'.polyTimeSelectable_of_NPkV (hQ : PropositionQ' A) (k : ℕ)
    {R : List Bool → List Bool → Prop} (hR : R ∈ NPkVWithOracle A encBits k)
    (htot : IsTotalSearch R) : PolyTimeSelectableWithOracle A encBits R := by
  induction k generalizing R with
  | zero =>
    obtain ⟨w, hw⟩ := htot []
    obtain ⟨s, hs, hRs⟩ := hR.2 []
    obtain rfl : s = ∅ := Finset.card_eq_zero.1 (by omega)
    exact absurd (hRs w hw) (Finset.notMem_empty w)
  | succ k ih =>
    rcases k with _ | k
    · -- One value: a single-valued function, and Lemma 8.
      refine hQ.polyTimeSelectable_of_NPSV ⟨hR.1, fun x w w' hw hw' => ?_⟩ htot
      obtain ⟨s, hs, hRs⟩ := hR.2 x
      exact Finset.card_le_one.1 hs _ (hRs w hw) _ (hRs w' hw')
    · obtain ⟨R', hR', htot', hR'R⟩ := hQ.exists_refinement_succ hR htot
      obtain ⟨f, hf, hfR'⟩ := ih hR' htot'
      exact ⟨f, hf, fun x => hR'R x _ (hfR' x)⟩

/-- Under Q′, for each fixed `k` one can compute a length-`k` prefix of some solution of any
total NP search problem in polynomial time relative to the oracle. A solution shorter than `k`
is returned whole. The possible prefixes form a total multivalued function with at most
`2 ^ (k + 1) - 1` values. -/
theorem PropositionQ'.polyTimeSelectable_take (hQ : PropositionQ' A) (k : ℕ)
    {R : List Bool → List Bool → Prop} (hR : R ∈ TFNPWithOracle A encBits) :
    PolyTimeSelectableWithOracle A encBits (fun x u => ∃ w, R x w ∧ w.take k = u) := by
  let S : List Bool → List Bool → Prop := fun x u => ∃ w, R x w ∧ w.take k = u
  have hlen (x u) (hu : S x u) : u.length ≤ k := by
    obtain ⟨w, _, rfl⟩ := hu
    exact List.length_take_le k w
  apply hQ.polyTimeSelectable_of_NPkV (2 ^ (k + 1) - 1) (R := S)
  · refine ⟨mem_NPMVWithOracle.2 ⟨⟨Polynomial.C k, fun x u hu => ?_⟩, ?_⟩, ?_⟩
    · simpa only [Polynomial.eval_C] using hlen x u hu
    · obtain ⟨⟨p, hp⟩, V, hV, hRV⟩ := mem_FNPWithOracle.1 hR.1
      let T : (List Bool × List Bool) → List Bool → Prop :=
        fun xu w => R xu.1 w ∧ w.take k = xu.2
      refine mem_NPWithOracle_iff_exists_FNPWithOracle.2 ⟨T, mem_FNPWithOracle.2
        ⟨⟨p, fun xu w hw => (hp xu.1 w hw.1).trans (p.eval_mono ?_)⟩,
          fun q => V (q.1.1, q.2) && decide (q.2.take k = q.1.2), ?_, ?_⟩, rfl⟩
      · simp only [encProd_apply, encBits_apply, List.length_append, length_delimit]
        omega
      · exact (hV.preprocess (input := encProd (encProd encBits encBits) encBits)
          (g := fun q : (List Bool × List Bool) × List Bool =>
          (q.1.1, q.2)) (by fun_prop)).map_with
          (g := fun q b => b && decide (q.2.take k = q.1.2)) (by fun_prop)
      · intro xu w
        simp only [T, hRV, Bool.and_eq_true, decide_eq_true_eq]
    · exact fun x => ⟨Cslib.BitString.shortWords k, (Cslib.BitString.card_shortWords k).le,
        fun u hu => Cslib.BitString.mem_shortWords.2 (hlen x u hu)⟩
  · intro x
    obtain ⟨w, hw⟩ := hR.2 x
    exact ⟨w.take k, w, hw, rfl⟩

/-- **For `k ≥ 2`, Q′ holds exactly when total `NPkV` functions have refinements in `PF`**,
relative to every oracle ([FennerFortnowNaikRogers2003], 1995 version, Theorem 7, with Theorem 3,
(1) ⇔ (3)). The source states the equivalence for all `k ≥ 0`; for `k ≤ 1` only the implication from
Q′ (`Cslib.Complexity.PropositionQ'.polyTimeSelectable_of_NPkV`) is known, since a total `NPbV`
function may have two values. -/
theorem propositionQ'_iff_NPkV {k : ℕ} (hk : 2 ≤ k) :
    PropositionQ' A ↔ ∀ R ∈ NPkVWithOracle A encBits k, IsTotalSearch R →
      PolyTimeSelectableWithOracle A encBits R := by
  refine ⟨fun hQ R hR htot => hQ.polyTimeSelectable_of_NPkV k hR htot,
    fun h => propositionQ'_iff_NPbV.2 fun R ⟨hRM, hbit⟩ htot => h R ⟨hRM, fun x => ?_⟩ htot⟩
  refine ⟨{[false], [true]}, (Finset.card_le_two).trans hk, fun w hw => ?_⟩
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 (hbit x w hw)
  cases b <;> simp

end Cslib.Complexity
