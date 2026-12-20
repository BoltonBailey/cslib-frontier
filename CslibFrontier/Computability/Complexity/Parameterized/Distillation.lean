/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.NP.Advice
public import CslibFrontier.Computability.Complexity.Classes.PH.Yap
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Foundations.Combinatorics.TupleCover
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Tactic.PolyTime
import Cslib.Foundations.Data.Polynomial.Monotone

/-!
# OR-distillation and `coNP ⊆ NP/poly`

A *weak OR-distillation* of a problem `A` into a problem `B`
[BodlaenderJansenKratsch2014, Definition 4] (`Cslib.Complexity.IsORDistillation`) maps a nonempty
list of instances of `A`, in polynomial time, to one instance of `B` that is a yes-instance exactly
when some entry of the list is, and whose length is bounded by a polynomially bounded function of
the largest length of an entry, whatever the length of the list. Fortnow and Santhanam proved that
no `NP`-hard problem has one unless `coNP ⊆ NP/poly`: this is the `NP ⊆ coNP/poly` conclusion of
[BodlaenderJansenKratsch2014, Theorem 2] (`Cslib.Complexity.coNP_subset_NPPoly_of_orDistillation`,
with `Cslib.Complexity.NPPoly`), and Yap's theorem [Yap][Yap1983]
(`Cslib.Complexity.PH_eq_SigmaP_three_of_coNP_subset_NPPoly`) gives its second conclusion, the
collapse of the polynomial hierarchy to `Σ₃`
(`Cslib.Complexity.PH_eq_SigmaP_three_of_orDistillation`).

The proof is a counting argument. Fix a length `n`, and compress lists of `t(n)` no-instances of
length `n` to words shorter than `t(n)`. Fewer than `2 ^ t(n)` such words exist, so
`⌊log₂ 2 ^ n⌋ + 1 = n + 1` of them cover all no-instances of length `n`: each no-instance is an
entry of a list compressed to one of them (`Finset.exists_tupleCover`). These words are the advice.
To certify that `a` is a no-instance, a verifier guesses a list containing `a` and checks that it is
compressed to an advice word; then every entry is a no-instance, as the advice word is the image of
a list of no-instances, and the OR property applies to both lists.

The theorem is proved here in the class-wise form underlying the cross-composition framework of
Bodlaender, Jansen and Kratsch [BodlaenderJansenKratsch2014, Section 3]. The lists are restricted to
pairwise equivalent instances, for an equivalence relation that is decidable in polynomial time and
splits the instances up to any length `n` into polynomially many classes in `n`
(`Cslib.Complexity.IsPolyEquivalence`, [BodlaenderJansenKratsch2014, Definition 8]). The OR
property is required only for nonempty lists of equivalent instances, and compression to fewer than
`t(n)` bits only for lists of exactly `t(n)` equivalent instances of length exactly `n`
(`Cslib.Complexity.compl_mem_NPPoly_of_orCompression`). The advice covers each of the
polynomially many classes separately, as in the proof of [BodlaenderJansenKratsch2014, Theorem 6].
Taking the relation relating all instances recovers the OR-distillation theorem
(`Cslib.Complexity.IsORDistillation.compl_mem_NPPoly`).

The core theorem needs a decoder for the encoding of instances (`Turing.MultiTapeTM.Decoder`), to
parse the list of instances in a certificate. The corollaries for `NP`-hard problems need none:
they transfer the hypotheses along a reduction from `SAT`
(`Cslib.Complexity.CookLevin.SAT_npComplete`), whose formulas have a decoder, and the relation
along the reduction (`Cslib.Complexity.IsPolyEquivalence.comap`). Equality of a key computed in
polynomial time with unary output, such as a number of vertices, is a polynomial equivalence
relation (`Cslib.Complexity.IsPolyEquivalence.of_key`).

The distillation is computed in time polynomial in the length `t + 2 (|x₁| + ⋯ + |xₜ|)` of the
encoded list `[x₁, …, xₜ]` (`Turing.MultiTapeTM.encList`, `Turing.MultiTapeTM.length_encList`);
[BodlaenderJansenKratsch2014, Definition 4] bounds the time by a polynomial in `∑ |xᵢ|`. A bound
polynomial in `∑ |xᵢ|` is also polynomial in the encoded length, so the time hypothesis here is
weaker, and the theorem correspondingly stronger; the two agree up to the polynomial when no
instance has the empty encoding, as then `t ≤ ∑ |xᵢ|`. The OR property and the length bound are
required only for nonempty lists, as Definition 4 concerns `t ≥ 1` instances.

## Main definitions

* `Cslib.Complexity.IsPolyEquivalence`: a polynomial equivalence relation.
* `Cslib.Complexity.IsORDistillation`: a weak OR-distillation.

## Main results

* `Cslib.Complexity.compl_mem_NPPoly_of_orCompression`: compressing lists of equivalent instances
  puts the complement in `NP/poly`.
* `Cslib.Complexity.IsORDistillation.compl_mem_NPPoly`: the complement of a problem with an
  OR-distillation is in `NP/poly`.
* `Cslib.Complexity.coNP_subset_NPPoly_of_orCompression`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_orDistillation`,
  `Cslib.Complexity.NP_subset_coNPPoly_of_orDistillation`,
  `Cslib.Complexity.PH_eq_SigmaP_three_of_orCompression`,
  `Cslib.Complexity.PH_eq_SigmaP_three_of_orDistillation`: **Fortnow–Santhanam**: if an `NP`-hard
  problem has an OR-distillation, then `coNP ⊆ NP/poly` (equivalently `NP ⊆ coNP/poly`) and
  `PH = Σ₃`.

## References

* [H. L. Bodlaender, B. M. P. Jansen, S. Kratsch, *Kernelization lower bounds by
  cross-composition*][BodlaenderJansenKratsch2014]
* [L. Fortnow, R. Santhanam, *Infeasibility of instance compression and succinct PCPs for
  NP*][FortnowSanthanam2011]
* [C.-K. Yap, *Some consequences of non-uniform conditions on uniform classes*][Yap1983]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime Finset

/-! ### Polynomial equivalence relations -/

section Defs

variable {α β : Type}

/-- `r` is a *polynomial equivalence relation* on the instances encoded by `enc`
[BodlaenderJansenKratsch2014, Definition 8]: an equivalence relation, decidable in polynomial time,
such that for some polynomially bounded `c`, the instances whose encodings have length at most `n`
meet at most `c n` classes, given by representatives `T`. -/
structure IsPolyEquivalence (enc : α ↪ List Bool) (r : α × α → Bool) : Prop where
  /-- `r` is an equivalence relation. -/
  equivalence : Equivalence fun a b => r (a, b) = true
  /-- `r` is decidable in polynomial time. -/
  polyTime : ComputableInPolyTime r (encProd enc enc) encBool
  /-- The instances up to any length meet polynomially many classes. -/
  classes : ∃ c : ℕ → ℕ, PolynomiallyBounded c ∧ ∀ n, ∃ T : Finset α, #T ≤ c n ∧
    ∀ a, (enc a).length ≤ n → ∃ z ∈ T, r (z, a) = true

/-- `f` is a *weak OR-distillation* of `A` into `B` with size bound `s`
[BodlaenderJansenKratsch2014, Definition 4]: it maps lists of instances of `A` in polynomial time to
instances of `B`, such that for every nonempty list `l`, `f l ∈ B` exactly when some entry of `l`
is in `A`, and the output has length at most `s n` when every entry has length at most `n`. The
value of `f` on the empty list is unconstrained. -/
structure IsORDistillation (encA : α ↪ List Bool) (encB : β ↪ List Bool) (A : Set α) (B : Set β)
    (f : List α → β) (s : ℕ → ℕ) : Prop where
  /-- The distillation is computable in polynomial time. -/
  polyTime : ComputableInPolyTime f (encList encA) encB
  /-- On a nonempty list, the output is a yes-instance exactly when some entry is. -/
  mem_iff : ∀ l, l ≠ [] → (f l ∈ B ↔ ∃ a ∈ l, a ∈ A)
  /-- On a nonempty list, the output length is bounded by a function of the largest length of an
  entry. -/
  length_le : ∀ n l, l ≠ [] → (∀ a ∈ l, (encA a).length ≤ n) → (encB (f l)).length ≤ s n

end Defs

variable {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}

/-- The relation relating all instances is a polynomial equivalence relation, with one class. -/
theorem isPolyEquivalence_const_true (enc : α ↪ List Bool) :
    IsPolyEquivalence enc fun _ => true := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩, const true, fun _ => 1, by fun_prop,
    fun n => ?_⟩
  rcases isEmpty_or_nonempty α with hα | ⟨⟨z⟩⟩
  · exact ⟨∅, by simp, fun a => isEmptyElim a⟩
  · exact ⟨{z}, by simp, fun _ _ => ⟨z, mem_singleton_self z, rfl⟩⟩

/-- **Pulling back a polynomial equivalence relation** along a polynomial-time map `g` gives a
polynomial equivalence relation: `a` and `b` are related when `g a` and `g b` are. -/
theorem IsPolyEquivalence.comap {encC : β ↪ List Bool} {r : β × β → Bool}
    (hr : IsPolyEquivalence encC r) {g : α → β} (hg : ComputableInPolyTime g enc encC) :
    IsPolyEquivalence enc fun p => r (g p.1, g p.2) := by
  classical
  obtain ⟨c, hc, hT⟩ := hr.classes
  obtain ⟨q, hq⟩ := hg.polyBounded_length.exists_polynomial
  refine ⟨hr.equivalence.comap g, by polytime, fun n => c (q.eval n), by fun_prop, fun n => ?_⟩
  obtain ⟨T, hTc, hTr⟩ := hT (q.eval n)
  let P : β → Prop := fun z => ∃ y, (enc y).length ≤ n ∧ r (z, g y) = true
  refine ⟨(T.filter P).attach.image fun z => (mem_filter.1 z.property).2.choose,
    card_image_le.trans (card_attach.trans_le ((card_filter_le _ _).trans hTc)),
    fun a ha => ?_⟩
  obtain ⟨z, hzT, hz⟩ := hTr (g a) ((hq a).trans (q.eval_mono ha))
  have hPz : P z := ⟨a, ha, hz⟩
  exact ⟨hPz.choose, mem_image.2 ⟨⟨z, mem_filter.2 ⟨hzT, hPz⟩⟩, mem_attach _ _, rfl⟩,
    hr.equivalence.trans (hr.equivalence.symm hPz.choose_spec.2) hz⟩

/-- Equality of unary numbers is a polynomial equivalence relation, with the `n + 1` classes of the
numbers `m ≤ n` up to length `n`. -/
theorem isPolyEquivalence_eq_unary :
    IsPolyEquivalence encUnary fun p : ℕ × ℕ => decide (p.1 = p.2) :=
  ⟨⟨fun _ => by simp, fun h => by simp_all, fun h h' => by simp_all⟩, by polytime,
    fun n => n + 1, by fun_prop, fun n => ⟨range (n + 1), (card_range _).le, fun a ha =>
      ⟨a, mem_range.2 (by simpa using Nat.lt_succ_of_le ha), by simp⟩⟩⟩

/-- **Equal keys** form a polynomial equivalence relation, for a key computable in polynomial time
with unary output: instances are related when they have the same key. -/
theorem IsPolyEquivalence.of_key {key : α → ℕ} (hkey : ComputableInPolyTime key enc encUnary) :
    IsPolyEquivalence enc fun p => decide (key p.1 = key p.2) :=
  isPolyEquivalence_eq_unary.comap hkey

/-! ### The advice -/

/-- **The advice for one length.** Let lists of `t n` pairwise `r`-related instances of length `n`
be compressed by `f` to words shorter than `t n`, and let every instance of length `n` be related to
one of the representatives `T`. Then a set `S` of at most `#T * (n + 1)` words shorter than `t n`
covers the no-instances of length `n`: each is an entry of a list of `t n` related no-instances of
length `n` compressed into `S`, and each word in `S` is the compression of a nonempty list of
related no-instances. -/
private theorem exists_orCompression_advice {r : α × α → Bool}
    (hr : Equivalence fun a b => r (a, b) = true) (f : List α → β) (t : ℕ → ℕ) (n : ℕ)
    (hshort : ∀ l : List α, l.length = t n → (∀ a ∈ l, (enc a).length = n) →
      (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) → (encB (f l)).length < t n)
    (T : Finset α) (hT : ∀ a, (enc a).length ≤ n → ∃ z ∈ T, r (z, a) = true) :
    ∃ S : Finset (List Bool), #S ≤ #T * (n + 1) ∧
      (∀ a, a ∉ A → (enc a).length = n → ∃ l : List α, a ∈ l ∧ (∀ b ∈ l, r (a, b) = true) ∧
        encB (f l) ∈ S ∧ (encList enc l).length ≤ t n * (2 * n + 1)) ∧
      (∀ w ∈ S, w.length < t n ∧ ∃ l : List α, l ≠ [] ∧ (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) ∧
        (∀ a ∈ l, a ∉ A) ∧ encB (f l) = w) := by
  classical
  let R (z : α) : Finset α :=
    ((BitString.shortWords n).preimage enc enc.injective.injOn).filter
      fun a => (enc a).length = n ∧ a ∉ A ∧ r (z, a) = true
  have hR {z a : α} : a ∈ R z ↔ (enc a).length = n ∧ a ∉ A ∧ r (z, a) = true := by
    simp only [R, mem_filter, mem_preimage, BitString.mem_shortWords]
    exact ⟨And.right, fun h => ⟨h.1.le, h⟩⟩
  have hlog (z : α) : Nat.log 2 #(R z) ≤ n :=
    (Nat.eq_zero_or_pos #(R z)).elim (fun h0 => by simp [h0]) fun hpos =>
      Nat.lt_succ_iff.1 <| Nat.log_lt_of_lt_pow hpos.ne' <| (card_filter_le _ _).trans_lt <|
        (card_le_card_of_injOn enc (fun _ h => mem_preimage.1 h) enc.injective.injOn).trans_lt
          (BitString.card_shortWords_lt n)
  have hmem {z : α} {g : Fin (t n) → α} (hg : ∀ i, g i ∈ R z) {a : α} (ha : a ∈ List.ofFn g) :
      (enc a).length = n ∧ a ∉ A ∧ r (z, a) = true :=
    let ⟨i, hi⟩ := List.mem_ofFn.1 ha
    hi ▸ hR.1 (hg i)
  let F : (Fin (t n) → α) → List Bool := fun g => encB (f (List.ofFn g))
  have hpair {z : α} {g : Fin (t n) → α} (hg : ∀ i, g i ∈ R z) :
      ∀ a ∈ List.ofFn g, ∀ b ∈ List.ofFn g, r (a, b) = true :=
    fun _ ha _ hb => hr.trans (hr.symm (hmem hg ha).2.2) (hmem hg hb).2.2
  have hFshort {z : α} {g : Fin (t n) → α} (hg : ∀ i, g i ∈ R z) : (F g).length < t n :=
    hshort _ List.length_ofFn (fun _ ha => (hmem hg ha).1) (hpair hg)
  have htpos : 0 < t n := Nat.pos_of_ne_zero fun h0 =>
    Nat.not_lt_zero _ (h0 ▸ hshort [] (by simp [h0]) (by simp) (by simp))
  choose S' hS'Y hS'card hS'cov using fun z => exists_tupleCover F (BitString.shortWords (t n - 1))
    (by simpa [Nat.sub_add_cancel htpos] using BitString.card_shortWords_lt (t n - 1)) (R z)
    fun g hg => BitString.mem_shortWords.2 (Nat.le_sub_one_of_lt (hFshort hg))
  let S (z : α) : Finset (List Bool) :=
    (S' z).filter fun w => ∃ g : Fin (t n) → α, (∀ i, g i ∈ R z) ∧ F g = w
  refine ⟨T.biUnion S, card_biUnion_le.trans <| by
      simpa using sum_le_card_nsmul T (fun z => #(S z)) (n + 1) fun z _ =>
        (card_filter_le _ _).trans ((hS'card z).trans (Nat.add_le_add_right (hlog z) 1)),
    fun a ha han => ?_, fun w hw => ?_⟩
  · obtain ⟨z, hzT, hz⟩ := hT a han.le
    obtain ⟨g, hg, ⟨i, hi⟩, hgS⟩ := hS'cov z a (hR.2 ⟨han, ha, hz⟩)
    exact ⟨List.ofFn g, List.mem_ofFn.2 ⟨i, hi⟩,
      fun _ hb => hr.trans (hr.symm hz) (hmem hg hb).2.2,
      mem_biUnion.2 ⟨z, hzT, mem_filter.2 ⟨hgS, g, hg, rfl⟩⟩,
      by simpa [List.length_ofFn] using length_encList_le enc (List.ofFn g) fun _ hb =>
        (hmem hg hb).1.le⟩
  · obtain ⟨z, -, hwz⟩ := mem_biUnion.1 hw
    obtain ⟨_, g, hg, rfl⟩ := mem_filter.1 hwz
    exact ⟨hFshort hg, List.ofFn g, List.ne_nil_of_length_pos (by simp [htpos]), hpair hg,
      fun _ ha => (hmem hg ha).2.1, rfl⟩

/-! ### The theorem of Fortnow and Santhanam -/

/-- **Compressing lists of equivalent instances puts the complement in `NP/poly`**, in the
class-wise form of [BodlaenderJansenKratsch2014, Theorem 6] of the theorem of Fortnow and Santhanam
(the `NP ⊆ coNP/poly` conclusion of [BodlaenderJansenKratsch2014, Theorem 2]). Let `r` be a
polynomial equivalence relation, and let
`f : List α → β` be computable in polynomial time, with `f l ∈ B` exactly when some entry of `l` is
in `A` for every nonempty list `l` of pairwise related instances. If, for a polynomially bounded
`t`, every list of `t n` pairwise related instances of length `n` is mapped to an instance of `B`
of length less than `t n`, then the complement of `A` is in `NP/poly`. The decoder `D` parses the
lists of instances in certificates. -/
theorem compl_mem_NPPoly_of_orCompression (D : Decoder enc) {r : α × α → Bool}
    (hr : IsPolyEquivalence enc r) {f : List α → β}
    (hf : ComputableInPolyTime f (encList enc) encB)
    (hOR : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      (f l ∈ B ↔ ∃ a ∈ l, a ∈ A))
    {t : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (hshort : ∀ n (l : List α), l.length = t n → (∀ a ∈ l, (enc a).length = n) →
      (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) → (encB (f l)).length < t n) :
    Aᶜ ∈ NPPoly enc := by
  classical
  obtain ⟨c, hc, hT⟩ := hr.classes
  choose T hTc hT using hT
  choose S hScard hScomplete hSsound using fun n =>
    exists_orCompression_advice (A := A) hr.equivalence f t n (hshort n) (T n) (hT n)
  obtain ⟨Q, hQ⟩ := (PolyBounded.of_polynomiallyBounded id
    (show PolynomiallyBounded fun n => t n * (2 * n + 1) by fun_prop)).exists_polynomial
  let adv : ℕ → List Bool := fun n => encList encBits (S n).toList
  let D' := Decoder.list Decoder.bits
  let check : (List Bool × α) × List α → Bool := fun p =>
    decide (p.1.2 ∈ p.2) && p.2.all (fun b => r (p.1.2, b)) &&
      decide (encB (f p.2) ∈ D'.decode p.1.1) &&
      decide ((encList enc p.2).length ≤ Q.eval (enc p.1.2).length)
  have hNP : {x : List Bool × α | ∃ l, check (x, l) = true} ∈ NP (encProd encBits enc) := by
    refine mem_NP_of_witness (p := Q) (R := fun x l => check (x, l) = true) (Decoder.list D)
      (by polytime [check]) (fun _ _ => Iff.rfl) fun x l hl => ⟨l, hl, ?_⟩
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hl
    exact hl.2.trans (Q.eval_mono (length_le_encProd_right _ _ _))
  refine ⟨adv, ?_, _, hNP, fun a => ?_⟩
  · refine PolynomiallyBounded.mono_of_le (g := fun n => c n * (n + 1) * (2 * t n + 1))
      (by fun_prop) fun n => ?_
    refine (length_encList_le encBits (S n).toList (b := t n) fun w hw =>
      (hSsound n w (Finset.mem_toList.1 hw)).1.le).trans ?_
    rw [Finset.length_toList]
    dsimp only
    have hST : #(S n) ≤ c n * (n + 1) := (hScard n).trans (Nat.mul_le_mul_right _ (hTc n))
    gcongr
  · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, check, adv, D'.decode_enc, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, Finset.mem_toList]
    constructor
    · intro ha
      obtain ⟨l, hal, hrel, hS, hlen⟩ := hScomplete (enc a).length a ha rfl
      exact ⟨l, ⟨⟨hal, hrel⟩, hS⟩, hlen.trans (hQ (enc a).length)⟩
    · rintro ⟨l, ⟨⟨hal, hrel⟩, hS⟩, -⟩ haA
      obtain ⟨-, l', hl'ne, hl'rel, hl'A, hl'f⟩ := hSsound _ _ hS
      have hpair : ∀ b ∈ l, ∀ b' ∈ l, r (b, b') = true := fun b hb b' hb' =>
        hr.equivalence.trans (hr.equivalence.symm (hrel b hb)) (hrel b' hb')
      obtain ⟨b, hb, hbA⟩ := (hOR l' hl'ne hl'rel).1
        (encB.injective hl'f ▸ (hOR l (List.ne_nil_of_mem hal) hpair).2 ⟨a, hal, haA⟩)
      exact hl'A b hb hbA

/-- **Fortnow–Santhanam for compressions of equivalent instances**, the `NP ⊆ coNP/poly`
conclusion of [BodlaenderJansenKratsch2014, Theorem 2] in the class-wise form of
[BodlaenderJansenKratsch2014, Theorem 6]: if an `NP`-hard problem `A` has a polynomial-time
map `f` with the OR property on nonempty lists of instances equivalent under a polynomial
equivalence relation `r`, which maps every list of `t n` equivalent instances of length at most `n`
to an instance of length less than `t n`, for a polynomially bounded `t`, then `coNP ⊆ NP/poly`. -/
theorem coNP_subset_NPPoly_of_orCompression (hA : NPHard enc A) {r : α × α → Bool}
    (hr : IsPolyEquivalence enc r) {f : List α → β}
    (hf : ComputableInPolyTime f (encList enc) encB)
    (hOR : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      (f l ∈ B ↔ ∃ a ∈ l, a ∈ A))
    {t : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (hshort : ∀ n (l : List α), l.length = t n → (∀ a ∈ l, (enc a).length ≤ n) →
      (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) → (encB (f l)).length < t n)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC := by
  obtain ⟨red, hred, hSAT⟩ := hA encCNF SAT CookLevin.SAT_npComplete.1
  obtain ⟨q, hq⟩ := hred.polyBounded_length.exists_polynomial
  have hUNSAT : SATᶜ ∈ NPPoly encCNF :=
    compl_mem_NPPoly_of_orCompression (B := B) cnfDecoder (hr.comap hred)
      (hf.comp (ComputableInPolyTime.map hred))
      (fun l hl hrel => by
        simp only [Function.comp_apply, hOR (l.map red) (by simpa using hl) (by simpa using hrel),
          List.mem_map, exists_exists_and_eq_and, hSAT])
      (t := fun n => t (q.eval n)) (by fun_prop)
      fun n l hlen hl hrel => hshort (q.eval n) (l.map red) (by simpa using hlen)
        (fun _ hb => let ⟨a, ha, he⟩ := List.mem_map.1 hb
          he ▸ (hq a).trans (q.eval_mono (hl a ha).le))
        (by simpa using hrel)
  exact fun C hC => by simpa using (CookLevin.SAT_npComplete.2 encC Cᶜ hC).compl.mem_NPPoly hUNSAT

/-- **OR-distillations put the complement in `NP/poly`**: if `f` is an OR-distillation of `A` with
a polynomially bounded size bound, then the complement of `A` is in `NP/poly`. The decoder `D`
parses the lists of instances in certificates. -/
theorem IsORDistillation.compl_mem_NPPoly (D : Decoder enc) {f : List α → β} {s : ℕ → ℕ}
    (h : IsORDistillation enc encB A B f s) (hs : PolynomiallyBounded s) : Aᶜ ∈ NPPoly enc :=
  compl_mem_NPPoly_of_orCompression D (isPolyEquivalence_const_true enc) h.polyTime
    (fun l hl _ => h.mem_iff l hl) (t := fun n => s n + 1) (by fun_prop)
    fun n l hlen hl _ => Nat.lt_succ_of_le (h.length_le n l (List.ne_nil_of_length_pos
      (by rw [hlen]; exact Nat.succ_pos _)) fun a ha => (hl a ha).le)

/-- **Fortnow–Santhanam**, the `NP ⊆ coNP/poly` conclusion of
[BodlaenderJansenKratsch2014, Theorem 2], stated as `coNP ⊆ NP/poly`: if an `NP`-hard problem has
an OR-distillation into any problem, with a polynomially bounded size bound, then
`coNP ⊆ NP/poly`, for every encoding of instances. For the collapse `PH = Σ₃` that Theorem 2
derives from it by Yap's theorem, see `Cslib.Complexity.PH_eq_SigmaP_three_of_orDistillation`. -/
theorem coNP_subset_NPPoly_of_orDistillation (hA : NPHard enc A) {f : List α → β} {s : ℕ → ℕ}
    (h : IsORDistillation enc encB A B f s) (hs : PolynomiallyBounded s) {γ : Type}
    (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_orCompression hA (isPolyEquivalence_const_true enc) h.polyTime
    (fun l hl _ => h.mem_iff l hl) (t := fun n => s n + 1) (by fun_prop)
    (fun n l hlen hl _ => Nat.lt_succ_of_le (h.length_le n l (List.ne_nil_of_length_pos
      (by rw [hlen]; exact Nat.succ_pos _)) hl)) encC

/-- **Fortnow–Santhanam**, the `NP ⊆ coNP/poly` conclusion of
[BodlaenderJansenKratsch2014, Theorem 2]: if an `NP`-hard problem has an OR-distillation into any
problem, with a polynomially bounded size bound, then `NP ⊆ coNP/poly`, for every encoding of
instances. For the collapse `PH = Σ₃` that Theorem 2 derives from it by Yap's theorem, see
`Cslib.Complexity.PH_eq_SigmaP_three_of_orDistillation`. -/
theorem NP_subset_coNPPoly_of_orDistillation (hA : NPHard enc A) {f : List α → β} {s : ℕ → ℕ}
    (h : IsORDistillation enc encB A B f s) (hs : PolynomiallyBounded s) {γ : Type}
    (encC : γ ↪ List Bool) : NP encC ⊆ coNPPoly encC :=
  coNP_subset_NPPoly_iff.1 (coNP_subset_NPPoly_of_orDistillation hA h hs encC)

/-- **Fortnow–Santhanam and Yap for compressions of equivalent instances**
[BodlaenderJansenKratsch2014, Theorems 2 and 6], [Yap][Yap1983]: under the hypotheses of
`Cslib.Complexity.coNP_subset_NPPoly_of_orCompression`, the polynomial hierarchy collapses to its
third level, `PH = Σ₃`. -/
theorem PH_eq_SigmaP_three_of_orCompression (hA : NPHard enc A) {r : α × α → Bool}
    (hr : IsPolyEquivalence enc r) {f : List α → β}
    (hf : ComputableInPolyTime f (encList enc) encB)
    (hOR : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      (f l ∈ B ↔ ∃ a ∈ l, a ∈ A))
    {t : ℕ → ℕ} (ht : PolynomiallyBounded t)
    (hshort : ∀ n (l : List α), l.length = t n → (∀ a ∈ l, (enc a).length ≤ n) →
      (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) → (encB (f l)).length < t n)
    {γ : Type} (encC : γ ↪ List Bool) : PH encC = SigmaP 3 encC :=
  PH_eq_SigmaP_three_of_coNP_subset_NPPoly
    (coNP_subset_NPPoly_of_orCompression hA hr hf hOR ht hshort)

/-- **Fortnow–Santhanam and Yap**, the `PH = Σ₃` conclusion of
[BodlaenderJansenKratsch2014, Theorem 2] via [Yap][Yap1983]: if an `NP`-hard problem has an
OR-distillation into any problem, with a polynomially bounded size bound, then `PH = Σ₃`, for
every encoding of instances. -/
theorem PH_eq_SigmaP_three_of_orDistillation (hA : NPHard enc A) {f : List α → β} {s : ℕ → ℕ}
    (h : IsORDistillation enc encB A B f s) (hs : PolynomiallyBounded s) {γ : Type}
    (encC : γ ↪ List Bool) : PH encC = SigmaP 3 encC :=
  PH_eq_SigmaP_three_of_coNP_subset_NPPoly (coNP_subset_NPPoly_of_orDistillation hA h hs)

end Cslib.Complexity
