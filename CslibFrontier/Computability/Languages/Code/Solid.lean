/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import Cslib.Computability.Languages.LanguageHom
public import CslibFrontier.Computability.Languages.Code.Hierarchy

/-!
# Solid codes and unique error decompositions

A language `K` of nonempty words is a *solid code* if it is an infix code and overlap-free: no
nonempty `u₁, u₂, u₃` satisfy `u₁ u₂ ∈ K` and `u₂ u₃ ∈ K`. An *error decomposition* of a word
`w` over `K` is a factorization `w = u₀ k₁ u₁ ⋯ kₙ uₙ` with every `kᵢ ∈ K` and no word of `K`
occurring as an infix of any `uᵢ`.

Following Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §11, p. 586], this module
proves **Theorem 11.1** for finite words: `K` is a solid code iff every word has exactly one
error decomposition over `K` (`isSolid_iff_existsUnique_errorDecomposition`). Every word has an
error decomposition over any language of nonempty words
(`ErrorDecomposition.exists_isValid`), solid codes are codes (`IsSolid.isUniquelyDecodable`)
while overlap-free languages need not be (`isOverlapFree_and_not_isUniquelyDecodable_example`,
p. 555), and preimages of solid codes under non-erasing morphisms are solid codes
(`IsSolid.preimage`, the first part of Theorem 11.6, p. 591).

Theorem 11.1 concerns finite words (`S(X*)`, pp. 519, 586) and assumes `K ⊆ X⁺`. The Lean
equivalence also covers `[] ∈ K`, when neither side holds. The extension to right-infinite words
in Theorem 11.2 is in `CslibFrontier.Computability.Languages.Code.SolidOmega`.

## Main definitions

* `Cslib.Language.IsOverlapFree`, `Cslib.Language.IsSolid`: overlap-free languages and solid
  codes.
* `Cslib.Language.AvoidsInfixes`: a word with no infix in `K`.
* `Cslib.Language.ErrorDecomposition`: a factorization `u₀ k₁ u₁ ⋯ kₙ uₙ`, with its word and its
  validity over `K`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory

variable {α : Type*} {K : Set (List α)}

/-- A language is *overlap-free* if no proper nonempty suffix of one of its words is a proper
nonempty prefix of one of its words. -/
def IsOverlapFree (K : Set (List α)) : Prop :=
  ∀ u₁ u₂ u₃ : List α, u₁ ≠ [] → u₂ ≠ [] → u₃ ≠ [] → u₁ ++ u₂ ∈ K → u₂ ++ u₃ ∉ K

/-- A *solid code*: an overlap-free infix code of nonempty words. -/
def IsSolid (K : Set (List α)) : Prop :=
  [] ∉ K ∧ IsInfixFree K ∧ IsOverlapFree K

/-- Every subset of a solid code is a solid code. -/
theorem IsSolid.anti {K' : Set (List α)} (hK : IsSolid K) (h : K' ⊆ K) : IsSolid K' :=
  ⟨fun hn => hK.1 (h hn), fun x hx y hy => hK.2.1 x (h hx) y (h hy),
    fun u₁ u₂ u₃ h₁ h₂ h₃ hx hy => hK.2.2 u₁ u₂ u₃ h₁ h₂ h₃ (h hx) (h hy)⟩

/-- [JurgensenKonstantinidis1997, p. 555]: overlap-freeness does not imply being a code;
`{0, 01, 001}` is overlap-free but not a code, as `(0)(01) = (001)`. -/
theorem isOverlapFree_and_not_isUniquelyDecodable_example :
    IsOverlapFree ({[false], [false, true], [false, false, true]} : Set (List Bool)) ∧
      ¬ IsUniquelyDecodable ({[false], [false, true], [false, false, true]} : Set (List Bool)) := by
  refine ⟨fun u₁ u₂ u₃ h₁ h₂ h₃ hu hv => ?_, fun h => ?_⟩
  · obtain ⟨c, u₃, rfl⟩ := List.exists_cons_of_ne_nil h₃
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, List.append_eq_cons_iff] at hu hv
    rcases hu with hu | hu | hu
    · simp_all
    · simp_all [List.cons_eq_append_iff]
    · rcases hu with ⟨rfl, -⟩ | ⟨as, -, has⟩
      · exact h₁ rfl
      obtain rfl | rfl : u₂ = [false, true] ∨ u₂ = [true] := by
        rcases as with _ | ⟨_, _ | ⟨_, as⟩⟩
        · exact Or.inl has.symm
        · exact Or.inr (List.cons.inj has).2.symm
        · have := congrArg List.length has
          simp only [List.length_cons, List.length_nil, List.cons_append,
            List.length_append] at this
          exact absurd (List.eq_nil_of_length_eq_zero (by omega)) h₂
      all_goals simp at hv
  · have := h [[false], [false, true]] [[false, false, true]] (by simp) (by simp) rfl
    simp at this

/-- The word `u` has no infix in `K`. -/
def AvoidsInfixes (K : Set (List α)) (u : List α) : Prop :=
  ∀ v ∈ K, ¬v <:+: u

/-- A factorization `u₀ k₁ u₁ ⋯ kₙ uₙ`, stored as `u₀` and the list of pairs `(kᵢ, uᵢ)`. -/
structure ErrorDecomposition (α : Type*) where
  /-- The leading segment `u₀`. -/
  head : List α
  /-- The pairs `(kᵢ, uᵢ)` of a codeword and the segment after it. -/
  pairs : List (List α × List α)

namespace ErrorDecomposition

/-- The word `u₀ k₁ u₁ ⋯ kₙ uₙ`. -/
def word (d : ErrorDecomposition α) : List α :=
  d.head ++ (d.pairs.map fun p => p.1 ++ p.2).flatten

/-- An *error decomposition* over `K`: every `kᵢ` lies in `K` and no `uᵢ` has an infix in `K`. -/
def IsValid (K : Set (List α)) (d : ErrorDecomposition α) : Prop :=
  AvoidsInfixes K d.head ∧ ∀ p ∈ d.pairs, p.1 ∈ K ∧ AvoidsInfixes K p.2

/-- Insert the codeword `v` between error decompositions of `a` and `b`. -/
def splice (da : ErrorDecomposition α) (v : List α) (db : ErrorDecomposition α) :
    ErrorDecomposition α :=
  ⟨da.head, da.pairs ++ (v, db.head) :: db.pairs⟩

theorem word_splice (da : ErrorDecomposition α) (v : List α) (db : ErrorDecomposition α) :
    (splice da v db).word = da.word ++ v ++ db.word := by
  simp [splice, word, List.append_assoc]

theorem IsValid.splice {da db : ErrorDecomposition α} {v : List α} (ha : da.IsValid K)
    (hv : v ∈ K) (hb : db.IsValid K) : (ErrorDecomposition.splice da v db).IsValid K := by
  refine ⟨ha.1, ?_⟩
  simp only [ErrorDecomposition.splice, List.mem_append, List.mem_cons]
  rintro p (hp | rfl | hp)
  exacts [ha.2 p hp, ⟨hv, hb.1⟩, hb.2 p hp]

theorem length_fst_le_length_word {d : ErrorDecomposition α} {p : List α × List α}
    (hp : p ∈ d.pairs) : p.1.length ≤ d.word.length := by
  have h : p.1 ++ p.2 <:+: d.word := by
    unfold word
    exact (List.infix_of_mem_flatten (List.mem_map_of_mem (f := fun p : List α × List α =>
      p.1 ++ p.2) hp)).trans (List.suffix_append _ _).isInfix
  exact ((List.prefix_append p.1 p.2).isInfix.trans h).length_le

/-- Every word has an error decomposition over a language of nonempty words. -/
theorem exists_isValid (hK : [] ∉ K) (w : List α) :
    ∃ d : ErrorDecomposition α, d.IsValid K ∧ d.word = w := by
  classical
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hfree : AvoidsInfixes K w
    · exact ⟨⟨w, []⟩, ⟨hfree, by simp⟩, by simp [word]⟩
    have hex : ∃ m, ∃ a v r, v ∈ K ∧ w = a ++ v ++ r ∧ (a ++ v).length = m := by
      simp only [AvoidsInfixes, not_forall, not_not] at hfree
      obtain ⟨v, hv, a, r, rfl⟩ := hfree
      exact ⟨_, a, v, r, hv, rfl, rfl⟩
    obtain ⟨a, v, r, hv, rfl, hm⟩ := Nat.find_spec hex
    have hvlen : 0 < v.length := List.length_pos_of_ne_nil fun h => hK (h ▸ hv)
    have ha : AvoidsInfixes K a := by
      rintro v' hv' ⟨a₁, a₂, rfl⟩
      have := Nat.find_min' hex ⟨a₁, v', a₂ ++ v ++ r, hv', by simp, rfl⟩
      simp only [List.length_append] at hm this
      omega
    obtain ⟨dr, hdr, hdrw⟩ := ih r.length (by simp only [List.length_append] at hn; omega) r rfl
    refine ⟨splice ⟨a, []⟩ v dr, IsValid.splice ⟨ha, by simp⟩ hv hdr, ?_⟩
    rw [word_splice, hdrw]
    simp [word]

end ErrorDecomposition

theorem IsSolid.isUniquelyDecodable (hK : IsSolid K) : IsUniquelyDecodable K :=
  hK.2.1.isUniquelyDecodable hK.1

/-- In a solid code, the first codewords of two error decompositions of a word are aligned,
provided the first one starts no later. -/
private theorem IsSolid.align_of_le (hK : IsSolid K) {u u' k k' r r' : List α}
    (hu' : AvoidsInfixes K u') (hk : k ∈ K) (hk' : k' ∈ K)
    (h : u ++ (k ++ r) = u' ++ (k' ++ r')) (hle : u.length ≤ u'.length) :
    u = u' ∧ k = k' ∧ r = r' := by
  obtain ⟨t, rfl, h₁⟩ : ∃ t, u' = u ++ t ∧ k ++ r = t ++ (k' ++ r') := by
    rcases List.append_eq_append_iff.mp h with ⟨t, ht, h⟩ | ⟨c, hc, h⟩
    · exact ⟨t, ht, h⟩
    · obtain rfl : c = [] := List.eq_nil_of_length_eq_zero (by
        simp only [hc, List.length_append] at hle; omega)
      exact ⟨[], by simpa using hc.symm, by simpa using h.symm⟩
  clear h
  rcases List.append_eq_append_iff.mp h₁ with ⟨s, rfl, -⟩ | ⟨m, rfl, h⟩
  · exact absurd ⟨u, s, by simp⟩ (hu' k hk)
  rcases eq_or_ne t [] with rfl | ht
  · obtain rfl : m = k' := by
      rcases List.append_eq_append_iff.mp h with ⟨a, rfl, -⟩ | ⟨c, rfl, -⟩
      · exact (hK.2.1 _ hk' _ hk (List.prefix_append _ _).isInfix).symm
      · exact hK.2.1 _ hk _ hk' (List.prefix_append _ _).isInfix
    exact ⟨by simp, by simp, (List.append_cancel_left h).symm⟩
  exfalso
  rcases List.append_eq_append_iff.mp h with ⟨a, rfl, -⟩ | ⟨c, rfl, -⟩
  · have := congrArg List.length (hK.2.1 _ hk' _ hk ⟨t, a, by simp⟩)
    simp only [List.length_append] at this
    exact ht (List.eq_nil_of_length_eq_zero (by omega))
  rcases eq_or_ne m [] with rfl | hm
  · exact hu' _ hk ⟨u, [], by simp⟩
  rcases eq_or_ne c [] with rfl | hc
  · have := congrArg List.length (hK.2.1 _ hk' _ hk ⟨t, [], by simp⟩)
    simp only [List.length_append, List.append_nil] at this
    exact ht (List.eq_nil_of_length_eq_zero (by omega))
  · exact hK.2.2 t m c ht hm hc hk hk'

private theorem IsSolid.align (hK : IsSolid K) {u u' k k' r r' : List α}
    (hu : AvoidsInfixes K u) (hu' : AvoidsInfixes K u') (hk : k ∈ K) (hk' : k' ∈ K)
    (h : u ++ (k ++ r) = u' ++ (k' ++ r')) : u = u' ∧ k = k' ∧ r = r' := by
  rcases le_total u.length u'.length with hle | hle
  · exact hK.align_of_le hu' hk hk' h hle
  · obtain ⟨h₁, h₂, h₃⟩ := hK.align_of_le hu hk' hk h.symm hle
    exact ⟨h₁.symm, h₂.symm, h₃.symm⟩

/-- Over a solid code, error decompositions are unique. -/
theorem IsSolid.errorDecomposition_unique (hK : IsSolid K) {d d' : ErrorDecomposition α}
    (hd : d.IsValid K) (hd' : d'.IsValid K) (h : d.word = d'.word) : d = d' := by
  obtain ⟨u, ps⟩ := d
  obtain ⟨u', ps'⟩ := d'
  induction ps generalizing u u' ps' with
  | nil =>
    obtain _ | ⟨⟨k', x'⟩, ps'⟩ := ps'
    · simpa [ErrorDecomposition.word] using h
    · simp only [ErrorDecomposition.word, List.map_nil, List.flatten_nil, List.append_nil,
        List.map_cons, List.flatten_cons] at h
      exact (hd.1 k' (hd'.2 _ (List.mem_cons_self ..)).1
        ⟨u', x' ++ (ps'.map fun p => p.1 ++ p.2).flatten, by rw [h]; simp⟩).elim
  | cons p ps ih =>
    obtain ⟨k, x⟩ := p
    obtain _ | ⟨⟨k', x'⟩, ps'⟩ := ps'
    · simp only [ErrorDecomposition.word, List.map_nil, List.flatten_nil, List.append_nil,
        List.map_cons, List.flatten_cons] at h
      exact (hd'.1 k (hd.2 _ (List.mem_cons_self ..)).1
        ⟨u, x ++ (ps.map fun p => p.1 ++ p.2).flatten, by rw [← h]; simp⟩).elim
    simp only [ErrorDecomposition.word, List.map_cons, List.flatten_cons,
      List.append_assoc] at h
    obtain ⟨rfl, rfl, h⟩ := hK.align hd.1 hd'.1 (hd.2 _ (List.mem_cons_self ..)).1
      (hd'.2 _ (List.mem_cons_self ..)).1 h
    have := ih x ⟨(hd.2 _ (List.mem_cons_self ..)).2, fun q hq => hd.2 q (by simp [hq])⟩ x' ps'
      ⟨(hd'.2 _ (List.mem_cons_self ..)).2, fun q hq => hd'.2 q (by simp [hq])⟩
      (by simpa [ErrorDecomposition.word] using h)
    simp only [ErrorDecomposition.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rfl

/-- **Jürgensen–Konstantinidis, Theorem 11.1 (finite words).** A language is a solid code iff
every word has exactly one error decomposition over it. -/
theorem isSolid_iff_existsUnique_errorDecomposition :
    IsSolid K ↔ ∀ w : List α, ∃! d : ErrorDecomposition α, d.IsValid K ∧ d.word = w := by
  constructor
  · intro hS w
    obtain ⟨d, hd, rfl⟩ := ErrorDecomposition.exists_isValid hS.1 w
    exact ⟨d, ⟨hd, rfl⟩, fun d' hd' => hS.errorDecomposition_unique hd'.1 hd hd'.2⟩
  intro huniq
  have hK : [] ∉ K := by
    obtain ⟨d, ⟨hd, -⟩, -⟩ := huniq []
    exact fun h => hd.1 [] h ⟨[], d.head, rfl⟩
  have hnil : (⟨[], []⟩ : ErrorDecomposition α).IsValid K := ⟨fun v hv h => hK (by
    simpa [List.eq_nil_of_infix_nil h] using hv), by simp⟩
  have uniq : ∀ d d' : ErrorDecomposition α, d.IsValid K → d'.IsValid K →
      d.word = d'.word → d = d' := fun d d' hd hd' h =>
    (huniq d.word).unique ⟨hd, rfl⟩ ⟨hd', h.symm⟩
  refine ⟨hK, ?_, ?_⟩
  · rintro v hv k hk ⟨a, b, rfl⟩
    obtain ⟨da, hda, rfl⟩ := ErrorDecomposition.exists_isValid hK a
    obtain ⟨db, hdb, rfl⟩ := ErrorDecomposition.exists_isValid hK b
    have h := uniq _ _ (hda.splice hv hdb) (hnil.splice hk hnil)
      (by rw [ErrorDecomposition.word_splice, ErrorDecomposition.word_splice]
          simp [ErrorDecomposition.word])
    obtain ⟨da₀, das⟩ := da
    obtain ⟨db₀, dbs⟩ := db
    simp only [ErrorDecomposition.splice, ErrorDecomposition.mk.injEq, List.nil_append] at h
    obtain ⟨rfl, h⟩ := h
    rcases List.append_eq_singleton_iff.mp h with ⟨rfl, h⟩ | ⟨-, h⟩
    · simp only [List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨-, rfl⟩, rfl⟩ := h
      simp [ErrorDecomposition.word]
    · simp at h
  · intro u₁ u₂ u₃ h₁ h₂ h₃ hk₁ hk₂
    obtain ⟨da, hda, rfl⟩ := ErrorDecomposition.exists_isValid hK u₁
    obtain ⟨db, hdb, rfl⟩ := ErrorDecomposition.exists_isValid hK u₃
    have h := uniq _ _ (hnil.splice hk₁ hdb) (hda.splice hk₂ hnil)
      (by rw [ErrorDecomposition.word_splice, ErrorDecomposition.word_splice]
          simp [ErrorDecomposition.word])
    obtain ⟨da₀, das⟩ := da
    simp only [ErrorDecomposition.splice, ErrorDecomposition.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain _ | ⟨p, das⟩ := das
    · exact h₁ (by simp [ErrorDecomposition.word])
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    have hlen := ErrorDecomposition.length_fst_le_length_word
      (d := ⟨[], p :: das⟩) (List.mem_cons_self ..)
    have hp := congrArg (fun q : List α × List α => q.1.length) h.1
    simp only [List.length_append] at hp
    exact h₂ (List.eq_nil_of_length_eq_zero (by omega))

/-- **Jürgensen–Konstantinidis, Theorem 11.6 (first part).** The preimage of a solid code under a
non-erasing morphism is a solid code. -/
theorem IsSolid.preimage {β : Type*} {K : Set (List β)} (hK : IsSolid K)
    (f : _root_.Language.Hom α β)
    (hf : ∀ w, f w = [] → w = []) : IsSolid {w | f w ∈ K} := by
  refine ⟨fun h => hK.1 (by simpa [_root_.Language.Hom.map_nil] using h), ?_, ?_⟩
  · rintro v hv w hw ⟨a, b, rfl⟩
    have hinf : f v <:+: f (a ++ v ++ b) := ⟨f a, f b, by simp [_root_.Language.Hom.map_append]⟩
    have hlen := congrArg List.length (hK.2.1 _ hv _ hw hinf)
    simp only [_root_.Language.Hom.map_append, List.length_append] at hlen
    rw [hf a (List.eq_nil_of_length_eq_zero (by omega)),
      hf b (List.eq_nil_of_length_eq_zero (by omega))]
    simp
  · intro u₁ u₂ u₃ h₁ h₂ h₃ hk₁ hk₂
    simp only [Set.mem_ofPred_eq, _root_.Language.Hom.map_append] at hk₁ hk₂
    exact hK.2.2 _ _ _ (mt (hf u₁) h₁) (mt (hf u₂) h₂) (mt (hf u₃) h₃) hk₁ hk₂

end Cslib.Language
