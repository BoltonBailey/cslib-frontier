/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Solid
public import CslibFrontier.Computability.Languages.Code.OmegaCodes

/-!
# Error decompositions of infinite words over solid codes

An *error decomposition* of a right-infinite word `w` over a language `K` of nonempty words is a
factorization `w = u₀ k₁ u₁ k₂ u₂ ⋯` with every `kᵢ ∈ K` and no word of `K` occurring as an
infix of any `uᵢ` [JurgensenKonstantinidis1997, §11, pp. 585–586]. There are two shapes: either
there are infinitely many codewords `kᵢ` and every `uᵢ` is finite, or there are finitely many
codewords `k₁, …, kₙ` and the last segment `uₙ` is infinite.

Following Jürgensen and Konstantinidis, this module proves for right-infinite words (`η = ω`):

* **Theorem 11.2** (p. 586): over a solid code, every infinite word has exactly one error
  decomposition (`IsSolid.existsUnique_omegaErrorDecomposition`). Existence holds over every
  language of nonempty words (`OmegaErrorDecomposition.exists_isValid`); uniqueness
  (`IsSolid.omegaErrorDecomposition_unique`) compares the first segment and codeword of two
  decompositions on a finite prefix with the finite-word uniqueness
  `IsSolid.errorDecomposition_unique`, and proceeds by induction.
* **Corollary 11.1** (p. 588) for `η = ω`: every solid code is an ω-code (`IsSolid.isOmegaCode`),
  since a factorization into codewords is an error decomposition with empty segments. Dually,
  every solid code is a (−ω)-code (`IsSolid.isNegOmegaCode`).

The source states Theorem 11.2 for all `η ≤ ζ` and Corollary 11.1 for bi-infinite words
(`ζ`-codes). Bi-infinite words, and error decompositions of left-infinite words, are not
formalized here; (−ω)-codes are available only through reversal (`IsNegOmegaCode`).

## Main definitions

* `Cslib.Language.OmegaErrorDecomposition`: a factorization `u₀ k₁ u₁ k₂ ⋯` of an infinite word,
  with its word and its validity over `K`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory Cslib.ωSequence

variable {α : Type*} {K : Set (List α)}

/-- A factorization `u₀ k₁ u₁ k₂ u₂ ⋯` of an infinite word, stored as the pairs `(uᵢ₋₁, kᵢ)` of a
segment and the codeword after it. -/
inductive OmegaErrorDecomposition (α : Type*) where
  /-- Finitely many pairs `(uᵢ₋₁, kᵢ)`, followed by the infinite last segment `tail`. -/
  | finite (pairs : List (List α × List α)) (tail : ωSequence α)
  /-- Infinitely many pairs `(uᵢ₋₁, kᵢ)`. -/
  | infinite (pairs : ωSequence (List α × List α))

namespace OmegaErrorDecomposition

/-- The infinite word `u₀ k₁ u₁ k₂ ⋯`. -/
noncomputable def word [Inhabited α] : OmegaErrorDecomposition α → ωSequence α
  | finite ps tail => (ps.map fun p => p.1 ++ p.2).flatten ++ω tail
  | infinite ps => (ps.map fun p => p.1 ++ p.2).flatten

/-- An *error decomposition* over `K`: every `kᵢ` lies in `K` and no segment `uᵢ` has an infix in
`K`; for the infinite last segment, this means that none of its prefixes has. -/
def IsValid (K : Set (List α)) : OmegaErrorDecomposition α → Prop
  | finite ps tail =>
    (∀ p ∈ ps, AvoidsInfixes K p.1 ∧ p.2 ∈ K) ∧ ∀ n, AvoidsInfixes K (tail.take n)
  | infinite ps => ∀ i, AvoidsInfixes K (ps i).1 ∧ (ps i).2 ∈ K

end OmegaErrorDecomposition

/-- An infinite word containing a word of `K` starts with a segment avoiding `K`, followed by a
word of `K`. -/
private theorem exists_first_codeword (hK : [] ∉ K) {s : ωSequence α}
    (h : ¬∀ n, AvoidsInfixes K (s.take n)) :
    ∃ p : List α × List α, ∃ r, (AvoidsInfixes K p.1 ∧ p.2 ∈ K) ∧ s = p.1 ++ω (p.2 ++ω r) := by
  push Not at h
  obtain ⟨n, hn⟩ := h
  obtain ⟨⟨u, ps⟩, hd, hdw⟩ := ErrorDecomposition.exists_isValid hK (s.take n)
  obtain _ | ⟨⟨k, x⟩, ps⟩ := ps
  · exact (hn (by rw [← hdw]; simpa [ErrorDecomposition.word] using hd.1)).elim
  refine ⟨(u, k), (x ++ (ps.map fun p => p.1 ++ p.2).flatten) ++ω s.drop n,
    ⟨hd.1, (hd.2 _ (List.mem_cons_self ..)).1⟩, ?_⟩
  conv_lhs => rw [← append_take_drop n s, ← hdw]
  simp [ErrorDecomposition.word, List.append_assoc]

/-- An infinite word all of whose prefixes avoid `K` does not contain a word of `K`. -/
private theorem not_avoids_of_eq {s r : ωSequence α} {u k : List α} (hk : k ∈ K)
    (hs : ∀ n, AvoidsInfixes K (s.take n)) (h : s = u ++ω (k ++ω r)) : False := by
  refine hs (u ++ k).length k hk ?_
  rw [h, ← append_append_ωSequence, take_append_of_le_length _ _ r le_rfl,
    List.take_length]
  exact (List.suffix_append u k).isInfix

/-- Two error decompositions of an infinite word over a solid code agree on their first segment
and codeword. -/
private theorem IsSolid.eq_of_append_eq (hK : IsSolid K) {u u' k k' : List α}
    {r r' : ωSequence α} (hu : AvoidsInfixes K u) (hu' : AvoidsInfixes K u') (hk : k ∈ K)
    (hk' : k' ∈ K) (h : u ++ω (k ++ω r) = u' ++ω (k' ++ω r')) : u = u' ∧ k = k' ∧ r = r' := by
  rw [← append_append_ωSequence, ← append_append_ωSequence] at h
  set m := (u ++ k).length
  set m' := (u' ++ k').length
  have hpre : u ++ k ++ r.take m' = u' ++ k' ++ r'.take m := by
    rw [append_take, append_take, h, Nat.add_comm]
  obtain ⟨d, hd, hdw⟩ := ErrorDecomposition.exists_isValid hK.1 (r.take m')
  obtain ⟨d', hd', hdw'⟩ := ErrorDecomposition.exists_isValid hK.1 (r'.take m)
  have huniq := hK.errorDecomposition_unique
    (ErrorDecomposition.IsValid.splice (da := ⟨u, []⟩) ⟨hu, by simp⟩ hk hd)
    (ErrorDecomposition.IsValid.splice (da := ⟨u', []⟩) ⟨hu', by simp⟩ hk' hd')
    (by rw [ErrorDecomposition.word_splice, ErrorDecomposition.word_splice, hdw, hdw']
        simpa [ErrorDecomposition.word] using hpre)
  simp only [ErrorDecomposition.splice, List.nil_append, ErrorDecomposition.mk.injEq,
    List.cons.injEq, Prod.mk.injEq] at huniq
  obtain ⟨rfl, ⟨rfl, -⟩, -⟩ := huniq
  exact ⟨rfl, rfl, append_right_injective _ _ _ h⟩

private theorem length_pos_of_isValid {ps : ωSequence (List α × List α)} (hK : [] ∉ K)
    (hps : ∀ i, AvoidsInfixes K (ps i).1 ∧ (ps i).2 ∈ K) (i : ℕ) :
    0 < ((ps.map fun p => p.1 ++ p.2) i).length := by
  have : (ps i).2 ≠ [] := fun h0 => hK (h0 ▸ (hps i).2)
  simp only [get_map, List.length_append]
  exact Nat.lt_add_left _ (List.length_pos_iff.mpr this)

private theorem flatten_map_eq [Inhabited α] {ps : ωSequence (List α × List α)} (hK : [] ∉ K)
    (hps : ∀ i, AvoidsInfixes K (ps i).1 ∧ (ps i).2 ∈ K) :
    (ps.map fun p => p.1 ++ p.2).flatten =
      (ps 0).1 ++ω ((ps 0).2 ++ω (ps.tail.map fun p => p.1 ++ p.2).flatten) := by
  rw [← append_append_ωSequence]
  exact (cons_flatten (length_pos_of_isValid hK hps)).symm

/-- An infinite word cannot have both an error decomposition with finitely many codewords and one
with infinitely many codewords over a solid code. -/
private theorem IsSolid.finite_ne_infinite [Inhabited α] (hK : IsSolid K)
    (ps : List (List α × List α)) (tail : ωSequence α) (qs : ωSequence (List α × List α))
    (hd : (OmegaErrorDecomposition.finite ps tail).IsValid K)
    (hd' : (OmegaErrorDecomposition.infinite qs).IsValid K) :
    (OmegaErrorDecomposition.finite ps tail).word ≠ (OmegaErrorDecomposition.infinite qs).word := by
  induction ps generalizing qs with
  | nil =>
    intro h
    simp only [OmegaErrorDecomposition.word, List.map_nil, List.flatten_nil,
      nil_append_ωSequence, flatten_map_eq hK.1 hd'] at h
    exact not_avoids_of_eq (hd' 0).2 hd.2 h
  | cons p ps ih =>
    intro h
    simp only [OmegaErrorDecomposition.word, List.map_cons, List.flatten_cons,
      append_append_ωSequence, flatten_map_eq hK.1 hd'] at h
    obtain ⟨-, -, h⟩ := hK.eq_of_append_eq (hd.1 p (List.mem_cons_self ..)).1 (hd' 0).1
      (hd.1 p (List.mem_cons_self ..)).2 (hd' 0).2 h
    exact ih qs.tail ⟨fun q hq => hd.1 q (List.mem_cons_of_mem _ hq), hd.2⟩
      (fun i => hd' (i + 1)) h

/-- Over a solid code, error decompositions of infinite words are unique. -/
theorem IsSolid.omegaErrorDecomposition_unique [Inhabited α] (hK : IsSolid K)
    {d d' : OmegaErrorDecomposition α} (hd : d.IsValid K) (hd' : d'.IsValid K)
    (h : d.word = d'.word) : d = d' := by
  cases d with
  | finite ps tail =>
    cases d' with
    | finite ps' tail' =>
      induction ps generalizing ps' with
      | nil =>
        obtain _ | ⟨p', ps'⟩ := ps'
        · simpa [OmegaErrorDecomposition.word] using h
        simp only [OmegaErrorDecomposition.word, List.map_nil, List.flatten_nil,
          nil_append_ωSequence, List.map_cons, List.flatten_cons, append_append_ωSequence] at h
        exact (not_avoids_of_eq (hd'.1 p' (List.mem_cons_self ..)).2 hd.2 h).elim
      | cons p ps ih =>
        obtain _ | ⟨p', ps'⟩ := ps'
        · simp only [OmegaErrorDecomposition.word, List.map_nil, List.flatten_nil,
            nil_append_ωSequence, List.map_cons, List.flatten_cons, append_append_ωSequence] at h
          exact (not_avoids_of_eq (hd.1 p (List.mem_cons_self ..)).2 hd'.2 h.symm).elim
        simp only [OmegaErrorDecomposition.word, List.map_cons, List.flatten_cons,
          append_append_ωSequence] at h
        obtain ⟨h₁, h₂, h⟩ := hK.eq_of_append_eq (hd.1 p (List.mem_cons_self ..)).1
          (hd'.1 p' (List.mem_cons_self ..)).1 (hd.1 p (List.mem_cons_self ..)).2
          (hd'.1 p' (List.mem_cons_self ..)).2 h
        have := ih ⟨fun q hq => hd.1 q (List.mem_cons_of_mem _ hq), hd.2⟩ ps'
          ⟨fun q hq => hd'.1 q (List.mem_cons_of_mem _ hq), hd'.2⟩ h
        simp only [OmegaErrorDecomposition.finite.injEq] at this ⊢
        exact ⟨by rw [this.1, Prod.ext h₁ h₂], this.2⟩
    | infinite qs => exact (hK.finite_ne_infinite ps tail qs hd hd' h).elim
  | infinite ps =>
    cases d' with
    | finite qs tail => exact (hK.finite_ne_infinite qs tail ps hd' hd h.symm).elim
    | infinite qs =>
      have key : ∀ n, ps n = qs n ∧ ((ps.drop (n + 1)).map fun p => p.1 ++ p.2).flatten =
          ((qs.drop (n + 1)).map fun p => p.1 ++ p.2).flatten := by
        intro n
        induction n with
        | zero =>
          simp only [OmegaErrorDecomposition.word, flatten_map_eq hK.1 hd,
            flatten_map_eq hK.1 hd'] at h
          obtain ⟨h₁, h₂, h⟩ := hK.eq_of_append_eq (hd 0).1 (hd' 0).1 (hd 0).2 (hd' 0).2 h
          exact ⟨Prod.ext h₁ h₂, by simpa [← tail_eq_drop] using h⟩
        | succ n ih =>
          have e := ih.2
          rw [flatten_map_eq (ps := ps.drop (n + 1)) hK.1 (fun i => hd _),
            flatten_map_eq (ps := qs.drop (n + 1)) hK.1 (fun i => hd' _)] at e
          obtain ⟨h₁, h₂, e⟩ := hK.eq_of_append_eq (hd _).1 (hd' _).1 (hd _).2 (hd' _).2 e
          simp only [Nat.zero_add] at h₁ h₂
          exact ⟨Prod.ext h₁ h₂, by simpa [tail_drop', Nat.add_comm] using e⟩
      exact congrArg _ (ωSequence.ext fun n => (key n).1)

/-- Every infinite word has an error decomposition over a language of nonempty words: split off
the shortest prefix ending with a codeword, as long as the remaining word contains one. -/
theorem OmegaErrorDecomposition.exists_isValid [Inhabited α] (hK : [] ∉ K) (s : ωSequence α) :
    ∃ d : OmegaErrorDecomposition α, d.IsValid K ∧ d.word = s := by
  classical
  let P : ωSequence α → Prop := fun t => ¬∀ n, AvoidsInfixes K (t.take n)
  let first : ωSequence α → List α × List α := fun t =>
    if h : P t then (exists_first_codeword hK h).choose else ([], [])
  let next : ωSequence α → ωSequence α := fun t =>
    if h : P t then (exists_first_codeword hK h).choose_spec.choose else t
  have spec : ∀ t, P t → (AvoidsInfixes K (first t).1 ∧ (first t).2 ∈ K) ∧
      t = (first t).1 ++ω ((first t).2 ++ω next t) := fun t h => by
    simp only [first, next, h, ↓reduceDIte]
    exact (exists_first_codeword hK h).choose_spec.choose_spec
  let rest : ℕ → ωSequence α := fun n => next^[n] s
  let ps : ωSequence (List α × List α) := fun n => first (rest n)
  have inv : ∀ n, (∀ j < n, P (rest j)) →
      s = ((ps.take n).map fun p => p.1 ++ p.2).flatten ++ω rest n := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro h
      rw [ih fun j hj => h j (by omega), take_succ', List.map_append, List.flatten_append,
        append_append_ωSequence, append_right_inj, List.map_singleton, List.flatten_singleton,
        append_append_ωSequence, show rest (n + 1) = next (rest n) from
          Function.iterate_succ_apply' next n s]
      exact (spec _ (h n (by omega))).2
  by_cases hall : ∀ n, P (rest n)
  · have hps : (OmegaErrorDecomposition.infinite ps).IsValid K := fun i => (spec _ (hall i)).1
    refine ⟨.infinite ps, hps, ωSequence.ext fun i => ?_⟩
    have hpos := length_pos_of_isValid hK hps
    have hs := inv (i + 1) fun j _ => hall j
    have hi := (cumLen_strictMono hpos).id_le (i + 1)
    rw [map_take, flatten_take hpos] at hs
    rw [hs, get_append_left _ _ _ (by rw [length_take]; exact Nat.lt_of_succ_le hi), take_get]
    rfl
  push Not at hall
  obtain hn := Nat.find_spec hall
  refine ⟨.finite (ps.take (Nat.find hall)) (rest (Nat.find hall)), ⟨?_, hn⟩,
    (inv _ fun j hj => Nat.find_min hall hj).symm⟩
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  rw [take_get]
  exact (spec _ (Nat.find_min hall (by simpa using hj))).1

/-- **Jürgensen–Konstantinidis, Theorem 11.2 (η = ω).** Over a solid code, every infinite word
has exactly one error decomposition. -/
theorem IsSolid.existsUnique_omegaErrorDecomposition [Inhabited α] (hK : IsSolid K)
    (s : ωSequence α) : ∃! d : OmegaErrorDecomposition α, d.IsValid K ∧ d.word = s := by
  obtain ⟨d, hd, rfl⟩ := OmegaErrorDecomposition.exists_isValid hK.1 s
  exact ⟨d, ⟨hd, rfl⟩, fun d' hd' => hK.omegaErrorDecomposition_unique hd'.1 hd hd'.2⟩

/-- **Jürgensen–Konstantinidis, Corollary 11.1 (η = ω).** Every solid code is an ω-code: a
factorization into codewords is an error decomposition with empty segments, so it is unique by
Theorem 11.2. -/
theorem IsSolid.isOmegaCode [Inhabited α] (hK : IsSolid K) : IsOmegaCode K := by
  refine ⟨hK.1, fun ls ls' hls hls' h => ?_⟩
  have hnil : AvoidsInfixes K [] := fun v hv hinf => hK.1 (List.eq_nil_of_infix_nil hinf ▸ hv)
  have hmap : ∀ t : ωSequence (List α),
      (t.map fun k => (([] : List α), k)).map (fun p => p.1 ++ p.2) = t :=
    fun t => ωSequence.ext fun n => by simp
  have := hK.omegaErrorDecomposition_unique (d := .infinite (ls.map fun k => ([], k)))
    (d' := .infinite (ls'.map fun k => ([], k))) (fun i => ⟨hnil, hls i⟩)
    (fun i => ⟨hnil, hls' i⟩) (by simpa only [OmegaErrorDecomposition.word, hmap] using h)
  simp only [OmegaErrorDecomposition.infinite.injEq] at this
  exact ωSequence.ext fun n => by simpa using congrArg (fun t => (t n).2) this

/-- **Jürgensen–Konstantinidis, Corollary 11.1 (η = −ω), by duality.** Every solid code is a
(−ω)-code, as it is a suffix code. -/
theorem IsSolid.isNegOmegaCode [Inhabited α] (hK : IsSolid K) : IsNegOmegaCode K :=
  hK.2.1.isBiprefix.2.isNegOmegaCode hK.1

end Cslib.Language
