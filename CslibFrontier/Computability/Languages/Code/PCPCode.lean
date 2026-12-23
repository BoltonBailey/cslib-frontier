/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PostCorrespondence.Basic
public import CslibFrontier.Computability.Languages.Code.Hierarchy
public import CslibFrontier.Computability.Languages.Code.Solid
public import Mathlib.InformationTheory.Coding.UniquelyDecodable
import CslibFrontier.Computability.PostCorrespondence.Undecidable

/-!
# Undecidability of code properties via Post's correspondence problem

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Theorem 3.3] show that no algorithm
decides, given a linear grammar, whether the generated language is a code. This file formalizes
only the PCP-indexed reduction step of the proof, not the grammar-level theorem. The proof (due to
S. Yu) assigns to an instance `(U, V)` of Post's correspondence problem the language
`K = {#} ∪ K_U ∪ K_V`, where `K_U` consists of the words
`β(i_{m-1})¢ ⋯ β(i_0)¢ u_{i_0} ⋯ u_{i_{m-1}} $` and `K_V` of the words
`β(i_{m-1})¢ ⋯ β(i_0)¢ v_{i_0} ⋯ v_{i_{m-1}} $#` for `m ≥ 1`, and shows that `K` is a code
exactly when the instance has no solution. [JurgensenKonstantinidis1997, Theorem 9.5] extends
the grammar-level result to prefix, suffix, bifix, `4`-ps, infix, and solid codes; its proof
sketch (pp. 581–582) gives separate PCP constructions for prefix codes, for bifix and `4`-ps-codes,
for infix codes, and for solid codes. This file formalizes PCP-indexed reduction steps after that
sketch for all six classes: for prefix codes it reuses the Theorem 3.3 words `K_U ∪ K_V` (without
`#`) in place of the sketch's prefix-code words, suffix codes are handled by reversal as in the
source, for bifix, `4`-ps, and infix codes it uses one shared end-marked language, a different PCP
construction from the source's separate ones, and for solid codes it uses the source's language
of the words `#β(i_{m-1})¢ ⋯ β(i_0)$ u_{i_0} ⋯ u_{i_{m-1}} %` and
`##β(i_{m-1})¢ ⋯ β(i_0)$ v_{i_0} ⋯ v_{i_{m-1}} %%` with a fresh letter `%` (p. 582).

**Scope.** Linear grammars are not formalized here: each language (`pcpCode P`,
`pcpPrefixLanguage P`, `pcpInfixLanguage P`, `pcpSolidLanguage P`) is defined directly as a set of
words over `α ⊕ Mark` indexed by a PCP instance `P : List (Domino α)`, so the undecidability
theorems state that no computable predicate on PCP instances (over an alphabet with two distinct
letters) decides the corresponding property for these families rather than taking grammars as
input. The index `i` is encoded in unary as `0^i ¢` instead of the binary representation `β(i)¢`
of the source (any injective `¢`-free encoding works). For Theorem 9.5, `pcpInfixLanguage P` uses
fresh end markers `⊢`, `⊣` in place of the source's constructions, and in `pcpSolidLanguage P` the
separator `$` after `β(i_0)` is the `¢` of the unary index encoding (the body is the same as in
`pcpCode P`). The grammar-level statements, with linear grammars generating these languages,
are in `CslibFrontier.Computability.Languages.Code.PCPGrammar`.
Following Mathlib's `IsPrefixFree` and `Cslib.Language`'s `IsSuffixFree`, `IsBiprefix`, and
`IsInfixFree`, the results after the proof sketch of Theorem 9.5 are stated via those freeness
predicates
(`nil_notMem_pcpPrefixLanguage` and `nil_notMem_pcpInfixLanguage` confirm `[]` is excluded, so
each implies `IsUniquelyDecodable`). Since the source defines prefix and suffix dependence by
proper containment and `𝓛₄₋ₚₛ = 𝓛ₚ ∪ 𝓛ₛ` (pp. 550–551), the disjunction
`IsPrefixFree ∨ IsSuffixFree` matches `4`-ps-codes for these languages, which exclude `[]`.

## Main results

* `Cslib.Language.PCPCode.pcpCode`: the language `K` of a PCP instance.
* `Cslib.Language.PCPCode.isUniquelyDecodable_pcpCode_iff`,
  `Cslib.Language.PCPCode.not_computablePred_isUniquelyDecodable_pcpCode`: `pcpCode P` is uniquely
  decodable iff `P` has no solution, so deciding unique decodability of `pcpCode P` is
  undecidable.
* `Cslib.Language.PCPCode.pcpPrefixLanguage`,
  `Cslib.Language.PCPCode.isPrefixFree_pcpPrefixLanguage_iff`,
  `Cslib.Language.PCPCode.isSuffixFree_reverse_pcpPrefixLanguage_iff`,
  `Cslib.Language.PCPCode.not_computablePred_isPrefixFree_pcpPrefixLanguage`,
  `Cslib.Language.PCPCode.not_computablePred_isSuffixFree_reverse_pcpPrefixLanguage`: dropping `#`,
  `pcpPrefixLanguage P` (`K_U ∪ K_V`) is prefix-free—and its reversal is suffix-free—iff `P` has
  no solution, giving undecidability for prefix-free and suffix-free codes for this PCP-indexed
  family (after the proof sketch of Theorem 9.5).
* `Cslib.Language.PCPCode.pcpInfixLanguage`,
  `Cslib.Language.PCPCode.isInfixFree_pcpInfixLanguage_iff`,
  `Cslib.Language.PCPCode.isBiprefix_pcpInfixLanguage_iff`,
  `Cslib.Language.PCPCode.isPrefixFree_or_isSuffixFree_pcpInfixLanguage_iff`,
  `Cslib.Language.PCPCode.not_computablePred_isInfixFree_pcpInfixLanguage`,
  `Cslib.Language.PCPCode.not_computablePred_isBiprefix_pcpInfixLanguage`,
  `Cslib.Language.PCPCode.not_computablePred_isPrefixFree_or_isSuffixFree_pcpInfixLanguage`: the
  language `⊢(K_U ∪ K_V) ∪ (K_U ∪ K_V)ᴿ⊣` is infix-free, biprefix, and prefix-free or suffix-free
  (a `4`-ps-code) iff `P` has no solution, giving undecidability for these properties of this
  PCP-indexed family (after the proof sketch of Theorem 9.5, with a different construction).
* `Cslib.Language.PCPCode.pcpSolidLanguage`,
  `Cslib.Language.PCPCode.isSolid_pcpSolidLanguage_iff`,
  `Cslib.Language.PCPCode.not_computablePred_isSolid_pcpSolidLanguage`: the language of the words
  `#β(i_{m-1})¢ ⋯ β(i_0)¢ u_{i_0} ⋯ u_{i_{m-1}} %` and
  `##β(i_{m-1})¢ ⋯ β(i_0)¢ v_{i_0} ⋯ v_{i_{m-1}} %%` is a solid code (`IsSolid`) iff `P` has no
  solution, giving undecidability for solid codes for this PCP-indexed family (proof sketch of
  Theorem 9.5).

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language.PCPCode

open Cslib.PostCorrespondence InformationTheory

/-- The fresh marker letters `0`, `¢`, `$` and `#` of the construction, the end markers
`⊢`, `⊣` used for bifix and infix codes, and the letter `%` used for solid codes. -/
inductive Mark
  | zero
  | cent
  | dollar
  | hash
  | left
  | right
  | percent
  deriving DecidableEq

variable {α : Type*}

/-- The encoding `0^i ¢` of the index `i`. -/
def idx (i : ℕ) : List (α ⊕ Mark) := List.replicate i (.inr .zero) ++ [.inr .cent]

/-- The index block `idx i₀ ⋯ idx i_{k-1}`. -/
def indexBlock (is : List ℕ) : List (α ⊕ Mark) := is.flatMap idx

/-- The body `β(i_{m-1})¢ ⋯ β(i_0)¢ s_{i_0} ⋯ s_{i_{m-1}}` of a codeword, where `s` picks the
top or the bottom word of each domino. -/
def body (P : List (Domino α)) (side : List (Domino α) → List α)
    (is : List (Fin P.length)) : List (α ⊕ Mark) :=
  indexBlock (is.reverse.map Fin.val) ++ (side (is.map P.get)).map .inl

/-- The codeword `β(i_{m-1})¢ ⋯ β(i_0)¢ u_{i_0} ⋯ u_{i_{m-1}} $` of `K_U`. -/
def topWord (P : List (Domino α)) (is : List (Fin P.length)) : List (α ⊕ Mark) :=
  body P tops is ++ [.inr .dollar]

/-- The codeword `β(i_{m-1})¢ ⋯ β(i_0)¢ v_{i_0} ⋯ v_{i_{m-1}} $#` of `K_V`. -/
def bottomWord (P : List (Domino α)) (is : List (Fin P.length)) : List (α ⊕ Mark) :=
  body P bottoms is ++ [.inr .dollar, .inr .hash]

/-- The language `K = {#} ∪ K_U ∪ K_V` of the PCP instance `P`
[JurgensenKonstantinidis1997, proof of Theorem 3.3]. -/
def pcpCode (P : List (Domino α)) : Set (List (α ⊕ Mark)) :=
  {w | w = [.inr .hash] ∨ (∃ is, is ≠ [] ∧ w = topWord P is) ∨
    ∃ is, is ≠ [] ∧ w = bottomWord P is}

private theorem idx_append_inj {i j : ℕ} {r s : List (α ⊕ Mark)} (h : idx i ++ r = idx j ++ s) :
    i = j ∧ r = s := by
  simp only [idx, List.append_assoc, List.singleton_append] at h
  obtain ⟨h, rfl⟩ := (List.append_cons_inj_of_notMem_prefix (by simp [List.mem_replicate])
    (by simp [List.mem_replicate])).mp h
  exact ⟨by simpa using congrArg List.length h, rfl⟩

private theorem cent_mem_indexBlock {is : List ℕ} (h : is ≠ []) :
    (.inr .cent : α ⊕ Mark) ∈ indexBlock is := by
  obtain ⟨i, is, rfl⟩ := List.exists_cons_of_ne_nil h
  simp [indexBlock, idx]

/-- Index blocks followed by words over `α` parse uniquely. -/
private theorem indexBlock_append_inj {is js : List ℕ} {b c : List α}
    (h : indexBlock is ++ b.map .inl = indexBlock js ++ c.map (.inl : α → α ⊕ Mark)) :
    is = js ∧ b = c := by
  have hne : ∀ {ks : List ℕ} {d e : List α}, ks ≠ [] →
      indexBlock ks ++ d.map (.inl : α → α ⊕ Mark) ≠ e.map .inl := fun hks heq => by
    have : (.inr .cent : α ⊕ Mark) ∈ _ := heq ▸ List.mem_append_left _ (cent_mem_indexBlock hks)
    simp at this
  induction is generalizing js with
  | nil =>
    cases js with
    | nil => exact ⟨rfl, List.map_injective_iff.mpr Sum.inl_injective (by simpa using h)⟩
    | cons j js => exact absurd (by simpa [indexBlock] using h.symm) (hne (List.cons_ne_nil j js))
  | cons i is ih =>
    cases js with
    | nil => exact absurd (by simpa [indexBlock] using h) (hne (List.cons_ne_nil i is))
    | cons j js =>
      simp only [indexBlock, List.flatMap_cons, List.append_assoc] at h
      obtain ⟨rfl, h'⟩ := idx_append_inj h
      obtain ⟨rfl, rfl⟩ := ih (js := js) h'
      exact ⟨rfl, rfl⟩

/-- The only markers in a body are the `0`s and `¢`s of its index block. -/
theorem inr_notMem_body {m : Mark} (h₀ : m ≠ .zero) (h₁ : m ≠ .cent) (P : List (Domino α))
    (side : List (Domino α) → List α) (is : List (Fin P.length)) :
    (.inr m : α ⊕ Mark) ∉ body P side is := by
  simp [body, indexBlock, idx, List.mem_replicate, h₀, h₁]

private theorem exists_cons_body (P : List (Domino α)) (side : List (Domino α) → List α)
    {is : List (Fin P.length)} (h : is ≠ []) :
    ∃ m r, m ≠ Mark.hash ∧ body P side is = .inr m :: r := by
  obtain ⟨j, js, hj⟩ := List.exists_cons_of_ne_nil
    (by simpa using h : is.reverse.map Fin.val ≠ [])
  rcases j with _ | j
  · exact ⟨.cent, _, by simp, by simp [body, hj, indexBlock, idx]; rfl⟩
  · exact ⟨.zero, _, by simp, by simp [body, hj, indexBlock, idx, List.replicate_succ]; rfl⟩

/-- A top body equal to a bottom body (of a nonempty index sequence) yields a solution: the index
blocks parse uniquely, so both bodies use the same indices. -/
theorem solvable_of_body_top_eq_body_bottom {P : List (Domino α)} {is js : List (Fin P.length)}
    (h : body P tops is = body P bottoms js) (hne : is ≠ []) : Solvable P := by
  obtain ⟨hidx, hside⟩ := indexBlock_append_inj h
  have hij : is = js := List.reverse_injective
    (List.map_injective_iff.mpr Fin.val_injective hidx)
  subst hij
  exact (solvable_iff_exists_indices P).mpr ⟨is, hne, hside⟩

/-- The empty word does not belong to `pcpCode P`. -/
theorem nil_notMem_pcpCode (P : List (Domino α)) : [] ∉ pcpCode P := by
  rintro (h | ⟨is, -, h⟩ | ⟨is, -, h⟩) <;> simp [topWord, bottomWord] at h

private theorem hash_append_ne_body {P : List (Domino α)} {side : List (Domino α) → List α}
    {is : List (Fin P.length)} (hne : is ≠ []) {s t : List (α ⊕ Mark)} :
    [.inr .hash] ++ s ≠ body P side is ++ t := by
  obtain ⟨m, r, hm, hr⟩ := exists_cons_body P side hne
  rw [hr]
  simp only [List.cons_append, ne_eq, List.cons.injEq, Sum.inr.injEq,
    not_and]
  exact fun h => absurd h.symm hm

/-- Two codewords of `K` beginning the same message coincide, unless the instance is
solvable. -/
private theorem eq_of_append_eq_append {P : List (Domino α)} (hP : ¬Solvable P)
    {x y s t : List (α ⊕ Mark)} (hx : x ∈ pcpCode P) (hy : y ∈ pcpCode P)
    (h : x ++ s = y ++ t) : x = y := by
  have hd := inr_notMem_body (α := α) (m := .dollar) (by simp) (by simp) P
  rcases hx with rfl | ⟨is, his, rfl⟩ | ⟨is, his, rfl⟩ <;>
    rcases hy with rfl | ⟨js, hjs, rfl⟩ | ⟨js, hjs, rfl⟩
  · rfl
  · exact (hash_append_ne_body (side := tops) (t := .inr .dollar :: t) hjs
      (by rw [h]; simp [topWord])).elim
  · exact (hash_append_ne_body (side := bottoms) (t := .inr .dollar :: .inr .hash :: t) hjs
      (by rw [h]; simp [bottomWord])).elim
  · exact (hash_append_ne_body (side := tops) (t := .inr .dollar :: s) his
      (by rw [← h]; simp [topWord])).elim
  · simp only [topWord, List.append_assoc, List.singleton_append] at h
    rw [topWord, topWord, ((List.append_cons_inj_of_notMem_prefix (hd _ _) (hd _ _)).mp h).1]
  · simp only [topWord, bottomWord, List.append_assoc, List.cons_append] at h
    exact absurd (solvable_of_body_top_eq_body_bottom
      ((List.append_cons_inj_of_notMem_prefix (hd _ _) (hd _ _)).mp h).1 his) hP
  · exact (hash_append_ne_body (side := bottoms) (t := .inr .dollar :: .inr .hash :: s) his
      (by rw [← h]; simp [bottomWord])).elim
  · simp only [topWord, bottomWord, List.append_assoc, List.cons_append] at h
    exact absurd (solvable_of_body_top_eq_body_bottom
      ((List.append_cons_inj_of_notMem_prefix (hd _ _) (hd _ _)).mp h).1.symm hjs) hP
  · simp only [bottomWord, List.append_assoc, List.cons_append] at h
    rw [bottomWord, bottomWord, ((List.append_cons_inj_of_notMem_prefix (hd _ _) (hd _ _)).mp h).1]

/-- **[JurgensenKonstantinidis1997, proof of Theorem 3.3]** The language `pcpCode P` (`K`) of a
PCP instance is uniquely decodable (a code) exactly when the instance has no solution. -/
theorem isUniquelyDecodable_pcpCode_iff (P : List (Domino α)) :
    IsUniquelyDecodable (pcpCode P) ↔ ¬Solvable P := by
  constructor
  · intro hud hP
    obtain ⟨is, hne, heq⟩ := (solvable_iff_exists_indices P).mp hP
    have h := hud [topWord P is, [.inr .hash]] [bottomWord P is]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro w (rfl | rfl)
          exacts [Or.inr (Or.inl ⟨is, hne, rfl⟩), Or.inl rfl])
      (fun w hw => (List.mem_singleton.mp hw) ▸
        (Or.inr (Or.inr ⟨is, hne, rfl⟩) : bottomWord P is ∈ pcpCode P))
      (by simp [topWord, bottomWord, body, heq])
    simp at h
  · intro hP
    exact IsPrefixFree.isUniquelyDecodable
      (fun _ hx _ hy ⟨_, ht⟩ => eq_of_append_eq_append hP hx hy (ht.trans (List.append_nil _).symm))
      (nil_notMem_pcpCode P)

private theorem not_computablePred_of_iff [Primcodable α] {a b : α} (hab : a ≠ b)
    {Q : List (Domino α) → Prop} (hQ : ∀ P, Q P ↔ ¬Solvable P) : ¬ComputablePred Q := by
  intro h
  have hs : (fun P : List (Domino α) => ¬Q P) = Solvable :=
    funext fun P => propext <| by rw [hQ, not_not]
  exact not_computablePred_solvable hab (hs ▸ h.not)

/-- **[JurgensenKonstantinidis1997, proof of Theorem 3.3, PCP reduction step]** No computable
procedure decides, from a PCP instance over an alphabet with two distinct letters, whether
`pcpCode P` (`K`) is uniquely decodable (`IsUniquelyDecodable`). -/
theorem not_computablePred_isUniquelyDecodable_pcpCode [Primcodable α] {a b : α}
    (hab : a ≠ b) :
    ¬ComputablePred fun P : List (Domino α) => IsUniquelyDecodable (pcpCode P) :=
  not_computablePred_of_iff hab isUniquelyDecodable_pcpCode_iff

/-! ### Prefix codes and suffix codes (after the proof sketch of Theorem 9.5) -/

/-- The language `K_U ∪ K_V` of a PCP instance: `K` without the word `#`. -/
def pcpPrefixLanguage (P : List (Domino α)) : Set (List (α ⊕ Mark)) :=
  {w | (∃ is, is ≠ [] ∧ w = topWord P is) ∨ ∃ is, is ≠ [] ∧ w = bottomWord P is}

/-- `pcpPrefixLanguage P` is contained in `pcpCode P`. -/
theorem pcpPrefixLanguage_subset (P : List (Domino α)) : pcpPrefixLanguage P ⊆ pcpCode P :=
  fun _ hw => Or.inr hw

/-- The empty word does not belong to `pcpPrefixLanguage P` (so prefix-freeness implies unique
decodability). -/
theorem nil_notMem_pcpPrefixLanguage (P : List (Domino α)) : [] ∉ pcpPrefixLanguage P :=
  fun h => nil_notMem_pcpCode P (pcpPrefixLanguage_subset P h)

private theorem exists_strict_prefix_pcpPrefixLanguage {P : List (Domino α)} (hP : Solvable P) :
    ∃ x ∈ pcpPrefixLanguage P, ∃ y ∈ pcpPrefixLanguage P, x <+: y ∧ x ≠ y := by
  obtain ⟨is, hne, heq⟩ := (solvable_iff_exists_indices P).mp hP
  have hbot : topWord P is ++ [.inr .hash] = bottomWord P is := by
    simp [topWord, bottomWord, body, heq]
  exact ⟨topWord P is, Or.inl ⟨is, hne, rfl⟩, bottomWord P is, Or.inr ⟨is, hne, rfl⟩,
    ⟨[.inr .hash], hbot⟩, fun h => by simp [← h] at hbot⟩

/-- **[JurgensenKonstantinidis1997, after proof sketch of Theorem 9.5]** The language
`pcpPrefixLanguage P` (`K_U ∪ K_V`) of a PCP instance is prefix-free (`IsPrefixFree`) exactly when
the instance has no solution. -/
theorem isPrefixFree_pcpPrefixLanguage_iff (P : List (Domino α)) :
    IsPrefixFree (pcpPrefixLanguage P) ↔ ¬Solvable P := by
  constructor
  · intro hpf hP
    obtain ⟨x, hx, y, hy, hpre, hne⟩ := exists_strict_prefix_pcpPrefixLanguage hP
    exact hne (hpf x hx y hy hpre)
  · rintro hP x hx y hy ⟨t, rfl⟩
    exact eq_of_append_eq_append hP (pcpPrefixLanguage_subset P hx)
      (pcpPrefixLanguage_subset P hy) (List.append_nil _).symm

/-- **[JurgensenKonstantinidis1997, after proof sketch of Theorem 9.5]** The reversal
`Language.reverse (pcpPrefixLanguage P)` of `K_U ∪ K_V` is suffix-free (`IsSuffixFree`) exactly when
the instance has no solution. -/
theorem isSuffixFree_reverse_pcpPrefixLanguage_iff (P : List (Domino α)) :
    IsSuffixFree (_root_.Language.reverse (pcpPrefixLanguage P)) ↔ ¬Solvable P := by
  let L : _root_.Language (α ⊕ Mark) := pcpPrefixLanguage P
  rw [isSuffixFree_iff_isPrefixFree_reverse L.reverse, _root_.Language.reverse_reverse]
  exact isPrefixFree_pcpPrefixLanguage_iff P

/-- **[JurgensenKonstantinidis1997, after proof sketch of Theorem 9.5, prefix codes]** No computable
procedure decides, from a PCP instance over an alphabet with two distinct letters, whether
`pcpPrefixLanguage P` (`K_U ∪ K_V`) is prefix-free (`IsPrefixFree`). -/
theorem not_computablePred_isPrefixFree_pcpPrefixLanguage [Primcodable α] {a b : α}
    (hab : a ≠ b) :
    ¬ComputablePred fun P : List (Domino α) => IsPrefixFree (pcpPrefixLanguage P) :=
  not_computablePred_of_iff hab isPrefixFree_pcpPrefixLanguage_iff

/-- **[JurgensenKonstantinidis1997, after proof sketch of Theorem 9.5, suffix codes]** No computable
procedure decides, from a PCP instance over an alphabet with two distinct letters, whether the
reversal `Language.reverse (pcpPrefixLanguage P)` of `K_U ∪ K_V` is suffix-free (`IsSuffixFree`). -/
theorem not_computablePred_isSuffixFree_reverse_pcpPrefixLanguage [Primcodable α] {a b : α}
    (hab : a ≠ b) :
    ¬ComputablePred fun P : List (Domino α) =>
      IsSuffixFree (_root_.Language.reverse (pcpPrefixLanguage P)) :=
  not_computablePred_of_iff hab isSuffixFree_reverse_pcpPrefixLanguage_iff

/-! ### Bifix codes, `4`-ps-codes and infix codes (after the proof sketch of Theorem 9.5) -/

private theorem end_markers_notMem {P : List (Domino α)} {w : List (α ⊕ Mark)}
    (hw : w ∈ pcpPrefixLanguage P) : .inr .left ∉ w ∧ .inr .right ∉ w := by
  rcases hw with ⟨is, -, rfl⟩ | ⟨is, -, rfl⟩ <;>
    simp [topWord, bottomWord, body, indexBlock, idx, List.mem_replicate]

/-- The language `⊢(K_U ∪ K_V) ∪ (K_U ∪ K_V)ᴿ⊣`: the words of `K_U ∪ K_V` behind a start marker,
and their reversals before an end marker. -/
def pcpInfixLanguage (P : List (Domino α)) : Set (List (α ⊕ Mark)) :=
  (fun w => .inr .left :: w) '' pcpPrefixLanguage P ∪
    (fun w => (.inr .right :: w).reverse) '' pcpPrefixLanguage P

/-- The empty word does not belong to `pcpInfixLanguage P` (so prefix-, suffix-, biprefix-, and
infix-freeness each imply unique decodability). -/
theorem nil_notMem_pcpInfixLanguage (P : List (Domino α)) : [] ∉ pcpInfixLanguage P := by
  rintro (⟨w, -, h⟩ | ⟨w, -, h⟩) <;> simp at h

private theorem prefix_of_cons_infix_cons {m : α ⊕ Mark} {a b : List (α ⊕ Mark)} (hb : m ∉ b)
    (h : (m :: a) <:+: (m :: b)) : a <+: b := by
  obtain ⟨s, t, h⟩ := h
  rcases s with _ | ⟨c, s⟩
  · exact ⟨t, by simpa using h⟩
  · simp only [List.cons_append, List.cons.injEq] at h
    exact absurd (h.2 ▸ by simp) hb

private theorem isInfixFree_pcpInfixLanguage {P : List (Domino α)} (hP : ¬Solvable P) :
    IsInfixFree (pcpInfixLanguage P) := by
  have hpf := (isPrefixFree_pcpPrefixLanguage_iff P).mpr hP
  rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) _ (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) hxy
  · rw [hpf a ha b hb (prefix_of_cons_infix_cons (end_markers_notMem hb).1 hxy)]
  · exact absurd (hxy.subset List.mem_cons_self) (by simpa using (end_markers_notMem hb).1)
  · exact absurd (hxy.subset (by simp : (.inr .right : α ⊕ Mark) ∈ (.inr .right :: a).reverse))
      (by simpa using (end_markers_notMem hb).2)
  · rw [hpf a ha b hb (prefix_of_cons_infix_cons (end_markers_notMem hb).2
      (by simpa using hxy.reverse))]

private theorem not_isPrefixFree_and_not_isSuffixFree_pcpInfixLanguage {P : List (Domino α)}
    (hP : Solvable P) :
    ¬IsPrefixFree (pcpInfixLanguage P) ∧ ¬IsSuffixFree (pcpInfixLanguage P) := by
  obtain ⟨x, hx, y, hy, hpre, hne⟩ := exists_strict_prefix_pcpPrefixLanguage hP
  refine ⟨fun h => hne ?_, fun h => hne ?_⟩
  · simpa using h _ (Or.inl ⟨_, hx, rfl⟩) _ (Or.inl ⟨_, hy, rfl⟩)
      (List.prefix_cons_inj _ |>.mpr hpre)
  · simpa using h _ (Or.inr ⟨_, hx, rfl⟩) _ (Or.inr ⟨_, hy, rfl⟩)
      (List.reverse_suffix.mpr (List.prefix_cons_inj _ |>.mpr hpre))

/-- **[JurgensenKonstantinidis1997, after proof sketch of Theorem 9.5, infix codes]**
`pcpInfixLanguage P` (`⊢(K_U ∪ K_V) ∪ (K_U ∪ K_V)ᴿ⊣`) is infix-free (`IsInfixFree`) iff the PCP
instance has no solution. -/
theorem isInfixFree_pcpInfixLanguage_iff (P : List (Domino α)) :
    IsInfixFree (pcpInfixLanguage P) ↔ ¬Solvable P :=
  ⟨fun h hP => (not_isPrefixFree_and_not_isSuffixFree_pcpInfixLanguage hP).1 h.isBiprefix.1,
    isInfixFree_pcpInfixLanguage⟩

/-- **[JurgensenKonstantinidis1997, after proof sketch of Theorem 9.5, bifix codes]**
`pcpInfixLanguage P` (`⊢(K_U ∪ K_V) ∪ (K_U ∪ K_V)ᴿ⊣`) is biprefix (`IsBiprefix`) iff the PCP
instance has no solution. -/
theorem isBiprefix_pcpInfixLanguage_iff (P : List (Domino α)) :
    IsBiprefix (pcpInfixLanguage P) ↔ ¬Solvable P :=
  ⟨fun h hP => (not_isPrefixFree_and_not_isSuffixFree_pcpInfixLanguage hP).1 h.1,
    fun hP => (isInfixFree_pcpInfixLanguage hP).isBiprefix⟩

/-- **[JurgensenKonstantinidis1997, after proof sketch of Theorem 9.5, `4`-ps-codes]**
`pcpInfixLanguage P` (`⊢(K_U ∪ K_V) ∪ (K_U ∪ K_V)ᴿ⊣`) is prefix-free or suffix-free
(`IsPrefixFree ∨ IsSuffixFree`, i.e., a `4`-ps-code) iff the PCP instance has no solution. -/
theorem isPrefixFree_or_isSuffixFree_pcpInfixLanguage_iff (P : List (Domino α)) :
    IsPrefixFree (pcpInfixLanguage P) ∨ IsSuffixFree (pcpInfixLanguage P) ↔ ¬Solvable P :=
  ⟨fun h hP => (not_isPrefixFree_and_not_isSuffixFree_pcpInfixLanguage hP).elim
    fun h₁ h₂ => h.elim h₁ h₂, fun hP => Or.inl ((isBiprefix_pcpInfixLanguage_iff P).mpr hP).1⟩

/-- **[JurgensenKonstantinidis1997, after proof sketch of Theorem 9.5, infix codes]** No computable
procedure decides, from a PCP instance over an alphabet with two distinct letters, whether
`pcpInfixLanguage P` is infix-free (`IsInfixFree`). -/
theorem not_computablePred_isInfixFree_pcpInfixLanguage [Primcodable α] {a b : α}
    (hab : a ≠ b) :
    ¬ComputablePred fun P : List (Domino α) => IsInfixFree (pcpInfixLanguage P) :=
  not_computablePred_of_iff hab isInfixFree_pcpInfixLanguage_iff

/-- **[JurgensenKonstantinidis1997, after proof sketch of Theorem 9.5, bifix codes]** No computable
procedure decides, from a PCP instance over an alphabet with two distinct letters, whether
`pcpInfixLanguage P` is biprefix (`IsBiprefix`). -/
theorem not_computablePred_isBiprefix_pcpInfixLanguage [Primcodable α] {a b : α}
    (hab : a ≠ b) :
    ¬ComputablePred fun P : List (Domino α) => IsBiprefix (pcpInfixLanguage P) :=
  not_computablePred_of_iff hab isBiprefix_pcpInfixLanguage_iff

/-- **[JurgensenKonstantinidis1997, after proof sketch of Theorem 9.5, `4`-ps-codes]** No computable
procedure decides, from a PCP instance over an alphabet with two distinct letters, whether
`pcpInfixLanguage P` is prefix-free or suffix-free (`IsPrefixFree ∨ IsSuffixFree`, i.e., a
`4`-ps-code). -/
theorem not_computablePred_isPrefixFree_or_isSuffixFree_pcpInfixLanguage [Primcodable α]
    {a b : α} (hab : a ≠ b) :
    ¬ComputablePred fun P : List (Domino α) =>
      IsPrefixFree (pcpInfixLanguage P) ∨ IsSuffixFree (pcpInfixLanguage P) :=
  not_computablePred_of_iff hab isPrefixFree_or_isSuffixFree_pcpInfixLanguage_iff

/-! ### Solid codes (proof sketch of Theorem 9.5) -/

/-- The codeword `#β(i_{m-1})¢ ⋯ β(i_0)¢ u_{i_0} ⋯ u_{i_{m-1}} %` of the solid-code
construction. -/
def solidTopWord (P : List (Domino α)) (is : List (Fin P.length)) : List (α ⊕ Mark) :=
  .inr .hash :: (body P tops is ++ [.inr .percent])

/-- The codeword `##β(i_{m-1})¢ ⋯ β(i_0)¢ v_{i_0} ⋯ v_{i_{m-1}} %%` of the solid-code
construction. -/
def solidBottomWord (P : List (Domino α)) (is : List (Fin P.length)) : List (α ⊕ Mark) :=
  .inr .hash :: .inr .hash :: (body P bottoms is ++ [.inr .percent, .inr .percent])

/-- The language of the words `#β(i_{m-1})¢ ⋯ β(i_0)¢ u_{i_0} ⋯ u_{i_{m-1}} %` and
`##β(i_{m-1})¢ ⋯ β(i_0)¢ v_{i_0} ⋯ v_{i_{m-1}} %%` for `m ≥ 1`
[JurgensenKonstantinidis1997, proof sketch of Theorem 9.5]. -/
def pcpSolidLanguage (P : List (Domino α)) : Set (List (α ⊕ Mark)) :=
  {w | (∃ is, is ≠ [] ∧ w = solidTopWord P is) ∨ ∃ is, is ≠ [] ∧ w = solidBottomWord P is}

/-- The empty word does not belong to `pcpSolidLanguage P`. -/
theorem nil_notMem_pcpSolidLanguage (P : List (Domino α)) : [] ∉ pcpSolidLanguage P := by
  rintro (⟨is, -, h⟩ | ⟨is, -, h⟩) <;> simp [solidTopWord, solidBottomWord] at h

/-- Without a solution, no word of `pcpSolidLanguage P` is an infix of another one: the `#`s
locate the occurrence, and the `%`s then force equal bodies. -/
private theorem isInfixFree_pcpSolidLanguage {P : List (Domino α)} (hP : ¬Solvable P) :
    IsInfixFree (pcpSolidLanguage P) := by
  have hh := inr_notMem_body (α := α) (m := .hash) (by simp) (by simp) P
  have hp := inr_notMem_body (α := α) (m := .percent) (by simp) (by simp) P
  have hinj {s₁ s₂ : List (Domino α) → List α} {is js : List (Fin P.length)}
      {r r' : List (α ⊕ Mark)} :=
    (List.append_cons_inj_of_notMem_prefix (z₁ := r) (z₂ := r') (hp s₁ is) (hp s₂ js)).mp
  rintro _ (⟨is, his, rfl⟩ | ⟨is, his, rfl⟩) _ (⟨js, hjs, rfl⟩ | ⟨js, hjs, rfl⟩)
    ⟨_ | ⟨c, _ | ⟨c', s⟩⟩, t, h⟩ <;>
    simp only [solidTopWord, solidBottomWord, List.append_assoc, List.cons_append,
      List.nil_append, List.cons.injEq, true_and] at h ⊢
  case inl.inr.nil =>
    obtain ⟨m, r, hm, hr⟩ := exists_cons_body P tops his
    rw [hr] at h
    exact (hm (Sum.inr_injective (List.cons.inj h).1)).elim
  all_goals first
    | rw [(hinj h).1]
    | exact absurd (solvable_of_body_top_eq_body_bottom (hinj h.2).1 his) hP
    | exact absurd (congrArg (Sum.inr Mark.hash ∈ ·) h) (by simp [hh])
    | exact absurd (congrArg (Sum.inr Mark.hash ∈ ·) h.2) (by simp [hh])
    | exact absurd (congrArg (Sum.inr Mark.hash ∈ ·) h.2.2) (by simp [hh])

/-- `pcpSolidLanguage P` is always overlap-free: an overlap must begin with a `#` that is not
the first letter of a word, so it is `#v%%` for a bottom body `v`, which is a prefix of no other
word. -/
private theorem isOverlapFree_pcpSolidLanguage (P : List (Domino α)) :
    IsOverlapFree (pcpSolidLanguage P) := by
  have hh := inr_notMem_body (α := α) (m := .hash) (by simp) (by simp) P
  intro u₁ u₂ u₃ h₁ h₂ h₃ hx hy
  obtain ⟨a, u₁, rfl⟩ := List.exists_cons_of_ne_nil h₁
  obtain ⟨c, u₂, rfl⟩ := List.exists_cons_of_ne_nil h₂
  obtain rfl : c = .inr .hash := by
    rcases hy with ⟨js, -, h⟩ | ⟨js, -, h⟩ <;>
      simp only [solidTopWord, solidBottomWord, List.cons_append, List.cons.injEq] at h <;>
      exact h.1
  rcases hx with ⟨is, -, h⟩ | ⟨is, his, h⟩ <;>
    simp only [solidTopWord, solidBottomWord, List.cons_append, List.cons.injEq] at h
  · exact absurd (congrArg (Sum.inr Mark.hash ∈ ·) h.2) (by simp [hh])
  rcases u₁ with _ | ⟨b, u₁⟩
  · obtain rfl := (List.cons.inj h.2).2
    rcases hy with ⟨js, -, h'⟩ | ⟨js, -, h'⟩ <;>
      simp only [solidTopWord, solidBottomWord, List.cons_append, List.append_assoc,
        List.cons.injEq, true_and] at h'
    · have hp := inr_notMem_body (α := α) (m := .percent) (by simp) (by simp) P
      have := (List.append_cons_inj_of_notMem_prefix (hp _ _) (hp _ _)).mp h'
      simp at this
    · obtain ⟨m, r, hm, hr⟩ := exists_cons_body P bottoms his
      rw [hr] at h'
      exact hm (Sum.inr_injective (List.cons.inj h').1)
  · simp only [List.cons_append, List.cons.injEq] at h
    exact absurd (congrArg (Sum.inr Mark.hash ∈ ·) h.2.2) (by simp [hh])

/-- **[JurgensenKonstantinidis1997, proof sketch of Theorem 9.5, solid codes]**
`pcpSolidLanguage P` is a solid code (`IsSolid`) iff the PCP instance has no solution. -/
theorem isSolid_pcpSolidLanguage_iff (P : List (Domino α)) :
    IsSolid (pcpSolidLanguage P) ↔ ¬Solvable P := by
  refine ⟨fun h hP => ?_, fun hP => ⟨nil_notMem_pcpSolidLanguage P,
    isInfixFree_pcpSolidLanguage hP, isOverlapFree_pcpSolidLanguage P⟩⟩
  obtain ⟨is, hne, heq⟩ := (solvable_iff_exists_indices P).mp hP
  have h := congrArg List.length (h.2.1 (solidTopWord P is) (Or.inl ⟨is, hne, rfl⟩)
    (solidBottomWord P is) (Or.inr ⟨is, hne, rfl⟩)
    ⟨[.inr .hash], [.inr .percent], by simp [solidTopWord, solidBottomWord, body, heq]⟩)
  simp [solidTopWord, solidBottomWord, body, heq] at h
  omega

/-- **[JurgensenKonstantinidis1997, proof sketch of Theorem 9.5, solid codes]** No computable
procedure decides, from a PCP instance over an alphabet with two distinct letters, whether
`pcpSolidLanguage P` is a solid code (`IsSolid`). -/
theorem not_computablePred_isSolid_pcpSolidLanguage [Primcodable α] {a b : α} (hab : a ≠ b) :
    ¬ComputablePred fun P : List (Domino α) => IsSolid (pcpSolidLanguage P) :=
  not_computablePred_of_iff hab isSolid_pcpSolidLanguage_iff

end Cslib.Language.PCPCode
