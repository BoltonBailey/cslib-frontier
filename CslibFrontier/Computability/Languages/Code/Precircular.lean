/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Synchronization
public import Mathlib.Data.List.Rotate
import CslibFrontier.Foundations.Data.List.Append

/-!
# Precircular codes

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §6, p. 557] define *precircular codes*
(condition (C_precirc)): a language `L` of nonempty words is precircular if, whenever a message
`u₀ ⋯ u_{n-1}` over `L` is obtained from a product `v₀ v₁ ⋯ v_{m-1}` of codewords by cutting
`v₀ = t s` and moving `t` to the end, `u₀ ⋯ u_{n-1} = s v₁ ⋯ v_{m-1} t`, the factorization
`u₀, …, u_{n-1}` is a cyclic shift of `v₀, …, v_{m-1}` (`IsPrecircularCode`).

The printed condition reads `st = v₀` instead of `ts = v₀`. Taken literally, it makes the
chapter's own example `K₂ = {0, 01, 11}` non-precircular (`0 · 01 · 1 = 0 · 0 · 11` with
`v₀ = 01 = 0 · 1`), contradicting Theorem 7.1; the condition stated here is the rotation reading,
under which the cut word is a conjugate of `v₀ ⋯ v_{m-1}`. This order `ts = v₀` agrees with the
definition of J. Devolder and E. Timmerman, *Finitary codes for biinfinite words*, RAIRO Theor.
Inform. Appl. 26 (1992), p. 372 (the chapter's [21]); the chapter's own reference [19]
(J. Devolder, 1993) was not consulted.

This file proves selected inclusions and incomparabilities of Theorem 7.1 (pp. 558–560,
Fig. 7.1) among precircular codes, circular codes, ω-codes, (−ω)-codes, and right and left
decodable codes; the edges at ζ-codes are in
`CslibFrontier.Computability.Languages.Code.ZetaHierarchy`:

* `𝓛_circular ⊆ 𝓛_precirc ⊆ 𝒦_*` (`IsCircularCode.isPrecircularCode`,
  `IsPrecircularCode.isUniquelyDecodable`), both proper (`isPrecircularCode_incomparable`,
  `isCircularCode_incomparable`).
* With the codes `K₀ = {00}`, `K₁ = {01, 10}`, `K₂ = {0, 01, 11}`, `K₃ = {0, 10, 11}`,
  `K₄ = {01} ∪ {01ⁿ01ⁿ⁺¹ | n ≥ 1}` (`circularCodeExample`) and its reversal `K₅`:
  `𝓛_precirc` is incomparable with `𝒦_ω`, `𝒦_−ω`, `𝓛_rdecodable` and `𝓛_ldecodable`
  (`isPrecircularCode_incomparable`), and so is `𝓛_circular` (`isCircularCode_incomparable`).
* `𝓛_ldecodable ⊆ 𝒦_−ω` (`isNegOmegaCode_of_hasDecipheringDelay_reverse`), `𝓛_ldecodable` is
  incomparable with `𝒦_ω`, and `𝓛_rdecodable` is incomparable with `𝒦_−ω`
  (`hasDecipheringDelay_and_reverse_incomparable`).

Figure 7.1 marks every inclusion as proper. Not established here: `𝓛_rdecodable ⊊ 𝒦_ω`,
`𝓛_ldecodable ⊊ 𝒦_−ω` (only the inclusions), and the proper inclusions of `𝓛_unif-synch`.

Here `K` is *right decodable* (`𝓛_rdecodable`) if `HasDecipheringDelay K d` for some `d`, and
*left decodable* (`𝓛_ldecodable`, defined by duality on p. 539) if
`HasDecipheringDelay K.reverse d` for some `d`. Precircularity and circularity are invariant
under reversal (`isPrecircularCode_reverse_iff`, `IsCircularCode.reverse`).

The source obtains `K₀ ∈ 𝓛_precirc` and `K₀ ∉ 𝓛_circular` through ζ-codes; here `K₀` is shown
precircular directly. The witnesses are binary codes, written over `Bool` with `0 = false` and
`1 = true`.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory Cslib.ωSequence List

variable {α : Type*}

/-- `K` is a *precircular code* [JurgensenKonstantinidis1997, condition (C_precirc), §6, p. 557]:
for codewords `u₀, …, u_{n-1}` (`n ≥ 1`), `v₀, …, v_{m-1}` and words `s`, `t` with `t s = v₀`,
`u₀ ⋯ u_{n-1} = s v₁ ⋯ v_{m-1} t` implies that `n = m` and `u_i = v_{(i+h) mod n}` for some `h`,
i.e. `[u₀, …, u_{n-1}]` is a rotation of `[v₀, …, v_{m-1}]`. The source prints `st = v₀`; see
the module docstring for this correction. -/
def IsPrecircularCode (K : Language α) : Prop :=
  ∀ (U : List (List α)) (v₀ : List α) (V : List (List α)), U ≠ [] → (∀ z ∈ U, z ∈ K) →
    v₀ ∈ K → (∀ z ∈ V, z ∈ K) → ∀ s t : List α, t ++ s = v₀ →
      U.flatten = s ++ V.flatten ++ t → U ~r v₀ :: V

/-! ### Inclusions -/

/-- To check precircularity of a code, it suffices to consider cuts strictly inside `v₀`. -/
private theorem isPrecircularCode_of_isUniquelyDecodable {K : Language α}
    (hK : IsUniquelyDecodable K)
    (h : ∀ (U : List (List α)) (v₀ : List α) (V : List (List α)), (∀ z ∈ U, z ∈ K) → v₀ ∈ K →
      (∀ z ∈ V, z ∈ K) → ∀ s t : List α, s ≠ [] → t ≠ [] → t ++ s = v₀ →
        U.flatten = s ++ V.flatten ++ t → U ~r v₀ :: V) :
    IsPrecircularCode K := by
  intro U v₀ V _ hU hv₀ hV s t hts hflat
  rcases eq_or_ne t [] with rfl | ht
  · rw [List.nil_append] at hts
    subst hts
    have := hK U (s :: V) hU (forall_mem_cons.2 ⟨hv₀, hV⟩) (by simpa using hflat)
    exact this ▸ IsRotated.refl _
  rcases eq_or_ne s [] with rfl | hs
  · rw [List.append_nil] at hts
    subst hts
    have := hK U (V ++ [t]) hU
      (forall_mem_append.2 ⟨hV, fun z hz => (List.mem_singleton.mp hz) ▸ hv₀⟩)
      (by simpa using hflat)
    exact this ▸ isRotated_concat _ _
  exact h U v₀ V hU hv₀ hV s t hs ht hts hflat

/-- A precircular code does not contain the empty word: `[[]]` and `[[], []]` have the same
concatenation. -/
private theorem IsPrecircularCode.nil_notMem {K : Language α} (h : IsPrecircularCode K) :
    [] ∉ K := fun h0 => by
  have := (h [[]] [] [[]] (by simp) (by simpa) h0 (by simpa) [] [] rfl rfl).perm.length_eq
  simp at this

/-- A precircular code relates any two factorizations of the same word by a rotation. -/
private theorem IsPrecircularCode.isRotated {K : Language α} (h : IsPrecircularCode K)
    {U W : List (List α)} (hU : ∀ z ∈ U, z ∈ K) (hW : ∀ z ∈ W, z ∈ K) (hne : U ≠ [])
    (hW0 : W ≠ []) (hflat : U.flatten = W.flatten) : U ~r W := by
  obtain ⟨v₀, V, rfl⟩ := List.exists_cons_of_ne_nil hW0
  exact h U v₀ V hne hU (hW v₀ (by simp)) (fun z hz => hW z (by simp [hz])) v₀ [] (by simp)
    (by simpa using hflat)

private theorem rotate_append_self (l : List α) (n : ℕ) :
    (l ++ l).rotate n = l.rotate n ++ l.rotate n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← rotate_rotate, ih, ← rotate_rotate l n 1]
    cases l.rotate n with
    | nil => simp
    | cons a k => simp

/-- **[JurgensenKonstantinidis1997, Theorem 7.1, `𝓛_precirc ⊆ 𝒦_*`]** Every precircular code is
a code. If `L` and `L'` have the same concatenation, then `L ++ L'` is a rotation of `L' ++ L'`,
which forces `L = L'`. -/
theorem IsPrecircularCode.isUniquelyDecodable {K : Language α} (h : IsPrecircularCode K) :
    IsUniquelyDecodable K := by
  intro L L' hL hL' hflat
  have h0 := h.nil_notMem
  have nil_of : ∀ M : List (List α), (∀ z ∈ M, z ∈ K) → M.flatten = [] → M = [] :=
    fun M hM hMf => List.eq_nil_iff_forall_not_mem.mpr fun z hz =>
      h0 (List.flatten_eq_nil_iff.mp hMf z hz ▸ hM z hz)
  rcases eq_or_ne L' [] with rfl | hL'0
  · exact nil_of L hL (by simpa using hflat)
  have hrot := h.isRotated (U := L ++ L') (W := L' ++ L') (forall_mem_append.2 ⟨hL, hL'⟩)
    (forall_mem_append.2 ⟨hL', hL'⟩) (by simp [hL'0]) (by simp [hL'0]) (by simp [hflat])
  have hlen : L.length = L'.length := by simpa using hrot.perm.length_eq
  obtain ⟨n, hn⟩ := hrot.symm
  rw [rotate_append_self] at hn
  have := List.append_inj hn (by simpa using hlen.symm)
  exact this.2.symm ▸ this.1.symm

/-- **[JurgensenKonstantinidis1997, Theorem 7.1, `𝓛_circular ⊆ 𝓛_precirc`]** A circular code of
nonempty words is precircular: a cut `v₀ = t s` with `s, t` nonempty gives
`t u₀ ⋯ u_{n-1} = v₀ v₁ ⋯ v_{m-1} t`. -/
theorem IsCircularCode.isPrecircularCode {K : Language α} (h : IsCircularCode K)
    (hK : [] ∉ K) : IsPrecircularCode K := by
  refine isPrecircularCode_of_isUniquelyDecodable (h.isUniquelyDecodable hK) ?_
  intro U v₀ V hU hv₀ hV s t hs ht hts hflat
  refine absurd ?_ (h U v₀ V hU hv₀ hV t ht ?_)
  · rw [hflat, ← hts]
    simp
  · rw [← hts, List.length_append]
    have := List.length_pos_iff.mpr hs
    omega

/-! ### Reversal -/

private theorem forall_mem_reverse_map {K : Language α} {L : List (List α)}
    (hL : ∀ z ∈ L, z ∈ K.reverse) : ∀ z ∈ (L.map List.reverse).reverse, z ∈ K := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
  exact hL y hy

private theorem IsPrecircularCode.reverse {K : Language α} (h : IsPrecircularCode K) :
    IsPrecircularCode K.reverse := by
  intro U v₀ V hU0 hU hv₀ hV s t hts hflat
  have hrot := h ((U.map List.reverse).reverse) v₀.reverse ((V.map List.reverse).reverse)
    (by simpa using hU0) (forall_mem_reverse_map hU) hv₀ (forall_mem_reverse_map hV)
    t.reverse s.reverse (by rw [← List.reverse_append, hts])
    (by rw [← List.reverse_flatten, ← List.reverse_flatten, hflat]; simp)
  have := (hrot.map List.reverse).reverse
  simp only [List.map_cons, List.reverse_cons, List.map_reverse, List.reverse_reverse,
    List.map_map, Function.comp_def, List.reverse_reverse, List.map_id'] at this
  exact this.trans (isRotated_concat _ _)

/-- Precircularity is invariant under reversal of the code. -/
theorem isPrecircularCode_reverse_iff (K : Language α) :
    IsPrecircularCode K.reverse ↔ IsPrecircularCode K :=
  ⟨fun h => by simpa [Language.reverse_reverse] using h.reverse, IsPrecircularCode.reverse⟩

/-- Circularity is invariant under reversal of the code: `w u₀ ⋯ u_{n-1} = v₀ ⋯ v_{m-1} w` with
`v₀ = w s` reverses to `s^R u_{n-1}^R ⋯ u₀^R = v₀^R v_{m-1}^R ⋯ v₁^R s^R`. -/
theorem IsCircularCode.reverse {K : Language α} (h : IsCircularCode K) :
    IsCircularCode K.reverse := by
  intro U v₀ V hU hv₀ hV w hw hlt heq
  obtain ⟨s, rfl⟩ : w <+: v₀ := List.prefix_of_prefix_length_le (List.prefix_append w _)
    (heq ▸ List.prefix_append_of_prefix (List.prefix_append v₀ _)) hlt.le
  have hs : s ≠ [] := by rintro rfl; simp at hlt
  have hU' : U.flatten = s ++ V.flatten ++ w := by simpa using heq
  refine h ((U.map List.reverse).reverse) (w ++ s).reverse ((V.map List.reverse).reverse)
    (forall_mem_reverse_map hU) hv₀ (forall_mem_reverse_map hV) s.reverse (by simpa)
    (by simpa using List.length_pos_iff.mpr hw) ?_
  rw [← List.reverse_flatten, ← List.reverse_flatten, hU']
  simp

/-! ### Left decodability -/

/-- **[JurgensenKonstantinidis1997, Theorem 7.1, `𝓛_ldecodable ⊆ 𝒦_−ω`]** A left decodable
language of nonempty words is a (−ω)-code: this is the dual of
`HasDecipheringDelay.isOmegaCode`. -/
theorem isNegOmegaCode_of_hasDecipheringDelay_reverse [Inhabited α] {K : Language α} {d : ℕ}
    (h : HasDecipheringDelay K.reverse d) (hK : [] ∉ K) : IsNegOmegaCode K :=
  h.isOmegaCode fun h0 => hK h0

private theorem not_hasDecipheringDelay [Inhabited α] {K : Language α} (hK : [] ∉ K)
    (h : ¬IsOmegaCode K) (d : ℕ) : ¬HasDecipheringDelay K d :=
  fun hd => h (hd.isOmegaCode hK)

private theorem not_hasDecipheringDelay_reverse [Inhabited α] {K : Language α} (hK : [] ∉ K)
    (h : ¬IsNegOmegaCode K) (d : ℕ) : ¬HasDecipheringDelay K.reverse d :=
  fun hd => h (isNegOmegaCode_of_hasDecipheringDelay_reverse hd hK)

/-! ### The codes `K₀ = {00}`, `K₁ = {01, 10}`, `K₂ = {0, 01, 11}` and `K₃ = {0, 10, 11}` -/

/-- `K₀ = {00}` is precircular: all factorizations of a word over `K₀` agree. -/
private theorem isPrecircularCode_zeroZero :
    IsPrecircularCode ({[false, false]} : Set (List Bool)) := by
  intro U v₀ V _ hU hv₀ hV s t hts hflat
  have hrep : ∀ M : List (List Bool), (∀ z ∈ M, z ∈ ({[false, false]} : Set (List Bool))) →
      M = replicate M.length [false, false] := fun M hM => eq_replicate_iff.2 ⟨rfl, hM⟩
  have hW : ∀ z ∈ v₀ :: V, z ∈ ({[false, false]} : Set (List Bool)) := forall_mem_cons.2 ⟨hv₀, hV⟩
  have hlen := congrArg length hflat
  rw [hrep U hU, hrep V hV] at hlen
  have hv : v₀ = [false, false] := hv₀
  subst hv
  have : (t ++ s).length = 2 := by rw [hts]; rfl
  simp only [length_flatten, map_replicate, sum_replicate, length_append, length_cons,
    length_nil, smul_eq_mul] at hlen this
  rw [hrep U hU, hrep _ hW, show U.length = (V.length + 1) by omega]
  exact IsRotated.refl _

/-- `K₀ = {00}` is not circular: `0 · 00 = 00 · 0`. -/
theorem not_isCircularCode_zeroZero :
    ¬IsCircularCode ({[false, false]} : Set (List Bool)) :=
  fun h => h [[false, false]] [false, false] []
    (forall_mem_singleton.2 (Set.mem_singleton _)) (Set.mem_singleton _) (by simp) [false]
    (by simp) (by simp) rfl

private theorem isPrefixFree_zeroZero : IsPrefixFree ({[false, false]} : Set (List Bool)) := by
  simp only [IsPrefixFree, Set.mem_singleton_iff]
  rintro x rfl y rfl _
  rfl

private theorem isSuffixFree_zeroZero : IsSuffixFree ({[false, false]} : Set (List Bool)) := by
  simp only [IsSuffixFree, Set.mem_singleton_iff]
  rintro x rfl y rfl _
  rfl

private theorem isPrefixFree_zeroOne_oneZero :
    IsPrefixFree ({[false, true], [true, false]} : Set (List Bool)) := by
  simp only [IsPrefixFree, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro x (rfl | rfl) y (rfl | rfl) <;> decide

private theorem isSuffixFree_zeroOne_oneZero :
    IsSuffixFree ({[false, true], [true, false]} : Set (List Bool)) := by
  simp only [IsSuffixFree, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro x (rfl | rfl) y (rfl | rfl) <;> decide

/-- `K₁ = {01, 10}` is not precircular: the cut `01 = 0 · 1` gives the message `1 · 0 = 10`,
which is not a rotation of `[01]`. -/
private theorem not_isPrecircularCode_zeroOne_oneZero :
    ¬IsPrecircularCode ({[false, true], [true, false]} : Set (List Bool)) := fun h => by
  have := h [[true, false]] [false, true] [] (by simp)
    (forall_mem_singleton.2 (Or.inr rfl)) (Or.inl rfl) (by simp)
    [true] [false] rfl rfl
  simp [isRotated_singleton_iff] at this

/-- Over `K₂ = {0, 01, 11}`, a message starting with `1` starts with the codeword `11`. -/
private theorem omegaCodeExample_peel {L : List (List Bool)}
    (hL : ∀ z ∈ L, z ∈ omegaCodeExample) {r : List Bool} (h : L.flatten = true :: r) :
    ∃ L' : List (List Bool), (∀ z ∈ L', z ∈ omegaCodeExample) ∧ r = true :: L'.flatten := by
  cases L with
  | nil => simp at h
  | cons c L =>
    have hc : c ∈ omegaCodeExample := hL c mem_cons_self
    simp only [omegaCodeExample, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl
    · simp at h
    · simp at h
    · simp only [flatten_cons, cons_append, nil_append, cons.injEq, true_and] at h
      exact ⟨L, fun z hz => hL z (mem_cons_of_mem _ hz), h.symm⟩

/-- Over `K₂ = {0, 01, 11}`, if `1 v z` is a message for a message `v = v₁ ⋯ v_k`, then every
`vᵢ` is `11` and `1 z` is a message. -/
private theorem omegaCodeExample_one_append {V : List (List Bool)}
    (hV : ∀ z ∈ V, z ∈ omegaCodeExample) {z : List Bool} :
    ∀ U : List (List Bool), (∀ y ∈ U, y ∈ omegaCodeExample) →
      U.flatten = true :: (V.flatten ++ z) →
        V = replicate V.length [true, true] ∧
          ∃ U' : List (List Bool), (∀ y ∈ U', y ∈ omegaCodeExample) ∧ U'.flatten = true :: z := by
  induction V with
  | nil => exact fun U hU h => ⟨rfl, U, hU, by simpa using h⟩
  | cons c V ih =>
    intro U hU h
    obtain ⟨L', hL', hr⟩ := omegaCodeExample_peel hU h
    have hc : c ∈ omegaCodeExample := hV c mem_cons_self
    simp only [omegaCodeExample, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl
    · simp at hr
    · simp at hr
    · simp only [flatten_cons, cons_append, nil_append, cons.injEq, true_and] at hr
      obtain ⟨hrep, hU'⟩ := ih (fun y hy => hV y (mem_cons_of_mem _ hy)) L' hL' hr.symm
      exact ⟨by rw [length_cons, replicate_succ, ← hrep], hU'⟩

/-- **[JurgensenKonstantinidis1997, §7, p. 559]** `K₂ = {0, 01, 11}` is precircular. -/
theorem isPrecircularCode_omegaCodeExample : IsPrecircularCode omegaCodeExample := by
  refine isPrecircularCode_of_isUniquelyDecodable isUniquelyDecodable_omegaCodeExample ?_
  intro U v₀ V hU hv₀ hV s t hs ht hts hflat
  have hv : v₀ ∈ omegaCodeExample := hv₀
  simp only [omegaCodeExample, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  have hlen := congrArg length hts
  have := length_pos_iff.mpr hs
  have := length_pos_iff.mpr ht
  rcases hv with rfl | rfl | rfl
  · simp at hlen; omega
  all_goals
    obtain ⟨a, rfl⟩ : ∃ a, t = [a] := length_eq_one_iff.mp (by simp at hlen; omega)
    obtain ⟨b, rfl⟩ : ∃ b, s = [b] := length_eq_one_iff.mp (by simp at hlen; omega)
    simp only [cons_append, nil_append, cons.injEq, and_true] at hts
    obtain ⟨rfl, rfl⟩ := hts
    obtain ⟨hrep, U', hU', h1⟩ :=
      omegaCodeExample_one_append hV U hU (by simpa using hflat)
  · obtain ⟨L', -, hr⟩ := omegaCodeExample_peel hU' h1
    simp at hr
  · have hall : V.flatten ++ [true] = true :: V.flatten := by
      have : ∀ b ∈ V.flatten, b = true := by
        intro b hb
        obtain ⟨l, hl, hb⟩ := mem_flatten.mp hb
        rw [hrep] at hl
        rw [eq_of_mem_replicate hl] at hb
        simpa using hb
      obtain ⟨n, hn⟩ : ∃ n, V.flatten = replicate n true := ⟨_, eq_replicate_iff.2 ⟨rfl, this⟩⟩
      rw [hn, ← replicate_succ', replicate_succ]
    rw [isUniquelyDecodable_omegaCodeExample U ([true, true] :: V) hU
      (forall_mem_cons.2 ⟨hv₀, hV⟩) (by simp [hflat, hall])]

/-! ### The code `K₄ = {01} ∪ {01ⁿ01ⁿ⁺¹ | n ≥ 1}` -/

/-- The code `K₄ = {01} ∪ {01ⁿ01ⁿ⁺¹ | n ≥ 1}` of [JurgensenKonstantinidis1997, §7, p. 559]
(`ℕ` denotes the positive integers there, p. 516). It is circular but not an ω-code. -/
def circularCodeExample : Set (List Bool) :=
  {w | w = [false, true] ∨
    ∃ n, 0 < n ∧ w = false :: replicate n true ++ false :: replicate (n + 1) true}

/-- Every nonempty message over `K₄` starts with `0`. -/
private theorem circularCodeExample_flatten {L : List (List Bool)}
    (hL : ∀ z ∈ L, z ∈ circularCodeExample) : L.flatten = [] ∨ ∃ r, L.flatten = false :: r := by
  cases L with
  | nil => exact Or.inl rfl
  | cons c L =>
    rcases hL c mem_cons_self with rfl | ⟨k, -, rfl⟩ <;> simp

/-- Over `K₄`, a message `01ʲ0x` with `j ≥ 2` starts with the codeword `01ʲ01ʲ⁺¹`. -/
private theorem circularCodeExample_peel {L : List (List Bool)}
    (hL : ∀ z ∈ L, z ∈ circularCodeExample) {j : ℕ} (hj : 2 ≤ j) {X : List Bool}
    (h : L.flatten = false :: (replicate j true ++ false :: X)) :
    ∃ L' : List (List Bool), (∀ z ∈ L', z ∈ circularCodeExample) ∧
      X = replicate (j + 1) true ++ L'.flatten := by
  cases L with
  | nil => simp at h
  | cons c L =>
    have hL' : ∀ z ∈ L, z ∈ circularCodeExample := fun z hz => hL z (mem_cons_of_mem _ hz)
    rcases hL c mem_cons_self with rfl | ⟨k, -, rfl⟩
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
      simp only [flatten_cons, cons_append, nil_append, replicate_succ, cons.injEq,
        true_and] at h
      rcases circularCodeExample_flatten hL' with h' | ⟨r, h'⟩ <;> simp [h'] at h
    · simp only [flatten_cons, cons_append, append_assoc, cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := List.replicate_true_append_false_inj h
      exact ⟨L, hL', by simp⟩

/-- Over `K₄`, no message has the form `01ʲ v 01ⁿ` with `v` a message and `n ≤ j`, `2 ≤ j`: the
codewords `01ʲ01ʲ⁺¹, 01ʲ⁺²01ʲ⁺³, …` forced at the start run into the final `01ⁿ`. -/
private theorem circularCodeExample_not_flatten {L : List (List Bool)}
    (hL : ∀ z ∈ L, z ∈ circularCodeExample) :
    ∀ {j n : ℕ} {M : List (List Bool)}, 2 ≤ j → n ≤ j → (∀ z ∈ M, z ∈ circularCodeExample) →
      M.flatten ≠ false :: (replicate j true ++ (L.flatten ++ false :: replicate n true)) := by
  induction L with
  | nil =>
    intro j n M hj hn hM h
    obtain ⟨L', -, hX⟩ := circularCodeExample_peel hM hj (by simpa using h)
    have := congrArg length hX
    simp at this
    omega
  | cons c L ih =>
    intro j n M hj hn hM h
    have hL' : ∀ z ∈ L, z ∈ circularCodeExample := fun z hz => hL z (mem_cons_of_mem _ hz)
    rcases hL c mem_cons_self with rfl | ⟨k, -, rfl⟩
    · obtain ⟨L', -, hX⟩ := circularCodeExample_peel hM hj (by simpa using h)
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
      simp only [replicate_succ, cons_append, cons.injEq, true_and] at hX
      rcases circularCodeExample_flatten hL' with h' | ⟨r, h'⟩ <;> simp [h'] at hX
    · obtain ⟨L', hL'K, hX⟩ := circularCodeExample_peel hM hj (by simpa using h)
      rcases circularCodeExample_flatten hL'K with h' | ⟨r, h'⟩
      · have := congrArg (false ∈ ·) hX
        simp [h'] at this
      · rw [h'] at hX
        obtain ⟨rfl, rfl⟩ := List.replicate_true_append_false_inj (by simpa using hX)
        exact ih hL' (j := j + 2) (by omega) (by omega) hL'K h'

private theorem replicate_append_false_eq {k m : ℕ} {w s : List Bool}
    (h : replicate k true ++ false :: replicate m true = w ++ false :: s) :
    w = replicate k true ∧ s = replicate m true := by
  induction k generalizing w with
  | zero =>
    cases w with
    | nil => simp_all
    | cons a w =>
      simp only [replicate_zero, nil_append, cons_append, cons.injEq] at h
      have := congrArg (false ∈ ·) h.2
      simp at this
  | succ k ih =>
    cases w with
    | nil => simp [replicate_succ] at h
    | cons a w =>
      simp only [replicate_succ, cons_append, cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := ih h.2
      simp [h.1, replicate_succ]

/-- **[JurgensenKonstantinidis1997, §7, p. 559]** `K₄ = {01} ∪ {01ⁿ01ⁿ⁺¹ | n ≥ 1}` is circular.
A conjugation `w u₀ ⋯ u_{n-1} = v₀ ⋯ v_{m-1} w` with `0 < |w| < |v₀|` must cut
`v₀ = 01ᵏ01ᵏ⁺¹` after `01ᵏ`, and then the message `u₀ ⋯ u_{n-1} = 01ᵏ⁺¹ v₁ ⋯ v_{m-1} 01ᵏ` is
impossible (`circularCodeExample_not_flatten`). -/
theorem isCircularCode_circularCodeExample : IsCircularCode circularCodeExample := by
  intro U v₀ V hU hv₀ hV w hw hlt heq
  obtain ⟨s, rfl⟩ : w <+: v₀ := List.prefix_of_prefix_length_le (List.prefix_append w _)
    (heq ▸ List.prefix_append_of_prefix (List.prefix_append v₀ _)) hlt.le
  have hs : s ≠ [] := by rintro rfl; simp at hlt
  have hU' : U.flatten = s ++ V.flatten ++ w := by simpa using heq
  obtain ⟨s, rfl⟩ : ∃ s', s = false :: s' := by
    rcases circularCodeExample_flatten hU with h' | ⟨r, h'⟩
    · simp [h', hs] at hU'
    · cases s with
      | nil => exact absurd rfl hs
      | cons b s => simp only [h', cons_append, cons.injEq] at hU'; exact ⟨s, by rw [hU'.1]⟩
  rcases (hv₀ : w ++ false :: s ∈ circularCodeExample) with h | ⟨k, hk, h⟩
  · rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩ <;> simp_all
  · cases w with
    | nil => exact hw rfl
    | cons a w =>
      simp only [cons_append, cons.injEq] at h
      obtain ⟨rfl, hws⟩ := h
      obtain ⟨rfl, rfl⟩ := replicate_append_false_eq hws.symm
      exact circularCodeExample_not_flatten hV (j := k + 1) (n := k) (by omega) (by omega) hU
        (by rw [hU']; simp)

/-- The ω-sequence `ls₀ ls₁, ls₂ ls₃, …` of consecutive pairs of words of `ls`. -/
private def pairSeq (ls : ωSequence (List α)) : ωSequence (List α) :=
  ⟨fun i => ls (2 * i) ++ ls (2 * i + 1)⟩

private theorem flatten_pairSeq [Inhabited α] {ls : ωSequence (List α)}
    (h : ∀ k, 0 < (ls k).length) : (pairSeq ls).flatten = ls.flatten := by
  have hmono := cumLen_strictMono h
  have hf : StrictMono fun i => ls.cumLen (2 * i) := hmono.comp fun a b hab => by omega
  have : pairSeq ls = ls.flatten.toSegs fun i => ls.cumLen (2 * i) := by
    refine ωSequence.ext fun i => ?_
    rw [toSegs_def, show 2 * (i + 1) = 2 * i + 1 + 1 by omega,
      ← append_extract_extract (hmono.monotone (Nat.le_succ _))
        (hmono.monotone (Nat.le_succ _)), extract_flatten h, extract_flatten h]
    rfl
  rw [this, strictMono_flatten hf (by simp)]

/-- The blocks `01, 011, 0111, …`. -/
private def blockSeq : ωSequence (List Bool) := ⟨fun i => false :: replicate (i + 1) true⟩

/-- **[JurgensenKonstantinidis1997, §7, p. 559]** `K₄ = {01} ∪ {01ⁿ01ⁿ⁺¹ | n ≥ 1}` is not an
ω-code: `01·011·0111·01111⋯` factorizes as `(01011)(011101111)⋯` and as
`(01)(0110111)(01111011111)⋯`.
-/
theorem not_isOmegaCode_circularCodeExample : ¬IsOmegaCode circularCodeExample := by
  rintro ⟨-, h⟩
  have hB : ∀ k, 0 < (blockSeq k).length := fun k => by simp [blockSeq]
  have hpos : ∀ k, 0 < ((blockSeq 0 ::ω pairSeq blockSeq.tail) k).length := by
    rintro (_ | k) <;> simp [get_zero_cons, get_succ_cons, pairSeq, blockSeq]
  have heq := h (pairSeq blockSeq) (blockSeq 0 ::ω pairSeq blockSeq.tail)
    (fun i => Or.inr ⟨2 * i + 1, by omega, rfl⟩) (by
      rintro (_ | k)
      · exact Or.inl rfl
      · exact Or.inr ⟨2 * k + 2, by omega, rfl⟩) (by
      rw [flatten_pairSeq hB, ← cons_flatten hpos, ωSequence.head_cons, ωSequence.tail_cons,
        flatten_pairSeq fun k => hB (k + 1), ← cons_flatten hB])
  have := congrArg (fun ls => (ls 0).length) heq
  simp [get_zero_cons, pairSeq, blockSeq] at this

/-- `K₅ = {10} ∪ {1ⁿ⁺¹01ⁿ0 | n ≥ 1}`, the reversal of `K₄`, is circular. -/
private theorem isCircularCode_reverse_circularCodeExample :
    IsCircularCode (Language.reverse circularCodeExample) :=
  isCircularCode_circularCodeExample.reverse

/-- `K₅ = {10} ∪ {1ⁿ⁺¹01ⁿ0 | n ≥ 1}`, the reversal of `K₄`, is not a (−ω)-code. -/
private theorem not_isNegOmegaCode_reverse_circularCodeExample :
    ¬IsNegOmegaCode (Language.reverse circularCodeExample) := fun h =>
  not_isOmegaCode_circularCodeExample ((isNegOmegaCode_reverse_iff _).mp h)

/-! ### Theorem 7.1: incomparabilities -/

/-- `K₄` does not contain the empty word. -/
theorem nil_notMem_circularCodeExample : [] ∉ circularCodeExample := by
  rintro (h | ⟨n, -, h⟩) <;> simp at h

private theorem nil_notMem_omegaCodeExample : [] ∉ omegaCodeExample := by
  simp [omegaCodeExample]

private theorem not_isNegOmegaCode_reverse_omegaCodeExample :
    ¬IsNegOmegaCode (Language.reverse omegaCodeExample) := fun h =>
  not_isOmegaCode_omegaCodeExample ((isNegOmegaCode_reverse_iff _).mp h)

/-- **[JurgensenKonstantinidis1997, Theorem 7.1, proof, p. 559]** `𝓛_precirc` is incomparable
with `𝒦_ω`, `𝒦_−ω`, `𝓛_rdecodable` and `𝓛_ldecodable`: `K₂ = {0, 01, 11}` is precircular but
neither an ω-code nor right decodable, `K₃ = {0, 10, 11}` is precircular but neither a (−ω)-code
nor left decodable, and `K₁ = {01, 10}` is an ω-code, a (−ω)-code, right and left decodable with
delay `0`, but not precircular. In particular `𝓛_precirc ⊊ 𝒦_*` (ω-codes are codes). -/
theorem isPrecircularCode_incomparable :
    (∃ K : Language Bool,
      IsPrecircularCode K ∧ ¬IsOmegaCode K ∧ ∀ d, ¬HasDecipheringDelay K d) ∧
    (∃ K : Language Bool,
      IsPrecircularCode K ∧ ¬IsNegOmegaCode K ∧ ∀ d, ¬HasDecipheringDelay K.reverse d) ∧
    ∃ K : Language Bool, IsOmegaCode K ∧ IsNegOmegaCode K ∧ HasDecipheringDelay K 0 ∧
      HasDecipheringDelay K.reverse 0 ∧ ¬IsPrecircularCode K :=
  ⟨⟨omegaCodeExample, isPrecircularCode_omegaCodeExample, not_isOmegaCode_omegaCodeExample,
    not_hasDecipheringDelay nil_notMem_omegaCodeExample not_isOmegaCode_omegaCodeExample⟩,
    ⟨Language.reverse omegaCodeExample,
      (isPrecircularCode_reverse_iff _).mpr isPrecircularCode_omegaCodeExample,
      not_isNegOmegaCode_reverse_omegaCodeExample,
      not_hasDecipheringDelay_reverse (fun h0 => nil_notMem_omegaCodeExample h0)
        not_isNegOmegaCode_reverse_omegaCodeExample⟩,
    ({[false, true], [true, false]} : Set (List Bool)),
    IsPrefixFree.isOmegaCode isPrefixFree_zeroOne_oneZero (by simp),
    IsSuffixFree.isNegOmegaCode isSuffixFree_zeroOne_oneZero (by simp),
    hasDecipheringDelay_zero_iff.mpr isPrefixFree_zeroOne_oneZero,
    hasDecipheringDelay_zero_iff.mpr ((isSuffixFree_iff_isPrefixFree_reverse _).mp
      isSuffixFree_zeroOne_oneZero), not_isPrecircularCode_zeroOne_oneZero⟩

/-- **[JurgensenKonstantinidis1997, Theorem 7.1, proof, pp. 559–560]** `𝓛_circular` is
incomparable with `𝒦_ω`, `𝒦_−ω`, `𝓛_rdecodable` and `𝓛_ldecodable`, and properly contained in
`𝓛_precirc`: `K₄ = {01} ∪ {01ⁿ01ⁿ⁺¹ | n ≥ 1}` is circular but neither an ω-code nor right
decodable, its reversal `K₅` is circular but neither a (−ω)-code nor left decodable, and
`K₀ = {00}` is an ω-code, a (−ω)-code, right and left decodable with delay `0` and precircular,
but not circular. -/
theorem isCircularCode_incomparable :
    (∃ K : Language Bool, IsCircularCode K ∧ [] ∉ K ∧ ¬IsOmegaCode K ∧
      ∀ d, ¬HasDecipheringDelay K d) ∧
    (∃ K : Language Bool, IsCircularCode K ∧ [] ∉ K ∧ ¬IsNegOmegaCode K ∧
      ∀ d, ¬HasDecipheringDelay K.reverse d) ∧
    ∃ K : Language Bool, IsOmegaCode K ∧ IsNegOmegaCode K ∧ HasDecipheringDelay K 0 ∧
      HasDecipheringDelay K.reverse 0 ∧ IsPrecircularCode K ∧ ¬IsCircularCode K :=
  ⟨⟨circularCodeExample, isCircularCode_circularCodeExample, nil_notMem_circularCodeExample,
    not_isOmegaCode_circularCodeExample,
    not_hasDecipheringDelay nil_notMem_circularCodeExample not_isOmegaCode_circularCodeExample⟩,
    ⟨Language.reverse circularCodeExample, isCircularCode_reverse_circularCodeExample,
      fun h0 => nil_notMem_circularCodeExample h0, not_isNegOmegaCode_reverse_circularCodeExample,
      not_hasDecipheringDelay_reverse (fun h0 => nil_notMem_circularCodeExample h0)
        not_isNegOmegaCode_reverse_circularCodeExample⟩,
    ({[false, false]} : Set (List Bool)),
    IsPrefixFree.isOmegaCode isPrefixFree_zeroZero (by simp),
    IsSuffixFree.isNegOmegaCode isSuffixFree_zeroZero (by simp),
    hasDecipheringDelay_zero_iff.mpr isPrefixFree_zeroZero,
    hasDecipheringDelay_zero_iff.mpr ((isSuffixFree_iff_isPrefixFree_reverse _).mp
      isSuffixFree_zeroZero), isPrecircularCode_zeroZero, not_isCircularCode_zeroZero⟩

/-- **[JurgensenKonstantinidis1997, Theorem 7.1, proof, pp. 559–560]** `𝓛_ldecodable` is
incomparable with `𝒦_ω` and with `𝓛_rdecodable`, and `𝓛_rdecodable` is incomparable with
`𝒦_−ω` (via Example 3.1(4)): `K₂ = {0, 01, 11}` is left decodable with delay `0` and a (−ω)-code
but neither an ω-code nor right decodable, and `K₃ = {0, 10, 11}` is right decodable with delay
`0` and an ω-code but neither a (−ω)-code nor left decodable. -/
theorem hasDecipheringDelay_and_reverse_incomparable :
    (∃ K : Language Bool, HasDecipheringDelay K.reverse 0 ∧ IsNegOmegaCode K ∧ ¬IsOmegaCode K ∧
      ∀ d, ¬HasDecipheringDelay K d) ∧
    ∃ K : Language Bool, HasDecipheringDelay K 0 ∧ IsOmegaCode K ∧ ¬IsNegOmegaCode K ∧
      ∀ d, ¬HasDecipheringDelay K.reverse d := by
  have hpre : HasDecipheringDelay (Language.reverse omegaCodeExample) 0 := by
    refine hasDecipheringDelay_zero_iff.mpr ((isSuffixFree_iff_isPrefixFree_reverse _).mp ?_)
    simp only [IsSuffixFree, omegaCodeExample, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;> decide
  exact ⟨⟨omegaCodeExample, hpre, isNegOmegaCode_omegaCodeExample,
    not_isOmegaCode_omegaCodeExample,
    not_hasDecipheringDelay nil_notMem_omegaCodeExample not_isOmegaCode_omegaCodeExample⟩,
    Language.reverse omegaCodeExample, hpre, isNegOmegaCode_omegaCodeExample,
    not_isNegOmegaCode_reverse_omegaCodeExample,
    not_hasDecipheringDelay_reverse (fun h0 => nil_notMem_omegaCodeExample h0)
      not_isNegOmegaCode_reverse_omegaCodeExample⟩

end Cslib.Language
