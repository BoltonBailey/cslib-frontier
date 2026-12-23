/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Precircular

/-!
# ζ-codes in the hierarchy of Theorem 7.1

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997] place the ζ-codes `𝒦_ζ`
(`IsZetaCode`: every bi-infinite word has at most one factorization up to a shift) in the
hierarchy of Theorem 7.1 (Fig. 7.1, pp. 558–560). This file proves:

* Theorem 4.6, `𝓛_unif-synch ⊊ 𝒦_ζ` (pp. 540–541): a uniformly synchronous code is a ζ-code
  (`IsUniformlySynchronous.isZetaCode`), and the source's code `{010, 20} ∪ 2(001)*`
  (`zetaCodeExample`, over `Fin 3`) is a ζ-code (`isZetaCode_zetaCodeExample`) that is not right
  decodable (`not_hasDecipheringDelay_zetaCodeExample`), hence not uniformly synchronous
  (`not_isUniformlySynchronous_zetaCodeExample`, `exists_isZetaCode_not_isUniformlySynchronous`).
  As in the source, two factorizations over an ω-code and (−ω)-code with a common cut point are
  equivalent (`exists_shift_eq_of_zetaFlatten_eq`); uniform synchronization provides the cut
  point.
* `𝒦_ζ ⊊ 𝓛_precirc` (p. 557 and Theorem 7.1, p. 558; the source cites [21]): every ζ-code is
  precircular (`IsZetaCode.isPrecircularCode`). The two periodic sequences of codewords in
  condition (C_precirc) factorize the same periodic bi-infinite word.
* The remaining edges at `𝒦_ζ` in Fig. 7.1 (`isZetaCode_incomparable`): `𝒦_ζ ⊊ 𝓛_precirc` is
  proper (`K₂ = {0, 01, 11}`), `𝒦_ζ` and `𝓛_circular` are incomparable (`K₀ = {00}` and
  `K₄ = {01} ∪ {01ⁿ01ⁿ⁺¹ | n ≥ 1}`), and `𝒦_ζ` is incomparable with `𝓛_rdecodable` and with
  `𝓛_ldecodable` (`K₁ = {01, 10}`, the code of Theorem 4.6 and its reversal).
* As a consequence of Theorem 4.6, the inclusions of `𝓛_unif-synch` in `𝓛_rdecodable`,
  `𝓛_ldecodable` and `𝓛_circular` are proper (`exists_not_isUniformlySynchronous`; the source
  cites [4]).
* The code of Theorem 4.6 also shows that `𝓛_rdecodable ⊊ 𝒦_ω` and `𝓛_ldecodable ⊊ 𝒦_−ω` are
  proper (`exists_isOmegaCode_not_hasDecipheringDelay`; the source cites [128]).

On p. 560 the source says that the code `{010, 20} ∪ 2(001)*` of Theorem 4.6 "is in
`𝓛_rdecodable`, but not in `𝒦_ζ`". This contradicts the proof of Theorem 4.6 (p. 540), which
says that it is a ζ-code and not right decodable; the latter is what is proved here, and it gives
the incomparability of `𝒦_ζ` and `𝓛_rdecodable` together with `K₁ ∈ 𝓛_rdecodable \ 𝒦_ζ`.

Right decodability is `∃ d, HasDecipheringDelay K d` and left decodability is its dual on
reversed words, as in `CslibFrontier.Computability.Languages.Code.Precircular`. Uniform
synchronization is `IsUniformlySynchronous` (Definition 4.2 for the noiseless channel and
finite messages) of a code. The binary witnesses are over `Bool` with `0 = false`, `1 = true`.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory Cslib.ωSequence

variable {α : Type*} [Inhabited α]

/-! ### Theorem 4.6: uniformly synchronous codes are ζ-codes -/

/-- Moving the origin of a bi-infinite concatenation of nonempty words `n` words to the right
moves it by the total length of the words `φ 0, …, φ (n - 1)`. -/
private theorem zetaFlatten_natCast_add {φ : ℤ → List α} (hφ : ∀ i, φ i ≠ []) (n : ℕ) (m : ℤ) :
    zetaFlatten (fun i => φ (n + i)) m =
      zetaFlatten φ ((⟨fun k => φ k⟩ : ωSequence (List α)).cumLen n + m) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have := zetaFlatten_one_add (φ := fun i => φ (n + i)) (fun i => hφ _) m
    rw [show (fun i => φ (((n + 1 : ℕ) : ℤ) + i)) = fun i => φ (n + (1 + i)) from
      funext fun i => by congr 1; push_cast; omega, this, add_zero, ih, cumLen_succ]
    congr 1
    push_cast
    change _ = _ + ((φ n).length : ℤ) + m
    omega

/-- The synchronization step of the proof of Theorem 4.6 for right-infinite words: if `b` is a
factorization of the suffix after position `r` of the right-infinite word factorized by `a`,
over a uniformly synchronous code with delay `d`, then `a` has a cut point where `b` has its
cut point after `d` codewords. -/
private theorem exists_cumLen_eq {K : Language α} {d : ℕ} (hK : IsUniquelyDecodable K)
    (h : IsUniformlySynchronous K d) {a b : ωSequence (List α)} (ha : ∀ k, a k ∈ K)
    (hb : ∀ k, b k ∈ K) {r : ℕ} (hab : b.flatten = a.flatten.drop r) :
    ∃ n, a.cumLen n = r + b.cumLen d := by
  have hpos : ∀ c : ωSequence (List α), (∀ k, c k ∈ K) → ∀ k, 0 < (c k).length :=
    fun c hc k => List.length_pos_iff.mpr fun h0 => hK.epsilon_notMem (h0 ▸ hc k)
  have hmem : ∀ c : ωSequence (List α), (∀ k, c k ∈ K) → ∀ n, ∀ w ∈ c.take n, w ∈ K := by
    intro c hc n w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    rw [take_get]
    exact hc i
  set N := b.cumLen (d + d)
  have hP : r + N ≤ a.cumLen (r + N) := (cumLen_strictMono (hpos a ha)).id_le _
  set v := (a.flatten.drop (r + N)).take (a.cumLen (r + N) - (r + N))
  have hW : (a.take (r + N)).flatten = a.flatten.take r ++ (b.take d).flatten ++
      ((b.drop d).take d).flatten ++ v := by
    rw [flatten_take (hpos a ha), show a.cumLen (r + N) = r + N + (a.cumLen (r + N) - (r + N))
      by omega, take_add, take_add, ← hab, ← flatten_take (hpos b hb), take_add,
      List.flatten_append]
    simp only [List.append_assoc, v]
  have hu := (h (b.take d) (length_take _ _) (hmem b hb d) (a.flatten.take r)
    (((b.drop d).take d).flatten ++ v) (by
      have := Language.join_mem_kstar (hmem a ha (r + N))
      rw [hW] at this
      simpa only [List.append_assoc] using this)).1
  have hv := (h ((b.drop d).take d) (length_take _ _)
    (hmem (b.drop d) (fun k => hb _) d) (a.flatten.take r ++ (b.take d).flatten) v (by
      rw [← hW]
      exact Language.join_mem_kstar (hmem a ha _))).2
  obtain ⟨M₁, hM₁, hM₁K⟩ := Language.mem_kstar.mp hu
  obtain ⟨M₂, hM₂, hM₂K⟩ := Language.mem_kstar.mp hv
  have hsplit := hK _ (M₁ ++ M₂) (hmem a ha _)
    (fun w hw => (List.mem_append.mp hw).elim (hM₁K w) (hM₂K w))
    (by rw [hW, List.flatten_append, ← hM₁, ← hM₂, List.append_assoc])
  have htake : a.take M₁.length = M₁ := by
    have := congrArg (List.take M₁.length) hsplit
    rwa [take_take, List.take_left' rfl, Nat.min_eq_right] at this
    have := congrArg List.length hsplit
    rw [length_take, List.length_append] at this
    omega
  refine ⟨M₁.length, ?_⟩
  rw [← map_length_take_sum, htake, ← List.length_flatten, ← hM₁, List.length_append,
    List.length_flatten, map_length_take_sum, length_take]

/-- **[JurgensenKonstantinidis1997, Theorem 4.6, `𝓛_unif-synch ⊆ 𝒦_ζ`]** A code that is
uniformly synchronous (for the noiseless channel) is a ζ-code. Following the source, a
uniformly synchronous code is an ω-code and a (−ω)-code, so it suffices that two
ζ-factorizations of the same bi-infinite word have a common cut point. Synchronization at the
first `d` codewords of the first factorization, followed by `d` further codewords, gives one.
(The source argues with Fig. 4.1 instead; the common cut point is found here by a direct
synchronization argument.) -/
theorem IsUniformlySynchronous.isZetaCode {K : Language α} {d : ℕ}
    (hK : IsUniquelyDecodable K) (h : IsUniformlySynchronous K d) : IsZetaCode K := by
  refine ⟨hK.epsilon_notMem, fun y φ ⟨hφ, j, hj⟩ φ' ⟨hφ', j', hj'⟩ => ?_⟩
  have hne : ∀ ψ : ℤ → List α, (∀ i, ψ i ∈ K) → ∀ i, ψ i ≠ [] :=
    fun ψ hψ i h0 => hK.epsilon_notMem (h0 ▸ hψ i)
  obtain ⟨p, r, -, hp⟩ := exists_shift_of_position (hne φ' hφ') (j - j')
  -- The word of `φ'` at index `p` starts `r` positions before the word `φ 0`.
  have hpos : ∀ i, zetaFlatten φ i = zetaFlatten (fun i => φ' (p + i)) (r + i) := fun i => by
    rw [hp, hj, hj']
    congr 1
    omega
  obtain ⟨n, hn⟩ := exists_cumLen_eq hK h (a := ⟨fun k => φ' (p + k)⟩) (b := ⟨fun k => φ k⟩)
    (fun k => hφ' _) (fun k => hφ _) (r := r)
    (ωSequence.ext fun m => by
      rw [get_drop]
      exact hpos m)
  refine exists_shift_eq_of_zetaFlatten_eq (h.isOmegaCode hK) (h.isNegOmegaCode hK) hφ hφ'
    (p := d) (p' := p + n) (funext fun m => ?_)
  rw [zetaFlatten_natCast_add (hne φ hφ), hpos,
    show (fun i => φ' (p + n + i)) = fun i => (fun i => φ' (p + i)) (n + i) from
      funext fun i => by rw [add_assoc],
    zetaFlatten_natCast_add (fun i => hne φ' hφ' _)]
  congr 1
  rw [hn]
  push_cast
  omega

/-! ### The code `{010, 20} ∪ 2(001)*` of Theorem 4.6 -/

/-- The code `K = {010, 20} ∪ 2(001)*` over the alphabet `{0, 1, 2}`
[JurgensenKonstantinidis1997, proof of Theorem 4.6, p. 540]. It is a ζ-code but not right
decodable, hence not uniformly synchronous. -/
def zetaCodeExample : Language (Fin 3) :=
  {w | w = [0, 1, 0] ∨ w = [2, 0] ∨ ∃ k, w = 2 :: (List.replicate k [0, 0, 1]).flatten}

/-- Every word of `{010, 20} ∪ 2(001)*` is `010` or starts with its only letter `2`. -/
private theorem zetaCodeExample_shape {w : List (Fin 3)} (hw : w ∈ zetaCodeExample) :
    w = [0, 1, 0] ∨ ∃ t, w = 2 :: t ∧ 2 ∉ t := by
  rcases hw with rfl | rfl | ⟨k, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨[0], rfl, by decide⟩
  · refine Or.inr ⟨_, rfl, fun h => ?_⟩
    obtain ⟨l, hl, h2⟩ := List.mem_flatten.mp h
    rw [List.eq_of_mem_replicate hl] at h2
    revert h2
    decide

/-- In a word of `{010, 20} ∪ 2(001)*`, the letter `2` occurs only at the start. -/
private theorem eq_zero_of_getElem_eq_two {w : List (Fin 3)} (hw : w ∈ zetaCodeExample) {r : ℕ}
    (hr : r < w.length) (h2 : w[r] = 2) : r = 0 := by
  rcases zetaCodeExample_shape hw with rfl | ⟨t, rfl, ht⟩
  · obtain _ | _ | _ | r := r <;> simp at h2 hr ⊢
    omega
  · rcases r with _ | r
    · rfl
    · exact absurd (h2 ▸ List.getElem_mem _) ht

/-- A word of `{010, 20} ∪ 2(001)*` that does not start with `2` is `010`. -/
private theorem eq_of_getElem_zero_ne_two {w : List (Fin 3)} (hw : w ∈ zetaCodeExample)
    (hr : 0 < w.length) (h2 : w[0] ≠ 2) : w = [0, 1, 0] := by
  rcases zetaCodeExample_shape hw with h | ⟨t, rfl, -⟩
  · exact h
  · simp at h2

private theorem nil_notMem_zetaCodeExample : [] ∉ zetaCodeExample := fun h => by
  rcases zetaCodeExample_shape h with h | ⟨t, h, -⟩ <;> simp at h

/-- `{010, 20} ∪ 2(001)*` is a suffix code: a suffix of a word `2t` that contains `2` is `2t`
itself, and `010` is not a suffix of `2(001)ᵏ`, which ends with `1`. -/
private theorem isSuffixFree_zetaCodeExample : IsSuffixFree zetaCodeExample := by
  intro x hx y hy hxy
  rcases zetaCodeExample_shape hy with rfl | ⟨t, rfl, ht⟩
  · rcases zetaCodeExample_shape hx with h | ⟨t', rfl, -⟩
    · exact h
    · exact absurd (hxy.subset List.mem_cons_self) (by decide)
  rcases List.suffix_cons_iff.mp hxy with h | h
  · exact h
  rcases zetaCodeExample_shape hx with rfl | ⟨t', rfl, -⟩
  · exfalso
    rcases hy with h' | h' | ⟨k, h'⟩
    · simp at h'
    · simp only [List.cons.injEq, true_and] at h'
      subst h'
      simpa using h.length_le
    · simp only [List.cons.injEq, true_and] at h'
      subst h'
      have hrev := List.reverse_prefix.mpr h
      rw [List.reverse_flatten, List.map_replicate, List.reverse_replicate] at hrev
      rcases k with _ | k
      · simpa using hrev.length_le
      · simp [List.replicate_succ] at hrev
  · exact absurd (h.subset List.mem_cons_self) ht

/-- `{010, 20} ∪ 2(001)*` is a (−ω)-code, since it is a suffix code. -/
private theorem isNegOmegaCode_zetaCodeExample : IsNegOmegaCode zetaCodeExample :=
  IsSuffixFree.isNegOmegaCode isSuffixFree_zetaCodeExample nil_notMem_zetaCodeExample

private theorem isUniquelyDecodable_zetaCodeExample : IsUniquelyDecodable zetaCodeExample :=
  IsSuffixFree.isUniquelyDecodable isSuffixFree_zetaCodeExample nil_notMem_zetaCodeExample

private theorem zero_cons_flatten_replicate (d : ℕ) :
    (0 : Fin 3) :: (List.replicate d [0, 1, 0]).flatten =
      (List.replicate d [0, 0, 1]).flatten ++ [0] := by
  induction d with
  | zero => rfl
  | succ d ih => simp [List.replicate_succ, ih]

/-- **[JurgensenKonstantinidis1997, proof of Theorem 4.6, p. 540]** `{010, 20} ∪ 2(001)*` is not
right decodable: for every delay `d`, the message `20 (010)ᵈ` is a prefix of the codeword
`2(001)ᵈ⁺¹`. (The source cites [128] for this.) -/
theorem not_hasDecipheringDelay_zetaCodeExample (d : ℕ) :
    ¬HasDecipheringDelay zetaCodeExample d := fun h => by
  have := h [2, 0] (Or.inr (Or.inl rfl)) _ (Or.inr (Or.inr ⟨d + 1, rfl⟩))
    (List.replicate d [0, 1, 0]) [] (List.length_replicate ..)
    (fun z hz => (List.eq_of_mem_replicate hz) ▸ Or.inl rfl) (by simp) ⟨[0, 1], by
      rw [List.flatten_nil, List.append_nil, List.replicate_succ', List.flatten_append,
        show [2, 0] ++ (List.replicate d [0, 1, 0]).flatten =
          2 :: (0 :: (List.replicate d [(0 : Fin 3), 1, 0]).flatten) from rfl,
        zero_cons_flatten_replicate]
      simp⟩
  have := congrArg List.length this
  simp at this

omit [Inhabited α] in
/-- If the factorization `t` of `t.flatten` consists of nonempty words, every position `p` of
`t.flatten` lies in a word `t n`, at offset `r`. -/
private theorem exists_cumLen_add_eq {t : ωSequence (List α)} (ht : ∀ k, 0 < (t k).length)
    (p : ℕ) : ∃ n r, r < (t n).length ∧ t.cumLen n + r = p := by
  have hm := cumLen_strictMono ht
  have hl := Nat.segment_lower_bound hm cumLen_zero p
  have hu := Nat.segment_upper_bound hm cumLen_zero p
  rw [cumLen_succ] at hu
  exact ⟨Nat.segment t.cumLen p, p - t.cumLen (Nat.segment t.cumLen p), by omega, by omega⟩

/-- A language of nonempty words is an ω-code if it is a code and any two factorizations of the
same right-infinite word have common cut points arbitrarily far to the right: the
factorizations agree up to each common cut point by unique decodability. -/
private theorem isOmegaCode_of_exists_cumLen_eq {K : Language α} (hK : IsUniquelyDecodable K)
    (h : ∀ ls ls' : ωSequence (List α), (∀ k, ls k ∈ K) → (∀ k, ls' k ∈ K) →
      ls.flatten = ls'.flatten → ∀ N, ∃ n ≥ N, ∃ n', ls.cumLen n = ls'.cumLen n') :
    IsOmegaCode K := by
  refine ⟨hK.epsilon_notMem, fun ls ls' hls hls' hflat => take_theorem _ _ fun N => ?_⟩
  have hpos : ∀ c : ωSequence (List α), (∀ k, c k ∈ K) → ∀ k, 0 < (c k).length :=
    fun c hc k => List.length_pos_iff.mpr fun h0 => hK.epsilon_notMem (h0 ▸ hc k)
  have hmem : ∀ c : ωSequence (List α), (∀ k, c k ∈ K) → ∀ n, ∀ w ∈ c.take n, w ∈ K := by
    intro c hc n w hw
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    rw [take_get]
    exact hc i
  obtain ⟨n, hn, n', hc⟩ := h ls ls' hls hls' hflat N
  have heq := hK _ _ (hmem ls hls n) (hmem ls' hls' n')
    (by rw [flatten_take (hpos ls hls), flatten_take (hpos ls' hls'), hflat, hc])
  have hnn : n = n' := by simpa using congrArg List.length heq
  subst hnn
  have := congrArg (List.take N) heq
  rwa [take_take, take_take, Nat.min_eq_right hn] at this

/-- `{010, 20} ∪ 2(001)*` is an ω-code. Every occurrence of `2` is a cut point of every
factorization. If `2` occurs only finitely often, all codewords after some point are `010`, and
the positions of the letter `1` fix their phase. -/
private theorem isOmegaCode_zetaCodeExample : IsOmegaCode zetaCodeExample := by
  refine isOmegaCode_of_exists_cumLen_eq isUniquelyDecodable_zetaCodeExample
    fun ls ls' hls hls' hflat N => ?_
  have hpos : ∀ c : ωSequence (List (Fin 3)), (∀ k, c k ∈ zetaCodeExample) →
      ∀ k, 0 < (c k).length :=
    fun c hc k => List.length_pos_iff.mpr fun h0 => nil_notMem_zetaCodeExample (h0 ▸ hc k)
  have hget : ∀ c : ωSequence (List (Fin 3)), (hc : ∀ k, c k ∈ zetaCodeExample) →
      ∀ n r, (hr : r < (c n).length) → c.flatten (c.cumLen n + r) = (c n)[r] :=
    fun c hc n r hr => flatten_get_add c hr (hpos c hc)
  by_cases h2 : ∀ P, ∃ p ≥ P, ls.flatten p = 2
  · have hcut : ∀ c : ωSequence (List (Fin 3)), (∀ k, c k ∈ zetaCodeExample) →
        ∀ p, c.flatten p = 2 → ∃ n, c.cumLen n = p := by
      intro c hc p hp
      obtain ⟨n, r, hr, rfl⟩ := exists_cumLen_add_eq (hpos c hc) p
      rw [hget c hc n r hr] at hp
      exact ⟨n, by rw [eq_zero_of_getElem_eq_two (hc n) hr hp, add_zero]⟩
    obtain ⟨p, hp, hp2⟩ := h2 (ls.cumLen N)
    obtain ⟨n, hn⟩ := hcut ls hls p hp2
    obtain ⟨n', hn'⟩ := hcut ls' hls' p (hflat ▸ hp2)
    exact ⟨n, (cumLen_strictMono (hpos ls hls)).le_iff_le.mp (hn ▸ hp), n', hn.trans hn'.symm⟩
  push Not at h2
  obtain ⟨P, hP⟩ := h2
  -- After `P` codewords, every codeword is `010`.
  have hper : ∀ c : ωSequence (List (Fin 3)), (∀ k, c k ∈ zetaCodeExample) →
      c.flatten = ls.flatten → (∀ m, c.cumLen (P + m) = c.cumLen P + 3 * m) ∧
        ∀ x, c.flatten (c.cumLen P + x) = 1 ↔ x % 3 = 1 := by
    intro c hc hcs
    have h010 : ∀ n ≥ P, c n = [0, 1, 0] := fun n hn =>
      eq_of_getElem_zero_ne_two (hc n) (hpos c hc n) (by
        rw [← hget c hc n 0 (hpos c hc n), add_zero, hcs]
        exact hP _ (hn.trans ((cumLen_strictMono (hpos c hc)).id_le n)))
    have hlen : ∀ m, c.cumLen (P + m) = c.cumLen P + 3 * m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [← add_assoc, cumLen_succ, ih, h010 _ (by omega)]
        simp only [List.length_cons, List.length_nil]
        omega
    refine ⟨hlen, fun x => ?_⟩
    have hx := hget c hc (P + x / 3) (x % 3) (by rw [h010 _ (by omega)]; simp; omega)
    rw [hlen, add_assoc, show 3 * (x / 3) + x % 3 = x by omega] at hx
    rw [hx]
    obtain h | h | h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    all_goals simp [h010 _ (show P ≤ P + x / 3 by omega), h]
  obtain ⟨hlen, h1⟩ := hper ls hls rfl
  obtain ⟨hlen', h1'⟩ := hper ls' hls' hflat.symm
  set c := ls.cumLen P
  set c' := ls'.cumLen P
  have key : ∀ j, (c' + 1 + j) % 3 = 1 ↔ (c + 1 + j) % 3 = 1 := fun j => by
    rw [← h1, ← h1', hflat, show c + (c' + 1 + j) = c' + (c + 1 + j) by omega]
  have := key 0
  have := key 1
  have := key 2
  refine ⟨P + (N + c'), by omega, P + (c + 3 * (N + c') - c') / 3, ?_⟩
  rw [hlen, hlen']
  omega

/-- **[JurgensenKonstantinidis1997, proof of Theorem 4.6, p. 540]** `{010, 20} ∪ 2(001)*` is a
ζ-code. (The source states this without proof.) It is an ω-code and a (−ω)-code; if a
bi-infinite word over it contains the letter `2`, every factorization has a cut point there,
and otherwise every factorization is `⋯(010)(010)(010)⋯`. -/
theorem isZetaCode_zetaCodeExample : IsZetaCode zetaCodeExample := by
  set K := zetaCodeExample
  have hne : ∀ ψ : ℤ → List (Fin 3), (∀ i, ψ i ∈ K) → ∀ i, ψ i ≠ [] :=
    fun ψ hψ i h0 => nil_notMem_zetaCodeExample (h0 ▸ hψ i)
  refine ⟨nil_notMem_zetaCodeExample, fun y φ hφ φ' hφ' => ?_⟩
  by_cases h2 : ∃ q, y q = 2
  · obtain ⟨q, hq⟩ := h2
    -- Every factorization has a cut point at the position `q` of the letter `2`.
    have hcut : ∀ ψ ∈ zetaFactorizations K y, ∃ p : ℤ,
        zetaFlatten (fun i => ψ (p + i)) = fun i => y (q + i) := by
      rintro ψ ⟨hψ, j, hj⟩
      obtain ⟨p, r, hr, hp⟩ := exists_shift_of_position (hne ψ hψ) (q - j)
      have hy : ∀ i, zetaFlatten (fun i => ψ (p + i)) i = y (q - r + i) := fun i => by
        rw [hp, hj]
        congr 1
        omega
      have hr0 : r = 0 := by
        have := hy r
        rw [zetaFlatten_natCast (φ := fun i => ψ (p + i)) (fun i => hne ψ hψ _)
          (by simpa using hr)] at this
        simp only [add_zero, sub_add_cancel, hq] at this
        exact eq_zero_of_getElem_eq_two (hψ p) hr this
      exact ⟨p, funext fun i => by rw [hy, hr0]; simp⟩
    obtain ⟨p, hp⟩ := hcut φ hφ
    obtain ⟨p', hp'⟩ := hcut φ' hφ'
    exact exists_shift_eq_of_zetaFlatten_eq isOmegaCode_zetaCodeExample
      isNegOmegaCode_zetaCodeExample hφ.1 hφ'.1 (hp.trans hp'.symm)
  · push Not at h2
    have hconst : ∀ ψ ∈ zetaFactorizations K y, ∀ i, ψ i = [0, 1, 0] := by
      rintro ψ ⟨hψ, j, hj⟩ i
      obtain ⟨c, hc⟩ := exists_position_of_shift (hne ψ hψ) i
      refine eq_of_getElem_zero_ne_two (hψ i) (List.length_pos_iff.mpr (hne ψ hψ i)) ?_
      have := (zetaFlatten_natCast (φ := fun k => ψ (i + k)) (fun k => hne ψ hψ _) (m := 0)
        (by simpa using List.length_pos_iff.mpr (hne ψ hψ i))).symm.trans ((hc 0).trans (hj _))
      simp only [add_zero] at this
      rw [this]
      exact h2 _
    exact ⟨0, fun i => by rw [hconst φ hφ, hconst φ' hφ']⟩

/-! ### ζ-codes are precircular -/

omit [Inhabited α] in
private theorem getD_emod_mem {K : Language α} {L : List (List α)} (hL0 : L ≠ [])
    (hL : ∀ z ∈ L, z ∈ K) (i : ℤ) : L.getD (i % L.length).toNat [] ∈ K := by
  have hpos : (0 : ℤ) < L.length := by simpa using List.length_pos_iff.mpr hL0
  have := Int.emod_lt_of_pos i hpos
  have := Int.emod_nonneg i hpos.ne'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact hL _ (List.getElem_mem _)

omit [Inhabited α] in
/-- The first `|L|` words of the periodic sequence `L L L ⋯` form `L`. -/
private theorem take_periodic (L : List (List α)) :
    (⟨fun k : ℕ => L.getD (((k : ℤ) % L.length).toNat) []⟩ : ωSequence (List α)).take
      L.length = L := by
  refine List.ext_getElem (length_take _ _) fun k _ h2 => ?_
  rw [take_get]
  change L.getD (((k : ℤ) % L.length).toNat) [] = _
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2, Option.getD_some]

omit [Inhabited α] in
/-- Reading a rotation of a word periodically is reading the word periodically from a later
position. -/
private theorem getD_rotate_emod {β : Type*} (L : List β) (j : ℕ) (d : β) (i : ℤ) :
    (L.rotate j).getD ((i % L.length).toNat) d = L.getD (((j + i) % L.length).toNat) d := by
  by_cases hL : L = []
  · simp [hL]
  have hpos : (0 : ℤ) < L.length := by simpa using List.length_pos_iff.mpr hL
  have := Int.emod_lt_of_pos i hpos
  have := Int.emod_nonneg i hpos.ne'
  have := Int.emod_lt_of_pos (j + i) hpos
  have := Int.emod_nonneg (j + i) hpos.ne'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    List.getElem_rotate]
  congr 1
  have h : ((((i % L.length).toNat + j) % L.length : ℕ) : ℤ) =
      ((((j + i) % L.length).toNat : ℕ) : ℤ) := by
    push_cast [Int.toNat_of_nonneg (show 0 ≤ i % L.length by omega),
      Int.toNat_of_nonneg (show 0 ≤ (j + i) % L.length by omega)]
    rw [Int.emod_add_emod, add_comm]
  exact_mod_cast h

/-- The bi-infinite concatenation `⋯ L L L ⋯` of a nonempty list `L` of nonempty words, with the
first word of `L` at position `0`, is the periodic word `⋯ F F F ⋯` for `F` the concatenation of
`L`. -/
private theorem zetaFlatten_periodic {L : List (List α)} (hL : ∀ w ∈ L, w ≠ []) (hL0 : L ≠ [])
    (i : ℤ) : zetaFlatten (fun i => L.getD ((i % L.length).toNat) []) i =
      L.flatten.getD ((i % L.flatten.length).toNat) default := by
  set φ := fun i : ℤ => L.getD ((i % L.length).toNat) []
  have hφ : ∀ i, φ i ≠ [] := fun i => getD_emod_mem (K := {w | w ≠ []}) hL0 hL i
  have hcum : (⟨fun k : ℕ => φ k⟩ : ωSequence (List α)).cumLen L.length = L.flatten.length := by
    rw [← map_length_take_sum, take_periodic, List.length_flatten]
  set P := L.flatten.length
  have hP : (0 : ℤ) < P := by
    have := hcum ▸ (cumLen_strictMono (ls := ⟨fun k : ℕ => φ k⟩)
      fun k => List.length_pos_iff.mpr (hφ k)) (List.length_pos_iff.mpr hL0)
    simp only [cumLen_zero] at this
    omega
  have hper : ∀ m, zetaFlatten φ (P + m) = zetaFlatten φ m := fun m => by
    have := zetaFlatten_natCast_add hφ L.length m
    rw [hcum] at this
    rw [← this]
    congr 1
    funext k
    simp only [φ, Int.add_emod_left]
  have hF : L.flatten = (⟨fun k : ℕ => φ k⟩ : ωSequence (List α)).flatten.take P := by
    rw [← hcum, ← flatten_take fun k => List.length_pos_iff.mpr (hφ k)]
    exact congrArg List.flatten (take_periodic L).symm
  have hbase : ∀ m : ℕ, m < P → zetaFlatten φ m = L.flatten.getD m default := fun m hm => by
    change (⟨fun k : ℕ => φ k⟩ : ωSequence (List α)).flatten m = _
    rw [List.getD_eq_getElem?_getD, hF, getElem?_take hm]
    rfl
  have hk : ∀ x : ℤ, ∀ k : ℤ, zetaFlatten φ (x + P * k) = zetaFlatten φ x := fun x k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [← ih, ← hper (x + P * k), Int.mul_add, Int.mul_one]
      generalize (P : ℤ) * k = z
      congr 1
      omega
    | pred k ih =>
      rw [← ih, ← hper (x + P * (-k - 1)), Int.mul_sub, Int.mul_one]
      generalize (P : ℤ) * -k = z
      congr 1
      omega
  have h0 := Int.emod_nonneg i hP.ne'
  have h1 := Int.emod_lt_of_pos i hP
  conv_lhs => rw [← Int.emod_add_mul_ediv i P]
  rw [hk]
  have := hbase (i % P).toNat (by omega)
  rwa [Int.toNat_of_nonneg h0] at this

/-- **[JurgensenKonstantinidis1997, Theorem 7.1, `𝒦_ζ ⊆ 𝓛_precirc`]** Every ζ-code is
precircular. (The source cites [21] for this.) If `u₀ ⋯ u_{n-1} = s v₁ ⋯ v_{m-1} t` with
`t s = v₀`, the periodic bi-infinite sequences `⋯ u₀ ⋯ u_{n-1} u₀ ⋯` and `⋯ v₀ ⋯ v_{m-1} v₀ ⋯`
are factorizations of the same bi-infinite word `⋯ (s v₁ ⋯ v_{m-1} t)(s v₁ ⋯ v_{m-1} t) ⋯`, so
they differ by a shift. The first `n` and the first `m` words of the shifted sequence then have
the same total length, so `n = m`, and the shift is a rotation. -/
theorem IsZetaCode.isPrecircularCode {K : Language α} (h : IsZetaCode K) :
    IsPrecircularCode K := by
  intro U v₀ V hU0 hU hv₀ hV s t hts hflat
  have hne : ∀ L : List (List α), (∀ z ∈ L, z ∈ K) → ∀ w ∈ L, w ≠ [] :=
    fun L hL w hw h0 => h.1 (h0 ▸ hL w hw)
  set W := v₀ :: V
  have hW : ∀ z ∈ W, z ∈ K := List.forall_mem_cons.2 ⟨hv₀, hV⟩
  have hrot : W.flatten = U.flatten.rotate (s ++ V.flatten).length := by
    rw [hflat, List.rotate_append_length_eq, List.flatten_cons, ← hts, List.append_assoc]
  obtain ⟨k, hk⟩ := h.2 (zetaFlatten fun i => U.getD ((i % U.length).toNat) [])
    (fun i => U.getD ((i % U.length).toNat) []) ⟨fun i => getD_emod_mem hU0 hU i, 0,
      fun i => by rw [zero_add]⟩
    (fun i => W.getD ((i % W.length).toNat) []) ⟨fun i => getD_emod_mem (List.cons_ne_nil _ _) hW i,
      (s ++ V.flatten).length, fun i => by
        rw [zetaFlatten_periodic (hne W hW) (List.cons_ne_nil _ _),
          zetaFlatten_periodic (hne U hU) hU0, hrot, List.length_rotate, getD_rotate_emod]⟩
  -- The sequence `u₀ u₁ ⋯` is `W` rotated by `r`, repeated.
  set r := (k % W.length).toNat
  have hpos : (0 : ℤ) < W.length := by simp [W]
  have hseq : (⟨fun i : ℕ => U.getD (((i : ℤ) % U.length).toNat) []⟩ : ωSequence (List α)) =
      ⟨fun i : ℕ => (W.rotate r).getD (((i : ℤ) % (W.rotate r).length).toNat) []⟩ := by
    congr 1
    funext i
    rw [hk, List.length_rotate, getD_rotate_emod]
    congr 2
    have h0 := Int.emod_nonneg k hpos.ne'
    rw [Int.toNat_of_nonneg h0, Int.emod_add_emod]
  have hpos' : ∀ i, 0 < ((⟨fun i : ℕ => U.getD (((i : ℤ) % U.length).toNat) []⟩ :
      ωSequence (List α)) i).length :=
    fun i => List.length_pos_iff.mpr (getD_emod_mem (K := {w | w ≠ []}) hU0 (hne U hU) i)
  have hcU := map_length_take_sum (ls := ⟨fun i : ℕ => U.getD (((i : ℤ) % U.length).toNat) []⟩)
    U.length
  have hcW := map_length_take_sum (ls := ⟨fun i : ℕ => U.getD (((i : ℤ) % U.length).toNat) []⟩)
    W.length
  rw [take_periodic, ← List.length_flatten] at hcU
  rw [hseq, ← List.length_rotate W r, take_periodic, ← List.length_flatten, ← hseq,
    List.length_rotate] at hcW
  have hlen : U.length = W.length := (cumLen_strictMono hpos').injective (by
    rw [← hcU, ← hcW, List.length_flatten, List.length_flatten, List.map_rotate,
      List.sum_rotate, ← List.length_flatten, ← List.length_flatten, hrot, List.length_rotate])
  have hUW := take_periodic U
  rw [hseq, hlen, ← List.length_rotate W r, take_periodic] at hUW
  exact (show W ~r U from ⟨r, hUW⟩).symm

/-! ### Theorem 4.6 and Theorem 7.1: properness and incomparabilities -/

/-- **[JurgensenKonstantinidis1997, proof of Theorem 4.6, p. 540]** `{010, 20} ∪ 2(001)*` is not
uniformly synchronous, since uniformly synchronous codes are right decodable (Theorem 4.4). -/
theorem not_isUniformlySynchronous_zetaCodeExample (d : ℕ) :
    ¬IsUniformlySynchronous zetaCodeExample d := fun h =>
  not_hasDecipheringDelay_zetaCodeExample d
    (h.hasDecipheringDelay isUniquelyDecodable_zetaCodeExample)

/-- **[JurgensenKonstantinidis1997, Theorem 4.6, `𝓛_unif-synch ⊊ 𝒦_ζ`]** The inclusion of the
uniformly synchronous codes in the ζ-codes (`IsUniformlySynchronous.isZetaCode`) is proper:
`{010, 20} ∪ 2(001)*` is a ζ-code that is not uniformly synchronous for any delay. -/
theorem exists_isZetaCode_not_isUniformlySynchronous :
    ∃ K : Language (Fin 3), IsZetaCode K ∧ ∀ d, ¬IsUniformlySynchronous K d :=
  ⟨zetaCodeExample, isZetaCode_zetaCodeExample, not_isUniformlySynchronous_zetaCodeExample⟩

/-- **[JurgensenKonstantinidis1997, Theorem 7.1, proof, pp. 559–560]** The edges of Fig. 7.1 at
`𝒦_ζ` other than `𝒦_ζ ⊊ 𝒦_ω`, `𝒦_ζ ⊊ 𝒦_−ω` (Proposition 3.1) and `𝓛_unif-synch ⊊ 𝒦_ζ`
(Theorem 4.6):

* `𝒦_ζ ⊊ 𝓛_precirc` (inclusion: `IsZetaCode.isPrecircularCode`): `K₂ = {0, 01, 11}` is
  precircular but not an ω-code, hence not a ζ-code. (The source cites [21] for the properness
  and gives no witness; deriving it from `K₂ ∈ 𝓛_precirc \ 𝒦_ω` (p. 559) is our own step.)
* `𝒦_ζ` and `𝓛_circular` are incomparable: `K₀ = {00}` is a ζ-code but not circular, and
  `K₄ = {01} ∪ {01ⁿ01ⁿ⁺¹ | n ≥ 1}` is circular but not an ω-code, hence not a ζ-code.
* `𝒦_ζ` is incomparable with `𝓛_rdecodable` and with `𝓛_ldecodable`: `K₁ = {01, 10}` is right
  and left decodable with delay `0` but not a ζ-code, `{010, 20} ∪ 2(001)*` is a ζ-code that is
  not right decodable, and its reversal `{010, 02} ∪ (100)*2` is a ζ-code that is not left
  decodable.

The source states on p. 560 that `{010, 20} ∪ 2(001)*` "is in `𝓛_rdecodable`, but not in
`𝒦_ζ`"; this contradicts its proof of Theorem 4.6 (p. 540), which shows the opposite, and the
opposite is what is proved here. With it, the incomparabilities follow as the source intends. -/
theorem isZetaCode_incomparable :
    (∃ K : Language Bool, IsPrecircularCode K ∧ ¬IsZetaCode K) ∧
    (∃ K : Language Bool, IsZetaCode K ∧ ¬IsCircularCode K) ∧
    (∃ K : Language Bool, IsCircularCode K ∧ [] ∉ K ∧ ¬IsZetaCode K) ∧
    (∃ K : Language Bool,
      [] ∉ K ∧ HasDecipheringDelay K 0 ∧ HasDecipheringDelay K.reverse 0 ∧ ¬IsZetaCode K) ∧
    (∃ K : Language (Fin 3), IsZetaCode K ∧ ∀ d, ¬HasDecipheringDelay K d) ∧
    ∃ K : Language (Fin 3), IsZetaCode K ∧ ∀ d, ¬HasDecipheringDelay K.reverse d := by
  obtain ⟨K₁, hb, hω, -, hK₁⟩ := exists_isBiprefix_not_isZetaCode
  refine ⟨⟨omegaCodeExample, isPrecircularCode_omegaCodeExample,
      fun h => not_isOmegaCode_omegaCodeExample h.isOmegaCode⟩,
    ⟨({[false, false]} : Set (List Bool)), ⟨by simp, fun y φ hφ φ' hφ' => ⟨0, fun i => by
      rw [Set.mem_singleton_iff.mp (hφ.1 i), Set.mem_singleton_iff.mp (hφ'.1 (0 + i))]⟩⟩,
      not_isCircularCode_zeroZero⟩,
    ⟨circularCodeExample, isCircularCode_circularCodeExample, nil_notMem_circularCodeExample,
      fun h => not_isOmegaCode_circularCodeExample h.isOmegaCode⟩,
    ⟨K₁, hω.1, hasDecipheringDelay_zero_iff.mpr hb.1,
      hasDecipheringDelay_zero_iff.mpr ((isSuffixFree_iff_isPrefixFree_reverse _).mp hb.2), hK₁⟩,
    ⟨zetaCodeExample, isZetaCode_zetaCodeExample, not_hasDecipheringDelay_zetaCodeExample⟩,
    Language.reverse zetaCodeExample, isZetaCode_zetaCodeExample.reverse, fun d => ?_⟩
  rw [Language.reverse_reverse]
  exact not_hasDecipheringDelay_zetaCodeExample d

/-- **[JurgensenKonstantinidis1997, Theorem 7.1, proof, p. 558]** The inclusions
`𝓛_unif-synch ⊆ 𝓛_rdecodable`, `𝓛_unif-synch ⊆ 𝓛_ldecodable` and `𝓛_unif-synch ⊆ 𝓛_circular`
(`IsUniformlySynchronous.hasDecipheringDelay`, its dual, and
`IsUniformlySynchronous.isCircularCode`) are proper. (The source cites [4] for this.) By
Theorem 4.6 a code that is not a ζ-code is not uniformly synchronous: `K₁ = {01, 10}` is right
and left decodable with delay `0`, and `K₄ = {01} ∪ {01ⁿ01ⁿ⁺¹ | n ≥ 1}` is circular. -/
theorem exists_not_isUniformlySynchronous :
    (∃ K : Language Bool, [] ∉ K ∧ HasDecipheringDelay K 0 ∧ HasDecipheringDelay K.reverse 0 ∧
      ∀ d, ¬IsUniformlySynchronous K d) ∧
    ∃ K : Language Bool, IsCircularCode K ∧ [] ∉ K ∧ ∀ d, ¬IsUniformlySynchronous K d := by
  obtain ⟨K₁, hb, hω, -, hK₁⟩ := exists_isBiprefix_not_isZetaCode
  exact ⟨⟨K₁, hω.1, hasDecipheringDelay_zero_iff.mpr hb.1,
      hasDecipheringDelay_zero_iff.mpr ((isSuffixFree_iff_isPrefixFree_reverse _).mp hb.2),
      fun d h => hK₁ (h.isZetaCode hω.isUniquelyDecodable)⟩,
    circularCodeExample, isCircularCode_circularCodeExample, nil_notMem_circularCodeExample,
    fun d h => not_isOmegaCode_circularCodeExample (h.isZetaCode
      (isCircularCode_circularCodeExample.isUniquelyDecodable
        nil_notMem_circularCodeExample)).isOmegaCode⟩

/-- **[JurgensenKonstantinidis1997, Theorem 7.1, proof, p. 558]** The inclusions
`𝓛_rdecodable ⊆ 𝒦_ω` (`HasDecipheringDelay.isOmegaCode`) and `𝓛_ldecodable ⊆ 𝒦_−ω`
(`isNegOmegaCode_of_hasDecipheringDelay_reverse`) are proper. (The source cites [128] for this.)
The code `{010, 20} ∪ 2(001)*` of Theorem 4.6 is a ζ-code, hence an ω-code, but not right
decodable, and its reversal is a ζ-code, hence a (−ω)-code, but not left decodable. -/
theorem exists_isOmegaCode_not_hasDecipheringDelay :
    (∃ K : Language (Fin 3), IsOmegaCode K ∧ ∀ d, ¬HasDecipheringDelay K d) ∧
    ∃ K : Language (Fin 3), IsNegOmegaCode K ∧ ∀ d, ¬HasDecipheringDelay K.reverse d := by
  refine ⟨⟨zetaCodeExample, isZetaCode_zetaCodeExample.isOmegaCode,
    not_hasDecipheringDelay_zetaCodeExample⟩, Language.reverse zetaCodeExample,
    isZetaCode_zetaCodeExample.reverse.isNegOmegaCode, fun d => ?_⟩
  rw [Language.reverse_reverse]
  exact not_hasDecipheringDelay_zetaCodeExample d

end Cslib.Language
