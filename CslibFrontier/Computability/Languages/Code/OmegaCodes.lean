/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Hierarchy
public import Cslib.Foundations.Data.OmegaSequence.Flatten
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.KonigLemma
import Mathlib.Basic.Finite.Prod

/-!
# ω-codes

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §3, Definitions 3.4 and 3.5] call a
language `K` of nonempty words an *ω-code* if every right-infinite word has at most one
factorization into words of `K`. This file formalizes ω-codes with Cslib's `ωSequence.flatten`
and proves:

* Proposition 3.1, `𝒦_ω ⊆ 𝒦_*`: every ω-code is a code (`IsOmegaCode.isUniquelyDecodable`). Two
  different factorizations of a finite word, followed by the same infinite repetition of a
  codeword, would give two factorizations of an infinite word.
* Every prefix code of nonempty words is an ω-code (`IsPrefixFree.isOmegaCode`, stated on
  p. 550; it is the delay-`0` case of Theorem 4.5), and hence so is every block code
  (Example 3.1(2)).
* Example 3.1(4): `{0, 01, 11}` is a code but not an ω-code, since
  `0 (11)^ω = 01 (11)^ω`; so the inclusion `𝒦_ω ⊆ 𝒦_*` is proper.
* Example 3.1(3): `{101, 01}` is an ω-code and a (−ω)-code.
* Theorem 4.5: a finite language of nonempty words has finite deciphering delay
  (`HasDecipheringDelay`, Definition 4.4 for the noiseless channel) if and only if it is an
  ω-code (`exists_hasDecipheringDelay_iff_isOmegaCode`). The forward direction holds for all
  languages (`HasDecipheringDelay.isOmegaCode`); the converse uses Kőnig's lemma to combine
  arbitrarily long ambiguous prefixes into two factorizations of one infinite word. The
  languages with delay `0` are the prefix codes.
* (−ω)-codes (`IsNegOmegaCode`), via reversal: every (−ω)-code is a code, suffix codes are
  (−ω)-codes, and by Example 3.1(4) the classes of ω-codes and (−ω)-codes are incomparable.
* Theorem 5.1 for η = ω: a letter-to-word encoding is injective on infinite words if and only if
  it is injective on letters and its image is an ω-code (`injective_flatten_map_iff`).
* Theorem 3.1: for a language `K` of nonempty words, with `factorizations K s` the set of
  factorizations of an infinite word `s` over `K`, the following are equivalent: (a) `K` is a
  code; (b) for every `u ∈ K⁺`, `u^ω` has at most one factorization
  (`isUniquelyDecodable_iff_forall_subsingleton_factorizations`); (c) for every nonempty `u`,
  `u^ω` has finitely many factorizations (`isUniquelyDecodable_iff_forall_finite_factorizations`);
  (d) every `x v^ω` with `v` nonempty has finitely many factorizations
  (`isUniquelyDecodable_iff_forall_finite_factorizations_append`). The key step, (a) ⇒ (b), uses
  that among any `|u| + 1` consecutive cut points of a factorization of `u^ω` two have the same
  residue modulo `|u|`; unique decodability turns this into `P ++ B = U^t ++ P` for the
  factorization prefix `P`, so `P` is a prefix of the periodic factorization. For (a) ⇒ (d),
  every factorization of `x v^ω` continues, from some cut point, with the unique factorization of
  a periodic word, and is determined by the residues of that cut point. Conversely, two different
  factorizations `L₁ ≠ L₂` of a word `w` give the infinitely many factorizations `L₁ⁿ L₂ L₁^ω` of
  `w^ω`.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory Cslib.ωSequence

variable {α : Type*} [Inhabited α]

/-- `K` is an *ω-code* [JurgensenKonstantinidis1997, Definitions 3.4, 3.5]: it does not contain
the empty word, and an infinite word has at most one factorization into words of `K`. -/
def IsOmegaCode (K : Set (List α)) : Prop :=
  [] ∉ K ∧ ∀ ls ls' : ωSequence (List α), (∀ k, ls k ∈ K) → (∀ k, ls' k ∈ K) →
    ls.flatten = ls'.flatten → ls = ls'

omit [Inhabited α] in
private theorem take_const (v : List α) (m : ℕ) :
    (ωSequence.const v).take m = List.replicate m v :=
  List.ext_getElem (by simp) fun i _ _ => by simp [get_const]

omit [Inhabited α] in
private theorem mem_of_mem_take {K : Set (List α)} {ls : ωSequence (List α)}
    (hls : ∀ k, ls k ∈ K) (n : ℕ) : ∀ w ∈ ls.take n, w ∈ K := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  rw [take_get]
  exact hls i

omit [Inhabited α] in
private theorem length_pos_of_forall_mem {K : Set (List α)} (hK : [] ∉ K)
    {ls : ωSequence (List α)} (hls : ∀ k, ls k ∈ K) (k : ℕ) : 0 < (ls k).length :=
  List.length_pos_iff.mpr fun h0 => hK (h0 ▸ hls k)

omit [Inhabited α] in
private theorem flatten_ne_nil_of_mem {K : Set (List α)} (hK : [] ∉ K) {L : List (List α)}
    (hL : L ≠ []) (hLK : ∀ w ∈ L, w ∈ K) : L.flatten ≠ [] := by
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil L hL
  exact fun h0 => hK (List.flatten_eq_nil_iff.mp h0 w hw ▸ hLK w hw)

omit [Inhabited α] in
private theorem le_length_flatten_take {K : Set (List α)} (hK : [] ∉ K) {ls : ωSequence (List α)}
    (hls : ∀ k, ls k ∈ K) (n : ℕ) : n ≤ (ls.take n).flatten.length := by
  simpa [List.length_flatten] using List.length_le_sum_of_one_le ((ls.take n).map List.length) (by
    simp only [List.mem_map]
    rintro _ ⟨w, hw, rfl⟩
    exact List.length_pos_iff.mpr fun h0 => hK (h0 ▸ mem_of_mem_take hls n w hw))

private theorem flatten_append {L : List (List α)} {s : ωSequence (List α)}
    (hs : ∀ k, 0 < (s k).length) (hL : ∀ w ∈ L, w ≠ []) :
    (L ++ω s).flatten = L.flatten ++ω s.flatten := by
  have hpos : ∀ k, 0 < ((L ++ω s) k).length := by
    intro k
    rcases lt_or_ge k L.length with hk | hk
    · rw [get_append_left _ _ _ hk]
      exact List.length_pos_iff.mpr (hL _ (List.getElem_mem hk))
    · rw [get_append_right' hk]
      exact hs _
  rw [← append_flatten hpos L.length, take_append_of_le_length (h := le_rfl), List.take_length,
    drop_append_ωSequence]

private theorem flatten_append_const {L : List (List α)} {v : List α} (hv : v ≠ [])
    (hL : ∀ w ∈ L, w ≠ []) :
    (L ++ω ωSequence.const v).flatten = L.flatten ++ω (ωSequence.const v).flatten :=
  flatten_append (fun k => by simpa [get_const] using List.length_pos_iff.mpr hv) hL

omit [Inhabited α] in
private theorem forall_mem_append {K : Set (List α)} {L : List (List α)} {s : ωSequence (List α)}
    (hL : ∀ w ∈ L, w ∈ K) (hs : ∀ k, s k ∈ K) : ∀ k, (L ++ω s) k ∈ K := by
  intro k
  rcases lt_or_ge k L.length with hk | hk
  · rw [get_append_left _ _ _ hk]
    exact hL _ (List.getElem_mem hk)
  · rw [get_append_right' hk]
    exact hs _

/-- **[JurgensenKonstantinidis1997, Proposition 3.1]** Every ω-code is a code. -/
theorem IsOmegaCode.isUniquelyDecodable {K : Set (List α)} (h : IsOmegaCode K) :
    IsUniquelyDecodable K := by
  intro L₁ L₂ h₁ h₂ hflat
  rcases K.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · cases L₁ with
    | nil => cases L₂ with
      | nil => rfl
      | cons w _ => exact absurd (h₂ w List.mem_cons_self) (Set.notMem_empty w)
    | cons w _ => exact absurd (h₁ w List.mem_cons_self) (Set.notMem_empty w)
  have hv0 : v ≠ [] := fun h0 => h.1 (h0 ▸ hv)
  have hne : ∀ L : List (List α), (∀ w ∈ L, w ∈ K) → ∀ w ∈ L, w ≠ [] :=
    fun L hL w hw h0 => h.1 (h0 ▸ hL w hw)
  have hseq := h.2 _ _ (forall_mem_append h₁ (fun _ => hv))
    (forall_mem_append h₂ (fun _ => hv)) (by
    rw [flatten_append_const hv0 (hne L₁ h₁), flatten_append_const hv0 (hne L₂ h₂), hflat])
  -- Compare the first `|L₁| + |L₂|` entries of the two sequences.
  have htake := congrArg (·.take (L₁.length + L₂.length)) hseq
  rw [← append_take, Nat.add_comm, ← append_take, take_const, take_const] at htake
  have hlen := congrArg (fun L : List (List α) => L.flatten.length) htake
  simp only [List.flatten_append, List.length_append, hflat, List.length_flatten,
    List.map_replicate, List.sum_replicate, smul_eq_mul] at hlen
  have hv' : 0 < v.length := List.length_pos_iff.mpr hv0
  have hl : L₂.length = L₁.length := Nat.eq_of_mul_eq_mul_right hv' (by omega)
  exact List.append_inj_left htake (by simp [hl])

omit [Inhabited α] in
private theorem prefix_of_append_eq {x y : List α} {a b : ωSequence α} (hxy : x ++ω a = y ++ω b)
    (hle : x.length ≤ y.length) : x <+: y := by
  have := congrArg (·.take x.length) hxy
  simp only [take_append_of_le_length (h := le_rfl), List.take_length,
    take_append_of_le_length (h := hle)] at this
  exact this ▸ List.take_prefix _ _

/-! ### Theorem 3.1: codes and periodic infinite words -/

/-- `l^ω` is a fixed point of `l ++ω ·`. -/
private theorem flatten_const_eq_append {l : List α} (hl : l ≠ []) :
    (ωSequence.const l).flatten = l ++ω (ωSequence.const l).flatten := by
  have hpos : ∀ k, 0 < ((ωSequence.const l) k).length := fun k => by
    simpa [get_const] using List.length_pos_iff.mpr hl
  conv_lhs => rw [← cons_flatten hpos]
  simp [head, get_const, tail_const]

/-- The only fixed point of `l ++ω ·`, for a nonempty `l`, is `l^ω`. -/
private theorem eq_flatten_const_of_eq_append {l : List α} (hl : l ≠ []) {s : ωSequence α}
    (hs : s = l ++ω s) : s = (ωSequence.const l).flatten := by
  have ht := flatten_const_eq_append hl
  refine ωSequence.ext fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [hs, ht]
    rcases lt_or_ge n l.length with h | h
    · rw [get_append_left _ _ _ h, get_append_left _ _ _ h]
    · rw [get_append_right' h, get_append_right' h]
      exact ih _ (by have := List.length_pos_iff.mpr hl; omega)

omit [Inhabited α] in
private theorem eq_replicate_append_of_eq_append {l : List α} {s : ωSequence α}
    (hs : s = l ++ω s) (t : ℕ) : s = (List.replicate t l).flatten ++ω s := by
  induction t with
  | zero => rfl
  | succ t ih => rw [List.replicate_succ, List.flatten_cons, append_append_ωSequence, ← ih, ← hs]

omit [Inhabited α] in
/-- A list `P` with `P ++ B = Z ++ P` is a prefix of a power of `Z`. -/
private theorem prefix_replicate_of_append_eq {Z : List α} :
    ∀ (n : ℕ) {P B : List α}, P ++ B = Z ++ P → P.length ≤ n * Z.length →
      P <+: (List.replicate n Z).flatten
  | 0, P, _, _, hle => by simp_all
  | n + 1, P, B, h, hle => by
    rw [List.replicate_succ, List.flatten_cons]
    have hP : P <+: Z ++ P := h ▸ List.prefix_append P B
    rcases le_total P.length Z.length with h' | h'
    · exact (List.prefix_of_prefix_length_le hP (List.prefix_append Z P) h').trans
        (List.prefix_append _ _)
    · obtain ⟨P', rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append Z P) hP h'
      refine (List.prefix_append_right_inj _).mpr (prefix_replicate_of_append_eq n (B := B)
        (by simpa using h) ?_)
      simp only [List.length_append, Nat.succ_mul] at hle
      omega

/-- The factorizations of an infinite word `s` over `K`: the ω-sequences of words of `K` whose
concatenation is `s`. -/
def factorizations (K : Set (List α)) (s : ωSequence α) : Set (ωSequence (List α)) :=
  {ls | (∀ k, ls k ∈ K) ∧ ls.flatten = s}

/-- Cutting a factorization of `s` after `j` codewords leaves a factorization of the
corresponding suffix of `s`. -/
private theorem flatten_drop_eq_drop {K : Set (List α)} (hK : [] ∉ K) {s : ωSequence α}
    {ls : ωSequence (List α)} (hls : ls ∈ factorizations K s) (j : ℕ) :
    (ls.drop j).flatten = s.drop (ls.take j).flatten.length := by
  simpa only [hls.2, List.length_flatten, map_length_take_sum] using
    flatten_drop (length_pos_of_forall_mem hK hls.1) j

private theorem flatten_take_eq_take {K : Set (List α)} (hK : [] ∉ K) {s : ωSequence α}
    {ls : ωSequence (List α)} (hls : ls ∈ factorizations K s) (j : ℕ) :
    (ls.take j).flatten = s.take (ls.take j).flatten.length := by
  simpa only [hls.2, List.length_flatten, map_length_take_sum] using
    flatten_take (length_pos_of_forall_mem hK hls.1) j

omit [Inhabited α] in
/-- Among the cut points after `N, …, N + m` codewords of `ls`, two have the same residue modulo
`m > 0`: some nonempty block of consecutive codewords, starting after `j ≥ N` codewords, has total
length divisible by `m`. -/
private theorem exists_dvd_length_flatten_drop_take (ls : ωSequence (List α)) (N : ℕ) {m : ℕ}
    (hm : 0 < m) : ∃ j ≥ N, ∃ d, 0 < d ∧ m ∣ ((ls.drop j).take d).flatten.length := by
  let r : Fin (m + 1) → Fin m := fun i => ⟨(ls.take (N + i)).flatten.length % m, Nat.mod_lt _ hm⟩
  obtain ⟨i, i', hii', hr⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp)
  wlog hlt : i < i' generalizing i i'
  · exact this i' i hii'.symm hr.symm (lt_of_le_of_ne (not_lt.mp hlt) hii'.symm)
  have hmod : (ls.take (N + i)).flatten.length % m =
      (ls.take (N + i + (i' - i))).flatten.length % m := by
    rw [show N + i + (i' - i) = N + (i' : ℕ) by omega]
    exact congrArg Fin.val hr
  rw [take_add (N + i) (i' - i) ls, List.flatten_append, List.length_append] at hmod
  refine ⟨N + i, by omega, i' - i, by omega, Nat.dvd_of_mod_eq_zero ?_⟩
  simpa only [Nat.add_sub_cancel_left] using Nat.sub_mod_eq_zero_of_mod_eq hmod.symm

/-- Over a code, if the `d` codewords after the first `j` codewords of a factorization of `u^ω`,
for `u = U.flatten` with `U` a nonempty list of codewords, have total length divisible by `|u|`,
then the first `j` codewords agree with the periodic factorization `U^ω`. -/
private theorem take_eq_of_dvd {K : Set (List α)} (h : IsUniquelyDecodable K)
    {U : List (List α)} (hU : U ≠ []) (hUK : ∀ w ∈ U, w ∈ K) {ls : ωSequence (List α)}
    (hls : ∀ k, ls k ∈ K) (hflat : ls.flatten = (ωSequence.const U.flatten).flatten)
    {j d : ℕ} (hd : 0 < d)
    (hdvd : U.flatten.length ∣ ((ls.drop j).take d).flatten.length) :
    ls.take j = (ωSequence.const U).flatten.take j := by
  set c := (ωSequence.const U).flatten
  set cf := (ωSequence.const U.flatten).flatten
  have hu := flatten_ne_nil_of_mem h.epsilon_notMem hU hUK
  have hmemTake := mem_of_mem_take hls
  have hT := flatten_take_eq_take h.epsilon_notMem (s := cf) ⟨hls, hflat⟩
  set P := ls.take j
  set B := (ls.drop j).take d
  have hPB : ls.take (j + d) = P ++ B := take_add _ _ _
  obtain ⟨t, ht⟩ := hdvd
  set Ut := (List.replicate t U).flatten
  have hUt : Ut.flatten = (List.replicate t U.flatten).flatten := by
    simp [Ut, List.flatten_flatten, List.map_replicate]
  have hlenUt : (List.replicate t U.flatten).flatten.length = U.flatten.length * t := by
    simp [List.length_flatten, List.map_replicate, Nat.mul_comm]
  have heq : P ++ B = Ut ++ P := by
    refine h _ _ (by rw [← hPB]; exact hmemTake _) ?_ ?_
    · intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨l, hl, hwl⟩ := List.mem_flatten.mp hw
        exact hUK w (List.eq_of_mem_replicate hl ▸ hwl)
      · exact hmemTake _ w hw
    · have hq : (ls.take (j + d)).flatten.length =
          (List.replicate t U.flatten).flatten.length + P.flatten.length := by
        rw [hPB, List.flatten_append, List.length_append, hlenUt]
        omega
      rw [← hPB, hT, hq, List.flatten_append, hUt,
        show P.flatten = cf.take P.flatten.length from hT _, append_take,
        ← eq_replicate_append_of_eq_append (flatten_const_eq_append hu), length_take]
  have hlenB : Ut.length = d := by
    have := congrArg List.length heq
    simp only [List.length_append, B, length_take] at this
    omega
  have hPlen : P.length = j := length_take _ _
  have hc : c = U ++ω c := flatten_const_eq_append hU
  have hR := eq_replicate_append_of_eq_append (eq_replicate_append_of_eq_append hc t) j
  have hpre := prefix_replicate_of_append_eq j heq (hPlen ▸ Nat.le_mul_of_pos_right _ (by omega))
  rw [List.prefix_iff_eq_take.mp hpre, hPlen, hR,
    take_append_of_le_length (h := hPlen ▸ hpre.length_le)]

/-- Over a code, the only factorization of `u^ω`, for `u = U.flatten` with `U` a nonempty list
of codewords, is the periodic one `U^ω`: among any `|u| + 1` consecutive cut points two have the
same residue modulo `|u|`. -/
private theorem eq_flatten_const {K : Set (List α)}
    (h : IsUniquelyDecodable K) {U : List (List α)} (hU : U ≠ [])
    (hUK : ∀ w ∈ U, w ∈ K) {ls : ωSequence (List α)} (hls : ∀ k, ls k ∈ K)
    (hflat : ls.flatten = (ωSequence.const U.flatten).flatten) :
    ls = (ωSequence.const U).flatten := by
  have hm := List.length_pos_iff.mpr (flatten_ne_nil_of_mem h.epsilon_notMem hU hUK)
  refine ωSequence.ext fun k => ?_
  obtain ⟨j, hj, d, hd, hdvd⟩ := exists_dvd_length_flatten_drop_take ls (k + 1) hm
  have := congrArg (fun l => l[k]?) (take_eq_of_dvd h hU hUK hls hflat hd hdvd)
  simp only [getElem?_take (show k < j by omega)] at this
  exact Option.some_inj.mp this

omit [Inhabited α] in
/-- Lists of codewords with the same concatenation, one a prefix of the other, are equal. -/
private theorem eq_of_append_eq_of_flatten_eq {K : Set (List α)} (hK : [] ∉ K)
    {A B : List (List α)} (hA : ∀ w ∈ A, w ∈ K) (hB : ∀ w ∈ B, w ∈ K)
    (hAB : A.flatten = B.flatten) {a b : ωSequence (List α)} (h : A ++ω a = B ++ω b) : A = B := by
  have key : ∀ {A B : List (List α)}, (∀ w ∈ B, w ∈ K) → A.flatten = B.flatten → A <+: B →
      A = B := by
    rintro A B hB hAB ⟨R, rfl⟩
    have hR : R.flatten = [] := by simpa using hAB
    rw [List.eq_nil_iff_forall_not_mem.mpr fun w hw => hK (List.flatten_eq_nil_iff.mp hR w hw ▸
      hB w (List.mem_append_right _ hw)), List.append_nil]
  rcases le_total A.length B.length with hle | hle
  · exact key hB hAB (prefix_of_append_eq h hle)
  · exact (key hA hAB.symm (prefix_of_append_eq h.symm hle)).symm

/-- If two different lists `L₁ ≠ L₂` of codewords have the same concatenation `w`, then the
words `L₁ⁿ L₂ L₁^ω` are pairwise different factorizations of `w^ω`. -/
private theorem injective_factorizations_of_ne {K : Set (List α)} (hK : [] ∉ K)
    {L₁ L₂ : List (List α)} (h₁ : ∀ w ∈ L₁, w ∈ K) (h₂ : ∀ w ∈ L₂, w ∈ K)
    (hflat : L₁.flatten = L₂.flatten) (hne : L₁ ≠ L₂) (hL : L₁ ≠ []) :
    Function.Injective (fun n => (List.replicate n L₁).flatten ++ω
        (L₂ ++ω (ωSequence.const L₁).flatten)) ∧
      ∀ n, (List.replicate n L₁).flatten ++ω (L₂ ++ω (ωSequence.const L₁).flatten) ∈
        factorizations K (ωSequence.const L₁.flatten).flatten := by
  set c := (ωSequence.const L₁).flatten
  have hnK : ∀ w ∈ K, w ≠ [] := fun w hw h0 => hK (h0 ▸ hw)
  have hc : c = L₁ ++ω c := flatten_const_eq_append hL
  have hcK : ∀ k, c k ∈ K := by
    have hpos : ∀ k, 0 < ((ωSequence.const L₁) k).length := fun k => by
      simpa [get_const] using List.length_pos_iff.mpr hL
    intro k
    have := (forall_flatten_iff hpos (· ∈ L₁)).mpr fun k => by
      simp [get_const, List.forall_iff_forall_mem]
    exact h₁ _ (this k)
  have hu := flatten_ne_nil_of_mem hK hL h₁
  have hRK : ∀ n, ∀ w ∈ (List.replicate n L₁).flatten, w ∈ K := fun n w hw => by
    obtain ⟨l, hl, hwl⟩ := List.mem_flatten.mp hw
    exact h₁ w (List.eq_of_mem_replicate hl ▸ hwl)
  have hcflat : c.flatten = (ωSequence.const L₁.flatten).flatten :=
    eq_flatten_const_of_eq_append hu (by
      rw [← flatten_append (length_pos_of_forall_mem hK hcK) fun w hw => hnK w (h₁ w hw), ← hc])
  have hX : ∀ k, (L₂ ++ω c) k ∈ K := forall_mem_append h₂ hcK
  refine ⟨fun n n' heq => ?_, fun n => ⟨forall_mem_append (hRK n) hX, ?_⟩⟩
  · by_contra hnn
    wlog hlt : n < n' generalizing n n'
    · exact this n' n heq.symm (Ne.symm hnn) (by omega)
    obtain ⟨d, rfl⟩ : ∃ d, n' = n + (d + 1) := ⟨n' - n - 1, by omega⟩
    simp only at heq
    rw [List.replicate_add, List.flatten_append, append_append_ωSequence] at heq
    have h' := (append_left_right_injective _ _ _ _ heq rfl).2
    rw [List.replicate_succ, List.flatten_cons, append_append_ωSequence] at h'
    exact hne (eq_of_append_eq_of_flatten_eq hK h₂ h₁ hflat.symm h').symm
  · rw [flatten_append (length_pos_of_forall_mem hK hX) fun w hw => hnK w (hRK n w hw),
      flatten_append (length_pos_of_forall_mem hK hcK) fun w hw => hnK w (h₂ w hw), hcflat,
      ← hflat, ← flatten_const_eq_append hu]
    have : (List.replicate n L₁).flatten.flatten = (List.replicate n L₁.flatten).flatten := by
      simp [List.flatten_flatten, List.map_replicate]
    rw [this, ← eq_replicate_append_of_eq_append (flatten_const_eq_append hu)]

/-- **[JurgensenKonstantinidis1997, Theorem 3.1, (a) ⇔ (b)]** A language `K` of nonempty words
is a code if and only if, for every `u ∈ K⁺` (written as `u = U.flatten` for a nonempty list `U`
of codewords), the infinite word `u^ω` has a unique factorization over `K`. -/
theorem isUniquelyDecodable_iff_forall_subsingleton_factorizations {K : Set (List α)}
    (hK : [] ∉ K) :
    IsUniquelyDecodable K ↔ ∀ U : List (List α), U ≠ [] → (∀ w ∈ U, w ∈ K) →
      (factorizations K (ωSequence.const U.flatten).flatten).Subsingleton := by
  refine ⟨fun h U hU hUK ls hls ls' hls' =>
    (eq_flatten_const h hU hUK hls.1 hls.2).trans
      (eq_flatten_const h hU hUK hls'.1 hls'.2).symm, fun h L₁ L₂ h₁ h₂ hflat => ?_⟩
  by_contra hne
  have hL : L₁ ≠ [] := by
    rintro rfl
    refine hne (List.eq_nil_iff_forall_not_mem.mpr fun w hw => hK ?_).symm
    exact List.flatten_eq_nil_iff.mp hflat.symm w hw ▸ h₂ w hw
  obtain ⟨hinj, hmem⟩ := injective_factorizations_of_ne hK h₁ h₂ hflat hne hL
  exact absurd (hinj (h L₁ hL h₁ (hmem 0) (hmem 1))) (by simp)

omit [Inhabited α] in
private theorem drop_add_mul_of_eq_append {v : List α} {c : ωSequence α} (hc : c = v ++ω c)
    (n k : ℕ) : c.drop (n + k * v.length) = c.drop n := by
  have h1 : c.drop v.length = c := by
    conv_lhs => rw [hc]
    exact drop_append_ωSequence v c
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) * v.length = v.length + (n + k * v.length) by rw [Nat.succ_mul]; omega,
      ← drop_drop, h1, ih]

/-- The infinite word `x v^ω` is `|v|`-periodic after position `|x|`. -/
private theorem drop_append_const_add_mul {x v : List α} (hv : v ≠ []) {p : ℕ}
    (hp : x.length ≤ p) (k : ℕ) :
    (x ++ω (ωSequence.const v).flatten).drop (p + k * v.length) =
      (x ++ω (ωSequence.const v).flatten).drop p := by
  rw [drop_append_of_ge_length hp, drop_append_of_ge_length (by omega),
    show p + k * v.length - x.length = p - x.length + k * v.length by omega,
    drop_add_mul_of_eq_append (flatten_const_eq_append hv)]

/-- Every factorization of `x v^ω` over a code has a cut point after `|x|` from which on the
rest of the word is `w^ω` for some `w ∈ K⁺`: some nonempty block of codewords after the first
`|x|` codewords has length divisible by `|v|`. -/
private theorem exists_periodic_cut {K : Set (List α)} (hK : [] ∉ K) {x v : List α}
    (hv : v ≠ []) {ls : ωSequence (List α)}
    (hls : ls ∈ factorizations K (x ++ω (ωSequence.const v).flatten)) :
    ∃ j, x.length ≤ (ls.take j).flatten.length ∧ ∃ B : List (List α), B ≠ [] ∧
      (∀ w ∈ B, w ∈ K) ∧ (x ++ω (ωSequence.const v).flatten).drop (ls.take j).flatten.length =
        (ωSequence.const B.flatten).flatten := by
  have hnK : ∀ w ∈ K, w ≠ [] := fun w hw h0 => hK (h0 ▸ hw)
  obtain ⟨j, hj, d, hd, t, ht⟩ :=
    exists_dvd_length_flatten_drop_take ls x.length (List.length_pos_iff.mpr hv)
  set B := (ls.drop j).take d
  have hPB : ls.take (j + d) = ls.take j ++ B := take_add _ _ _
  have hpj : x.length ≤ (ls.take j).flatten.length := hj.trans (le_length_flatten_take hK hls.1 j)
  have hBK : ∀ w ∈ B, w ∈ K := fun w hw =>
    mem_of_mem_take hls.1 _ w (hPB ▸ List.mem_append_right _ hw)
  have hBne : B ≠ [] := by
    rw [← List.length_pos_iff]
    simp only [B, length_take]
    omega
  refine ⟨j, hpj, B, hBne, hBK,
    eq_flatten_const_of_eq_append (flatten_ne_nil_of_mem hK hBne hBK) ?_⟩
  have hD : ls.drop j = B ++ω ls.drop (j + d) := by
    rw [← drop_drop d j ls]
    exact (append_take_drop _ _).symm
  have hX := length_pos_of_forall_mem hK (ls := ls.drop (j + d)) fun k => hls.1 _
  calc (x ++ω (ωSequence.const v).flatten).drop (ls.take j).flatten.length
      = (ls.drop j).flatten := (flatten_drop_eq_drop hK hls j).symm
    _ = B.flatten ++ω (x ++ω (ωSequence.const v).flatten).drop
          (ls.take (j + d)).flatten.length := by
      rw [hD, flatten_append hX fun w hw => hnK w (hBK w hw), flatten_drop_eq_drop hK hls]
    _ = _ := by
      rw [hPB, List.flatten_append, List.length_append, ht, Nat.mul_comm,
        drop_append_const_add_mul hv hpj]

/-- Two factorizations that, from cut points at positions `p` and `p + k |B.flatten|`, both
continue with the periodic factorization `B^ω`, are equal. -/
private theorem eq_of_drop_eq_flatten_const {K : Set (List α)} (h : IsUniquelyDecodable K)
    {s : ωSequence α} {B : List (List α)} (hB : B ≠ [])
    {ls ls' : ωSequence (List α)} (hls : ls ∈ factorizations K s)
    (hls' : ls' ∈ factorizations K s) {j j' k : ℕ} (hd : ls.drop j = (ωSequence.const B).flatten)
    (hd' : ls'.drop j' = (ωSequence.const B).flatten)
    (hk : (ls'.take j').flatten.length = (ls.take j).flatten.length + k * B.flatten.length) :
    ls = ls' := by
  have hc := flatten_const_eq_append hB
  have hR : ls.drop (j + k * B.length) = (ωSequence.const B).flatten := by
    rw [← drop_drop, hd]
    simpa using drop_add_mul_of_eq_append hc 0 k
  have hRt : (ls.drop j).take (k * B.length) = (List.replicate k B).flatten := by
    rw [hd, eq_replicate_append_of_eq_append hc k, take_append_of_le_length (h := by simp)]
    simp
  have hlen : (ls.take (j + k * B.length)).flatten.length =
      (ls.take j).flatten.length + k * B.flatten.length := by
    rw [take_add, hRt, List.flatten_append, List.length_append]
    simp [List.flatten_flatten, List.map_replicate, List.length_flatten]
  have hpre : ls.take (j + k * B.length) = ls'.take j' :=
    h _ _ (mem_of_mem_take hls.1 _) (mem_of_mem_take hls'.1 _) (by
      rw [flatten_take_eq_take h.epsilon_notMem hls,
        flatten_take_eq_take h.epsilon_notMem hls', hlen, hk])
  rw [← append_take_drop (j + k * B.length) ls, ← append_take_drop j' ls', hpre, hR, hd']

/-- **[JurgensenKonstantinidis1997, Theorem 3.1, (a) ⇒ (d)]** Over a code, every ultimately
periodic infinite word `x v^ω` has only finitely many factorizations. -/
theorem finite_factorizations_of_isUniquelyDecodable {K : Set (List α)}
    (h : IsUniquelyDecodable K) (x : List α) {v : List α} (hv : v ≠ []) :
    (factorizations K (x ++ω (ωSequence.const v).flatten)).Finite := by
  classical
  -- For each residue `r` modulo `|v|`, fix a periodic factorization `(B r)^ω` of the suffix
  -- of `x v^ω` from position `|x| + r`, if there is one.
  let IsPeriod (r : ℕ) (B : List (List α)) : Prop :=
    B ≠ [] ∧ (∀ w ∈ B, w ∈ K) ∧
      (x ++ω (ωSequence.const v).flatten).drop (x.length + r) =
        (ωSequence.const B.flatten).flatten
  let B (r : ℕ) := Classical.epsilon (IsPeriod r)
  have hB (r : ℕ) (hr : ∃ P, IsPeriod r P) : IsPeriod r (B r) := Classical.epsilon_spec hr
  -- A factorization is determined by the residue `r` of a periodic cut point `p` modulo `|v|`
  -- and by the residue of `p` modulo the period `|(B r).flatten|`.
  let S : ℕ → ℕ → Set (ωSequence (List α)) := fun r q =>
    {ls | ls ∈ factorizations K (x ++ω (ωSequence.const v).flatten) ∧ B r ≠ [] ∧ ∃ j,
      (ls.take j).flatten.length % (B r).flatten.length = q ∧
      ls.drop j = (ωSequence.const (B r)).flatten}
  have hsub : ∀ r q, (S r q).Subsingleton := by
    rintro r q ls hls ls' hls'
    obtain ⟨j, hq, hd⟩ := hls.2.2
    obtain ⟨j', hq', hd'⟩ := hls'.2.2
    wlog hle : (ls.take j).flatten.length ≤ (ls'.take j').flatten.length generalizing ls ls' j j'
    · exact (this hls' hls j' hq' hd' j hq hd (Nat.le_of_not_ge hle)).symm
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (hq'.trans hq.symm))
    rw [Nat.mul_comm] at hk
    exact eq_of_drop_eq_flatten_const h hls.2.1 hls.1 hls'.1 hd hd' (k := k) (by omega)
  refine Set.Finite.subset (Set.Finite.biUnion (Set.finite_lt_nat v.length) fun r _ =>
    Set.Finite.biUnion (Set.finite_lt_nat (B r).flatten.length) fun q _ => (hsub r q).finite) ?_
  intro ls hls
  obtain ⟨j, hj, B', hB'ne, hB'K, hdrop⟩ := exists_periodic_cut h.epsilon_notMem hv hls
  set p := (ls.take j).flatten.length
  have hp : (x ++ω (ωSequence.const v).flatten).drop (x.length + (p - x.length) % v.length) =
      (x ++ω (ωSequence.const v).flatten).drop p := by
    rw [← drop_append_const_add_mul hv (Nat.le_add_right _ _) ((p - x.length) / v.length)]
    congr 1
    have := Nat.mod_add_div' (p - x.length) v.length
    omega
  obtain ⟨hBne, hBK, hBdrop⟩ := hB ((p - x.length) % v.length) ⟨B', hB'ne, hB'K, hp ▸ hdrop⟩
  have hT := List.length_pos_iff.mpr (flatten_ne_nil_of_mem h.epsilon_notMem hBne hBK)
  have hd : ls.drop j = (ωSequence.const (B ((p - x.length) % v.length))).flatten :=
    eq_flatten_const h hBne hBK (fun k => by rw [get_drop]; exact hls.1 _)
      (by rw [flatten_drop_eq_drop h.epsilon_notMem hls, ← hp, hBdrop])
  exact Set.mem_iUnion₂.mpr ⟨_, Nat.mod_lt _ (List.length_pos_iff.mpr hv),
    Set.mem_iUnion₂.mpr ⟨_, Nat.mod_lt _ hT, hls, hBne, j, rfl, hd⟩⟩

/-- **[JurgensenKonstantinidis1997, Theorem 3.1, (a) ⇔ (c)]** A language `K` of nonempty words
is a code if and only if, for every nonempty word `u`, the infinite word `u^ω` has only finitely
many factorizations over `K`. -/
theorem isUniquelyDecodable_iff_forall_finite_factorizations {K : Set (List α)} (hK : [] ∉ K) :
    IsUniquelyDecodable K ↔
      ∀ u : List α, u ≠ [] → (factorizations K (ωSequence.const u).flatten).Finite := by
  refine ⟨fun h u hu => by simpa using finite_factorizations_of_isUniquelyDecodable h [] hu,
    fun h L₁ L₂ h₁ h₂ hflat => ?_⟩
  by_contra hne
  have hL : L₁ ≠ [] := by
    rintro rfl
    refine hne (List.eq_nil_iff_forall_not_mem.mpr fun w hw => hK ?_).symm
    exact List.flatten_eq_nil_iff.mp hflat.symm w hw ▸ h₂ w hw
  obtain ⟨hinj, hmem⟩ := injective_factorizations_of_ne hK h₁ h₂ hflat hne hL
  exact Set.infinite_of_injective_forall_mem hinj hmem (h _ (flatten_ne_nil_of_mem hK hL h₁))

/-- **[JurgensenKonstantinidis1997, Theorem 3.1, (a) ⇔ (d)]** A language `K` of nonempty words
is a code if and only if every ultimately periodic infinite word `x v^ω` has only finitely many
factorizations over `K`. -/
theorem isUniquelyDecodable_iff_forall_finite_factorizations_append {K : Set (List α)}
    (hK : [] ∉ K) :
    IsUniquelyDecodable K ↔ ∀ x v : List α, v ≠ [] →
      (factorizations K (x ++ω (ωSequence.const v).flatten)).Finite :=
  ⟨fun h x _ hv => finite_factorizations_of_isUniquelyDecodable h x hv, fun h =>
    (isUniquelyDecodable_iff_forall_finite_factorizations hK).mpr fun u hu => by
      simpa using h [] u hu⟩

/-! ### Deciphering delay -/

/-- A language of nonempty words is an ω-code as soon as any two factorizations of the same
infinite word start with the same codeword. -/
private theorem isOmegaCode_of_head_eq {K : Set (List α)} (hK : [] ∉ K)
    (h : ∀ ls ls' : ωSequence (List α), (∀ k, ls k ∈ K) → (∀ k, ls' k ∈ K) →
      ls.flatten = ls'.flatten → ls 0 = ls' 0) : IsOmegaCode K := by
  refine ⟨hK, fun ls ls' hls hls' hflat => ωSequence.ext fun k => ?_⟩
  induction k generalizing ls ls' with
  | zero => exact h ls ls' hls hls' hflat
  | succ k ih =>
    have h0 := h ls ls' hls hls' hflat
    rw [← cons_flatten (length_pos_of_forall_mem hK hls),
      ← cons_flatten (length_pos_of_forall_mem hK hls')] at hflat
    rw [get_succ, get_succ]
    exact ih ls.tail ls'.tail (fun k => hls (k + 1)) (fun k => hls' (k + 1))
      (append_left_right_injective _ _ _ _ hflat (congrArg List.length h0)).2

/-- `K` has *(right) deciphering delay* `d` [JurgensenKonstantinidis1997, Definition 4.4, for the
noiseless channel and η = *]: whenever a codeword `u` followed by `d` codewords is a prefix of a
codeword `u'` followed by any number of codewords, then `u = u'`. So a left-to-right decoder
identifies each codeword after reading the next `d` codewords. Here `d` is a bound: the source
calls `K` *decodable with delay `d`* and reserves *decoding delay* for the least such `d`
(p. 538). -/
def HasDecipheringDelay (K : Set (List α)) (d : ℕ) : Prop :=
  ∀ u ∈ K, ∀ u' ∈ K, ∀ v w : List (List α), v.length = d → (∀ z ∈ v, z ∈ K) →
    (∀ z ∈ w, z ∈ K) → u ++ v.flatten <+: u' ++ w.flatten → u = u'

omit [Inhabited α] in
/-- The languages with deciphering delay `0` are exactly the prefix codes. -/
theorem hasDecipheringDelay_zero_iff {K : Set (List α)} :
    HasDecipheringDelay K 0 ↔ IsPrefixFree K := by
  constructor
  · intro h u hu u' hu' hpre
    exact h u hu u' hu' [] [] rfl (by simp) (by simp) (by simpa using hpre)
  · intro h u hu u' hu' v w hv _ _ hpre
    rw [List.length_eq_zero_iff.mp hv, List.flatten_nil, List.append_nil] at hpre
    rcases le_total u.length u'.length with hle | hle
    · exact h u hu u' hu' (List.prefix_of_prefix_length_le hpre (List.prefix_append u' _) hle)
    · exact (h u' hu' u hu
        (List.prefix_of_prefix_length_le (List.prefix_append u' _) hpre hle)).symm

/-- **[JurgensenKonstantinidis1997, Theorem 4.5, ⇒]** A language of nonempty words with finite
deciphering delay is an ω-code: the first codeword of a factorization of an infinite word is
determined by a long enough prefix. (The source states the equivalence for finite languages.) -/
theorem HasDecipheringDelay.isOmegaCode {K : Set (List α)} {d : ℕ} (h : HasDecipheringDelay K d)
    (hK : [] ∉ K) : IsOmegaCode K := by
  refine isOmegaCode_of_head_eq hK fun ls ls' hls hls' hflat => ?_
  set N := (ls.take (d + 1)).flatten.length
  have hX := flatten_take_eq_take hK (s := ls.flatten) ⟨hls, rfl⟩ (d + 1)
  have hY := flatten_take_eq_take hK (s := ls'.flatten) ⟨hls', rfl⟩ (N + 1)
  have hle : N ≤ (ls'.take (N + 1)).flatten.length :=
    (Nat.le_succ N).trans (le_length_flatten_take hK hls' _)
  have hpre : (ls.take (d + 1)).flatten <+: (ls'.take (N + 1)).flatten := by
    rw [hX, hY, ← hflat, show ls.flatten.take N = (ls.flatten.take
      (ls'.take (N + 1)).flatten.length).take N by rw [take_take, Nat.min_eq_right hle]]
    exact List.take_prefix _ _
  rw [take_succ, take_succ, List.flatten_cons, List.flatten_cons] at hpre
  exact h _ (hls 0) _ (hls' 0) _ _ (length_take _ _) (mem_of_mem_take (fun k => hls (k + 1)) d)
    (mem_of_mem_take (fun k => hls' (k + 1)) _) hpre

/-- **[JurgensenKonstantinidis1997, §6, p. 550]** Every prefix code of nonempty words is an
ω-code: prefix codes are the languages with deciphering delay `0`. -/
theorem IsPrefixFree.isOmegaCode {K : Set (List α)} (h : IsPrefixFree K) (hK : [] ∉ K) :
    IsOmegaCode K :=
  (hasDecipheringDelay_zero_iff.mpr h).isOmegaCode hK

/-- **[JurgensenKonstantinidis1997, Example 3.1(2)]** Block codes, whose words all have the same
positive length, are ω-codes. -/
theorem isOmegaCode_of_forall_length_eq {K : Set (List α)} {n : ℕ} (hn : 0 < n)
    (hK : ∀ w ∈ K, w.length = n) : IsOmegaCode K :=
  IsPrefixFree.isOmegaCode (fun x hx y hy hxy => hxy.eq_of_length (by rw [hK x hx, hK y hy]))
    fun h => absurd (hK [] h) (by simpa using hn.ne)

/-! ### Example 3.1(4) -/

/-- The language `{0, 01, 11}` over `Bool`. -/
def omegaCodeExample : Set (List Bool) := {[false], [false, true], [true, true]}

private theorem isSuffixFree_omegaCodeExample : IsSuffixFree omegaCodeExample := by
  simp only [IsSuffixFree, omegaCodeExample, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;> decide

/-- **[JurgensenKonstantinidis1997, Example 3.1(4)]** `{0, 01, 11}` is a code (it is a suffix
code). -/
theorem isUniquelyDecodable_omegaCodeExample : IsUniquelyDecodable omegaCodeExample :=
  IsSuffixFree.isUniquelyDecodable isSuffixFree_omegaCodeExample (by simp [omegaCodeExample])

/-- **[JurgensenKonstantinidis1997, Example 3.1(4)]** `{0, 01, 11}` is not an ω-code:
`0 (11)^ω = 01 (11)^ω`. Hence `𝒦_ω ⊊ 𝒦_*`. -/
theorem not_isOmegaCode_omegaCodeExample : ¬IsOmegaCode omegaCodeExample := by
  rintro ⟨-, h⟩
  have hc : ∀ k, 0 < ((ωSequence.const [true, true]) k).length := fun k => by simp [get_const]
  have hF : (ωSequence.const [true, true]).flatten = ωSequence.const true := by
    ext n
    have := (forall_flatten_iff hc (· = true)).mpr fun k => by simp [get_const]
    rw [this n, get_const]
  have hpos : ∀ (w : List Bool), w ≠ [] →
      ∀ k, 0 < ((w ::ω ωSequence.const [true, true]) k).length := by
    intro w hw k
    cases k with
    | zero => simpa [get_zero_cons] using List.length_pos_iff.mpr hw
    | succ k => simp [get_succ_cons]
  have hmem : ∀ w ∈ omegaCodeExample, ∀ k, (w ::ω ωSequence.const [true, true]) k ∈
      omegaCodeExample := by
    intro w hw k
    cases k with
    | zero => simpa [get_zero_cons] using hw
    | succ k => simp [get_succ_cons, get_const, omegaCodeExample]
  have heq := h _ _ (hmem [false] (by simp [omegaCodeExample]))
    (hmem [false, true] (by simp [omegaCodeExample])) (by
      rw [← cons_flatten (hpos _ (by simp)), ← cons_flatten (hpos _ (by simp))]
      simp only [head_cons, tail_cons, hF]
      rw [show [false, true] = [false] ++ [true] from rfl, append_append_ωSequence,
        singleton_append_ωSequence true, ← const_eq])
  have := congrArg (· 0) heq
  simp [get_zero_cons] at this

/-- **[JurgensenKonstantinidis1997, Example 3.1(3)]** `{101, 01}` is an ω-code: it is a prefix
code. -/
theorem isOmegaCode_oneZeroOne_zeroOne :
    IsOmegaCode ({[true, false, true], [false, true]} : Set (List Bool)) := by
  refine IsPrefixFree.isOmegaCode ?_ (by simp)
  simp only [IsPrefixFree, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro x (rfl | rfl) y (rfl | rfl) <;> decide

/-! ### (−ω)-codes -/

/-- `K` is a *(−ω)-code* [JurgensenKonstantinidis1997, Definitions 3.4, 3.5]: a left-infinite
word `⋯ a₂ a₁ a₀` has at most one factorization `⋯ u₂ u₁ u₀` into words of `K`. Reading
left-infinite words from the right, this says that the reversals of the words of `K` form an
ω-code. -/
def IsNegOmegaCode (K : Set (List α)) : Prop :=
  IsOmegaCode (Language.reverse K)

/-- A language is a (−ω)-code if and only if its reversal is an ω-code, and vice versa. -/
theorem isNegOmegaCode_reverse_iff (K : Language α) : IsNegOmegaCode K.reverse ↔ IsOmegaCode K := by
  unfold IsNegOmegaCode
  rw [Language.reverse_reverse]

/-- **[JurgensenKonstantinidis1997, Proposition 3.1]** Every (−ω)-code is a code, by duality. -/
theorem IsNegOmegaCode.isUniquelyDecodable {K : Set (List α)} (h : IsNegOmegaCode K) :
    IsUniquelyDecodable K :=
  (isUniquelyDecodable_reverse_iff K).mp (IsOmegaCode.isUniquelyDecodable h)

/-- Every suffix code of nonempty words is a (−ω)-code. -/
theorem IsSuffixFree.isNegOmegaCode {K : Set (List α)} (h : IsSuffixFree K) (hK : [] ∉ K) :
    IsNegOmegaCode K :=
  IsPrefixFree.isOmegaCode ((isSuffixFree_iff_isPrefixFree_reverse K).mp h) fun h0 => hK h0

/-- **[JurgensenKonstantinidis1997, Example 3.1(4)]** `{0, 01, 11}` is a (−ω)-code. -/
theorem isNegOmegaCode_omegaCodeExample : IsNegOmegaCode omegaCodeExample :=
  IsSuffixFree.isNegOmegaCode isSuffixFree_omegaCodeExample (by simp [omegaCodeExample])

/-- **[JurgensenKonstantinidis1997, §3, p. 526 and §7, p. 559]** The classes of ω-codes and of
(−ω)-codes are incomparable: `{0, 01, 11}` is a (−ω)-code but not an ω-code, and its reversal
`{0, 10, 11}` is an ω-code but not a (−ω)-code. -/
theorem isOmegaCode_and_isNegOmegaCode_incomparable :
    (∃ K : Set (List Bool), IsNegOmegaCode K ∧ ¬IsOmegaCode K) ∧
      ∃ K : Set (List Bool), IsOmegaCode K ∧ ¬IsNegOmegaCode K :=
  ⟨⟨_, isNegOmegaCode_omegaCodeExample, not_isOmegaCode_omegaCodeExample⟩,
    ⟨Language.reverse omegaCodeExample, isNegOmegaCode_omegaCodeExample,
      fun h => not_isOmegaCode_omegaCodeExample ((isNegOmegaCode_reverse_iff _).mp h)⟩⟩

/-! ### Theorem 4.5: ω-codes of finite languages have finite deciphering delay -/

/-- If the concatenations of `ls.take i` and `ls'.take i` are prefix-comparable for every `i`,
then two sequences of nonempty words have the same concatenation. -/
private theorem flatten_eq_of_forall_prefix_or_prefix {K : Set (List α)} (hK : [] ∉ K)
    {ls ls' : ωSequence (List α)} (hls : ∀ k, ls k ∈ K) (hls' : ∀ k, ls' k ∈ K)
    (h : ∀ i, (ls.take i).flatten <+: (ls'.take i).flatten ∨
      (ls'.take i).flatten <+: (ls.take i).flatten) : ls.flatten = ls'.flatten := by
  refine ωSequence.ext fun n => Option.some_inj.mp ?_
  have h1 := le_length_flatten_take hK hls (n + 1)
  have h2 := le_length_flatten_take hK hls' (n + 1)
  have e1 : (ls.take (n + 1)).flatten[n]? = some (ls.flatten n) := by
    rw [flatten_take_eq_take hK (s := ls.flatten) ⟨hls, rfl⟩, getElem?_take (by omega)]
  have e2 : (ls'.take (n + 1)).flatten[n]? = some (ls'.flatten n) := by
    rw [flatten_take_eq_take hK (s := ls'.flatten) ⟨hls', rfl⟩, getElem?_take (by omega)]
  rw [← e1, ← e2]
  rcases h (n + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [← ht, List.getElem?_append_left (by omega)]
  · rw [← ht, List.getElem?_append_left (by omega)]

omit [Inhabited α] in
/-- Witnesses of the failure of deciphering delay `d`: two lists `P = u :: v` and `Q = u' :: w`
of codewords, both of length at least `d + 1`, with different first codewords and
`P.flatten <+: Q.flatten`. -/
private theorem exists_witness_of_not_hasDecipheringDelay {K : Set (List α)} {d : ℕ}
    (hnd : ¬HasDecipheringDelay K d) :
    ∃ P Q : List (List α), d + 1 ≤ P.length ∧ d + 1 ≤ Q.length ∧ (∀ w ∈ P, w ∈ K) ∧
      (∀ w ∈ Q, w ∈ K) ∧ P.flatten <+: Q.flatten ∧ P.head? ≠ Q.head? := by
  unfold HasDecipheringDelay at hnd
  push Not at hnd
  obtain ⟨u, hu, u', hu', v, w, hv, hvK, hwK, hpre, hne⟩ := hnd
  refine ⟨u :: v, u' :: (w ++ List.replicate d u), by simp [hv], by simp, fun z hz => ?_,
    fun z hz => ?_, ?_, by simpa using hne⟩
  · rcases List.mem_cons.mp hz with rfl | hz
    exacts [hu, hvK z hz]
  · rcases List.mem_cons.mp hz with rfl | hz
    · exact hu'
    rcases List.mem_append.mp hz with hz | hz
    exacts [hwK z hz, List.eq_of_mem_replicate hz ▸ hu]
  · rw [List.flatten_cons, List.flatten_cons, List.flatten_append, ← List.append_assoc]
    exact hpre.trans (List.prefix_append _ _)

omit [Inhabited α] in
/-- A coherent family of finite prefixes `g i` of lengths `i` comes from an ω-sequence. -/
private theorem exists_seq_take_eq {β : Type*} (g : ℕ → List β) (hlen : ∀ i, (g i).length = i)
    (hcoh : ∀ i j, i ≤ j → (g j).take i = g i) : ∃ s : ωSequence β, ∀ i, s.take i = g i := by
  refine ⟨⟨fun k => (g (k + 1))[k]'(by rw [hlen]; omega)⟩, fun i => ?_⟩
  refine List.ext_getElem (by rw [length_take, hlen]) fun k hk1 hk2 => ?_
  rw [take_get]
  rw [length_take] at hk1
  change (g (k + 1))[k]'(by rw [hlen]; omega) = _
  simp only [← hcoh (k + 1) i (by omega), List.getElem_take]

omit [Inhabited α] in
private theorem finite_setOf_length_eq {K : Set (List α)} (hfin : K.Finite) (i : ℕ) :
    {A : List (List α) | A.length = i ∧ ∀ w ∈ A, w ∈ K}.Finite := by
  have := hfin.to_subtype
  refine ((List.finite_length_eq K i).image (List.map Subtype.val)).subset ?_
  rintro A ⟨hA, hAK⟩
  exact ⟨A.attach.map fun w => ⟨w.val, hAK w.val w.property⟩, by simp [hA], by simp⟩

omit [Inhabited α] in
/-- **Kőnig's lemma** for witnesses over a finite language: if `P d` and `Q d` are lists of
codewords of lengths at least `d + 1`, then there are ω-sequences `ls`, `ls'` of codewords such
that every pair of prefixes `(ls.take i, ls'.take i)` is the pair of prefixes of some
`(P d, Q d)`. -/
private theorem exists_seqs_of_witnesses {K : Set (List α)} (hfin : K.Finite)
    {P Q : ℕ → List (List α)} (hP : ∀ d, d + 1 ≤ (P d).length) (hQ : ∀ d, d + 1 ≤ (Q d).length)
    (hPK : ∀ d, ∀ w ∈ P d, w ∈ K) (hQK : ∀ d, ∀ w ∈ Q d, w ∈ K) :
    ∃ ls ls' : ωSequence (List α), (∀ k, ls k ∈ K) ∧ (∀ k, ls' k ∈ K) ∧
      ∀ i, ∃ d, (P d).take i = ls.take i ∧ (Q d).take i = ls'.take i := by
  let S : ℕ → Set (List (List α)) := fun i => {A | A.length = i ∧ ∀ w ∈ A, w ∈ K}
  -- Level `i` of the Kőnig tree: pairs of length-`i` prefixes of some witness.
  let T : ℕ → Type _ := fun i => {AB : List (List α) × List (List α) //
    AB.1 ∈ S i ∧ AB.2 ∈ S i ∧ ∃ d, (P d).take i = AB.1 ∧ (Q d).take i = AB.2}
  have hTfin : ∀ i, Finite (T i) := fun i => by
    have : Finite (S i) := (finite_setOf_length_eq hfin i).to_subtype
    refine Finite.of_injective
      (fun x : T i => ((⟨x.val.1, x.property.1⟩ : S i), (⟨x.val.2, x.property.2.1⟩ : S i)))
      fun x y hxy => ?_
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at hxy
    exact Subtype.ext (Prod.ext hxy.1 hxy.2)
  have hTne : ∀ i, Nonempty (T i) := fun i =>
    ⟨⟨((P i).take i, (Q i).take i),
      ⟨by simp only [List.length_take]; have := hP i; omega,
        fun w hw => hPK i w (List.mem_of_mem_take hw)⟩,
      ⟨by simp only [List.length_take]; have := hQ i; omega,
        fun w hw => hQK i w (List.mem_of_mem_take hw)⟩, i, rfl, rfl⟩⟩
  let π : {i j : ℕ} → i ≤ j → T j → T i := fun {i j} hij x =>
    ⟨(x.val.1.take i, x.val.2.take i),
      ⟨by simp [x.property.1.1, hij], fun w hw => x.property.1.2 w (List.mem_of_mem_take hw)⟩,
      ⟨by simp [x.property.2.1.1, hij], fun w hw => x.property.2.1.2 w (List.mem_of_mem_take hw)⟩,
      x.property.2.2.imp fun d hd => ⟨by rw [← hd.1, List.take_take, Nat.min_eq_left hij],
        by rw [← hd.2, List.take_take, Nat.min_eq_left hij]⟩⟩
  obtain ⟨f, hf⟩ := @exists_seq_forall_proj_of_forall_finite T (hTfin 0) hTne π
    (fun i a => Subtype.ext (Prod.ext (List.take_of_length_le a.property.1.1.le)
      (List.take_of_length_le a.property.2.1.1.le)))
    (fun i j k hij hjk a => Subtype.ext (Prod.ext
      (by
        change (a.val.1.take j).take i = a.val.1.take i
        rw [List.take_take, Nat.min_eq_left hij])
      (by
        change (a.val.2.take j).take i = a.val.2.take i
        rw [List.take_take, Nat.min_eq_left hij])))
    (fun i a => by have := hTfin (i + 1); exact Set.toFinite _)
  obtain ⟨ls, hls⟩ := exists_seq_take_eq (fun i => (f i).val.1) (fun i => (f i).property.1.1)
    fun i j hij => by rw [← hf hij]
  obtain ⟨ls', hls'⟩ := exists_seq_take_eq (fun i => (f i).val.2) (fun i => (f i).property.2.1.1)
    fun i j hij => by rw [← hf hij]
  have hmem : ∀ (s : ωSequence (List α)) (k : ℕ), (∀ w ∈ s.take (k + 1), w ∈ K) → s k ∈ K :=
    fun s k h => by
      simpa [take_get] using h _ (List.getElem_mem (show k < (s.take (k + 1)).length by simp))
  refine ⟨ls, ls', fun k => hmem ls k ((hls (k + 1)).symm ▸ (f (k + 1)).property.1.2),
    fun k => hmem ls' k ((hls' (k + 1)).symm ▸ (f (k + 1)).property.2.1.2), fun i => ?_⟩
  obtain ⟨d, hd1, hd2⟩ := (f i).property.2.2
  exact ⟨d, hd1.trans (hls i).symm, hd2.trans (hls' i).symm⟩

/-- **[JurgensenKonstantinidis1997, Theorem 4.5, ⇐]** A finite ω-code has finite deciphering
delay. Otherwise, for every `d` there are factorizations `u v` and `u' w` with `u ≠ u'`,
`|v| = d` and `u v` a prefix of `u' w`; by Kőnig's lemma
(`exists_seq_forall_proj_of_forall_finite`), these combine into two different factorizations of
one infinite word. -/
theorem IsOmegaCode.exists_hasDecipheringDelay {K : Set (List α)} (h : IsOmegaCode K)
    (hfin : K.Finite) : ∃ d, HasDecipheringDelay K d := by
  by_contra hnd
  push Not at hnd
  choose P Q hP hQ hPK hQK hPQ hhead using fun d =>
    exists_witness_of_not_hasDecipheringDelay (hnd d)
  obtain ⟨ls, ls', hlsK, hls'K, hpref⟩ := exists_seqs_of_witnesses hfin hP hQ hPK hQK
  have heq := h.2 ls ls' hlsK hls'K (flatten_eq_of_forall_prefix_or_prefix h.1 hlsK hls'K
    fun i => by
      obtain ⟨d, hd1, hd2⟩ := hpref i
      rw [← hd1, ← hd2]
      exact List.prefix_or_prefix_of_prefix ((List.take_prefix i _).flatten.trans (hPQ d))
        (List.take_prefix i _).flatten)
  obtain ⟨d, hd1, hd2⟩ := hpref 1
  apply hhead d
  have e1 := congrArg List.head? hd1
  have e2 := congrArg List.head? hd2
  simp only [List.head?_take, take_one, Nat.one_ne_zero, ↓reduceIte, List.head?_cons] at e1 e2
  rw [e1, e2, heq]

/-- **[JurgensenKonstantinidis1997, Theorem 4.5]** A finite language of nonempty words has finite
deciphering delay if and only if it is an ω-code. -/
theorem exists_hasDecipheringDelay_iff_isOmegaCode {K : Set (List α)} (hfin : K.Finite)
    (hK : [] ∉ K) : (∃ d, HasDecipheringDelay K d) ↔ IsOmegaCode K :=
  ⟨fun ⟨_, hd⟩ => hd.isOmegaCode hK, fun h => h.exists_hasDecipheringDelay hfin⟩

/-- **[JurgensenKonstantinidis1997, Example 3.1(3)]** `{101, 01}` is a (−ω)-code: the reversed
language `{101, 10}` has deciphering delay `1`. -/
theorem isNegOmegaCode_oneZeroOne_zeroOne :
    IsNegOmegaCode ({[true, false, true], [false, true]} : Set (List Bool)) := by
  have hmem : ∀ z ∈ Language.reverse ({[true, false, true], [false, true]} : Set (List Bool)),
      z = [true, false, true] ∨ z = [true, false] := by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl (by simpa using congrArg List.reverse hz)
    · exact Or.inr (by simpa using congrArg List.reverse (Set.mem_singleton_iff.mp hz))
  have hW : ∀ w : List (List Bool), (∀ z ∈ w, z = [true, false, true] ∨ z = [true, false]) →
      w.flatten = [] ∨ ∃ W, w.flatten = true :: false :: W := by
    rintro (_ | ⟨z, w⟩) hw
    · simp
    · rcases hw z (by simp) with rfl | rfl <;> simp
  refine HasDecipheringDelay.isOmegaCode (d := 1) ?_ fun h0 => by
    rcases h0 with h0 | h0 <;> simp at h0
  intro u hu u' hu' v w hv hvK hwK hpre
  obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp hv
  rcases hW w fun z hz => hmem z (hwK z hz) with hw | ⟨W, hw⟩ <;> rw [hw] at hpre <;>
  rcases hmem u hu with rfl | rfl <;> rcases hmem u' hu' with rfl | rfl <;>
  rcases hmem z (hvK z (by simp)) with rfl | rfl <;> simp at hpre ⊢

/-! ### Theorem 5.1 for right-infinite words -/

/-- **[JurgensenKonstantinidis1997, Theorem 5.1, η = ω]** An encoding `f : β → Y⁺` is uniquely
ω-decodable, that is, every infinite word over `β` is determined by its encoding, if and only if
`f` is injective and its image is an ω-code. The case η = * is
`Cslib.Language.injective_languageHom_lift_iff`. -/
theorem injective_flatten_map_iff {β : Type*} {f : β → List α} (hf : ∀ b, f b ≠ []) :
    Function.Injective (fun s : ωSequence β => (s.map f).flatten) ↔
      Function.Injective f ∧ IsOmegaCode (Set.range f) := by
  constructor
  · intro hinj
    refine ⟨fun a b hab => ?_, by simpa [eq_comm] using hf, fun ls ls' hls hls' hflat => ?_⟩
    · have := congrArg (· 0) (hinj (a₁ := ωSequence.const a) (a₂ := ωSequence.const b)
        (by simp only [map, get_const, hab]))
      simpa [get_const] using this
    · choose xs hxs using hls
      choose ys hys using hls'
      have hl : ls = (xs : ωSequence β).map f := ωSequence.ext fun k => (hxs k).symm
      have hl' : ls' = (ys : ωSequence β).map f := ωSequence.ext fun k => (hys k).symm
      have hxy : (xs : ωSequence β) = ys := hinj (by simpa only [hl, hl'] using hflat)
      rw [hl, hl', hxy]
  · rintro ⟨hinj, hK⟩ s t hst
    have := hK.2 _ _ (fun k => ⟨s k, (get_map f k s).symm⟩)
      (fun k => ⟨t k, (get_map f k t).symm⟩) hst
    exact ωSequence.ext fun k => hinj (by simpa [get_map] using congrArg (· k) this)

end Cslib.Language
