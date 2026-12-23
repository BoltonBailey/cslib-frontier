/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ChannelSynchronization

/-!
# Right decodability for `η = ≤ω` and Example 4.3

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §4, pp. 538–539] define right
`(γ, η)`-decodability for `η ∈ {*, ≤ω}` (Definition 4.4) and illustrate it with the code
`K = {0011, 1100}` over the channel `γ = δ(1, 4)`, which deletes at most one symbol in any four
consecutive symbols (Example 4.3). This file formalizes Definition 4.4 for `η = ≤ω` and the
claims of Example 4.3.

## Main definitions

* `Channel.IsRightDecodableLeOmega γ K d`: Definition 4.4, `η = ≤ω`, with delay `d`.
* `Channel.example43`: the code `{0011, 1100}`.

## Main results

* `Channel.IsRightDecodableLeOmega.isRightDecodable`: the `≤ω` notion implies the `*` notion.
* `eraseFrom_eq_or_eraseIdx`: if at most one of any `l` consecutive positions is deleted, a word
  of length at most `l` loses at most one letter.
* `IsDeletion.exists_eraseFrom_take_eq`: deleting letters from a prefix of a right-infinite input
  gives a prefix of the output.
* `Channel.isOmegaCorrecting_deletion_example43`: Example 4.3, first claim: `K` is
  `(δ(1, 4), ω)`-correcting. The source gives no proof; the argument here is original: reading
  two factorizations of a common output codeword by codeword, their positions in the output stay
  equal or one letter apart, and the first output letter of a codeword `a a ¬a ¬a` is `a`.
* `Channel.mem_outputs_deletion_example43`: `w' = 001110001110⋯` is an output of `δ(1, 4)` on
  `(uv)^ω`, with `u = 0011` and `v = 1100`.
* `Channel.isAdmissible_deletion_example43`: `w'` has the two different factorizations
  `(001)(110)(001)(110)⋯` and `(0011)(100)(011)(100)(011)⋯` over the outputs of codewords, and
  both are `δ(1, 4)`-admissible for `(u)(v)(u)(v)⋯`.
* `Channel.eq_of_mem_outputs_deletion_example43`: the first conclusion of Definition 4.4 with
  delay `0` holds: if `x` is an output on the codeword `u` and `x w'` is an output on `u' w`, then
  `u = u'`.
* `Channel.not_isRightDecodableLeOmega_deletion_example43`,
  `Channel.not_isRightDecodable_deletion_example43`: Example 4.3 claims that `K` is right
  `(γ, ω)`-decodable with delay `0`. As Definition 4.4 is stated, this is false for `η = *` and
  for `η = ≤ω`, even with `w` restricted to ω-messages: `x = 001` is an output on `u = 0011` and
  a prefix of the output `0011(0011)^ω` on `u (0011)^ω`, but the remainder `1(0011)^ω` is not an
  output on `(0011)^ω`.

## References

* [JurgensenKonstantinidis1997] H. Jürgensen and S. Konstantinidis, *Codes*, in Handbook of
  Formal Languages, Vol. 1, Ch. 8, §4.
-/

@[expose] public section

namespace Cslib.Language

open Cslib.ωSequence

variable {α : Type*}

/-! ### Deletions -/

/-- If at most one of any `l` consecutive positions is deleted, a word of length at most `l`
loses at most one letter. -/
theorem eraseFrom_eq_or_eraseIdx {l : ℕ} {D : Set ℕ} (hD : IsWindowed 1 l D) (k : ℕ)
    {w : List α} (hw : w.length ≤ l) :
    eraseFrom D k w = w ∨ ∃ i < w.length, k + i ∈ D ∧ eraseFrom D k w = w.eraseIdx i := by
  by_cases hi : ∃ i < w.length, k + i ∈ D
  · obtain ⟨i, hiw, hiD⟩ := hi
    refine .inr ⟨i, hiw, hiD, ?_⟩
    rw [← eraseFrom_singleton k i w]
    refine eraseFrom_congr fun j _ hj => ⟨fun hjD => ?_, fun h => h ▸ hiD⟩
    rcases lt_trichotomy (k + i) j with hij | hij | hij
    · have := isWindowed_one_iff.mp hD _ hiD j hjD hij; omega
    · exact hij.symm
    · have := isWindowed_one_iff.mp hD j hjD _ hiD hij; omega
  · refine .inl ?_
    rw [eraseFrom_congr (D' := ∅) fun j hj hj' => ⟨fun h => hi ⟨j - k, by omega, by
      rwa [Nat.add_sub_cancel' hj]⟩, fun h => h.elim⟩, eraseFrom_empty]

/-- Deleting the letters at the positions of `D` from a prefix of an infinite input gives a
prefix of the output. -/
theorem IsDeletion.exists_eraseFrom_take_eq {D : Set ℕ} {s s' : ωSequence α}
    (h : IsDeletion D (.inf s) (.inf s')) (N : ℕ) : ∃ k, eraseFrom D 0 (s.take N) = s'.take k := by
  obtain ⟨g, hg, hrange, hs⟩ := h
  suffices ∀ N, ∃ k, eraseFrom D 0 (s.take N) = s'.take k ∧ ∀ j, g j < N ↔ j < k from
    (this N).imp fun _ => And.left
  intro N
  induction N with
  | zero => exact ⟨0, by simp [take_zero], fun j => by simp⟩
  | succ N ih =>
    obtain ⟨k, hk, hgk⟩ := ih
    rw [take_succ', eraseFrom_append, hk, length_take, zero_add]
    by_cases hN : N ∈ D
    · refine ⟨k, by rw [eraseFrom_cons_of_mem _ _ hN, eraseFrom_nil, List.append_nil],
        fun j => ?_⟩
      have hne : g j ≠ N := fun h => (hrange ▸ Set.mem_range_self j : g j ∈ Dᶜ) (h ▸ hN)
      rw [← hgk j]
      omega
    · obtain ⟨m, hm⟩ : N ∈ Set.range g := hrange ▸ hN
      have hmk : m = k := by
        have h1 : ¬m < k := fun h => lt_irrefl N (hm ▸ (hgk m).mpr h)
        have h2 : ¬k < m := fun h => lt_irrefl k ((hgk k).mp (hm ▸ hg h))
        omega
      subst hm hmk
      refine ⟨m + 1, ?_, fun j => ?_⟩
      · rw [eraseFrom_cons_of_notMem _ _ hN, eraseFrom_nil, ← hs m, concat_take_get]
      · rw [Nat.lt_succ_iff, Nat.lt_succ_iff, hg.le_iff_le]

open Classical in
/-- If deleting the letters at the positions of `D` from every prefix of `s` gives a prefix of
`s'`, and infinitely many positions are kept, then `s'` is `s` with these letters deleted. (The
open PR #21381 proves a more general characterization, isDeletion_inf_inf_iff; this helper can
be replaced by it once that PR is merged.) -/
private theorem isDeletion_inf_of_forall_exists_take_eq {D : Set ℕ} {s s' : ωSequence α}
    (hD : Dᶜ.Infinite) (h : ∀ N, ∃ k, eraseFrom D 0 (s.take N) = s'.take k) :
    IsDeletion D (.inf s) (.inf s') := by
  refine ⟨Nat.nth (· ∉ D), Nat.nth_strictMono hD, Nat.range_nth_of_infinite hD, fun k => ?_⟩
  have hlen : ∀ N, (eraseFrom D 0 (s.take N)).length = Nat.count (· ∉ D) N := by
    intro N
    induction N with
    | zero => simp [take_zero]
    | succ N ih =>
      rw [take_succ', eraseFrom_append, List.length_append, ih, Nat.count_succ, length_take,
        zero_add]
      by_cases hN : N ∈ D <;> simp [eraseFrom, hN]
  have hmem : Nat.nth (· ∉ D) k ∉ D := Nat.nth_mem_of_infinite hD k
  obtain ⟨m, hm⟩ := h (Nat.nth (· ∉ D) k + 1)
  have hmk : m = k + 1 := by
    rw [← length_take m s', ← hm, hlen, Nat.count_succ, Nat.count_nth_of_infinite hD]
    simp [hmem]
  subst hmk
  rw [take_succ', eraseFrom_append, zero_add, length_take, eraseFrom_cons_of_notMem _ _ hmem,
    eraseFrom_nil, take_succ'] at hm
  simpa using ((List.append_inj' hm rfl).2).symm

/-- If deleting the letters at the positions of `D` from the first `j` factors of `φ` gives the
first `j` factors of `φ'`, for every `j`, and infinitely many positions are kept, then
`φ'.flatten` is `φ.flatten` with these letters deleted. -/
private theorem isDeletion_flatten [Inhabited α] {D : Set ℕ} {φ φ' : ωSequence (List α)}
    (hφ : ∀ k, φ k ≠ []) (hφ' : ∀ k, φ' k ≠ []) (hD : Dᶜ.Infinite)
    (h : ∀ j, eraseFrom D 0 (φ.take j).flatten = (φ'.take j).flatten) :
    IsDeletion D (.inf φ.flatten) (.inf φ'.flatten) := by
  have hpos : ∀ k, 0 < (φ k).length := fun k => List.length_pos_iff.mpr (hφ k)
  have hpos' : ∀ k, 0 < (φ' k).length := fun k => List.length_pos_iff.mpr (hφ' k)
  refine isDeletion_inf_of_forall_exists_take_eq hD fun N => ?_
  have hN : N ≤ φ.cumLen N := (cumLen_strictMono hpos).id_le N
  have hpre : eraseFrom D 0 (φ.flatten.take N) <+: φ'.flatten.take (φ'.cumLen N) := by
    rw [← flatten_take hpos', ← h N, flatten_take hpos, ← Nat.add_sub_cancel' hN, take_add,
      eraseFrom_append]
    exact List.prefix_append _ _
  exact ⟨_, (List.prefix_iff_eq_take.mp hpre).trans take_take⟩

namespace Channel

/-! ### Definition 4.4 for `η = ≤ω` -/

variable (γ : Channel α)

/-- **[JurgensenKonstantinidis1997, Definition 4.4]**, `η = ≤ω`: `K` is *right
`(γ, ≤ω)`-decodable with delay `d`*: for every finite or right-infinite message `w` over `K`,
every word schema `w'`, all words `x`, `y`, all codewords `u`, `u'` and every product `v` of `d`
codewords, if `x w'` is an output of `γ` on `u' w`, `x y` is a prefix of `x w'` (that is, `y` is
a prefix of `w'`), and `(x)(y)` is `γ`-admissible for `(u)(v)`, then `u = u'` and `w'` is an
output of `γ` on `w`. The source takes `x`, `y ∈ S(X^{≤ω})`; as outputs on the finite words
`u`, `v` they are finite for channels satisfying `𝒫₀`, and they are finite words here. The
source assumes that `γ` is a P-channel and `K` is `(γ, ≤ω)`-correcting; neither is part of this
definition. -/
def IsRightDecodableLeOmega [Inhabited α] (K : Set (List α)) (d : ℕ) : Prop :=
  ∀ w ∈ finMessages K ∪ omegaMessages K, ∀ (w' : WordSchema α) (x y : List α), ∀ u ∈ K,
    ∀ u' ∈ K, ∀ v : List (List α), v.length = d → (∀ z ∈ v, z ∈ K) →
      .fin x ++ w' ∈ γ.outputs (.fin u' ++ w) → (∃ t, w' = .fin y ++ t) →
        γ.IsAdmissibleFor [x, y] [u, v.flatten] → u = u' ∧ w' ∈ γ.outputs w

variable {γ}

/-- Right `(γ, ≤ω)`-decodability with delay `d` implies right `(γ, *)`-decodability with delay
`d`. -/
theorem IsRightDecodableLeOmega.isRightDecodable [Inhabited α] {K : Set (List α)} {d : ℕ}
    (h : γ.IsRightDecodableLeOmega K d) : γ.IsRightDecodable K d := by
  intro w hw w' x y u hu u' hu' v hv hvK hxw hy hA
  obtain ⟨t, rfl⟩ := hy
  exact h (.fin w) (.inl hw) (.fin (y ++ t)) x y u hu u' hu' v hv hvK hxw ⟨.fin t, rfl⟩ hA

/-! ### First letters of outputs of `δ(1, l)` -/

/-- The first letter of a word schema. -/
private def firstLetter : WordSchema α → Option α
  | .fin w => w.head?
  | .inf s => some (s 0)

private theorem firstLetter_fin_append {x : List α} (hx : x ≠ []) (w : WordSchema α) :
    firstLetter (.fin x ++ w) = x.head? := by
  obtain ⟨a, x, rfl⟩ := List.exists_cons_of_ne_nil hx
  cases w <;> simp [firstLetter, get_cons_append_zero]

/-- If an input starts with two equal letters `a a`, every output of `δ(1, l)` with `2 ≤ l`
starts with `a`: the two letters are not both deleted. -/
private theorem firstLetter_of_mem_outputs_deletion {l : ℕ} (hl : 2 ≤ l) {a : α} {r : List α}
    {w y : WordSchema α} (hy : y ∈ (deletion 1 l).outputs (.fin (a :: a :: r) ++ w)) :
    firstLetter y = some a := by
  obtain ⟨D, hD, hdel⟩ := mem_outputs_deletion.mp hy
  have h01 : 0 ∉ D ∨ 1 ∉ D := by
    by_contra! h
    have := isWindowed_one_iff.mp hD 0 h.1 1 h.2 one_pos
    omega
  cases w with
  | fin w =>
    cases y with
    | inf s' => exact absurd hdel id
    | fin y =>
      change y = eraseFrom D 0 (a :: a :: (r ++ w)) at hdel
      subst hdel
      by_cases h0 : 0 ∈ D
      · rw [eraseFrom_cons_of_mem _ _ h0,
          eraseFrom_cons_of_notMem _ _ (h01.resolve_left (not_not.mpr h0))]
        rfl
      · rw [eraseFrom_cons_of_notMem _ _ h0]
        rfl
  | inf S =>
    cases y with
    | fin y =>
      obtain ⟨N, hN, -⟩ := hdel
      have := isWindowed_one_iff.mp hD N (hN N le_rfl) (N + 1) (hN _ (by omega)) (by omega)
      omega
    | inf s' =>
      obtain ⟨g, hg, hr, hs⟩ := hdel
      have hg0 : g 0 ≤ 1 := by
        obtain ⟨m, hm⟩ : ∃ m, g m ≤ 1 := by
          rcases h01 with h | h
          · obtain ⟨m, hm⟩ : 0 ∈ Set.range g := hr ▸ h
            exact ⟨m, by omega⟩
          · obtain ⟨m, hm⟩ : 1 ∈ Set.range g := hr ▸ h
            exact ⟨m, by omega⟩
        exact (hg.monotone (Nat.zero_le m)).trans hm
      change some (s' 0) = some a
      rw [hs 0]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hg0 with h | h <;> rw [h] <;> rfl

/-! ### Example 4.3 -/

private theorem length_flatten_take {ls : ωSequence (List Bool)} {m : ℕ}
    (h : ∀ k, (ls k).length = m) (j : ℕ) : (ls.take j).flatten.length = m * j := by
  induction j with
  | zero => simp [take_zero]
  | succ j ih =>
    rw [take_succ', List.flatten_append, List.length_append, ih]
    simp [h, Nat.mul_succ]

/-- If deleting the letters at the positions of `D` from the `k`-th block of four letters of
`φ.flatten` gives `φ' k`, then deleting them from the first `j` blocks gives the first `j`
factors of `φ'`. -/
private theorem eraseFrom_flatten_take {D : Set ℕ} {φ φ' : ωSequence (List Bool)}
    (hφ : ∀ k, (φ k).length = 4) (h : ∀ k, eraseFrom D (4 * k) (φ k) = φ' k) (j : ℕ) :
    eraseFrom D 0 (φ.take j).flatten = (φ'.take j).flatten := by
  induction j with
  | zero => simp [take_zero]
  | succ j ih =>
    rw [take_succ', take_succ', List.flatten_append, List.flatten_append, eraseFrom_append,
      zero_add, ih, length_flatten_take hφ, List.flatten_singleton, List.flatten_singleton, h]

/-- The code `{0011, 1100}` of Example 4.3. -/
def example43 : Set (List Bool) := {[false, false, true, true], [true, true, false, false]}

/-- The codeword `a a ¬a ¬a` of `example43`. -/
private def cw43 (a : Bool) : List Bool := [a, a, !a, !a]

private theorem mem_example43 {c : List Bool} : c ∈ example43 ↔ ∃ a, c = cw43 a := by
  constructor
  · rintro (rfl | rfl)
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  · rintro ⟨(_ | _), rfl⟩ <;> simp [example43, cw43]

/-- The codeword `cw43 a` after deleting the letter at position `t`, if any. -/
private def blk43 (a : Bool) : Option (Fin 4) → List Bool
  | none => cw43 a
  | some i => (cw43 a).eraseIdx i

private theorem three_le_length_blk43 : ∀ (a : Bool) (t : Option (Fin 4)),
    3 ≤ (blk43 a t).length := by
  decide

/-- One step of the decoding argument when both factorizations of the output are synchronized:
the outputs of the next codewords start at the same position. -/
private theorem step43_sync : ∀ (a₁ a₂ : Bool) (t₁ t₂ : Option (Fin 4)),
    (blk43 a₁ t₁ <+: blk43 a₂ t₂ ∨ blk43 a₂ t₂ <+: blk43 a₁ t₁) → a₁ = a₂ ∧
      ((blk43 a₁ t₁).length = (blk43 a₂ t₂).length ∨
        ((blk43 a₁ t₁).length + 1 = (blk43 a₂ t₂).length ∧ t₁ ∈ [some 2, some 3]) ∨
        ((blk43 a₂ t₂).length + 1 = (blk43 a₁ t₁).length ∧ t₂ ∈ [some 2, some 3])) := by
  decide

/-- One step of the decoding argument when the output of the next codeword of the second
factorization starts one letter later, and the first two letters of the next codeword of the
first factorization are not deleted. -/
private theorem step43_off : ∀ (a₁ a₂ : Bool) (t₁ t₂ : Option (Fin 4)),
    t₁ ∉ [some 0, some 1] →
    ((blk43 a₁ t₁).drop 1 <+: blk43 a₂ t₂ ∨ blk43 a₂ t₂ <+: (blk43 a₁ t₁).drop 1) → a₁ = a₂ ∧
      ((blk43 a₁ t₁).length = (blk43 a₂ t₂).length + 1 ∨
        ((blk43 a₁ t₁).length = (blk43 a₂ t₂).length ∧ t₁ ∈ [some 2, some 3])) := by
  decide

/-- The output of the `j`-th codeword of an ω-message over `example43` under a deletion. -/
private theorem exists_blk43 {ls : ωSequence (List Bool)} (h : ∀ k, ls k ∈ example43)
    {D : Set ℕ} (hD : IsWindowed 1 4 D) (j : ℕ) : ∃ a t, ls j = cw43 a ∧
      eraseFrom D 0 (ls.take (j + 1)).flatten = eraseFrom D 0 (ls.take j).flatten ++ blk43 a t ∧
        ∀ i : Fin 4, t = some i → 4 * j + i ∈ D := by
  have hlen := length_flatten_take (m := 4) fun k => by
    obtain ⟨a, ha⟩ := mem_example43.mp (h k); rw [ha]; rfl
  obtain ⟨a, ha⟩ := mem_example43.mp (h j)
  rw [take_succ', List.flatten_append, eraseFrom_append, zero_add, hlen, ha]
  rcases eraseFrom_eq_or_eraseIdx hD (4 * j) (w := cw43 a) (by simp [cw43]) with
    h₀ | ⟨i, hi, hiD, h₁⟩
  · exact ⟨a, none, rfl, by simp [h₀, blk43], by simp⟩
  · refine ⟨a, some ⟨i, by simpa [cw43] using hi⟩, rfl, by simp [h₁, blk43], ?_⟩
    rintro _ ⟨⟩
    exact hiD

/-- One step of the decoding argument: the next codewords agree, and the factorizations stay
synchronized or one letter apart. -/
private theorem step43 {s : ωSequence Bool} {D₁ D₂ : Set ℕ} (hD₁ : IsWindowed 1 4 D₁)
    (hD₂ : IsWindowed 1 4 D₂) {j L₁ L₂ k₁ k₂ : ℕ} {a₁ a₂ : Bool} {t₁ t₂ : Option (Fin 4)}
    (ht₁ : ∀ i : Fin 4, t₁ = some i → 4 * j + i ∈ D₁)
    (ht₂ : ∀ i : Fin 4, t₂ = some i → 4 * j + i ∈ D₂)
    (hB₁ : s.take L₁ ++ blk43 a₁ t₁ = s.take k₁) (hB₂ : s.take L₂ ++ blk43 a₂ t₂ = s.take k₂)
    (hst : L₁ = L₂ ∨ (L₂ = L₁ + 1 ∧ 4 * j ∉ D₁ ∧ 4 * j + 1 ∉ D₁)) :
    a₁ = a₂ ∧ (k₁ = k₂ ∨ (k₂ = k₁ + 1 ∧ 4 * (j + 1) ∉ D₁ ∧ 4 * (j + 1) + 1 ∉ D₁) ∨
      (k₁ = k₂ + 1 ∧ 4 * (j + 1) ∉ D₂ ∧ 4 * (j + 1) + 1 ∉ D₂)) := by
  have hseg : ∀ {L k : ℕ} {B : List Bool}, s.take L ++ B = s.take k →
      k = L + B.length ∧ B = (s.drop L).take B.length := by
    intro L k B h
    have hk : k = L + B.length := by simpa using (congrArg List.length h).symm
    subst hk
    exact ⟨rfl, List.append_cancel_left (h.trans (take_add _ _ _))⟩
  have hlate : ∀ {D : Set ℕ} {t : Option (Fin 4)}, IsWindowed 1 4 D →
      (∀ i : Fin 4, t = some i → 4 * j + i ∈ D) → t ∈ [some 2, some 3] →
        4 * (j + 1) ∉ D ∧ 4 * (j + 1) + 1 ∉ D := by
    intro D t hD ht htl
    obtain ⟨i, hi, h₁, h₂⟩ : ∃ i ∈ D, 4 * j + 2 ≤ i ∧ i ≤ 4 * j + 3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at htl
      rcases htl with rfl | rfl
      exacts [⟨_, ht 2 rfl, by simp, by simp⟩, ⟨_, ht 3 rfl, by simp, by simp⟩]
    constructor <;> intro hn <;> have := isWindowed_one_iff.mp hD i hi _ hn (by omega) <;> omega
  obtain ⟨hk₁, hb₁⟩ := hseg hB₁
  obtain ⟨hk₂, hb₂⟩ := hseg hB₂
  have hl₁ := three_le_length_blk43 a₁ t₁
  rcases hst with rfl | ⟨rfl, h0, h1⟩
  · have hcmp : blk43 a₁ t₁ <+: blk43 a₂ t₂ ∨ blk43 a₂ t₂ <+: blk43 a₁ t₁ := by
      rcases le_total (blk43 a₁ t₁).length (blk43 a₂ t₂).length with h | h
      · left; rw [hb₁, hb₂]; exact take_prefix_take_left _ _ _ h
      · right; rw [hb₁, hb₂]; exact take_prefix_take_left _ _ _ h
    obtain ⟨ha, hl⟩ := step43_sync a₁ a₂ t₁ t₂ hcmp
    refine ⟨ha, ?_⟩
    rcases hl with hl | ⟨hl, ht⟩ | ⟨hl, ht⟩
    · exact .inl (by omega)
    · exact .inr (.inl ⟨by omega, hlate hD₁ ht₁ ht⟩)
    · exact .inr (.inr ⟨by omega, hlate hD₂ ht₂ ht⟩)
  · have hd : (blk43 a₁ t₁).drop 1 = (s.drop (L₁ + 1)).take ((blk43 a₁ t₁).length - 1) := by
      rw [← drop_drop, take_drop, Nat.add_sub_cancel' (by omega), ← hb₁]
    have hcmp : (blk43 a₁ t₁).drop 1 <+: blk43 a₂ t₂ ∨ blk43 a₂ t₂ <+: (blk43 a₁ t₁).drop 1 := by
      rcases le_total ((blk43 a₁ t₁).length - 1) (blk43 a₂ t₂).length with h | h
      · left; rw [hd, hb₂]; exact take_prefix_take_left _ _ _ h
      · right; rw [hd, hb₂]; exact take_prefix_take_left _ _ _ h
    have ht : t₁ ∉ [some 0, some 1] := by
      intro ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      exacts [h0 (by simpa using ht₁ 0 rfl), h1 (by simpa using ht₁ 1 rfl)]
    obtain ⟨ha, hl⟩ := step43_off a₁ a₂ t₁ t₂ ht hcmp
    refine ⟨ha, ?_⟩
    rcases hl with hl | ⟨hl, ht⟩
    · exact .inl (by omega)
    · exact .inr (.inl ⟨by omega, hlate hD₁ ht₁ ht⟩)

/-- Two ω-messages over `example43` with a common output under `δ(1, 4)` coincide. Codeword by
codeword, the outputs of the two messages stay synchronized or one letter apart (`step43`). -/
private theorem eq_of_isDeletion_example43 {ls₁ ls₂ : ωSequence (List Bool)}
    (h₁ : ∀ k, ls₁ k ∈ example43) (h₂ : ∀ k, ls₂ k ∈ example43) {D₁ D₂ : Set ℕ}
    (hD₁ : IsWindowed 1 4 D₁) (hD₂ : IsWindowed 1 4 D₂) {s : ωSequence Bool}
    (hs₁ : IsDeletion D₁ (.inf ls₁.flatten) (.inf s))
    (hs₂ : IsDeletion D₂ (.inf ls₂.flatten) (.inf s)) : ls₁ = ls₂ := by
  have hpre : ∀ {ls : ωSequence (List Bool)} {D : Set ℕ}, (∀ k, ls k ∈ example43) →
      IsDeletion D (.inf ls.flatten) (.inf s) →
        ∀ j, ∃ k, eraseFrom D 0 (ls.take j).flatten = s.take k := by
    intro ls D h hs j
    rw [flatten_take (fun k => by obtain ⟨a, ha⟩ := mem_example43.mp (h k); simp [ha, cw43]) j]
    exact hs.exists_eraseFrom_take_eq _
  have key : ∀ j, (∀ i < j, ls₁ i = ls₂ i) ∧ ∃ L₁ L₂,
      eraseFrom D₁ 0 (ls₁.take j).flatten = s.take L₁ ∧
        eraseFrom D₂ 0 (ls₂.take j).flatten = s.take L₂ ∧
          (L₁ = L₂ ∨ (L₂ = L₁ + 1 ∧ 4 * j ∉ D₁ ∧ 4 * j + 1 ∉ D₁) ∨
            (L₁ = L₂ + 1 ∧ 4 * j ∉ D₂ ∧ 4 * j + 1 ∉ D₂)) := by
    intro j
    induction j with
    | zero => exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), 0, 0, by simp [take_zero],
        by simp [take_zero], .inl rfl⟩
    | succ j ih =>
      obtain ⟨hagree, L₁, L₂, hL₁, hL₂, hst⟩ := ih
      obtain ⟨a₁, t₁, hc₁, he₁, ht₁⟩ := exists_blk43 h₁ hD₁ j
      obtain ⟨a₂, t₂, hc₂, he₂, ht₂⟩ := exists_blk43 h₂ hD₂ j
      obtain ⟨k₁, hk₁⟩ := hpre h₁ hs₁ (j + 1)
      obtain ⟨k₂, hk₂⟩ := hpre h₂ hs₂ (j + 1)
      rw [he₁, hL₁] at hk₁
      rw [he₂, hL₂] at hk₂
      have hstep : a₁ = a₂ ∧ (k₁ = k₂ ∨ (k₂ = k₁ + 1 ∧ 4 * (j + 1) ∉ D₁ ∧
          4 * (j + 1) + 1 ∉ D₁) ∨ (k₁ = k₂ + 1 ∧ 4 * (j + 1) ∉ D₂ ∧ 4 * (j + 1) + 1 ∉ D₂)) := by
        rcases hst with hst | hst | hst
        · exact step43 hD₁ hD₂ ht₁ ht₂ hk₁ hk₂ (.inl hst)
        · exact step43 hD₁ hD₂ ht₁ ht₂ hk₁ hk₂ (.inr hst)
        · obtain ⟨ha, hk | hk | hk⟩ := step43 hD₂ hD₁ ht₂ ht₁ hk₂ hk₁ (.inr hst)
          exacts [⟨ha.symm, .inl hk.symm⟩, ⟨ha.symm, .inr (.inr hk)⟩, ⟨ha.symm, .inr (.inl hk)⟩]
      refine ⟨fun i hi => ?_, k₁, k₂, by rw [he₁, hL₁, hk₁], by rw [he₂, hL₂, hk₂], hstep.2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact hagree i hi
      · rw [hc₁, hc₂, hstep.1]
  exact ωSequence.ext fun i => (key (i + 1)).1 i (Nat.lt_succ_self i)

/-- **[JurgensenKonstantinidis1997, Example 4.3]** The code `{0011, 1100}` is
`(δ(1, 4), ω)`-correcting. The source asserts this without proof. The argument here is
original: the first letter of the output of a codeword `a a ¬a ¬a` is `a`, and reading two
factorizations of a common output codeword by codeword, their positions in the output stay
equal or one letter apart (`step43`), so the codewords agree. -/
theorem isOmegaCorrecting_deletion_example43 :
    (deletion 1 4 : Channel Bool).IsOmegaCorrecting example43 := by
  refine ⟨isOmegaCode_of_forall_length_eq (n := 4) (by omega) (by simp [example43]), ?_⟩
  rintro _ ⟨ls₁, h₁, rfl⟩ _ ⟨ls₂, h₂, rfl⟩ hne
  refine Set.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
  obtain ⟨D₁, hD₁, hdel₁⟩ := mem_outputs_deletion.mp hz₁
  obtain ⟨D₂, hD₂, hdel₂⟩ := mem_outputs_deletion.mp hz₂
  cases z with
  | fin z =>
    exact absurd ((preservesFiniteness_deletion (by omega) _ _ hz₁).mp trivial)
      (by simp [WordSchema.IsFin])
  | inf s => rw [eq_of_isDeletion_example43 h₁ h₂ hD₁ hD₂ hdel₁ hdel₂]

/-- The factorization `(u)(v)(u)(v)⋯` of `(uv)^ω` in Example 4.3, with `u = 0011` and
`v = 1100`. -/
def example43InputFactors : ωSequence (List Bool) :=
  .mk fun k => if k % 2 = 0 then [false, false, true, true] else [true, true, false, false]

/-- The factorization `(001)(110)(001)(110)⋯` of `w' = 001110001110⋯` in Example 4.3. -/
def example43OutputFactors : ωSequence (List Bool) :=
  .mk fun k => if k % 2 = 0 then [false, false, true] else [true, true, false]

/-- The factorization `(0011)(100)(011)(100)(011)⋯` of `w'` in Example 4.3. -/
def example43OutputFactors' : ωSequence (List Bool) :=
  .mk fun k => if k = 0 then [false, false, true, true]
    else if k % 2 = 1 then [true, false, false] else [false, true, true]

private theorem length_example43InputFactors (k : ℕ) :
    (example43InputFactors k).length = 4 := by
  simp only [example43InputFactors, get_fun]
  split_ifs <;> rfl

private theorem isWindowed_mod_four (r : ℕ) : IsWindowed 1 4 {i | i % 4 = r} :=
  isWindowed_one_iff.mpr fun i hi j hj _ => by simp only [Set.mem_ofPred_eq] at hi hj; omega

private theorem infinite_compl_mod_four (r : ℕ) : ({i | i % 4 = r} : Set ℕ)ᶜ.Infinite :=
  Set.infinite_of_forall_exists_gt fun a => by
    rcases Nat.lt_or_ge r 4 with h | h
    · exact ⟨4 * a + r + 1, by simp; omega, by omega⟩
    · exact ⟨4 * a + 4, by simp; omega, by omega⟩

/-- Deleting the last letter of every block of four letters. -/
private theorem eraseFrom_mod_four_three (j : ℕ) (b₀ b₁ b₂ b₃ : Bool) :
    eraseFrom {i | i % 4 = 3} (4 * j) [b₀, b₁, b₂, b₃] = [b₀, b₁, b₂] := by
  simp only [eraseFrom, Set.mem_ofPred_eq, show (4 * j) % 4 ≠ 3 by omega,
    show (4 * j + 1) % 4 ≠ 3 by omega, show (4 * j + 1 + 1) % 4 ≠ 3 by omega,
    show (4 * j + 1 + 1 + 1) % 4 = 3 by omega, ite_true, ite_false]

open Classical in
/-- Deleting the first letter of a block of four letters, if `4 j` is deleted. -/
private theorem eraseFrom_mod_four_zero {D : Set ℕ} (hD : D ⊆ {i | i % 4 = 0}) (j : ℕ)
    (b₀ b₁ b₂ b₃ : Bool) : eraseFrom D (4 * j) [b₀, b₁, b₂, b₃] =
      if 4 * j ∈ D then [b₁, b₂, b₃] else [b₀, b₁, b₂, b₃] := by
  have h : ∀ i, 4 * j < i → i < 4 * j + 4 → i ∉ D := fun i h₁ h₂ hi => by
    have := hD hi; simp only [Set.mem_ofPred_eq] at this; omega
  split_ifs with hj <;>
  simp only [eraseFrom, hj, h (4 * j + 1) (by omega) (by omega),
    h (4 * j + 1 + 1) (by omega) (by omega), h (4 * j + 1 + 1 + 1) (by omega) (by omega),
    ite_true, ite_false]

/-- The `k`-th factor of `example43OutputFactors` is the `k`-th factor of
`example43InputFactors` without its last letter. -/
private theorem eraseFrom_example43OutputFactors (s k : ℕ) :
    eraseFrom {i | i % 4 = 3} (4 * k) (example43InputFactors (s + k)) =
      example43OutputFactors (s + k) := by
  simp only [example43InputFactors, example43OutputFactors, get_fun]
  split_ifs <;> exact eraseFrom_mod_four_three _ _ _ _ _

/-- The `k`-th factor of `example43OutputFactors'` is the `k`-th factor of
`example43InputFactors`, without its first letter unless `k = 0`. The positions are counted
from the start of factor `s`. -/
private theorem eraseFrom_example43OutputFactors' (s k : ℕ) :
    eraseFrom {i | i % 4 = 0 ∧ (s = 0 → 4 ≤ i)} (4 * k) (example43InputFactors (s + k)) =
      example43OutputFactors' (s + k) := by
  have hD : ∀ b₀ b₁ b₂ b₃ : Bool, eraseFrom {i | i % 4 = 0 ∧ (s = 0 → 4 ≤ i)} (4 * k)
      [b₀, b₁, b₂, b₃] = if s + k = 0 then [b₀, b₁, b₂, b₃] else [b₁, b₂, b₃] := by
    intro b₀ b₁ b₂ b₃
    rw [eraseFrom_mod_four_zero (D := {i | i % 4 = 0 ∧ (s = 0 → 4 ≤ i)}) fun i hi => hi.1]
    split_ifs with h₁ h₂ h₂ <;> simp only [Set.mem_ofPred_eq] at h₁ <;> first | rfl | omega
  simp only [example43InputFactors, example43OutputFactors', get_fun]
  split_ifs <;> simp_all

/-- **[JurgensenKonstantinidis1997, Example 4.3]** With `u = 0011` and `v = 1100`, the word
`w' = 001110001110⋯ = (001)(110)(001)(110)⋯` is an output of `δ(1, 4)` on `(uv)^ω`: delete the
last letter of every codeword. -/
theorem mem_outputs_deletion_example43 :
    WordSchema.inf example43OutputFactors.flatten ∈
      (deletion 1 4).outputs (.inf example43InputFactors.flatten) := by
  refine mem_outputs_deletion.mpr ⟨_, isWindowed_mod_four 3, isDeletion_flatten
    (fun k => List.ne_nil_of_length_pos (by rw [length_example43InputFactors]; omega))
    (fun k => by simp only [example43OutputFactors, get_fun]; split_ifs <;> simp)
    (infinite_compl_mod_four 3) (eraseFrom_flatten_take length_example43InputFactors ?_)⟩
  simpa using eraseFrom_example43OutputFactors 0

private theorem flatten_get_of_length_eq {ls : ωSequence (List Bool)} {m : ℕ} (hm : 0 < m)
    (h : ∀ k, (ls k).length = m) (p : ℕ) : ls.flatten p = (ls (p / m))[p % m]! := by
  have hc : ∀ n, ls.cumLen n = m * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [cumLen_succ, ih, h, Nat.mul_succ]
  have hp := flatten_get_add ls (n := p / m) (k := p % m) (by rw [h]; exact Nat.mod_lt _ hm)
    (fun k => h k ▸ hm)
  rw [hc, Nat.div_add_mod] at hp
  rw [hp, getElem!_pos]

/-- The factorizations `example43OutputFactors` and `example43OutputFactors'` have the same
concatenation `w' = 001110001110⋯`. -/
private theorem flatten_example43OutputFactors' :
    example43OutputFactors'.flatten = example43OutputFactors.flatten := by
  have h3 : ∀ k, (example43OutputFactors k).length = 3 := fun k => by
    simp only [example43OutputFactors, get_fun]; split_ifs <;> rfl
  have h3' : ∀ k, (example43OutputFactors'.tail k).length = 3 := fun k => by
    simp only [example43OutputFactors', get_tail, get_fun, Nat.add_one_ne_zero, ↓reduceIte]
    split_ifs <;> rfl
  rw [← cons_flatten fun k => by
    simp only [example43OutputFactors', get_fun]; split_ifs <;> simp]
  ext p
  rw [flatten_get_of_length_eq (by omega) h3]
  have hhead : example43OutputFactors'.head = [false, false, true, true] := rfl
  rw [hhead]
  by_cases hp : p < 4
  · rw [get_append_left _ _ _ (by simpa using hp)]
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl <;> rfl
  · rw [get_append_right' (by simp; omega), flatten_get_of_length_eq (by omega) h3']
    simp only [example43OutputFactors, example43OutputFactors', get_tail, get_fun,
      List.length_cons, List.length_nil, Nat.add_one_ne_zero, ↓reduceIte]
    rw [show p / 3 % 2 = p % 6 / 3 by omega, show p % 3 = p % 6 % 3 by omega,
      show ((p - 4) / 3 + 1) % 2 = ((p % 6 + 2) % 6 / 3 + 1) % 2 by omega,
      show (p - 4) % 3 = (p % 6 + 2) % 6 % 3 by omega]
    have : p % 6 < 6 := Nat.mod_lt _ (by omega)
    generalize p % 6 = r at this ⊢
    revert r
    decide

/-- A factorization of an output of `δ(1, 4)` is admissible for a factorization of the input
into blocks of four letters if, for every `s`, a single set of deleted positions, counted from
the start of factor `s`, turns each factor of the input from `s` on into the corresponding factor
of the output. -/
private theorem isAdmissible_deletion_of_blocks {φ φ' : ωSequence (List Bool)}
    (hφ : ∀ k, (φ k).length = 4) (hφ' : ∀ k, φ' k ≠ []) (D : ℕ → Set ℕ)
    (hD : ∀ s, IsWindowed 1 4 (D s)) (hDinf : ∀ s, (D s)ᶜ.Infinite)
    (hblk : ∀ s k, eraseFrom (D s) (4 * k) (φ (s + k)) = φ' (s + k)) :
    (deletion 1 4).IsAdmissible (.inf φ.flatten) (.inf φ) (.inf φ'.flatten) (.inf φ') := by
  have hφd : ∀ s k, (φ.drop s k).length = 4 := fun s k => by rw [get_drop]; exact hφ _
  have htake : ∀ s j, eraseFrom (D s) 0 ((φ.drop s).take j).flatten =
      ((φ'.drop s).take j).flatten := fun s =>
    eraseFrom_flatten_take (hφd s) fun k => by rw [get_drop, get_drop]; exact hblk s k
  refine ⟨trivial, fun n n' _ s p _ => ⟨D s, hD s, ?_⟩⟩
  simp only [WordSchema.schema_atTime]
  rcases p with _ | p
  · have hne : ∀ k, φ.drop s k ≠ [] := fun k => List.ne_nil_of_length_pos (by rw [hφd]; omega)
    have hne' : ∀ k, φ'.drop s k ≠ [] := fun k => by rw [get_drop]; exact hφ' _
    simp only [WordSchema.segment]
    rw [WordSchema.flatten_inf_of_forall_ne_nil hne, WordSchema.flatten_inf_of_forall_ne_nil hne']
    exact isDeletion_flatten hne hne' (hDinf s) (htake s)
  · exact (htake s p).symm

/-- **[JurgensenKonstantinidis1997, Example 4.3]** The output `w' = 001110001110⋯` of
`δ(1, 4)` on `(uv)^ω` (`mem_outputs_deletion_example43`) has two different factorizations over
the outputs of codewords, `(001)(110)(001)(110)⋯` and `(0011)(100)(011)(100)(011)⋯`, and both
are `δ(1, 4)`-admissible for the factorization `(u)(v)(u)(v)⋯` of the input. -/
theorem isAdmissible_deletion_example43 :
    example43OutputFactors ≠ example43OutputFactors' ∧
      example43OutputFactors'.flatten = example43OutputFactors.flatten ∧
      (∀ k, .fin (example43OutputFactors k) ∈ (deletion 1 4).outputsOf example43 ∧
        .fin (example43OutputFactors' k) ∈ (deletion 1 4).outputsOf example43) ∧
      (deletion 1 4).IsAdmissible (.inf example43InputFactors.flatten) (.inf example43InputFactors)
        (.inf example43OutputFactors.flatten) (.inf example43OutputFactors) ∧
      (deletion 1 4).IsAdmissible (.inf example43InputFactors.flatten) (.inf example43InputFactors)
        (.inf example43OutputFactors.flatten) (.inf example43OutputFactors') := by
  have hin : ∀ k, example43InputFactors k ∈ example43 := fun k => by
    simp only [example43InputFactors, get_fun]; split_ifs <;> simp [example43]
  have hD₂ : ∀ s, IsWindowed 1 4 {i | i % 4 = 0 ∧ (s = 0 → 4 ≤ i)} := fun s =>
    isWindowed_one_iff.mpr fun i hi j hj _ => by
      simp only [Set.mem_ofPred_eq] at hi hj; omega
  have hinf₂ : ∀ s, ({i | i % 4 = 0 ∧ (s = 0 → 4 ≤ i)} : Set ℕ)ᶜ.Infinite := fun s =>
    (infinite_compl_mod_four 0).mono (Set.compl_subset_compl.mpr fun _ h => h.1)
  refine ⟨fun h => by
    have := congrArg (fun φ : ωSequence (List Bool) => φ 0) h
    simp [example43OutputFactors, example43OutputFactors', get_fun] at this,
    flatten_example43OutputFactors', fun k => ⟨?_, ?_⟩,
    isAdmissible_deletion_of_blocks length_example43InputFactors (fun k => by
      simp only [example43OutputFactors, get_fun]; split_ifs <;> simp) _
      (fun _ => isWindowed_mod_four 3) (fun _ => infinite_compl_mod_four 3)
      eraseFrom_example43OutputFactors, ?_⟩
  · exact Set.mem_biUnion (hin k) (mem_outputs_deletion.mpr ⟨_, isWindowed_mod_four 3,
      (by simpa using eraseFrom_example43OutputFactors k 0 : _ = _).symm⟩)
  · exact Set.mem_biUnion (hin k) (mem_outputs_deletion.mpr ⟨_, hD₂ k,
      (by simpa using eraseFrom_example43OutputFactors' k 0 : _ = _).symm⟩)
  · rw [← flatten_example43OutputFactors']
    exact isAdmissible_deletion_of_blocks length_example43InputFactors (fun k => by
      simp only [example43OutputFactors', get_fun]; split_ifs <;> simp) _ hD₂ hinf₂
      eraseFrom_example43OutputFactors'

/-- Under `δ(1, l)` with `2 ≤ l`, an output on a codeword of `example43` begins with the same
letter as the codeword. -/
private theorem firstLetter_example43 {u : List Bool} (hu : u ∈ example43) {w y : WordSchema Bool}
    (hy : y ∈ (deletion 1 4).outputs (.fin u ++ w)) : firstLetter y = u.head? := by
  obtain ⟨a, rfl⟩ := mem_example43.mp hu
  exact firstLetter_of_mem_outputs_deletion (by omega) hy

/-- **[JurgensenKonstantinidis1997, Example 4.3]**, first conclusion of Definition 4.4 with
delay `0`: if `x` is an output of `δ(1, 4)` on a codeword `u` of `{0011, 1100}` and `x w'` is an
output on `u' w` for a codeword `u'` and any word schema `w`, then `u = u'`. The second
conclusion, that `w'` is an output on `w`, fails
(`not_isRightDecodableLeOmega_deletion_example43`). -/
theorem eq_of_mem_outputs_deletion_example43 {u u' x : List Bool} (hu : u ∈ example43)
    (hu' : u' ∈ example43) {w w' : WordSchema Bool}
    (hx : .fin x ∈ (deletion 1 4).outputs (.fin u))
    (hxw : .fin x ++ w' ∈ (deletion 1 4).outputs (.fin u' ++ w)) : u = u' := by
  have h₁ := firstLetter_example43 hu (w := .fin []) (by rwa [WordSchema.append_nil])
  have h₂ := firstLetter_example43 hu' hxw
  have hx0 : x ≠ [] := by
    rintro rfl
    obtain ⟨a, rfl⟩ := mem_example43.mp hu
    simp [firstLetter, cw43] at h₁
  rw [firstLetter_fin_append hx0] at h₂
  obtain ⟨a, rfl⟩ := mem_example43.mp hu
  obtain ⟨a', rfl⟩ := mem_example43.mp hu'
  simp only [firstLetter, cw43, List.head?_cons] at h₁ h₂
  rw [← Option.some_inj.mp (h₁.symm.trans h₂)]

/-- `(x)(λ)` is admissible for `(u)(λ)` when `x` is an output on `u`. -/
private theorem isAdmissibleFor_deletion_nil {u x : List Bool}
    (hx : .fin x ∈ (deletion 1 4).outputs (.fin u)) :
    (deletion 1 4).IsAdmissibleFor [x, []] [u, []] := by
  refine (ignoresTime_deletion 1 4).isAdmissibleFor_iff.mpr ⟨by simpa using hx, rfl,
    fun s p hp hsp => ?_⟩
  simp only [List.length_cons, List.length_nil] at hsp
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (s = 0 ∧ p = 1) ∨ (s = 1 ∧ p = 1) ∨
      (s = 0 ∧ p = 2) := by omega
  · simpa using hx
  · simpa using mem_outputs_deletion_self 1 4 (.fin [])
  · simpa using hx

private theorem mem_outputs_zeroZeroOne :
    WordSchema.fin [false, false, true] ∈
      (deletion 1 4 : Channel Bool).outputs (.fin [false, false, true, true]) := by
  rw [outputs_deletion_one_of_length_le (by simp)]
  exact .inr ⟨3, by simp, rfl⟩

/-- **[JurgensenKonstantinidis1997, Example 4.3]** The claim that `{0011, 1100}` is right
`(δ(1, 4), ω)`-decodable with delay `0` fails for Definition 4.4 with `η = ≤ω`, already for an
ω-message `w`: with `u = u' = 0011` and `w = (0011)^ω`, the word `x = 001` is an output on `u`
and `x w'` with `w' = 1(0011)^ω` is the error-free output on `u' w`, but `w'` is not an output
on `w`, since every output on `w` starts with `0`. (Definition 4.4 takes `d ∈ ℕ`, the positive
integers by p. 516; like `Channel.IsRightDecodable`, `Channel.IsRightDecodableLeOmega` also
admits `d = 0`, the delay of the example.) -/
theorem not_isRightDecodableLeOmega_deletion_example43 :
    ¬(deletion 1 4 : Channel Bool).IsRightDecodableLeOmega example43 0 := by
  intro h
  set F := (ωSequence.const [false, false, true, true]).flatten with hF
  have hFF : WordSchema.inf F = .fin [false, false, true, true] ++ .inf F := by
    rw [WordSchema.fin_append_inf]
    conv_lhs => rw [hF, ← cons_flatten (fun _ => by simp)]
    rfl
  have hu : [false, false, true, true] ∈ example43 := by simp [example43]
  have hx : WordSchema.fin [false, false, true] ++ .inf ([true] ++ω F) =
      .fin [false, false, true, true] ++ .inf F := by
    simp only [WordSchema.fin_append_inf]
    rw [← append_append_ωSequence]
    rfl
  obtain ⟨-, hw'⟩ := h (.inf F) (.inr ⟨_, fun _ => hu, rfl⟩) (.inf ([true] ++ω F))
    [false, false, true] [] _ hu _ hu [] rfl (by simp)
    (hx ▸ mem_outputs_deletion_self 1 4 _) ⟨.inf ([true] ++ω F), by simp⟩
    (isAdmissibleFor_deletion_nil mem_outputs_zeroZeroOne)
  rw [hFF] at hw'
  have := firstLetter_example43 hu hw'
  simp [firstLetter] at this

/-- **[JurgensenKonstantinidis1997, Example 4.3]** `{0011, 1100}` is not right
`(δ(1, 4), *)`-decodable with delay `0`: with `u = u' = 0011` and `w = λ`, the word `x = 001` is
an output on `u` and a prefix of the output `0011` on `u' w`, but `1` is not an output on `λ`. -/
theorem not_isRightDecodable_deletion_example43 :
    ¬(deletion 1 4 : Channel Bool).IsRightDecodable example43 0 := by
  intro h
  have hu : [false, false, true, true] ∈ example43 := by simp [example43]
  obtain ⟨-, hw'⟩ := h [] ⟨[], by simp, rfl⟩ [true] [false, false, true] [] _ hu _ hu [] rfl
    (by simp) (by simpa using mem_outputs_deletion_self 1 4 (.fin [false, false, true, true]))
    (List.nil_prefix) (isAdmissibleFor_deletion_nil mem_outputs_zeroZeroOne)
  rw [outputs_deletion_one_of_length_le (by simp)] at hw'
  simp at hw'

end Channel

end Cslib.Language
