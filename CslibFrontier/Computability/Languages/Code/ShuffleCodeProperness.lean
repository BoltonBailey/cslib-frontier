/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.ShuffleCodes
import CslibFrontier.Computability.Languages.Code.ShuffleCodeFiniteness
import CslibFrontier.Foundations.Data.List.SumBounds

/-!
# Properness of the inclusions among shuffle codes of index `n`

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §6, p. 552 and Fig. 6.1, p. 553]
state that all inclusions of Fig. 6.1 between the classes of `iₙ`-, `oₙ`-, `pₙ`- and `sₙ`-codes
are proper, and give separating languages over `{0, 1}`. The inclusions themselves are in
`CslibFrontier.Computability.Languages.Code.ShuffleCodes`; this file proves that the source's
languages separate the classes. Words are lists of `Bool`, with `false` for `0` and `true`
for `1`. The source takes `n ≥ 1`. The separations for `{(0ᵏ1ᵏ)ⁿ0ᵏ | k ≥ 1}` and
`{(01)ⁿ0, 1ⁿ}` also hold at `n = 0`, so those two statements have no hypothesis on `n`; the
other four assume `0 < n`, without which they fail.

## Main results

* `Cslib.Language.isAntichain_iShuffle_oShuffle_not_pShuffle_sShuffle_succ`:
  `{(0ᵏ1ᵏ)ⁿ0ᵏ | k ≥ 1}` is in `iₙ ∩ oₙ` but not in `pₙ₊₁ ∪ sₙ₊₁`.
* `Cslib.Language.isAntichain_pShuffle_sShuffle_not_iShuffle_oShuffle`:
  `{(0ᵏ1ᵏ)ⁿ | k ≥ 1}` is in `pₙ ∩ sₙ` but not in `iₙ ∪ oₙ`.
* `Cslib.Language.isAntichain_oShuffle_not_iShuffle`: `{(01)ⁿ0, 1ⁿ}` is in `oₙ` but not `iₙ`.
* `Cslib.Language.isAntichain_iShuffle_not_oShuffle`: `{(01)ⁿ0, 0ⁿ⁺¹}` is in `iₙ` but not `oₙ`.
* `Cslib.Language.isAntichain_pShuffle_not_sShuffle`: `{1ⁿ, (01)ⁿ}` is in `pₙ` but not `sₙ`.
* `Cslib.Language.isAntichain_sShuffle_not_pShuffle`: `{1ⁿ, (10)ⁿ}` is in `sₙ` but not `pₙ`.

Together with the inclusions of `ShuffleCodes`, these make every line of Fig. 6.1 a proper
inclusion: `pₙ, sₙ ⊊ pₙ ∪ sₙ`, `pₙ ∩ sₙ ⊊ pₙ, sₙ`, `iₙ ∪ oₙ ⊊ pₙ ∩ sₙ`, `iₙ, oₙ ⊊ iₙ ∪ oₙ`,
`iₙ ∩ oₙ ⊊ iₙ, oₙ`, `pₙ₊₁ ∪ sₙ₊₁ ⊊ iₙ ∩ oₙ` and `pₙ₊₁, sₙ₊₁ ⊊ pₙ₊₁ ∪ sₙ₊₁`.

## Implementation notes

The words `(0ᵏ1ᵏ)ⁿ0ᵏ` and `(0ᵏ1ᵏ)ⁿ` are read positionally (letter `i` is `1` iff `⌊i / k⌋` is
odd). For `k ≠ k'`, a common factor of such words with block lengths `k` and `k'` changes letter
at most once, and a common prefix or suffix not at all; counting letter changes over the factors
of an insertion then rules out the insertions of index `n`. For the two-word languages, a factor
of `1ⁿ` or `0ⁿ⁺¹` occurring in `(01)ⁿ0` has length at most `1`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open List

/-! ### Alternating block words -/

/-- Letter `i` of the infinite word `0ᵏ1ᵏ0ᵏ1ᵏ⋯` (`false` = 0, `true` = 1). -/
private def bit (k i : ℕ) : Bool := decide (i / k % 2 = 1)

private theorem bit_ne_bit_succ_iff {k i : ℕ} :
    bit k i ≠ bit k (i + 1) ↔ (i + 1) % k = 0 := by
  rw [bit, bit, Nat.succ_div, ← Nat.dvd_iff_mod_eq_zero]
  split_ifs with h
  · simp [h]
    omega
  · simp [h]

/-- The word `0ᵏ1ᵏ0ᵏ⋯` with `m` blocks. -/
private def blocks (k m : ℕ) : List Bool := (range (m * k)).map (bit k)

private theorem blocks_succ (k m : ℕ) :
    blocks k (m + 1) = blocks k m ++ replicate k (decide (m % 2 = 1)) := by
  rw [blocks, blocks, Nat.succ_mul, range_add, map_append, map_map]
  congr 1
  refine eq_replicate_iff.mpr ⟨by simp, fun b hb => ?_⟩
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hb
  have hi := mem_range.mp hi
  have hk : 0 < k := by omega
  have : (m * k + i) / k = m := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hi, Nat.zero_add]
  simp [bit, this]

private theorem flatten_replicate_eq_blocks (k n : ℕ) :
    (replicate n (replicate k false ++ replicate k true)).flatten = blocks k (2 * n) := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    rw [replicate_succ', flatten_append, flatten_singleton, ih,
      show 2 * (n + 1) = 2 * n + 1 + 1 by omega, blocks_succ, blocks_succ, append_assoc]
    simp [Nat.add_mod]

private theorem blocks_odd (k n : ℕ) :
    (replicate n (replicate k false ++ replicate k true)).flatten ++ replicate k false =
      blocks k (2 * n + 1) := by
  rw [blocks_succ, flatten_replicate_eq_blocks]
  simp

/-- Rotating a periodic word: `x (y x)ⁿ = (x y)ⁿ x`. -/
private theorem rotate_replicate {α : Type*} (x y : List α) (n : ℕ) :
    x ++ (replicate n (y ++ x)).flatten = (replicate n (x ++ y)).flatten ++ x := by
  induction n with
  | zero => simp
  | succ n ih => simp only [replicate_succ, flatten_cons, append_assoc, ih]

private theorem getElem?_blocks {k m i : ℕ} (hi : i < m * k) :
    (blocks k m)[i]? = some (bit k i) := by
  simp [blocks, hi]

/-- Letters of a factor of `blocks k m` read off `bit k`. -/
private theorem getElem?_of_append_eq_blocks {k m : ℕ} {p x q : List Bool}
    (h : p ++ x ++ q = blocks k m) :
    p.length + x.length + q.length = m * k ∧
      ∀ j < x.length, x[j]? = some (bit k (p.length + j)) := by
  have hlen : p.length + x.length + q.length = m * k := by
    simpa [blocks, Nat.add_assoc] using congrArg length h
  refine ⟨hlen, fun j hj => ?_⟩
  have := congrArg (·[p.length + j]?) h
  rw [append_assoc, getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    getElem?_append_left hj, getElem?_blocks (by omega)] at this
  exact this

/-! ### Counting letter changes -/

/-- The number of positions `j` with `x[j] ≠ x[j + 1]`. -/
private def changes (x : List Bool) : ℕ :=
  ((Finset.range x.length).filter fun j => j + 1 < x.length ∧ x[j]? ≠ x[j + 1]?).card

private theorem changes_append_le (x y : List Bool) :
    changes (x ++ y) ≤ changes x + changes y + 1 := by
  let A := (Finset.range x.length).filter fun j => j + 1 < x.length ∧ x[j]? ≠ x[j + 1]?
  let B := (Finset.range y.length).filter fun j => j + 1 < y.length ∧ y[j]? ≠ y[j + 1]?
  have hsub : (Finset.range (x ++ y).length).filter
      (fun j => j + 1 < (x ++ y).length ∧ (x ++ y)[j]? ≠ (x ++ y)[j + 1]?) ⊆
      A ∪ B.image (· + x.length) ∪ {x.length - 1} := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, length_append] at hj
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image,
      Finset.mem_singleton, A, B]
    rcases lt_trichotomy (j + 1) x.length with h | h | h
    · rw [getElem?_append_left (by omega), getElem?_append_left h] at hj
      exact .inl (.inl ⟨by omega, h, hj.2.2⟩)
    · exact .inr (by omega)
    · rw [getElem?_append_right (by omega), getElem?_append_right (by omega)] at hj
      refine .inl (.inr ⟨j - x.length, ⟨by omega, by omega, ?_⟩, by omega⟩)
      rw [show j - x.length + 1 = j + 1 - x.length by omega]
      exact hj.2.2
  calc changes (x ++ y) ≤ (A ∪ B.image (· + x.length) ∪ {x.length - 1}).card :=
        Finset.card_le_card hsub
    _ ≤ A.card + (B.image (· + x.length)).card + 1 :=
        (Finset.card_union_le _ _).trans (by simpa using Finset.card_union_le _ _)
    _ ≤ changes x + changes y + 1 := by
        have := Finset.card_image_le (s := B) (f := (· + x.length))
        change A.card + _ + 1 ≤ A.card + B.card + 1
        omega

private theorem changes_flatten_add_one_le :
    ∀ {xs : List (List Bool)}, xs ≠ [] →
      changes xs.flatten + 1 ≤ (xs.map (changes · + 1)).sum
  | [], h => absurd rfl h
  | [x], _ => by simp
  | x :: y :: rest, _ => by
    have := changes_flatten_add_one_le (xs := y :: rest) (by simp)
    have := changes_append_le x (y :: rest).flatten
    simp only [flatten_cons, map_cons, sum_cons] at *
    omega

private theorem le_changes_blocks {k m : ℕ} (hk : 0 < k) : m ≤ changes (blocks k (m + 1)) := by
  refine Finset.le_card_of_inj_on_range (fun i => i * k + (k - 1)) (fun i hi => ?_)
    (fun i _ j _ hij => Nat.eq_of_mul_eq_mul_right hk (by omega))
  have him : i * k + k ≤ m * k := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right k (Nat.succ_le_of_lt hi)
  have hlen : (blocks k (m + 1)).length = m * k + k := by simp [blocks, Nat.succ_mul]
  have h1 : i * k + (k - 1) + 1 = (i + 1) * k := by rw [Nat.succ_mul]; omega
  simp only [Finset.mem_filter, Finset.mem_range, hlen]
  rw [getElem?_blocks (by rw [Nat.succ_mul]; omega),
    getElem?_blocks (by rw [Nat.succ_mul]; omega), ne_eq, Option.some_inj, ← ne_eq,
    bit_ne_bit_succ_iff, h1, Nat.mul_mod_left]
  exact ⟨by omega, by omega, rfl⟩

/-! ### Common factors of block words of different block lengths -/

/-- Arithmetic core: if `i₁ < i₂` are block starts of `0ᵏ'1ᵏ'⋯` read from `t`, and every block
start of `0ᵏ1ᵏ⋯` read from `s` strictly between them is one too, then `i₁` cannot be a block
start of the latter when `k < k'`. -/
private theorem false_of_mod_eq_zero_of_lt {k k' s t i₁ i₂ : ℕ} (hk : 0 < k) (hkk : k < k')
    (h12 : i₁ < i₂) (hP : ∀ i, i₁ < i → i < i₂ → (s + i) % k = 0 → (t + i) % k' = 0)
    (h₁ : (t + i₁) % k' = 0) (h₂ : (t + i₂) % k' = 0) (h₁' : (s + i₁) % k = 0) : False := by
  have hd : k' ∣ i₂ - i₁ := by
    have := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero h₂) (Nat.dvd_of_mod_eq_zero h₁)
    rwa [show t + i₂ - (t + i₁) = i₂ - i₁ by omega] at this
  have := Nat.le_of_dvd (by omega) hd
  have h3 := hP (i₁ + k) (by omega) (by omega) (by
    rw [← Nat.add_assoc, Nat.add_mod_right, h₁'])
  have := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero h3) (Nat.dvd_of_mod_eq_zero h₁)
  rw [show t + (i₁ + k) - (t + i₁) = k by omega] at this
  exact absurd (Nat.le_of_dvd hk this) (by omega)

private theorem ne_iff_mod {k s : ℕ} {x : List Bool}
    (hx : ∀ j < x.length, x[j]? = some (bit k (s + j))) {j : ℕ} (hj : j + 1 < x.length) :
    x[j]? ≠ x[j + 1]? ↔ (s + (j + 1)) % k = 0 := by
  rw [hx j (by omega), hx (j + 1) hj, ne_eq, Option.some_inj, ← ne_eq, ← Nat.add_assoc,
    bit_ne_bit_succ_iff]

/-- A word read off both `bit k` at offset `s` and `bit k'` at offset `t` cannot have two
positions `i₁ < i₂ ≤ x.length` at which both readings start a new block. -/
private theorem false_of_two_block_starts {k k' s t i₁ i₂ : ℕ} {x : List Bool} (hk : 0 < k)
    (hk' : 0 < k') (hne : k ≠ k') (hx : ∀ j < x.length, x[j]? = some (bit k (s + j)))
    (hx' : ∀ j < x.length, x[j]? = some (bit k' (t + j))) (h12 : i₁ < i₂)
    (hi₂ : i₂ ≤ x.length) (h₁ : (s + i₁) % k = 0) (h₁' : (t + i₁) % k' = 0)
    (h₂ : (s + i₂) % k = 0) (h₂' : (t + i₂) % k' = 0) : False := by
  have hP : ∀ i, i₁ < i → i < i₂ → ((s + i) % k = 0 ↔ (t + i) % k' = 0) := fun i _ _ => by
    have hi : i - 1 + 1 = i := by omega
    rw [← hi, ← ne_iff_mod hx (by omega), ← ne_iff_mod hx' (by omega)]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact false_of_mod_eq_zero_of_lt hk h h12 (fun i h1 h2 => (hP i h1 h2).1) h₁' h₂' h₁
  · exact false_of_mod_eq_zero_of_lt hk' h h12 (fun i h1 h2 => (hP i h1 h2).2) h₁ h₂ h₁'

private theorem mem_changes_iff {x : List Bool} {j : ℕ} :
    j ∈ (Finset.range x.length).filter (fun j => j + 1 < x.length ∧ x[j]? ≠ x[j + 1]?) ↔
      j + 1 < x.length ∧ x[j]? ≠ x[j + 1]? := by
  simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  omega

/-- A common factor of two block words of different block lengths has at most one change. -/
private theorem changes_le_one {k k' m m' : ℕ} (hk : 0 < k) (hk' : 0 < k') (hne : k ≠ k')
    {x : List Bool} (h : x <:+: blocks k m) (h' : x <:+: blocks k' m') : changes x ≤ 1 := by
  obtain ⟨p, q, hpq⟩ := h
  obtain ⟨p', q', hpq'⟩ := h'
  have hx := (getElem?_of_append_eq_blocks hpq).2
  have hx' := (getElem?_of_append_eq_blocks hpq').2
  by_contra hc
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_le hc)
  rw [mem_changes_iff] at ha hb
  wlog hlt : a < b generalizing a b
  · exact this b hb a ha (Ne.symm hab) (by omega)
  exact false_of_two_block_starts hk hk' hne hx hx' (Nat.succ_lt_succ hlt) hb.1.le
    ((ne_iff_mod hx ha.1).1 ha.2) ((ne_iff_mod hx' ha.1).1 ha.2)
    ((ne_iff_mod hx hb.1).1 hb.2) ((ne_iff_mod hx' hb.1).1 hb.2)

/-- A common prefix of two block words of different block lengths has no change. -/
private theorem changes_eq_zero_of_prefix {k k' m m' : ℕ} (hk : 0 < k) (hk' : 0 < k')
    (hne : k ≠ k') {x : List Bool} (h : x <+: blocks k m) (h' : x <+: blocks k' m') :
    changes x = 0 := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨q', hq'⟩ := h'
  have hx := (getElem?_of_append_eq_blocks (p := []) (by simpa using hq)).2
  have hx' := (getElem?_of_append_eq_blocks (p := []) (by simpa using hq')).2
  by_contra hc
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
  rw [mem_changes_iff] at ha
  exact false_of_two_block_starts (i₁ := 0) hk hk' hne hx hx' (Nat.succ_pos a) ha.1.le
    (by simp) (by simp) ((ne_iff_mod hx ha.1).1 ha.2) ((ne_iff_mod hx' ha.1).1 ha.2)

/-- A common suffix of two block words of different block lengths has no change. -/
private theorem changes_eq_zero_of_suffix {k k' m m' : ℕ} (hk : 0 < k) (hk' : 0 < k')
    (hne : k ≠ k') {x : List Bool} (h : x <:+ blocks k m) (h' : x <:+ blocks k' m') :
    changes x = 0 := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨p', hp'⟩ := h'
  obtain ⟨hl, hx⟩ := getElem?_of_append_eq_blocks (q := []) (by simpa using hp)
  obtain ⟨hl', hx'⟩ := getElem?_of_append_eq_blocks (q := []) (by simpa using hp')
  by_contra hc
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
  rw [mem_changes_iff] at ha
  refine false_of_two_block_starts hk hk' hne hx hx' ha.1 le_rfl
    ((ne_iff_mod hx ha.1).1 ha.2) ((ne_iff_mod hx' ha.1).1 ha.2) ?_ ?_
  · simp only [length_nil, Nat.add_zero] at hl
    rw [hl, Nat.mul_mod_left]
  · simp only [length_nil, Nat.add_zero] at hl'
    rw [hl', Nat.mul_mod_left]

/-! ### Factors of an insertion -/

private theorem infix_weave {α : Type*} {ps : List (List α × List α)} {p : List α × List α}
    (hp : p ∈ ps) : p.1 <:+: weave ps ∧ p.2 <:+: weave ps := by
  have h : p.1 ++ p.2 <:+: weave ps := infix_of_mem_flatten (mem_map_of_mem hp)
  exact ⟨(prefix_append _ _).isInfix.trans h, (suffix_append _ _).isInfix.trans h⟩

/-! ### The block languages `{(0ᵏ1ᵏ)ⁿ0ᵏ}` and `{(0ᵏ1ᵏ)ⁿ}` -/

private theorem not_iShuffle_blocks_odd {n k k' : ℕ} (hk : 0 < k) (hk' : 0 < k')
    (hne : k ≠ k') : ¬ IShuffle n (blocks k (2 * n + 1)) (blocks k' (2 * n + 1)) := by
  rintro ⟨v₀, ps, rfl, hu, hv⟩
  have hpc : ∀ x ∈ ps.map Prod.fst, changes x ≤ 1 := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hx
    exact changes_le_one hk hk' hne (hu ▸ infix_of_mem_flatten hx)
      (hv ▸ (infix_weave hp).1.trans (suffix_append _ _).isInfix)
  have hne' : ps.map Prod.fst ≠ [] := fun h => by
    have := congrArg length hu
    simp [h, blocks] at this
    omega
  have h1 := changes_flatten_add_one_le hne'
  have h2 := List.sum_map_le_length_mul (R := ℕ) (f := (changes · + 1)) (c := 2) fun x hx => by
    have := hpc x hx; omega
  have h3 := le_changes_blocks (m := 2 * ps.length) hk
  rw [hu] at h3
  simp only [Nat.cast_id, length_map] at h2
  omega

private theorem not_oShuffle_blocks_odd {n k k' : ℕ} (hk : 0 < k) (hk' : 0 < k')
    (hne : k ≠ k') : ¬ OShuffle n (blocks k (2 * n + 1)) (blocks k' (2 * n + 1)) := by
  rintro ⟨u₀, ps, rfl, hu, hv⟩
  rcases ps.eq_nil_or_concat with rfl | ⟨ps', p, rfl⟩
  · have := congrArg length (hu.trans (by simpa [weave] using hv.symm))
    exact hne (by simpa [blocks] using this)
  rw [concat_eq_append] at hu hv
  have h0 : changes u₀ = 0 := changes_eq_zero_of_prefix hk hk' hne (hu ▸ prefix_append _ _)
    (hv ▸ prefix_append _ _)
  have hsu : p.2 <:+ blocks k (2 * (ps' ++ [p]).length + 1) := by
    rw [hu]; simpa using suffix_append (u₀ ++ (ps'.map Prod.snd).flatten) p.2
  have hsv : p.2 <:+ blocks k' (2 * (ps' ++ [p]).length + 1) := by
    rw [hv]; simpa [weave] using suffix_append (u₀ ++ weave ps' ++ p.1) p.2
  have hp := changes_eq_zero_of_suffix hk hk' hne hsu hsv
  have hpc : ∀ x ∈ ps'.map Prod.snd, changes x + 1 ≤ 2 := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hx
    have hiu : q.2 <:+: blocks k (2 * (ps' ++ [p]).length + 1) := by
      rw [hu]
      exact (infix_of_mem_flatten hx).trans (by simp)
    have hiv : q.2 <:+: blocks k' (2 * (ps' ++ [p]).length + 1) := by
      rw [hv]
      exact (infix_weave hq).2.trans (by simp [weave_append])
    have := changes_le_one hk hk' hne hiu hiv
    omega
  have h1 := changes_flatten_add_one_le (xs := u₀ :: (ps'.map Prod.snd ++ [p.2])) (by simp)
  have h2 := List.sum_map_le_length_mul (R := ℕ) hpc
  rw [Nat.cast_id] at h2
  have h3 := le_changes_blocks (m := 2 * (ps' ++ [p]).length) hk
  rw [hu] at h3
  simp only [map_append, map_cons, map_nil, flatten_cons, flatten_append, flatten_nil,
    append_nil, sum_cons, sum_append, sum_nil, h0, hp, length_map, length_append,
    length_singleton] at h1 h2 h3
  omega

private theorem not_pShuffle_blocks_even {n k k' : ℕ} (hn : 0 < n) (hk : 0 < k) (hk' : 0 < k')
    (hne : k ≠ k') : ¬ PShuffle n (blocks k (2 * n)) (blocks k' (2 * n)) := by
  rintro ⟨ps, rfl, hu, hv⟩
  rcases ps with _ | ⟨p, ps'⟩
  · simp at hn
  have h0 : changes p.1 = 0 := changes_eq_zero_of_prefix hk hk' hne
    (by rw [hu]; simp [prefix_append]) (by rw [hv]; simp [append_assoc, prefix_append])
  have hpc : ∀ x ∈ ps'.map Prod.fst, changes x + 1 ≤ 2 := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hx
    have hiu : q.1 <:+: blocks k (2 * (p :: ps').length) := by
      rw [hu]
      exact (infix_of_mem_flatten hx).trans (by simpa using (suffix_append _ _).isInfix)
    have hiv : q.1 <:+: blocks k' (2 * (p :: ps').length) := by
      rw [hv]
      exact (infix_weave hq).1.trans
        (by simpa [append_assoc] using (suffix_append (p.1 ++ p.2) _).isInfix)
    have := changes_le_one hk hk' hne hiu hiv
    omega
  have h1 := changes_flatten_add_one_le (xs := p.1 :: ps'.map Prod.fst) (by simp)
  have h2 := List.sum_map_le_length_mul (R := ℕ) hpc
  rw [Nat.cast_id] at h2
  have h3 := le_changes_blocks (m := 2 * ps'.length + 1) hk
  rw [show 2 * ps'.length + 1 + 1 = 2 * (p :: ps').length by simp; omega, hu] at h3
  simp only [map_cons, flatten_cons, sum_cons, h0, length_map] at h1 h2 h3
  omega

private theorem not_sShuffle_blocks_even {n k k' : ℕ} (hn : 0 < n) (hk : 0 < k) (hk' : 0 < k')
    (hne : k ≠ k') : ¬ SShuffle n (blocks k (2 * n)) (blocks k' (2 * n)) := by
  rintro ⟨ps, rfl, hu, hv⟩
  rcases ps.eq_nil_or_concat with rfl | ⟨ps', p, rfl⟩
  · simp at hn
  rw [concat_eq_append] at hu hv
  have hsu : p.2 <:+ blocks k (2 * (ps' ++ [p]).length) := by
    rw [hu]; simp
  have hsv : p.2 <:+ blocks k' (2 * (ps' ++ [p]).length) := by
    rw [hv]; simpa [weave] using suffix_append (weave ps' ++ p.1) p.2
  have hp := changes_eq_zero_of_suffix hk hk' hne hsu hsv
  have hpc : ∀ x ∈ ps'.map Prod.snd, changes x + 1 ≤ 2 := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hx
    have hiu : q.2 <:+: blocks k (2 * (ps' ++ [p]).length) := by
      rw [hu]
      exact (infix_of_mem_flatten hx).trans (by simpa using (prefix_append _ _).isInfix)
    have hiv : q.2 <:+: blocks k' (2 * (ps' ++ [p]).length) := by
      rw [hv]
      exact (infix_weave hq).2.trans (by simpa [weave_append] using (prefix_append _ _).isInfix)
    have := changes_le_one hk hk' hne hiu hiv
    omega
  have h1 := changes_flatten_add_one_le (xs := ps'.map Prod.snd ++ [p.2]) (by simp)
  have h2 := List.sum_map_le_length_mul (R := ℕ) hpc
  rw [Nat.cast_id] at h2
  have h3 := le_changes_blocks (m := 2 * ps'.length + 1) hk
  rw [show 2 * ps'.length + 1 + 1 = 2 * (ps' ++ [p]).length by simp; omega, hu] at h3
  simp only [map_append, map_cons, map_nil, flatten_append, flatten_cons, flatten_nil,
    append_nil, sum_append, sum_cons, sum_nil, hp, length_map] at h1 h2 h3
  omega

/-! ### Two-word languages over `{0, 1}` -/

private theorem eq_replicate_of_infix {N : ℕ} {b : Bool} {x : List Bool}
    (h : x <:+: replicate N b) : ∀ j < x.length, x[j]? = some b := fun j hj => by
  rw [getElem?_eq_getElem hj, eq_of_mem_replicate (h.subset (getElem_mem hj))]

/-- A constant factor of `0101⋯` has length at most `1`. -/
private theorem length_le_one {N m : ℕ} {b : Bool} {x : List Bool} (h : x <:+: replicate N b)
    (h' : x <:+: blocks 1 m) : x.length ≤ 1 := by
  obtain ⟨p, q, hpq⟩ := h'
  have hx := (getElem?_of_append_eq_blocks hpq).2
  have hb := eq_replicate_of_infix h
  by_contra hc
  have := (ne_iff_mod hx (j := 0) (by omega)).2 (Nat.mod_one _)
  rw [hb 0 (by omega), hb 1 (by omega)] at this
  exact this rfl

/-- A prefix of a block word that consists of `1`s only is empty. -/
private theorem eq_nil_of_prefix {N k m : ℕ} {x : List Bool} (h : x <:+: replicate N true)
    (h' : x <+: blocks k m) : x = [] := by
  obtain ⟨q, hq⟩ := h'
  have hx := (getElem?_of_append_eq_blocks (p := []) (by simpa using hq)).2
  refine eq_nil_iff_forall_not_mem.mpr fun a ha => ?_
  have h0 : 0 < x.length := length_pos_of_mem ha
  have := (eq_replicate_of_infix h 0 h0).symm.trans (hx 0 h0)
  simp [bit] at this

/-- A suffix of `(01)ⁿ0` that consists of `1`s only is empty. -/
private theorem eq_nil_of_suffix {N n : ℕ} {x : List Bool} (h : x <:+: replicate N true)
    (h' : x <:+ blocks 1 (2 * n + 1)) : x = [] := by
  obtain ⟨p, hp⟩ := h'
  obtain ⟨hl, hx⟩ := getElem?_of_append_eq_blocks (q := []) (by simpa using hp)
  refine eq_nil_iff_forall_not_mem.mpr fun a ha => ?_
  have h0 : 0 < x.length := length_pos_of_mem ha
  have := (eq_replicate_of_infix h _ (Nat.sub_lt h0 Nat.one_pos)).symm.trans
    (hx _ (Nat.sub_lt h0 Nat.one_pos))
  simp only [length_nil, Nat.add_zero, Nat.mul_one] at hl
  rw [show p.length + (x.length - 1) = 2 * n by omega] at this
  simp [bit] at this

private theorem not_oShuffle_replicate_true {n : ℕ} :
    ¬ OShuffle n (replicate n true) (blocks 1 (2 * n + 1)) := by
  rintro ⟨u₀, ps, rfl, hu, hv⟩
  have hinf : ∀ x, x <:+: u₀ ++ (ps.map Prod.snd).flatten → x <:+: replicate ps.length true :=
    fun x hx => hu ▸ hx
  obtain rfl : u₀ = [] := eq_nil_of_prefix (hinf _ (prefix_append _ _).isInfix)
    (hv ▸ prefix_append _ _)
  rcases ps.eq_nil_or_concat with rfl | ⟨ps', p, rfl⟩
  · simpa [weave, blocks] using congrArg length hv
  rw [concat_eq_append, nil_append] at hu hv hinf
  have hp : p.2 = [] := eq_nil_of_suffix (hinf _ (by simpa using (suffix_append _ _).isInfix))
    (by rw [hv]; simpa [weave] using suffix_append (weave ps' ++ p.1) p.2)
  have hpc : ∀ x ∈ ps'.map Prod.snd, x.length ≤ 1 := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hx
    refine length_le_one (m := 2 * (ps' ++ [p]).length + 1)
      (hinf _ ((infix_of_mem_flatten hx).trans ?_)) ?_
    · simpa using (prefix_append _ _).isInfix
    · rw [hv]
      exact (infix_weave hq).2.trans (by simpa [weave_append] using (prefix_append _ _).isInfix)
  have h1 := congrArg length hu
  have h2 := List.sum_map_le_length_mul (R := ℕ) hpc
  rw [Nat.cast_id] at h2
  simp only [length_replicate, length_append, length_singleton, length_flatten, map_append,
    map_cons, map_nil, sum_append, sum_cons, sum_nil, hp, length_nil, length_map] at h1 h2
  omega

private theorem not_iShuffle_replicate_false {n : ℕ} :
    ¬ IShuffle n (replicate (n + 1) false) (blocks 1 (2 * n + 1)) := by
  rintro ⟨v₀, ps, rfl, hu, hv⟩
  have hpc : ∀ x ∈ ps.map Prod.fst, x.length ≤ 1 := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hx
    exact length_le_one (hu ▸ infix_of_mem_flatten hx)
      (hv ▸ (infix_weave hq).1.trans (suffix_append _ _).isInfix)
  have h1 := congrArg length hu
  have h2 := List.sum_map_le_length_mul (R := ℕ) hpc
  rw [Nat.cast_id] at h2
  simp only [length_replicate, length_flatten, length_map] at h1 h2
  omega

private theorem not_pShuffle_replicate_true {n : ℕ} (hn : 0 < n) :
    ¬ PShuffle n (replicate n true) (blocks 1 (2 * n)) := by
  rintro ⟨ps, rfl, hu, hv⟩
  rcases ps with _ | ⟨p, ps'⟩
  · simp at hn
  have hinf : ∀ x, x <:+: ((p :: ps').map Prod.fst).flatten →
      x <:+: replicate (p :: ps').length true := fun x hx => hu ▸ hx
  have h0 : p.1 = [] := eq_nil_of_prefix (hinf _ (by simpa using (prefix_append _ _).isInfix))
    (by rw [hv]; simp [append_assoc])
  have hpc : ∀ x ∈ ps'.map Prod.fst, x.length ≤ 1 := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hx
    refine length_le_one (m := 2 * (p :: ps').length)
      (hinf _ ((infix_of_mem_flatten hx).trans ?_)) ?_
    · simpa using (suffix_append _ _).isInfix
    · rw [hv]
      exact (infix_weave hq).1.trans
        (by simpa [append_assoc] using (suffix_append (p.1 ++ p.2) _).isInfix)
  have h1 := congrArg length hu
  have h2 := List.sum_map_le_length_mul (R := ℕ) hpc
  rw [Nat.cast_id] at h2
  simp only [length_replicate, length_cons, length_flatten, map_cons, sum_cons, h0,
    length_nil, length_map] at h1 h2
  omega

private theorem not_sShuffle_replicate_true {n : ℕ} (hn : 0 < n) :
    ¬ SShuffle n (replicate n true) (blocks 1 (2 * n + 1)).tail := by
  rintro ⟨ps, rfl, hu, hv⟩
  rcases ps.eq_nil_or_concat with rfl | ⟨ps', p, rfl⟩
  · simp at hn
  rw [concat_eq_append] at hu hv
  have hinf : ∀ x, x <:+: ((ps' ++ [p]).map Prod.snd).flatten →
      x <:+: replicate (ps' ++ [p]).length true := fun x hx => hu ▸ hx
  have hp : p.2 = [] := eq_nil_of_suffix (hinf _ (by simpa using (suffix_append _ _).isInfix))
    ((by rw [hv]; simpa [weave] using suffix_append (weave ps' ++ p.1) p.2 :
      p.2 <:+ _).trans (tail_suffix _))
  have hpc : ∀ x ∈ ps'.map Prod.snd, x.length ≤ 1 := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hx
    refine length_le_one (m := 2 * (ps' ++ [p]).length + 1)
      (hinf _ ((infix_of_mem_flatten hx).trans ?_)) ?_
    · simpa using (prefix_append _ _).isInfix
    · refine IsInfix.trans ?_ (tail_suffix _).isInfix
      rw [hv]
      exact (infix_weave hq).2.trans (by simpa [weave_append] using (prefix_append _ _).isInfix)
  have h1 := congrArg length hu
  have h2 := List.sum_map_le_length_mul (R := ℕ) hpc
  rw [Nat.cast_id] at h2
  simp only [length_replicate, length_append, length_singleton, length_flatten, map_append,
    map_cons, map_nil, sum_append, sum_cons, sum_nil, hp, length_nil, length_map] at h1 h2
  omega

/-! ### Explicit insertions -/

private theorem rotate_false_true (n : ℕ) :
    false :: (replicate n [true, false]).flatten = (replicate n [false, true]).flatten ++ [false] :=
  rotate_replicate [false] [true] n

/-- `(01)ⁿ⁺¹0` is a `pₙ₊₂`- and an `sₙ₊₂`-insertion of `(0011)ⁿ⁺¹00`. -/
private theorem pShuffle_sShuffle_odd (m : ℕ) :
    PShuffle (m + 1 + 1) ((replicate (m + 1) [false, true]).flatten ++ [false])
        ((replicate (m + 1) [false, false, true, true]).flatten ++ [false, false]) ∧
      SShuffle (m + 1 + 1) ((replicate (m + 1) [false, true]).flatten ++ [false])
        ((replicate (m + 1) [false, false, true, true]).flatten ++ [false, false]) := by
  have r := rotate_replicate [false, false, true] [true] m
  simp only [cons_append, nil_append] at r
  let ps := ([false], [false, true]) :: replicate m ([true, false], [false, true]) ++
    [([true, false], [false])]
  have hw : (replicate (m + 1) [false, false, true, true]).flatten ++ [false, false] =
      weave ps := by
    have r' := congrArg (· ++ [true, false, false]) r
    simp only [cons_append, append_assoc, nil_append] at r'
    simp [ps, weave, map_replicate, replicate_succ', r']
  have r₂ := congrArg (· ++ [true, false]) (rotate_false_true m)
  simp only [cons_append, append_assoc, nil_append] at r₂
  refine ⟨⟨ps, by simp [ps], ?_, hw⟩, ⟨ps, by simp [ps], ?_, hw⟩⟩
  · simp [ps, map_replicate, replicate_succ', r₂]
  · simp [ps, map_replicate, replicate_succ]

/-- `(01)ⁿ⁺¹` is an `iₙ₊₁`- and an `oₙ₊₁`-insertion of `(0011)ⁿ⁺¹`. -/
private theorem iShuffle_oShuffle_even (m : ℕ) :
    IShuffle (m + 1) (replicate (m + 1) [false, true]).flatten
        (replicate (m + 1) [false, false, true, true]).flatten ∧
      OShuffle (m + 1) (replicate (m + 1) [false, true]).flatten
        (replicate (m + 1) [false, false, true, true]).flatten := by
  have r := rotate_replicate [false] [false, true, true] m
  simp only [cons_append, nil_append] at r
  let ps := replicate m ([false, true], [true, false]) ++ [([false, true], [true])]
  have hw : (replicate (m + 1) [false, false, true, true]).flatten = [false] ++ weave ps := by
    have r' := congrArg (· ++ [false, true, true]) r
    simp only [cons_append, append_assoc, nil_append] at r'
    simp [ps, weave, map_replicate, replicate_succ', r']
  have r₂ := congrArg (· ++ [true]) (rotate_false_true m)
  simp only [cons_append, append_assoc, nil_append] at r₂
  refine ⟨⟨[false], ps, by simp [ps], ?_, hw⟩, ⟨[false], ps, by simp [ps], ?_, hw⟩⟩
  · simp [ps, map_replicate, replicate_succ']
  · simp [ps, map_replicate, replicate_succ', r₂]

/-! ### The separating languages of Fig. 6.1 -/

private theorem blocks_ne {k k' m : ℕ} (hm : 0 < m) (h : k ≠ k') : blocks k m ≠ blocks k' m :=
  fun he => h (Nat.eq_of_mul_eq_mul_left hm (by simpa [blocks] using congrArg length he))

/-- **[JurgensenKonstantinidis1997, §6, p. 552]** The language `{(0ᵏ1ᵏ)ⁿ0ᵏ | k ≥ 1}` is an
`iₙ`-code and an `oₙ`-code, but neither a `pₙ₊₁`-code nor an `sₙ₊₁`-code. -/
theorem isAntichain_iShuffle_oShuffle_not_pShuffle_sShuffle_succ {n : ℕ} :
    let L : Set (List Bool) := {w | ∃ k, 0 < k ∧
      w = (replicate n (replicate k false ++ replicate k true)).flatten ++ replicate k false}
    IsAntichain (IShuffle n) L ∧ IsAntichain (OShuffle n) L ∧
      ¬ IsAntichain (PShuffle (n + 1)) L ∧ ¬ IsAntichain (SShuffle (n + 1)) L := by
  intro L
  have hL : L = {w | ∃ k, 0 < k ∧ w = blocks k (2 * n + 1)} := by simp only [L, blocks_odd]
  have h12 := blocks_ne (m := 2 * n + 1) (by omega) (by decide : 1 ≠ 2)
  rw [hL]
  refine ⟨?_, ?_, fun h => h ⟨1, one_pos, rfl⟩ ⟨2, two_pos, rfl⟩ h12 ?_,
    fun h => h ⟨1, one_pos, rfl⟩ ⟨2, two_pos, rfl⟩ h12 ?_⟩
  · rintro _ ⟨k, hk, rfl⟩ _ ⟨k', hk', rfl⟩ huv
    exact not_iShuffle_blocks_odd hk hk' fun h => huv (h ▸ rfl)
  · rintro _ ⟨k, hk, rfl⟩ _ ⟨k', hk', rfl⟩ huv
    exact not_oShuffle_blocks_odd hk hk' fun h => huv (h ▸ rfl)
  all_goals rcases n with _ | m
  · exact ⟨[([false], [false])], rfl, by decide, by decide⟩
  · rw [← blocks_odd, ← blocks_odd]
    exact (pShuffle_sShuffle_odd m).1
  · exact ⟨[([false], [false])], rfl, by decide, by decide⟩
  · rw [← blocks_odd, ← blocks_odd]
    exact (pShuffle_sShuffle_odd m).2

/-- **[JurgensenKonstantinidis1997, §6, p. 552]** The language `{(0ᵏ1ᵏ)ⁿ | k ≥ 1}` is a
`pₙ`-code and an `sₙ`-code, but neither an `iₙ`-code nor an `oₙ`-code. -/
theorem isAntichain_pShuffle_sShuffle_not_iShuffle_oShuffle {n : ℕ} (hn : 0 < n) :
    let L : Set (List Bool) :=
      {w | ∃ k, 0 < k ∧ w = (replicate n (replicate k false ++ replicate k true)).flatten}
    IsAntichain (PShuffle n) L ∧ IsAntichain (SShuffle n) L ∧
      ¬ IsAntichain (IShuffle n) L ∧ ¬ IsAntichain (OShuffle n) L := by
  intro L
  have hL : L = {w | ∃ k, 0 < k ∧ w = blocks k (2 * n)} := by
    simp only [L, flatten_replicate_eq_blocks]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h12 := blocks_ne (m := 2 * (m + 1)) (by omega) (by decide : 1 ≠ 2)
  rw [hL]
  refine ⟨?_, ?_, fun h => h ⟨1, one_pos, rfl⟩ ⟨2, two_pos, rfl⟩ h12 ?_,
    fun h => h ⟨1, one_pos, rfl⟩ ⟨2, two_pos, rfl⟩ h12 ?_⟩
  · rintro _ ⟨k, hk, rfl⟩ _ ⟨k', hk', rfl⟩ huv
    exact not_pShuffle_blocks_even hn hk hk' fun h => huv (h ▸ rfl)
  · rintro _ ⟨k, hk, rfl⟩ _ ⟨k', hk', rfl⟩ huv
    exact not_sShuffle_blocks_even hn hk hk' fun h => huv (h ▸ rfl)
  · rw [← flatten_replicate_eq_blocks, ← flatten_replicate_eq_blocks]
    exact (iShuffle_oShuffle_even m).1
  · rw [← flatten_replicate_eq_blocks, ← flatten_replicate_eq_blocks]
    exact (iShuffle_oShuffle_even m).2

private theorem blocks_one_odd (n : ℕ) :
    (replicate n [false, true]).flatten ++ [false] = blocks 1 (2 * n + 1) := by
  simpa using blocks_odd 1 n

/-- **[JurgensenKonstantinidis1997, §6, p. 552]** The language `{(01)ⁿ0, 1ⁿ}` is an `oₙ`-code
but not an `iₙ`-code. -/
theorem isAntichain_oShuffle_not_iShuffle {n : ℕ} :
    let L : Set (List Bool) := {(replicate n [false, true]).flatten ++ [false], replicate n true}
    IsAntichain (OShuffle n) L ∧ ¬ IsAntichain (IShuffle n) L := by
  intro L
  have hne : replicate n true ≠ (replicate n [false, true]).flatten ++ [false] := fun he => by
    have := congrArg length he
    simp [blocks_one_odd, blocks] at this
    omega
  refine ⟨?_, fun h => h (Set.mem_insert_of_mem _ rfl) (Set.mem_insert _ _) hne
    ⟨[false], replicate n ([true], [false]), by simp, ?_, ?_⟩⟩
  · refine IsAntichain.singleton.insert (fun b hb _ => ?_) (fun b hb _ hR => ?_)
    · rw [Set.mem_singleton_iff.mp hb, blocks_one_odd]
      exact not_oShuffle_replicate_true
    · rw [Set.mem_singleton_iff.mp hb, blocks_one_odd] at hR
      have := hR.iShuffle_succ.sublist.length_le
      simp [blocks] at this
      omega
  · simp [map_replicate]
  · simp [weave, map_replicate, rotate_false_true]

/-- **[JurgensenKonstantinidis1997, §6, p. 552]** The language `{(01)ⁿ0, 0ⁿ⁺¹}` is an `iₙ`-code
but not an `oₙ`-code. -/
theorem isAntichain_iShuffle_not_oShuffle {n : ℕ} (hn : 0 < n) :
    let L : Set (List Bool) :=
      {(replicate n [false, true]).flatten ++ [false], replicate (n + 1) false}
    IsAntichain (IShuffle n) L ∧ ¬ IsAntichain (OShuffle n) L := by
  intro L
  have hne : replicate (n + 1) false ≠ (replicate n [false, true]).flatten ++ [false] :=
    fun he => by
      have := congrArg length he
      simp [blocks_one_odd, blocks] at this
      omega
  refine ⟨?_, fun h => h (Set.mem_insert_of_mem _ rfl) (Set.mem_insert _ _) hne
    ⟨[false], replicate n ([true], [false]), by simp, ?_, ?_⟩⟩
  · refine IsAntichain.singleton.insert (fun b hb _ => ?_) (fun b hb _ hR => ?_)
    · rw [Set.mem_singleton_iff.mp hb, blocks_one_odd]
      exact not_iShuffle_replicate_false
    · rw [Set.mem_singleton_iff.mp hb, blocks_one_odd] at hR
      have := hR.sublist.length_le
      simp [blocks] at this
      omega
  · simp [map_replicate, replicate_succ]
  · simp [weave, map_replicate, rotate_false_true]

/-- **[JurgensenKonstantinidis1997, §6, p. 552]** The language `{1ⁿ, (01)ⁿ}` is a `pₙ`-code
but not an `sₙ`-code. -/
theorem isAntichain_pShuffle_not_sShuffle {n : ℕ} (hn : 0 < n) :
    let L : Set (List Bool) := {replicate n true, (replicate n [false, true]).flatten}
    IsAntichain (PShuffle n) L ∧ ¬ IsAntichain (SShuffle n) L := by
  intro L
  have hV : (replicate n [false, true]).flatten = blocks 1 (2 * n) := by
    simpa using flatten_replicate_eq_blocks 1 n
  have hne : replicate n true ≠ (replicate n [false, true]).flatten := fun he => by
    have := congrArg length he
    simp [hV, blocks] at this
    omega
  refine ⟨?_, fun h => h (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl) hne
    ⟨replicate n ([false], [true]), by simp, ?_, ?_⟩⟩
  · refine IsAntichain.singleton.insert (fun b hb _ hR => ?_) (fun b hb _ => ?_)
    · rw [Set.mem_singleton_iff.mp hb, hV] at hR
      have := hR.iShuffle.sublist.length_le
      simp [blocks] at this
      omega
    · rw [Set.mem_singleton_iff.mp hb, hV]
      exact not_pShuffle_replicate_true hn
  · simp [map_replicate]
  · simp [weave, map_replicate]

/-- **[JurgensenKonstantinidis1997, §6, p. 552]** The language `{1ⁿ, (10)ⁿ}` is an `sₙ`-code
but not a `pₙ`-code. -/
theorem isAntichain_sShuffle_not_pShuffle {n : ℕ} (hn : 0 < n) :
    let L : Set (List Bool) := {replicate n true, (replicate n [true, false]).flatten}
    IsAntichain (SShuffle n) L ∧ ¬ IsAntichain (PShuffle n) L := by
  intro L
  have hV : (replicate n [true, false]).flatten = (blocks 1 (2 * n + 1)).tail := by
    rw [← blocks_one_odd, ← rotate_false_true, tail_cons]
  have hne : replicate n true ≠ (replicate n [true, false]).flatten := fun he => by
    have := congrArg length he
    simp [hV, blocks] at this
    omega
  refine ⟨?_, fun h => h (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl) hne
    ⟨replicate n ([true], [false]), by simp, ?_, ?_⟩⟩
  · refine IsAntichain.singleton.insert (fun b hb _ hR => ?_) (fun b hb _ => ?_)
    · rw [Set.mem_singleton_iff.mp hb, hV] at hR
      have := hR.iShuffle.sublist.length_le
      simp [blocks] at this
      omega
    · rw [Set.mem_singleton_iff.mp hb, hV]
      exact not_sShuffle_replicate_true hn
  · simp [map_replicate]
  · simp [weave, map_replicate]

end Cslib.Language
