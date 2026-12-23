/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Basic
public import CslibFrontier.Foundations.Combinatorics.Words.Primitive
import CslibFrontier.Foundations.Combinatorics.Words.DefectTheorem
import Mathlib.Data.Set.Finite.Lattice

/-!
# n-codes

A language `K` is an `n`-code if every subset of `K` with at most `n` elements is a code
[JurgensenKonstantinidis1997, §6, p. 549]. For positive `n`, the `n`-codes form a hierarchy
between the codes and the `1`-codes, which are the languages without the empty word (Lean also
admits `n = 0`, and every language is a `0`-code). This module proves the following facts about
it stated in the chapter:

* a language is a code iff it is an `n`-code for every `n` (`isUniquelyDecodable_iff_forall`);
  the classes decrease with `n` (`IsNCode.of_le`);
* the `1`-codes are the languages without the empty word (`isNCode_one_iff`);
* a set `{u, v}` of two distinct words is a code iff `uv ≠ vu` (`isUniquelyDecodable_pair_iff`),
  so the `2`-codes are the anti-commutative languages without the empty word (`isNCode_two_iff`);
  the empty-word condition is not implied, since `{[]}` has no two distinct words but is not a
  `2`-code;
* a language without the empty word is a `2`-code iff it contains at most one power of each
  primitive word (`isNCode_two_iff_primitive`, with primitive words
  `Cslib.Combinatorics.Words.IsPrimitive`);
* if `K` is a code and `w₁, …, wₙ` are distinct words of `K`, then `K ∪ {w₁ ⋯ wₙ}` is an
  `n`-code (`isNCode_insert_flatten`) and, for `n ≠ 1`, not an `(n + 1)`-code
  (`not_isNCode_insert_flatten`). The chapter states this without a restriction on `n`; Lean
  makes explicit the exception `n = 1` needed for the separation (inserting `w₁` leaves `K`
  unchanged), and extends the construction to `n = 0`, where it inserts the empty word, so the
  result is a `0`-code but not a `1`-code.

* for `n ≥ 3`, an `n`-code over an alphabet with two distinct letters has infinitely many
  primitive words none of whose powers lie in it
  (`IsNCode.infinite_setOf_forall_wordPow_notMem`). The chapter attributes this to [48] and
  states it without an alphabet assumption; over a one-letter alphabet the only primitive word is
  the letter itself and the code consisting of it is a counterexample
  (`isUniquelyDecodable_singleton_unit_and_setOf_forall_wordPow_notMem_eq_empty`). The bound
  `n ≥ 3` is sharp: the primitive words form a `2`-code (`isNCode_two_setOf_isPrimitive`).

The remaining claim on p. 549, that the `n`-codes are defined by an `(n + 1)`-dependence system
and by no `n'`-dependence system with `n' < n + 1`, is in
`CslibFrontier.Computability.Languages.Code.Dependence`.

## Main definitions

* `Cslib.Language.IsNCode`: `n`-codes.

## Main results

* `Cslib.Language.isUniquelyDecodable_iff_forall`: a language is a code iff it is an `n`-code for
  every `n`.
* `Cslib.Language.isNCode_one_iff`: the `1`-codes are the languages without the empty word.
* `Cslib.Language.isUniquelyDecodable_pair_iff` and `Cslib.Language.isNCode_two_iff`:
  anti-commutativity characterization of two-element codes and `2`-codes.
* `Cslib.Language.isNCode_insert_flatten` and `Cslib.Language.not_isNCode_insert_flatten`:
  strictness of the `n`-code hierarchy via `K ∪ {w₁ ⋯ wₙ}`.
* `Cslib.Language.isNCode_two_iff_primitive`: characterization of `2`-codes via powers of
  primitive words; `Cslib.Language.isNCode_two_iff_wordPow`: the same via positive powers of
  nonempty words.
* `Cslib.Language.IsNCode.infinite_setOf_forall_wordPow_notMem`: for `n ≥ 3`, infinitely many
  primitive words have no power in an `n`-code.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory

variable {α : Type*} {K J : Set (List α)} {m n : ℕ}

/-- A language is an `n`-*code* if each of its subsets with at most `n` elements is a code. -/
def IsNCode (n : ℕ) (K : Set (List α)) : Prop :=
  ∀ F : Finset (List α), (F : Set (List α)) ⊆ K → F.card ≤ n →
    IsUniquelyDecodable (F : Set (List α))

/-- Every `n`-code is also an `m`-code for `m ≤ n`. -/
theorem IsNCode.of_le (h : IsNCode n K) (hmn : m ≤ n) : IsNCode m K :=
  fun F hF hcard => h F hF (hcard.trans hmn)

/-- Every subset of an `n`-code is an `n`-code. -/
theorem IsNCode.anti (h : IsNCode n K) (hJK : J ⊆ K) : IsNCode n J :=
  fun F hF hcard => h F (hF.trans hJK) hcard

/-- Every uniquely decodable code is an `n`-code for every `n`. -/
theorem IsUniquelyDecodable.isNCode (h : IsUniquelyDecodable K) (n : ℕ) : IsNCode n K :=
  fun _ hF _ => h.anti hF

/-- A language is a code iff it is an `n`-code for every `n`. -/
theorem isUniquelyDecodable_iff_forall : IsUniquelyDecodable K ↔ ∀ n, IsNCode n K := by
  refine ⟨fun h n => IsUniquelyDecodable.isNCode h n, fun h => ?_⟩
  rw [isUniquelyDecodable_iff_forall_finset]
  exact fun F hF => h F.card F hF le_rfl

/-- The `1`-codes are the languages that do not contain the empty word. -/
theorem isNCode_one_iff : IsNCode 1 K ↔ [] ∉ K := by
  classical
  constructor
  · intro h hε
    have := h {[]} (by simpa using hε) (by simp)
    exact this.epsilon_notMem (by simp)
  · intro hε F hF hcard
    rcases F.eq_empty_or_nonempty with rfl | hne
    · simpa using IsUniquelyDecodable.empty
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hcard hne.card_pos)
    rw [Finset.coe_singleton] at hF ⊢
    exact IsUniquelyDecodable.singleton fun h => hε (h ▸ hF rfl)

/-- A set of two distinct words is a code iff the words do not commute. -/
theorem isUniquelyDecodable_pair_iff {u v : List α} (huv : u ≠ v) :
    IsUniquelyDecodable ({u, v} : Set (List α)) ↔ u ++ v ≠ v ++ u := by
  constructor
  · intro h hcomm
    have := h [u, v] [v, u] (by simp) (by simp) (by simpa using hcomm)
    exact huv (List.cons.inj this).1
  · intro hcomm
    by_contra hnot
    exact hcomm ((Cslib.Combinatorics.Words.append_eq_append_comm_iff_exists_common_root u v).mpr
      (Cslib.Combinatorics.Words.exists_common_root_of_not_isUniquelyDecodable_pair hnot))

/-- The `2`-codes are the languages without the empty word whose distinct words do not
commute. -/
theorem isNCode_two_iff :
    IsNCode 2 K ↔ [] ∉ K ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → u ++ v ≠ v ++ u := by
  classical
  constructor
  · intro h
    have hε := isNCode_one_iff.mp (h.of_le (by omega))
    refine ⟨hε, fun u hu v hv huv => ?_⟩
    have hpair := h {u, v} (by simp [Set.insert_subset_iff, hu, hv])
      (Finset.card_le_two)
    rw [Finset.coe_pair] at hpair
    exact (isUniquelyDecodable_pair_iff huv).mp hpair
  · rintro ⟨hε, hcomm⟩ F hF hcard
    rcases Nat.lt_or_ge F.card 2 with hlt | hge
    · exact isNCode_one_iff.mpr hε F hF (by omega)
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (le_antisymm hcard hge)
    rw [Finset.coe_pair] at hF ⊢
    have hu : u ∈ K := hF (Set.mem_insert _ _)
    have hv : v ∈ K := hF (by simp)
    exact (isUniquelyDecodable_pair_iff huv).mpr (hcomm u hu v hv huv)

section Insert

section Expand

variable [DecidableEq α]

/-- Replace each occurrence of `w` in a list of words by the list `ws`. -/
private def expand (w : List α) (ws : List (List α)) (L : List (List α)) : List (List α) :=
  L.flatMap fun x => if x = w then ws else [x]

private theorem expand_cons (w : List α) (ws : List (List α)) (x : List α)
    (L : List (List α)) :
    expand w ws (x :: L) = (if x = w then ws else [x]) ++ expand w ws L :=
  List.flatMap_cons

private theorem flatten_expand {ws : List (List α)} (L : List (List α)) :
    (expand ws.flatten ws L).flatten = L.flatten := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [expand_cons, List.flatten_append, ih, List.flatten_cons]
    split_ifs with h
    · rw [h]
    · simp

/-- A word `ws[j]` outside `T` does not occur in the first `j` positions of an expansion. -/
private theorem notMem_take_expand {w : List α} {ws : List (List α)} {T : Set (List α)}
    (hws : ws.Nodup) {j : ℕ} (hj : j < ws.length) (hjT : ws[j] ∉ T) :
    ∀ L : List (List α), (∀ x ∈ L, x ∈ insert w T) → ws[j] ∉ (expand w ws L).take j := by
  intro L
  induction L with
  | nil => simp [expand]
  | cons x L ih =>
    intro hL
    have hL' : ∀ z ∈ L, z ∈ insert w T := fun z hz => hL z (List.mem_cons_of_mem _ hz)
    rw [expand_cons]
    split_ifs with hx
    · rw [List.take_append_of_le_length hj.le]
      intro hmem
      obtain ⟨i, hi, heq⟩ := List.mem_take_iff_getElem.mp hmem
      have := hws.getElem_inj_iff.mp heq
      omega
    · cases j with
      | zero => simp
      | succ k =>
        simp only [List.singleton_append, List.take_succ_cons, List.mem_cons, not_or]
        refine ⟨fun h => hjT (h ▸ (hL x List.mem_cons_self).resolve_left hx), fun h => ih hL' ?_⟩
        exact (List.take_prefix_take_left (Nat.le_succ k)).subset h

/-- The expansion of `w` cannot start with a letter `y ∈ T` followed by another expansion. -/
private theorem ne_of_mem {w : List α} {ws : List (List α)} {T : Set (List α)}
    (hws : ws.Nodup) {j : ℕ} (hj : j < ws.length) (hjT : ws[j] ∉ T) {y : List α} (hy : y ∈ T)
    {L : List (List α)} (hL : ∀ x ∈ L, x ∈ insert w T) (A : List (List α)) :
    ws ++ A ≠ [y] ++ expand w ws L := by
  intro h
  have htake := congrArg (List.take (j + 1)) h
  rw [List.take_append_of_le_length hj, List.singleton_append, List.take_succ_cons] at htake
  have hmem : ws[j] ∈ y :: (expand w ws L).take j :=
    htake ▸ List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩
  rcases List.mem_cons.mp hmem with hwy | hmem
  · exact hjT (hwy ▸ hy)
  · exact notMem_take_expand hws hj hjT L hL hmem

/-- Expansion is injective on lists over `insert w T` when some `ws[j]` is outside `T`. -/
private theorem expand_injective {w : List α} {ws : List (List α)} {T : Set (List α)}
    (hws : ws.Nodup) {j : ℕ} (hj : j < ws.length) (hjT : ws[j] ∉ T) :
    ∀ L₁ L₂ : List (List α), (∀ x ∈ L₁, x ∈ insert w T) → (∀ x ∈ L₂, x ∈ insert w T) →
      expand w ws L₁ = expand w ws L₂ → L₁ = L₂ := by
  have hhead : ∀ x, (if x = w then ws else [x]) ≠ [] := fun x => by
    split_ifs <;> simp [List.ne_nil_of_length_pos (by omega : 0 < ws.length)]
  intro L₁
  induction L₁ with
  | nil =>
    rintro (_ | ⟨y, L₂⟩) _ _ h
    · rfl
    · exact (hhead y (List.append_eq_nil_iff.mp (expand_cons w ws y L₂ ▸ h.symm)).1).elim
  | cons x L₁ ih =>
    rintro (_ | ⟨y, L₂⟩) h₁ h₂ h
    · exact (hhead x (List.append_eq_nil_iff.mp (expand_cons w ws x L₁ ▸ h)).1).elim
    have h₁' : ∀ z ∈ L₁, z ∈ insert w T := fun z hz => h₁ z (List.mem_cons_of_mem _ hz)
    have h₂' : ∀ z ∈ L₂, z ∈ insert w T := fun z hz => h₂ z (List.mem_cons_of_mem _ hz)
    rw [expand_cons, expand_cons] at h
    by_cases hxy : x = y
    · subst hxy
      exact congrArg (x :: ·) (ih L₂ h₁' h₂' (List.append_cancel_left h))
    · exfalso
      have hx := h₁ x List.mem_cons_self
      have hy := h₂ y List.mem_cons_self
      split_ifs at h with hxw hyw hyw
      · exact hxy (hxw.trans hyw.symm)
      · exact ne_of_mem hws hj hjT (hy.resolve_left hyw) h₂' _ h
      · exact ne_of_mem hws hj hjT (hx.resolve_left hxw) h₁' _ h.symm
      · exact hxy (List.cons.inj h).1

end Expand

/-- If `K` is a code and `ws` lists distinct words of `K`, then adding their concatenation
`ws.flatten` to `K` gives a `ws.length`-code. -/
theorem isNCode_insert_flatten (hK : IsUniquelyDecodable K) {ws : List (List α)}
    (hws : ws.Nodup) (hsub : ∀ w ∈ ws, w ∈ K) :
    IsNCode ws.length (insert ws.flatten K) := by
  classical
  intro F hF hcard
  by_cases hwF : ws.flatten ∈ F
  · let T : Finset (List α) := F.erase ws.flatten
    obtain ⟨x, hxws, hxT⟩ := Finset.exists_mem_notMem_of_card_lt_card
      ((Finset.card_erase_lt_of_mem hwF).trans_le
        (hcard.trans_eq (List.toFinset_card_of_nodup hws).symm))
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hxws)
    have hFeq : (F : Set (List α)) = insert ws.flatten (T : Set (List α)) := by
      simp [T, hwF]
    have hTK : (T : Set (List α)) ⊆ K := fun y hy =>
      (hF (Finset.mem_erase.mp hy).2).resolve_left (Finset.mem_erase.mp hy).1
    have hexp : ∀ L : List (List α), (∀ y ∈ L, y ∈ insert ws.flatten (T : Set (List α))) →
        ∀ y ∈ expand ws.flatten ws L, y ∈ K := by
      intro L hL y hy
      obtain ⟨z, hz, hyz⟩ := List.mem_flatMap.mp hy
      split_ifs at hyz with h
      · exact hsub y hyz
      · exact hTK (List.mem_singleton.mp hyz ▸ (hL z hz).resolve_left h)
    rw [hFeq]
    intro L₁ L₂ h₁ h₂ hflat
    refine expand_injective hws hj (Finset.mem_coe.not.mpr hxT) L₁ L₂ h₁ h₂
      (hK _ _ (hexp L₁ h₁) (hexp L₂ h₂) ?_)
    rw [flatten_expand, flatten_expand, hflat]
  · exact hK.anti fun y hy => (hF hy).resolve_left fun h => hwF (h ▸ hy)

/-- If `ws` lists `n ≠ 1` words of `K`, then `K ∪ {w₁ ⋯ wₙ}` is not an `(n + 1)`-code.
For `n = 1` the insertion leaves `K` unchanged. -/
theorem not_isNCode_insert_flatten {ws : List (List α)} (hsub : ∀ w ∈ ws, w ∈ K)
    (hn : ws.length ≠ 1) : ¬ IsNCode (ws.length + 1) (insert ws.flatten K) := by
  classical
  intro h
  have hcode := h (insert ws.flatten ws.toFinset) (by
      intro x hx
      simp only [Finset.coe_insert, List.coe_toFinset, Set.mem_insert_iff, Set.mem_ofPred_eq] at hx
      rcases hx with rfl | hx
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hsub x hx))
    ((Finset.card_insert_le _ _).trans (by
      have := List.toFinset_card_le ws
      omega))
  have := hcode ws [ws.flatten] (fun x hx => by simp [hx]) (by simp) (by simp)
  exact hn (by simpa using congrArg List.length this)

end Insert

section Primitive

open Cslib.Combinatorics.Words

/-- A language is a `2`-code iff it does not contain the empty word and, for every primitive
word `w`, contains at most one power of `w`. -/
theorem isNCode_two_iff_primitive :
    IsNCode 2 K ↔ [] ∉ K ∧ ∀ w, IsPrimitive w → ∀ m n : ℕ,
      (List.replicate m w).flatten ∈ K → (List.replicate n w).flatten ∈ K → m = n := by
  rw [isNCode_two_iff]
  refine and_congr_right fun hε => ⟨fun h w hw m n hm hn => ?_, fun h u hu v hv huv hcomm => ?_⟩
  · by_contra hmn
    have hne : (List.replicate m w).flatten ≠ (List.replicate n w).flatten := by
      intro heq
      have := congrArg List.length heq
      simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul] at this
      exact hmn (Nat.eq_of_mul_eq_mul_right hw.1 this)
    exact h _ hm _ hn hne ((append_eq_append_comm_iff_exists_common_root _ _).mpr
      ⟨w, m, n, rfl, rfl⟩)
  · obtain ⟨t, i, j, rfl, rfl⟩ := (append_eq_append_comm_iff_exists_common_root u v).mp hcomm
    have ht : t ≠ [] := by
      rintro rfl
      exact hε (by simpa using hu)
    obtain ⟨z, hz, k, rfl⟩ := exists_isPrimitive_pow ht
    have hpow (i : ℕ) : (List.replicate i (wordPow z k)).flatten = wordPow z (k * i) :=
      (wordPow_mul z k i).symm
    rw [hpow, hpow] at huv
    rw [hpow] at hu hv
    exact huv (by rw [h z hz _ _ hu hv])

/-- A language is a `2`-code iff it does not contain the empty word and, for every nonempty
word `w`, contains at most one positive power of `w`. Unlike `isNCode_two_iff_primitive`, `w`
ranges over all nonempty words; this is the form used to decide the property for regular
languages (`Cslib.Language.isNCode_two_accepts_iff`). -/
theorem isNCode_two_iff_wordPow :
    IsNCode 2 K ↔ [] ∉ K ∧ ∀ w : List α, w ≠ [] → ∀ m n : ℕ, 0 < m → m < n →
      wordPow w m ∈ K → wordPow w n ∉ K := by
  rw [isNCode_two_iff]
  refine and_congr_right fun hε => ⟨fun h w hw m n hm hmn hwm hwn => ?_,
    fun h u hu v hv huv hcomm => ?_⟩
  · refine h _ hwm _ hwn (fun heq => ?_) (by rw [← wordPow_add, ← wordPow_add, Nat.add_comm])
    have := congrArg List.length heq
    rw [wordPow_length, wordPow_length] at this
    exact hmn.ne (Nat.eq_of_mul_eq_mul_right (List.length_pos_iff.mpr hw) this)
  · obtain ⟨t, i, j, rfl, rfl⟩ := (append_eq_append_comm_iff_exists_common_root u v).mp hcomm
    change wordPow t i ∈ K at hu
    change wordPow t j ∈ K at hv
    have hpos : ∀ k, wordPow t k ∈ K → 0 < k := fun k hk =>
      Nat.pos_of_ne_zero fun h0 => hε (by rwa [h0, wordPow_zero] at hk)
    have ht : t ≠ [] := fun h0 => hε (by rwa [h0, wordPow_nil] at hu)
    rcases Nat.lt_or_gt_of_ne (fun hij : i = j => huv (by rw [hij])) with hij | hij
    · exact h t ht i j (hpos i hu) hij hu hv
    · exact h t ht j i (hpos j hv) hij hv hu

/-- The primitive words form a `2`-code. It contains a power of every primitive word, so
`IsNCode.infinite_setOf_forall_wordPow_notMem` fails for `n = 2`. -/
theorem isNCode_two_setOf_isPrimitive : IsNCode 2 {w : List α | IsPrimitive w} := by
  refine isNCode_two_iff_primitive.mpr ⟨fun h => by simp [IsPrimitive] at h, ?_⟩
  intro w _ m n hm hn
  rw [(isPrimitive_iff_forall_wordPow.mp hm).2 w m rfl,
    (isPrimitive_iff_forall_wordPow.mp hn).2 w n rfl]

/-- Over a one-letter alphabet the code `{a}` contains a power of every primitive word, so the
two distinct letters assumed in `IsNCode.infinite_setOf_forall_wordPow_notMem` are needed. -/
theorem isUniquelyDecodable_singleton_unit_and_setOf_forall_wordPow_notMem_eq_empty :
    IsUniquelyDecodable ({[()]} : Set (List Unit)) ∧
      {w : List Unit | IsPrimitive w ∧ ∀ m, wordPow w m ∉ ({[()]} : Set (List Unit))} = ∅ := by
  refine ⟨IsUniquelyDecodable.singleton (by simp), Set.eq_empty_of_forall_notMem ?_⟩
  rintro w ⟨hw, hpow⟩
  have hrep : wordPow [()] w.length = w := by
    rw [wordPow_singleton]
    exact (List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩).symm
  have hlen := (isPrimitive_iff_forall_wordPow.mp hw).2 _ _ hrep
  rw [hlen, wordPow_singleton] at hrep
  exact hpow 1 (by rw [← hrep, wordPow_one]; exact Set.mem_singleton _)

/-- If `uv = tᵏ` with `u ≠ v` and `u`, `v`, `tʳ` lie in `K`, then `K` is not a `3`-code. If
`uv = vu`, then `K` is not even a `2`-code (`isNCode_two_iff`); otherwise `k, r ≠ 0` and
`(uv)ʳ = (tʳ)ᵏ` gives two factorizations over `{u, v, tʳ}`. -/
theorem not_isNCode_three_of_append_eq_wordPow {u v t : List α} {k r : ℕ} (huv : u ≠ v)
    (htk : u ++ v = wordPow t k) (hpK : u ∈ K) (hqK : v ∈ K) (hrK : wordPow t r ∈ K) :
    ¬ IsNCode 3 K := by
  intro h
  classical
  by_cases hcomm : u ++ v = v ++ u
  · exact (isNCode_two_iff.mp (h.of_le (by omega))).2 u hpK v hqK huv hcomm
  have hk : k ≠ 0 := by
    rintro rfl
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp htk
    exact huv rfl
  have hr : r ≠ 0 := by
    rintro rfl
    exact isNCode_one_iff.mp (h.of_le (by omega)) hrK
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hF := h {u, v, wordPow t (r + 1)}
    (by simp [Set.insert_subset_iff, hpK, hqK, hrK]) Finset.card_le_three
  have hL := hF (List.replicate (r + 1) [u, v]).flatten
    (List.replicate (k + 1) (wordPow t (r + 1))) (fun x hx => by
      obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx
      rw [List.eq_of_mem_replicate hl] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp)
    (fun x hx => by rw [List.eq_of_mem_replicate hx]; simp) (by
      simp only [List.flatten_flatten, List.map_replicate, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      change wordPow (u ++ v) (r + 1) = wordPow (wordPow t (r + 1)) (k + 1)
      rw [htk, ← wordPow_mul, ← wordPow_mul, Nat.mul_comm])
  have hhead : u = wordPow t (r + 1) := by
    simpa [List.replicate_succ] using congrArg List.head? hL
  have h5 : u ++ (u ++ v) = (u ++ v) ++ u := by
    rw [htk, hhead, ← wordPow_add, ← wordPow_add, Nat.add_comm]
  exact hcomm (List.append_cancel_left (h5.trans (List.append_assoc _ _ _)))

/-- In an `n`-code `K` with `n ≥ 3` over an alphabet with two distinct letters, infinitely many
primitive words `w` have no power `wᵐ` in `K` [JurgensenKonstantinidis1997, §6, p. 549].

If all primitive words of length at least `N` had a power in `K`, take `u = xᵖ` and `v = yᑫ` in
`K` for the primitive words `x = aᴺb` and `y = aᴺ⁺¹b`, write `uv = tᵏ` with `t` primitive (so
`|t| > N`) and take `tʳ ∈ K`; then `(uv)ʳ = (tʳ)ᵏ` gives two factorizations over
`{u, v, tʳ}`. -/
theorem IsNCode.infinite_setOf_forall_wordPow_notMem (h : IsNCode n K) (hn : 3 ≤ n) {a b : α}
    (hab : a ≠ b) : {w | IsPrimitive w ∧ ∀ m, wordPow w m ∉ K}.Infinite := by
  classical
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hε : [] ∉ K := isNCode_one_iff.mp (h.of_le (by omega))
  obtain ⟨N, hN⟩ : ∃ N, ∀ w ∈ {w | IsPrimitive w ∧ ∀ m, wordPow w m ∉ K}, w.length < N :=
    have ⟨M, hM⟩ := (Set.Finite.image List.length hfin).bddAbove
    ⟨M + 1, fun w hw => Nat.lt_succ_of_le (hM ⟨w, hw, rfl⟩)⟩
  have hpow : ∀ w, IsPrimitive w → N ≤ w.length → ∃ m ≠ 0, wordPow w m ∈ K := by
    intro w hw hlen
    by_contra hno
    refine absurd (hN w ⟨hw, fun m hm => hno ⟨m, ?_, hm⟩⟩) (by omega)
    rintro rfl
    exact hε hm
  have hcb (k : ℕ) : (List.replicate k a ++ [b]).count b = 1 := by
    simp [List.count_replicate, hab]
  have hc0 (k : ℕ) : (List.replicate k a).count b = 0 := by
    simp [List.count_replicate, hab]
  have hfac (k p : ℕ) (hp : p ≠ 0) : ∃ u, u = wordPow (List.replicate k a ++ [b]) p ∧
      List.replicate k a ++ [b] <+: u ∧ u.count b = p := by
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
    exact ⟨_, rfl, by rw [wordPow_succ']; exact List.prefix_append _ _, by
      rw [wordPow_count, hcb, Nat.mul_one]⟩
  obtain ⟨p, hp, hpK⟩ := hpow _ (isPrimitive_of_count_eq_one (hcb N)) (by simp)
  obtain ⟨q, hq, hqK⟩ := hpow _ (isPrimitive_of_count_eq_one (hcb (N + 1))) (by simp; omega)
  obtain ⟨u, rfl, hxu, hcu⟩ := hfac N p hp
  obtain ⟨v, rfl, hyv, hcv⟩ := hfac (N + 1) q hq
  generalize wordPow (List.replicate N a ++ [b]) p = u at hpK hxu hcu
  generalize wordPow (List.replicate (N + 1) a ++ [b]) q = v at hqK hyv hcv
  have hcomm : u ++ v ≠ v ++ u := by
    intro heq
    have h1 : List.replicate N a ++ [b] <+: v ++ u := heq ▸ hxu.trans (List.prefix_append u v)
    have h2 : List.replicate (N + 1) a <+: v ++ u :=
      (List.prefix_append _ [b]).trans (hyv.trans (List.prefix_append v u))
    have h3 := (List.prefix_of_prefix_length_le h1 h2 (by simp)).sublist.count_le b
    rw [hcb, hc0] at h3
    omega
  have huv : u ++ v ≠ [] := List.append_ne_nil_of_left_ne_nil (fun h0 => hε (h0 ▸ hpK)) v
  obtain ⟨t, ht, k, htk⟩ := exists_isPrimitive_pow huv
  have hk : k ≠ 0 := by
    rintro rfl
    exact huv htk
  have htN : N ≤ t.length := by
    by_contra hlt
    have h1 : t <+: u ++ v := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [htk, wordPow_succ']
      exact List.prefix_append _ _
    have h2 : List.replicate N a <+: u ++ v :=
      (List.prefix_append _ [b]).trans (hxu.trans (List.prefix_append u v))
    have h3 := (List.prefix_of_prefix_length_le h1 h2 (by simp; omega)).sublist.count_le b
    have h4 := congrArg (List.count b) htk
    rw [List.count_append, hcu, hcv, wordPow_count, show t.count b = 0 by rw [hc0] at h3; omega,
      Nat.mul_zero] at h4
    omega
  obtain ⟨r, hr, hrK⟩ := hpow t ht htN
  exact not_isNCode_three_of_append_eq_wordPow (fun he => hcomm (by rw [he])) htk hpK hqK hrK
    (h.of_le hn)

end Primitive

end Cslib.Language
