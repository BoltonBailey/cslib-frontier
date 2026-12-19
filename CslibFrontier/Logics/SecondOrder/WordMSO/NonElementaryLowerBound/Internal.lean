/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.SecondOrder.WordMSO.NonElementaryLowerBound.CounterWord

/-!
# Internal counter-word structural lemmas

Internal scaffolding for `NonElementaryLowerBound.StarFree` and `NonElementaryLowerBound.FirstOrder`
(delimiters, headers, chunk parsing, delimiter absence, and fooling-set transfer).
-/

public section

namespace Cslib.Logic.WordMSO.NonElementaryInternal

open Cslib.Logic.WordMSO

/-- Level-`r` chunk delimiter `[.bar] ++ List.replicate r .mark`. -/
@[expose] def delim (r : ℕ) : List CounterSym := [.bar] ++ List.replicate r .mark

/-- Level-`r` chunk header `delim r ++ [bitSym b]`. -/
@[expose] def header (r : ℕ) (b : Bool) : List CounterSym := delim r ++ [bitSym b]

/-- Length of a level-`r` delimiter. -/
@[simp, scoped grind =] theorem length_delim (r : ℕ) : (delim r).length = r + 1 := by simp [delim]

/-- Length of a level-`r` header. -/
@[scoped grind =] theorem length_header (r : ℕ) (b : Bool) : (header r b).length = r + 2 := by
  simp [header]

/-- A level-`r` header contains no `.hash`. -/
theorem hash_notMem_header (r : ℕ) (b : Bool) : CounterSym.hash ∉ header r b := by
  simp [header, delim, Ne.symm]

/-- Splitting a longer delimiter into a shorter delimiter followed by extra marks. -/
theorem delim_split_add {r k : ℕ} (hk : k ≤ r) :
    delim r = delim k ++ List.replicate (r - k) .mark := by
  simp [delim, Nat.add_sub_cancel' hk]

/-- The `i`-th symbol (`0 < i ≤ r`) of `delim r` is `.mark`. -/
theorem getElem?_delim_mark {r i : ℕ} (h1 : 0 < i) (h2 : i ≤ r) : (delim r)[i]? = some .mark := by
  cases i with
  | zero => omega
  | succ j => simp [delim, show j < r by omega]

/-- A non-initial index of `header r b` is never `.bar`. -/
theorem getElem?_header_ne_bar {r : ℕ} {b : Bool} {i : ℕ} (hi0 : 0 < i)
    (h : (header r b)[i]? = some .bar) : False := by
  cases i with
  | zero => omega
  | succ j =>
    rw [header, delim, List.append_assoc, List.singleton_append, List.getElem?_cons_succ] at h
    have hmem := List.mem_of_getElem? h
    simp [Ne.symm] at hmem

/-- Any `.bar` occurrence in `header r b` is at the start (`l = []`). -/
theorem header_split_bar_eq_nil {r : ℕ} {b : Bool} {l t : List CounterSym}
    (h : header r b = l ++ .bar :: t) : l = [] := by
  by_contra hne
  exact getElem?_header_ne_bar (List.length_pos_of_ne_nil hne)
    (by rw [h, List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero])

private theorem replicate_mark_bit_ne_replicate_mark {n m : ℕ} {b : Bool}
    {r₁ r₂ : List CounterSym}
    (heq : List.replicate n .mark ++ bitSym b :: r₁ = List.replicate m .mark ++ r₂)
    (hnm : n < m) : False := by
  have h := congrArg (·[n]?) heq
  simp [List.getElem?_append_left, hnm] at h

/-- A level-`r₁` header cannot start a word beginning with a strictly longer `delim r₂`. -/
theorem header_append_ne_delim_append {r₁ r₂ : ℕ} {b : Bool} {s₁ s₂ : List CounterSym}
    (heq : header r₁ b ++ s₁ = delim r₂ ++ s₂) (hlt : r₁ < r₂) : False :=
  replicate_mark_bit_ne_replicate_mark
    (List.cons.inj (by simpa only [header, delim, List.append_assoc, List.cons_append,
      List.nil_append] using heq)).2 hlt

/-- Splitting `A ++ B = l ++ x :: r` by whether `x` lies in `A` or in `B`. -/
theorem split_append_cons {α : Type*} {A B l r : List α} {x : α} (h : A ++ B = l ++ x :: r) :
    (∃ t, A = l ++ x :: t ∧ r = t ++ B) ∨ (∃ l', l = A ++ l' ∧ B = l' ++ x :: r) := by
  rcases List.append_eq_append_iff.1 h with ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩
  · exact .inr ⟨c, rfl, hc⟩
  · rcases c with _ | ⟨y, t⟩
    · exact .inr ⟨[], by simp, by simpa using hc.symm⟩
    · rcases List.cons.inj (by simpa only [List.cons_append] using hc) with ⟨rfl, rfl⟩
      exact .inl ⟨t, rfl, rfl⟩

/-- Concatenation of level-`(k + 1)` chunks for a list of addresses `xs`. -/
@[expose] def encChunks (k : ℕ) (x : Fin (Nat.twoTower (k + 2)))
    (xs : List (Fin (Nat.twoTower (k + 1)))) : List CounterSym :=
  xs.flatMap fun i => header (k + 1) (x.val.testBit i.val) ++ encWord k i

/-- `encWord (k + 1) x` as `encChunks` over `List.finRange`. -/
theorem encWord_succ (k : ℕ) (x : Fin (Nat.twoTower (k + 2))) :
    encWord (k + 1) x = encChunks k x (List.finRange (Nat.twoTower (k + 1))) := rfl

/-- Splitting `encWord (k + 1) w` around a chosen address `i`. -/
theorem encWord_split_at_mem {k : ℕ} {i : Fin (Nat.twoTower (k + 1))}
    {xs₁ xs₂ : List (Fin (Nat.twoTower (k + 1)))}
    (hfr : List.finRange (Nat.twoTower (k + 1)) = xs₁ ++ i :: xs₂)
    (w : Fin (Nat.twoTower (k + 2))) :
    encWord (k + 1) w =
      encChunks k w xs₁ ++ header (k + 1) (w.val.testBit i.val) ++
        encWord k i ++ encChunks k w xs₂ := by
  rw [encWord_succ, hfr, encChunks, List.flatMap_append, List.flatMap_cons]
  simp only [encChunks, List.append_assoc]

private theorem hash_notMem_encChunks_of (k : ℕ) (x : Fin (Nat.twoTower (k + 2)))
    (ih : ∀ i, CounterSym.hash ∉ encWord k i) (xs : List (Fin (Nat.twoTower (k + 1)))) :
    CounterSym.hash ∉ encChunks k x xs := by
  simp [encChunks, hash_notMem_header, ih]

/-- No counter word contains `.hash`. -/
theorem hash_notMem_encWord :
    ∀ (k : ℕ) (x : Fin (Nat.twoTower (k + 1))), CounterSym.hash ∉ encWord k x
  | 0, _ => by simp [encWord, Ne.symm]
  | k + 1, x => hash_notMem_encChunks_of k x (hash_notMem_encWord k) _

private theorem encChunks_split_bar_cases (k : ℕ) (x : Fin (Nat.twoTower (k + 2)))
    (xs : List (Fin (Nat.twoTower (k + 1)))) {l r : List CounterSym}
    (h : l ++ [.bar] ++ r = encChunks k x xs) :
    (∃ xs₁ i xs₂, xs = xs₁ ++ [i] ++ xs₂ ∧ l = encChunks k x xs₁ ∧
      r = List.replicate (k + 1) .mark ++ [bitSym (x.val.testBit i.val)] ++
        encWord k i ++ encChunks k x xs₂) ∨
    (∃ i l' t xs₂, l' ++ [.bar] ++ t = encWord k i ∧ r = t ++ encChunks k x xs₂) := by
  induction xs generalizing l with
  | nil => simp [encChunks] at h
  | cons i xs ih =>
    have hP : header (k + 1) (x.val.testBit i.val) ++ (encWord k i ++ encChunks k x xs) =
        l ++ .bar :: r := by
      simpa only [encChunks, List.flatMap_cons, List.append_assoc, List.cons_append,
        List.nil_append] using h.symm
    rcases split_append_cons hP with ⟨t, hPt, rfl⟩ | ⟨l', hl', hrest⟩
    · obtain rfl := header_split_bar_eq_nil hPt
      simp only [List.nil_append, header, delim, List.cons_append, List.cons.injEq, true_and] at hPt
      exact .inl ⟨[], i, xs, rfl, rfl, by simp [← hPt, List.append_assoc]⟩
    · rcases split_append_cons hrest with ⟨t, henc, rfl⟩ | ⟨l'', hl'', htail⟩
      · exact .inr ⟨i, l', t, xs, by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using henc.symm, rfl⟩
      · rcases ih (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            htail.symm) with ⟨xs₁, j, xs₂, rfl, hxs₁, hxs₂⟩ | hsub
        · exact .inl ⟨i :: xs₁, j, xs₂, rfl,
            by simp [hl', hl'', hxs₁, encChunks, List.append_assoc], hxs₂⟩
        · exact .inr hsub

private theorem encChunks_split_bar_of (k : ℕ) (x : Fin (Nat.twoTower (k + 2)))
    (ihk : ∀ (i : Fin (Nat.twoTower (k + 1))) {l r : List CounterSym},
      l ++ [.bar] ++ r = encWord k i →
      ∃ r₀ b r', 1 ≤ r₀ ∧ r₀ ≤ k ∧ r = List.replicate r₀ .mark ++ [bitSym b] ++ r')
    (xs : List (Fin (Nat.twoTower (k + 1)))) {l r : List CounterSym}
    (h : l ++ [.bar] ++ r = encChunks k x xs) :
    ∃ r₀ b r', 1 ≤ r₀ ∧ r₀ ≤ k + 1 ∧ r = List.replicate r₀ .mark ++ [bitSym b] ++ r' := by
  rcases encChunks_split_bar_cases k x xs h with
    ⟨_, i, xs₂, _, _, hr⟩ | ⟨i, _, _, xs₂, henc, rfl⟩
  · exact ⟨k + 1, x.val.testBit i.val, encWord k i ++ encChunks k x xs₂, by omega, le_rfl,
      by simpa only [List.append_assoc] using hr⟩
  · obtain ⟨r₀, b, r', hr1, hrk, hr⟩ := ihk i henc
    exact ⟨r₀, b, r' ++ encChunks k x xs₂, hr1, by omega, by rw [hr, List.append_assoc]⟩

private theorem encWord_split_bar :
    ∀ (k : ℕ) (x : Fin (Nat.twoTower (k + 1))) {l r : List CounterSym},
      l ++ [.bar] ++ r = encWord k x →
      ∃ r₀ b r', 1 ≤ r₀ ∧ r₀ ≤ k ∧ r = List.replicate r₀ .mark ++ [bitSym b] ++ r'
  | 0, _, [], _, h => by
    simp only [encWord, List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1.symm (bitSym_ne_bar _)
  | 0, _, _ :: _, _, h => by simp [encWord] at h
  | k + 1, x, _, _, h =>
    encChunks_split_bar_of k x (encWord_split_bar k) (List.finRange _) (encWord_succ k x ▸ h)

/-- Absence of `.hash` and any level-`(h + 1)` delimiter `delim (h + 1)` as an infix. -/
@[expose] def NoDelim (h : ℕ) (w : List CounterSym) : Prop :=
  CounterSym.hash ∉ w ∧ ¬ ∃ l r, l ++ delim (h + 1) ++ r = w

private theorem noDelim_of_split_bar {d h : ℕ} (hd : d ≤ h) {w : List CounterSym}
    (hhash : CounterSym.hash ∉ w)
    (hbar : ∀ l r, l ++ [.bar] ++ r = w →
      ∃ r₀ b r', 1 ≤ r₀ ∧ r₀ ≤ d ∧ r = List.replicate r₀ .mark ++ [bitSym b] ++ r') :
    NoDelim h w := by
  refine ⟨hhash, fun ⟨l, r, heq⟩ => ?_⟩
  obtain ⟨r₀, b, r', _, hrk, hr⟩ := hbar l (List.replicate (h + 1) .mark ++ r)
    (by simpa only [delim, List.append_assoc] using heq)
  exact replicate_mark_bit_ne_replicate_mark (by
    simpa only [List.append_assoc, List.singleton_append] using hr.symm) (by omega)

/-- Every level-`d` counter word with `d ≤ h` satisfies `NoDelim h`. -/
theorem noDelim_encWord {d h : ℕ} (hd : d ≤ h) (x : Fin (Nat.twoTower (d + 1))) :
    NoDelim h (encWord d x) :=
  noDelim_of_split_bar hd (hash_notMem_encWord d x) fun _ _ => encWord_split_bar d x

/-- Every concatenation of level-`(d + 1)` chunks with `d + 1 ≤ h` satisfies `NoDelim h`. -/
theorem noDelim_encChunks {d h : ℕ} (hd : d + 1 ≤ h) (x : Fin (Nat.twoTower (d + 2)))
    (xs : List (Fin (Nat.twoTower (d + 1)))) : NoDelim h (encChunks d x xs) :=
  noDelim_of_split_bar hd (hash_notMem_encChunks_of d x (hash_notMem_encWord d) xs)
    fun _ _ => encChunks_split_bar_of d x (encWord_split_bar d) xs

/-- Every `encChunks` is either empty or starts with `delim (k + 1)`. -/
theorem encChunks_eq_nil_or_delim (k : ℕ) (x : Fin (Nat.twoTower (k + 2)))
    (xs : List (Fin (Nat.twoTower (k + 1)))) :
    encChunks k x xs = [] ∨ ∃ r', delim (k + 1) ++ r' = encChunks k x xs := by
  cases xs with
  | nil => exact .inl rfl
  | cons i xs =>
    exact .inr ⟨[bitSym (x.val.testBit i.val)] ++ encWord k i ++ encChunks k x xs, by
      simp only [encChunks, header, List.flatMap_cons, List.append_assoc]⟩

/-- Any occurrence of `delim (k + 1)` inside `encChunks k x xs` aligns with a chunk boundary. -/
theorem encChunks_split (k : ℕ) (x : Fin (Nat.twoTower (k + 2)))
    (xs : List (Fin (Nat.twoTower (k + 1)))) {l r : List CounterSym}
    (h : l ++ delim (k + 1) ++ r = encChunks k x xs) :
    ∃ xs₁ i xs₂, xs = xs₁ ++ [i] ++ xs₂ ∧ l = encChunks k x xs₁ ∧
      r = [bitSym (x.val.testBit i.val)] ++ encWord k i ++ encChunks k x xs₂ := by
  rcases encChunks_split_bar_cases k x xs (by simpa only [delim, List.append_assoc] using h) with
    ⟨xs₁, i, xs₂, rfl, rfl, hr⟩ | ⟨i, _, t, xs₂, henc, hrem⟩
  · exact ⟨xs₁, i, xs₂, rfl, rfl,
      List.append_cancel_left (by simpa only [List.append_assoc] using hr)⟩
  · obtain ⟨r₀, b, r', _, hrk, hr⟩ := encWord_split_bar k i henc
    rw [hr, List.append_assoc, List.append_assoc, List.singleton_append] at hrem
    exact False.elim (replicate_mark_bit_ne_replicate_mark hrem.symm (by omega))

/-- A nonempty suffix `s` of a `NoDelim k` word followed by `t` (empty or starting with
`delim (k + 1)`) cannot begin with `delim (k + 1)`. -/
theorem noDelim_split_delim_prefix {k : ℕ} {a s t r' : List CounterSym}
    (hw : NoDelim k (a ++ s)) (hs : s ≠ []) (ht : t = [] ∨ ∃ t', delim (k + 1) ++ t' = t)
    (heq : s ++ t = delim (k + 1) ++ r') : False := by
  rcases List.append_eq_append_iff.1 heq with ⟨d, hd1, hd2⟩ | ⟨d, hd1, _⟩
  · rcases d with _ | ⟨d₀, ds⟩
    · exact hw.2 ⟨a, [], by simp [hd1]⟩
    · have hget := congrArg (·[s.length]?) hd1
      rw [getElem?_delim_mark (List.length_pos_of_ne_nil hs) (by grind),
        List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq] at hget
      subst hget
      rcases ht with rfl | ⟨t', rfl⟩ <;> simp [delim] at hd2
  · exact hw.2 ⟨a, d, by simp [hd1, List.append_assoc]⟩

/-- Distinct values in `Fin (Nat.twoTower (h + 1))` differ on some bit in `Fin (Nat.twoTower h)`. -/
theorem exists_testBit_ne_of_ne {h : ℕ} {u v : Fin (Nat.twoTower (h + 1))} (hne : u ≠ v) :
    ∃ i : Fin (Nat.twoTower h), u.val.testBit i.val ≠ v.val.testBit i.val := by
  by_contra hall
  push Not at hall
  refine hne (Fin.ext (Nat.eq_of_testBit_eq fun k => ?_))
  by_cases hk : k < Nat.twoTower h
  · exact hall ⟨k, hk⟩
  · have hlt : ∀ x : Fin (Nat.twoTower (h + 1)), x.val < 2 ^ k := fun x =>
      x.isLt.trans_le (Nat.pow_le_pow_right Nat.two_pos (not_lt.1 hk))
    exact (Nat.testBit_lt_two_pow (hlt u)).trans (Nat.testBit_lt_two_pow (hlt v)).symm

/-- Two values in `Fin (Nat.twoTower 1)` are equal iff their bit `0` coincides. -/
theorem testBit_zero_eq_iff {u v : Fin (Nat.twoTower 1)} :
    u.val.testBit 0 = v.val.testBit 0 ↔ u = v := by
  refine ⟨fun h => by_contra fun hne => ?_, fun h => h ▸ rfl⟩
  obtain ⟨⟨_, hi⟩, hbit⟩ := exists_testBit_ne_of_ne (h := 0) hne
  exact hbit (Nat.lt_one_iff.1 hi ▸ h)

/-- Shared NFA state lower bound from an exact characterization on `counterLeft ++ counterRight`. -/
theorem card_ge_twoTower_of_counter_iff {k : ℕ} {Q : Type*} [Fintype Q]
    {L : _root_.Language CounterSym}
    (hL : ∀ u v : Fin (Nat.twoTower (k + 1)), counterLeft k u ++ counterRight k v ∈ L ↔ u = v)
    (na : Cslib.Automata.NA.FinAcc Q CounterSym)
    (hna : Cslib.Automata.Acceptor.language na = L) :
    Nat.twoTower (k + 1) ≤ Fintype.card Q := by
  simpa only [Fintype.card_fin] using
    Cslib.Automata.NA.FinAcc.card_le_of_foolingSet na (counterLeft k) (counterRight k)
      (fun i => hna ▸ (hL i i).2 rfl)
      (fun i j hij => .inl fun hm => hij ((hL i j).1 (hna ▸ hm)))

end Cslib.Logic.WordMSO.NonElementaryInternal
