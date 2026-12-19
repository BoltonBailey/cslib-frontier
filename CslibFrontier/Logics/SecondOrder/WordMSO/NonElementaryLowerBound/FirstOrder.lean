/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.SecondOrder.WordMSO.FirstOrder
public import CslibFrontier.Logics.SecondOrder.WordMSO.NonElementaryLowerBound.CounterWord
import Cslib.Computability.Automata.DA.ToNA
import CslibFrontier.Foundations.Data.List.Extract
import CslibFrontier.Logics.SecondOrder.WordMSO.NonElementaryLowerBound.Internal

/-!
# Quadratic-size `FO[<]` sentences with `twoTower (k + 1)` state lower bound

Explicit `O(k²)`-size `FO[<]` sentence family `foCounterSentence k` over `CounterSym` accepting
`counterLeft k u ++ counterRight k v` iff `u = v` [Stockmeyer–Meyer][StockmeyerMeyer1973],
[Reinhardt][Reinhardt2002], [Frick–Grohe][FrickGrohe2004], yielding `Nat.twoTower (k + 1)` NFA and
DFA state lower bounds and a Mathlib `wordLanguage` bridge.
-/

public section

namespace Cslib.Logic.WordMSO

open NonElementaryInternal
open scoped Cslib.Logic.WordMSO.NonElementaryInternal

universe u

/-- Structural AST size of a `WordMSO` formula. -/
@[expose] def Formula.size {α : Type u} : {m n : ℕ} → Formula α m n → ℕ
  | _, _, .letter _ _ => 1
  | _, _, .lt _ _ => 1
  | _, _, .mem _ _ => 1
  | _, _, .falsum => 1
  | _, _, .imp φ ψ => φ.size + ψ.size + 1
  | _, _, .ex φ => φ.size + 1
  | _, _, .exSet φ => φ.size + 1

/-- `FO[<]` formula asserting that position `x` ends `r` `.mark` symbols immediately preceded by
`.bar`. -/
@[expose] def endsWithBarMarks (r : ℕ) {m : ℕ} (x : Fin m) : Formula CounterSym m 0 :=
  @Nat.rec (fun _ => ∀ {m : ℕ}, Fin m → Formula CounterSym m 0)
    (fun x => .letter .bar x)
    (fun _ rec m x => Formula.and (.letter .mark x)
      (.ex (Formula.and (Formula.succ (Fin.last m) x.castSucc) (rec (Fin.last m))))) r m x

/-- `FO[<]` formula asserting that position `x` is the header bit of a level-`r` chunk. -/
@[expose] def isHeaderBit (r : ℕ) {m : ℕ} (x : Fin m) : Formula CounterSym m 0 :=
  Formula.and (Formula.or (.letter .bit0 x) (.letter .bit1 x))
    (.ex (Formula.and (Formula.succ (Fin.last m) x.castSucc) (endsWithBarMarks r (Fin.last m))))

/-- `FO[<]` formula asserting that position `x` starts `r` `.mark` symbols followed by a bit. -/
@[expose] def startsBarMarksBit (r : ℕ) {m : ℕ} (x : Fin m) : Formula CounterSym m 0 :=
  @Nat.rec (fun _ => ∀ {m : ℕ}, Fin m → Formula CounterSym m 0)
    (fun x => Formula.or (.letter .bit0 x) (.letter .bit1 x))
    (fun _ rec m x => Formula.and (.letter .mark x)
      (.ex (Formula.and (Formula.succ x.castSucc (Fin.last m)) (rec (Fin.last m))))) r m x

/-- `FO[<]` formula asserting that position `x` is the leading `.bar` of a level-`r` header. -/
@[expose] def isHeaderBar (r : ℕ) {m : ℕ} (x : Fin m) : Formula CounterSym m 0 :=
  Formula.and (.letter .bar x)
    (.ex (Formula.and (Formula.succ x.castSucc (Fin.last m)) (startsBarMarksBit r (Fin.last m))))

/-- `FO[<]` formula asserting that `(p, q]` is a level-`r` child chunk span inside `(lo, hi]`. -/
@[expose] def isChildSpan (r : ℕ) {m : ℕ} (lo hi p q : Fin m) : Formula CounterSym m 0 :=
  Formula.and (.lt lo p) (Formula.and (.lt p q) (Formula.and (Formula.not (.lt hi q))
    (Formula.and (isHeaderBit r p)
      (Formula.and (Formula.or (Formula.eq q hi) (Formula.and (.lt q hi) (isHeaderBar r q)))
        (Formula.all (.imp (Formula.and (.lt p.castSucc (Fin.last m)) (.lt (Fin.last m) q.castSucc))
          (Formula.not (isHeaderBar r (Fin.last m)))))))))

/-- `FO[<]` formula asserting that the open span `(lo, hi)` contains a `.bit1` position. -/
@[expose] def hasBitOne {m : ℕ} (lo hi : Fin m) : Formula CounterSym m 0 :=
  .ex (Formula.and (.lt lo.castSucc (Fin.last m))
    (Formula.and (.lt (Fin.last m) hi.castSucc) (.letter .bit1 (Fin.last m))))

/-- `FO[<]` formula checking equality of level-`k` counter words occupying `(lo₁, hi₁)` and
`(lo₂, hi₂)`. -/
@[expose] def eqFO (k : ℕ) {m : ℕ} (lo₁ hi₁ lo₂ hi₂ : Fin m) : Formula CounterSym m 0 :=
  @Nat.rec (fun _ => ∀ {m : ℕ}, Fin m → Fin m → Fin m → Fin m → Formula CounterSym m 0)
    (fun lo₁ hi₁ lo₂ hi₂ =>
      Formula.and (.imp (hasBitOne lo₁ hi₁) (hasBitOne lo₂ hi₂))
        (.imp (hasBitOne lo₂ hi₂) (hasBitOne lo₁ hi₁)))
    (fun h rec m lo₁ hi₁ lo₂ hi₂ =>
      let lo₁' : Fin (m + 4) := lo₁.castSucc.castSucc.castSucc.castSucc
      let hi₁' : Fin (m + 4) := hi₁.castSucc.castSucc.castSucc.castSucc
      let lo₂' : Fin (m + 4) := lo₂.castSucc.castSucc.castSucc.castSucc
      let hi₂' : Fin (m + 4) := hi₂.castSucc.castSucc.castSucc.castSucc
      let p₁ : Fin (m + 4) := (Fin.last m).castSucc.castSucc.castSucc
      let q₁ : Fin (m + 4) := (Fin.last (m + 1)).castSucc.castSucc
      let p₂ : Fin (m + 4) := (Fin.last (m + 2)).castSucc
      let q₂ : Fin (m + 4) := Fin.last (m + 3)
      Formula.not (.ex (.ex (.ex (.ex
        (Formula.and (isChildSpan (h + 1) lo₁' hi₁' p₁ q₁)
          (Formula.and (isChildSpan (h + 1) lo₂' hi₂' p₂ q₂)
            (Formula.and (Formula.or (Formula.and (.letter .bit1 p₁) (.letter .bit0 p₂))
                    (Formula.and (.letter .bit0 p₁) (.letter .bit1 p₂)))
              (rec p₁ q₁ p₂ q₂))))))))) k m lo₁ hi₁ lo₂ hi₂

/-- Base case of `eqFO` at level `0`. -/
theorem eqFO_zero {m : ℕ} (lo₁ hi₁ lo₂ hi₂ : Fin m) :
    eqFO 0 lo₁ hi₁ lo₂ hi₂ =
      Formula.and (.imp (hasBitOne lo₁ hi₁) (hasBitOne lo₂ hi₂))
        (.imp (hasBitOne lo₂ hi₂) (hasBitOne lo₁ hi₁)) := rfl

/-- Recursive step of `eqFO` at level `h + 1`. -/
theorem eqFO_succ (h : ℕ) {m : ℕ} (lo₁ hi₁ lo₂ hi₂ : Fin m) :
    eqFO (h + 1) lo₁ hi₁ lo₂ hi₂ =
      let lo₁' : Fin (m + 4) := lo₁.castSucc.castSucc.castSucc.castSucc
      let hi₁' : Fin (m + 4) := hi₁.castSucc.castSucc.castSucc.castSucc
      let lo₂' : Fin (m + 4) := lo₂.castSucc.castSucc.castSucc.castSucc
      let hi₂' : Fin (m + 4) := hi₂.castSucc.castSucc.castSucc.castSucc
      let p₁ : Fin (m + 4) := (Fin.last m).castSucc.castSucc.castSucc
      let q₁ : Fin (m + 4) := (Fin.last (m + 1)).castSucc.castSucc
      let p₂ : Fin (m + 4) := (Fin.last (m + 2)).castSucc
      let q₂ : Fin (m + 4) := Fin.last (m + 3)
      Formula.not (.ex (.ex (.ex (.ex
        (Formula.and (isChildSpan (h + 1) lo₁' hi₁' p₁ q₁)
          (Formula.and (isChildSpan (h + 1) lo₂' hi₂' p₂ q₂)
            (Formula.and (Formula.or (Formula.and (.letter .bit1 p₁) (.letter .bit0 p₂))
                    (Formula.and (.letter .bit0 p₁) (.letter .bit1 p₂)))
              (eqFO h p₁ q₁ p₂ q₂)))))))) := rfl

/-- **Explicit `O(k²)` `FO[<]` sentence** accepting
`[#] ++ encWord k u ++ [#] ++ encWord k v ++ [#]`
if and only if `u = v`. -/
@[expose] def foCounterSentence (k : ℕ) : Sentence CounterSym :=
  let p₀ : Fin 3 := (Fin.last 0).castSucc.castSucc
  let p₁ : Fin 3 := (Fin.last 1).castSucc
  let p₂ : Fin 3 := Fin.last 2
  .ex (.ex (.ex
    (Formula.and (Formula.first p₀) (Formula.and (Formula.last p₂) (Formula.and (.lt p₀ p₁)
      (Formula.and (.lt p₁ p₂) (Formula.and (.letter .hash p₀) (Formula.and (.letter .hash p₁)
        (Formula.and (.letter .hash p₂)
          (Formula.and (Formula.all (.imp (.letter .hash (Fin.last 3))
            (Formula.or (Formula.eq (Fin.last 3) p₀.castSucc)
              (Formula.or (Formula.eq (Fin.last 3) p₁.castSucc)
                (Formula.eq (Fin.last 3) p₂.castSucc)))))
            (eqFO k p₀ p₁ p₁ p₂)))))))))))

/-! ### First-order fragment membership and quadratic AST size -/

private theorem endsWithBarMarks_succ (r : ℕ) {m : ℕ} (x : Fin m) :
    endsWithBarMarks (r + 1) x = Formula.and (.letter .mark x)
      (.ex (Formula.and (Formula.succ (Fin.last m) x.castSucc)
        (endsWithBarMarks r (Fin.last m)))) := rfl

private theorem startsBarMarksBit_succ (r : ℕ) {m : ℕ} (x : Fin m) :
    startsBarMarksBit (r + 1) x = Formula.and (.letter .mark x)
      (.ex (Formula.and (Formula.succ x.castSucc (Fin.last m))
        (startsBarMarksBit r (Fin.last m)))) := rfl

private theorem isFO_endsWithBarMarks :
    ∀ (r : ℕ) {m : ℕ} (x : Fin m), (endsWithBarMarks r x).IsFO
  | 0, _, x => by
    change (Formula.letter CounterSym.bar x).IsFO
    simp
  | r + 1, _, _ => by
    rw [endsWithBarMarks_succ]
    simp [isFO_endsWithBarMarks r]

private theorem isFO_startsBarMarksBit :
    ∀ (r : ℕ) {m : ℕ} (x : Fin m), (startsBarMarksBit r x).IsFO
  | 0, _, _ => by
    change (Formula.or _ _).IsFO
    simp
  | r + 1, _, _ => by
    rw [startsBarMarksBit_succ]
    simp [isFO_startsBarMarksBit r]

private theorem isFO_eqFO :
    ∀ (k : ℕ) {m : ℕ} (lo₁ hi₁ lo₂ hi₂ : Fin m), (eqFO k lo₁ hi₁ lo₂ hi₂).IsFO
  | 0, _, _, _, _, _ => by
    rw [eqFO_zero]
    simp [hasBitOne]
  | h + 1, _, _, _, _, _ => by
    rw [eqFO_succ]
    simp [isChildSpan, isHeaderBit, isHeaderBar, isFO_endsWithBarMarks, isFO_startsBarMarksBit,
      isFO_eqFO h]

/-- `foCounterSentence k` lies in the first-order fragment `FO[<]`. -/
theorem isFO_foCounterSentence (k : ℕ) : (foCounterSentence k).IsFO := by
  simp [foCounterSentence, isFO_eqFO]

private theorem size_endsWithBarMarks :
    ∀ (r : ℕ) {m : ℕ} (x : Fin m), (endsWithBarMarks r x).size = 1 + 32 * r
  | 0, _, _ => rfl
  | r + 1, _, _ => by
    rw [endsWithBarMarks_succ]
    simp only [Formula.and, Formula.not, Formula.all, Formula.succ, Formula.size,
      size_endsWithBarMarks r]
    omega

private theorem size_startsBarMarksBit :
    ∀ (r : ℕ) {m : ℕ} (x : Fin m), (startsBarMarksBit r x).size = 5 + 32 * r
  | 0, _, _ => rfl
  | r + 1, _, _ => by
    rw [startsBarMarksBit_succ]
    simp only [Formula.and, Formula.not, Formula.all, Formula.succ, Formula.size,
      size_startsBarMarksBit r]
    omega

private theorem size_eqFO_le :
    ∀ (k : ℕ) {m : ℕ} (lo₁ hi₁ lo₂ hi₂ : Fin m), (eqFO k lo₁ hi₁ lo₂ hi₂).size ≤ 350 * (k + 1) ^ 2
  | 0, _, _, _, _, _ => by
    rw [eqFO_zero]
    simp only [hasBitOne, Formula.and, Formula.not, Formula.size]
    decide
  | h + 1, m, _, _, _, _ => by
    have ih := size_eqFO_le h (m := m + 4) (Fin.last m).castSucc.castSucc.castSucc
      (Fin.last (m + 1)).castSucc.castSucc (Fin.last (m + 2)).castSucc (Fin.last (m + 3))
    rw [eqFO_succ]
    simp only [isChildSpan, isHeaderBit, isHeaderBar, Formula.and, Formula.or, Formula.not,
      Formula.all, Formula.eq, Formula.succ, Formula.size, size_endsWithBarMarks,
      size_startsBarMarksBit]
    nlinarith

/-- The `FO[<]` sentence `foCounterSentence k` has quadratic AST size `O(k²)`. -/
theorem foCounterSentence_size_le (k : ℕ) :
    (foCounterSentence k).size ≤ 350 * (k + 1) ^ 2 + 200 := by
  have h := size_eqFO_le k ((Fin.last 0).castSucc.castSucc) ((Fin.last 1).castSucc)
    ((Fin.last 1).castSucc) (Fin.last 2)
  simp only [foCounterSentence, Formula.and, Formula.or, Formula.not, Formula.all, Formula.eq,
    Formula.first, Formula.last, Formula.size]
  omega

/-! ### Extraction and header-recognition semantics -/

private theorem isBit_iff (c : CounterSym) :
    (c = .bit0 ∨ c = .bit1) ↔ ∃ b : Bool, c = bitSym b := by
  cases c <;> simp [bitSym]

private theorem length_of_extract_eq {α : Type*} {w m : List α} {a b : ℕ}
    (h : w.extract a b = m) (hb : b ≤ w.length) : b - a = m.length := by
  have := congrArg List.length h
  simp only [List.extract_eq_take_drop, List.length_take, List.length_drop] at this
  omega

private theorem getElem_append_singleton {α : Type*} {w l r : List α} {a : α}
    {i : Fin w.length} (hw : w = l ++ [a] ++ r) (hi : (i : ℕ) = l.length) : w[i] = a := by
  simp only [Fin.getElem_fin, hw, hi, List.append_assoc]
  rw [List.getElem_append_right le_rfl]
  simp

private theorem extract_eq_middle {α : Type*} {w l m r : List α} {a b : ℕ}
    (hw : w = l ++ m ++ r) (ha : a = l.length) (hb : b = l.length + m.length) :
    w.extract a b = m := by
  subst hw ha hb
  have h := List.extract_append_left l (m ++ r) 0 m.length
  rw [Nat.add_zero, ← List.append_assoc] at h
  rw [h, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, List.take_left' rfl]

private theorem extract_sub_middle {α : Type*} {w l m r : List α} {a b c d : ℕ}
    (h : w.extract a b = l ++ m ++ r)
    (hc : c = a + l.length) (hd : d = a + l.length + m.length) : w.extract c d = m := by
  subst hc hd
  have hlen := congrArg List.length h
  simp only [List.extract_eq_take_drop, List.length_take, List.length_drop,
    List.length_append] at hlen
  by_cases hab : a ≤ b
  · have h1 := List.extract_extract w (a := a) (b := b) (c := l.length)
      (d := l.length + m.length) (by omega)
    rw [h, extract_eq_middle rfl rfl rfl] at h1
    simpa only [Nat.add_assoc] using h1.symm
  · obtain rfl : m = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [List.extract_eq_take_drop]

private theorem extract_append_singleton_iff {α : Type*} {w l : List α} {a b : ℕ} {c : α}
    (hab : a ≤ b) (hb : b < w.length) :
    w.extract a (b + 1) = l ++ [c] ↔ w.extract a b = l ∧ w[b] = c := by
  rw [← List.extract_append_extract w hab (Nat.le_succ b),
    List.extract_eq_singleton (List.getElem?_eq_getElem hb), ← List.reverse_inj]
  simp [and_comm]

private theorem extract_cons_iff {α : Type*} {w l : List α} {a b : ℕ} {c : α}
    (hab : a < b) (hb : b ≤ w.length) :
    w.extract a b = c :: l ↔ w[a] = c ∧ w.extract (a + 1) b = l := by
  rw [← List.extract_append_extract w (Nat.le_succ a) hab,
    List.extract_eq_singleton (List.getElem?_eq_getElem (lt_of_lt_of_le hab hb)),
    List.singleton_append, List.cons.injEq]

private theorem encWord_length_pos :
    ∀ (k : ℕ) (x : Fin (Nat.twoTower (k + 1))), 0 < (encWord k x).length
  | 0, _ => by simp [encWord]
  | k + 1, x => by
    obtain ⟨xs₁, xs₂, hfr⟩ := List.append_of_mem
      (List.mem_finRange (⟨0, Nat.twoTower_pos (k + 1)⟩ : Fin _))
    rw [encWord_split_at_mem hfr x]
    grind

local grind_pattern encWord_length_pos => (encWord k x).length

private theorem realize_append_step {w pref : List CounterSym} {x : Fin w.length} {r : ℕ}
    {c : CounterSym} :
    (w[x] = c ∧ ∃ y : Fin w.length, (x : ℕ) = (y : ℕ) + 1 ∧
      ∃ s : ℕ, s + r = y ∧ w.extract s ((y : ℕ) + 1) = pref) ↔
    ∃ s : ℕ, s + (r + 1) = x ∧ w.extract s ((x : ℕ) + 1) = pref ++ [c] := by
  constructor
  · rintro ⟨hx, y, hy, s, hs, hex⟩
    refine ⟨s, by omega, ?_⟩
    rw [extract_append_singleton_iff (by omega) x.isLt]
    exact ⟨by simpa only [← hy] using hex, hx⟩
  · rintro ⟨s, hs, hex⟩
    rw [extract_append_singleton_iff (by omega) x.isLt] at hex
    exact ⟨hex.2, ⟨s + r, by omega⟩, by grind, s, rfl,
      by simpa only [← hs, Nat.add_assoc] using hex.1⟩

private theorem realize_cons_step {w : List CounterSym} {x : Fin w.length} {r : ℕ}
    {c : CounterSym} {tail : Bool → List CounterSym} :
    (w[x] = c ∧ ∃ y : Fin w.length, (y : ℕ) = (x : ℕ) + 1 ∧
      ∃ (e : Fin w.length) (b : Bool), (y : ℕ) + r = e ∧
        w.extract y ((e : ℕ) + 1) = tail b) ↔
    ∃ (e : Fin w.length) (b : Bool), (x : ℕ) + (r + 1) = e ∧
      w.extract x ((e : ℕ) + 1) = c :: tail b := by
  constructor
  · rintro ⟨hx, y, hy, e, b, he, hex⟩
    refine ⟨e, b, by omega, ?_⟩
    rw [extract_cons_iff (by omega) e.isLt]
    exact ⟨hx, by simpa only [hy] using hex⟩
  · rintro ⟨e, b, he, hex⟩
    rw [extract_cons_iff (by omega) e.isLt] at hex
    exact ⟨hex.1, ⟨(x : ℕ) + 1, by omega⟩, rfl, e, b, by grind, hex.2⟩

private theorem realize_endsWithBarMarks (w : List CounterSym) :
    ∀ (r : ℕ) {m : ℕ} (x : Fin m) (xs : Fin m → Fin w.length) (V : Fin 0 → Set (Fin w.length)),
      (endsWithBarMarks r x).Realize (fun i : Fin w.length => w[i]) xs V ↔
        ∃ s : ℕ, s + r = (xs x : ℕ) ∧ w.extract s ((xs x : ℕ) + 1) = delim r
  | 0, _, x, xs, _ => by
    change w[xs x] = .bar ↔ _
    simp only [Nat.add_zero, exists_eq_left, delim, List.replicate_zero, List.append_nil,
      List.extract_eq_singleton (List.getElem?_eq_getElem (xs x).isLt), List.singleton_inj]
    exact Iff.rfl
  | r + 1, _, x, xs, V => by
    rw [endsWithBarMarks_succ]
    simp only [Formula.realize_and, Formula.realize_letter, Formula.realize_ex,
      Formula.realize_succ, Fin.snoc_last, Fin.snoc_castSucc, realize_endsWithBarMarks w r,
      realize_append_step, delim, List.replicate_succ', List.append_assoc]

private theorem realize_isHeaderBit (w : List CounterSym) (r : ℕ) {m : ℕ} (x : Fin m)
    (xs : Fin m → Fin w.length) (V : Fin 0 → Set (Fin w.length)) :
    (isHeaderBit r x).Realize (fun i : Fin w.length => w[i]) xs V ↔
      ∃ (s : ℕ) (b : Bool), s + (r + 1) = (xs x : ℕ) ∧
        w.extract s ((xs x : ℕ) + 1) = header r b := by
  simp only [isHeaderBit, Formula.realize_and, Formula.realize_or, Formula.realize_letter,
    Formula.realize_ex, Formula.realize_succ, Fin.snoc_last, Fin.snoc_castSucc,
    realize_endsWithBarMarks, isBit_iff, ← exists_and_right, realize_append_step, header]
  exact exists_comm

private theorem realize_startsBarMarksBit (w : List CounterSym) :
    ∀ (r : ℕ) {m : ℕ} (x : Fin m) (xs : Fin m → Fin w.length) (V : Fin 0 → Set (Fin w.length)),
      (startsBarMarksBit r x).Realize (fun i : Fin w.length => w[i]) xs V ↔
        ∃ (e : Fin w.length) (b : Bool), (xs x : ℕ) + r = (e : ℕ) ∧
          w.extract (xs x) ((e : ℕ) + 1) = List.replicate r .mark ++ [bitSym b]
  | 0, _, x, xs, _ => by
    change (Formula.or _ _).Realize _ _ _ ↔ _
    simp only [Formula.realize_or, Formula.realize_letter, isBit_iff, Nat.add_zero,
      List.replicate_zero, List.nil_append, ← Fin.ext_iff]
    rw [exists_comm]
    simp only [exists_eq_left',
      List.extract_eq_singleton (List.getElem?_eq_getElem (xs x).isLt), List.singleton_inj]
    rfl
  | r + 1, _, x, xs, V => by
    rw [startsBarMarksBit_succ]
    simp only [Formula.realize_and, Formula.realize_letter, Formula.realize_ex,
      Formula.realize_succ, Fin.snoc_last, Fin.snoc_castSucc, realize_startsBarMarksBit w r,
      realize_cons_step, List.replicate_succ, List.cons_append]

private theorem realize_isHeaderBar (w : List CounterSym) (r : ℕ) {m : ℕ} (x : Fin m)
    (xs : Fin m → Fin w.length) (V : Fin 0 → Set (Fin w.length)) :
    (isHeaderBar r x).Realize (fun i : Fin w.length => w[i]) xs V ↔
      ∃ (e : Fin w.length) (b : Bool), (xs x : ℕ) + (r + 1) = (e : ℕ) ∧
        w.extract (xs x) ((e : ℕ) + 1) = header r b := by
  simp only [isHeaderBar, Formula.realize_and, Formula.realize_letter, Formula.realize_ex,
    Formula.realize_succ, Fin.snoc_last, Fin.snoc_castSucc, realize_startsBarMarksBit,
    realize_cons_step, header, delim, List.cons_append, List.nil_append]

/-! ### Child-span soundness and completeness -/

private theorem mem_delim_of_lt_header {w : List CounterSym} {r s e z : ℕ} {b : Bool}
    (hse : s + (r + 1) = e) (hex : w.extract s (e + 1) = header r b)
    (hsz : s ≤ z) (hze : z < e) (hz : z < w.length) : w[z] = .bar ∨ w[z] = .mark := by
  have hg := congrArg (·[z - s]?) hex
  rw [List.getElem?_extract w (by omega), Nat.add_sub_cancel' hsz, List.getElem?_eq_getElem hz,
    header, List.getElem?_append_left (by grind)] at hg
  have hmem : w[z] ∈ delim r := List.mem_of_getElem? hg.symm
  simp only [delim, List.mem_append, List.mem_singleton, List.mem_replicate] at hmem
  exact hmem.imp_right And.right

private theorem extract_after_encWord_boundary {h : ℕ} {w : List CounterSym}
    {u : Fin (Nat.twoTower (h + 2))} {i : Fin (Nat.twoTower (h + 1))}
    {xs₂ : List (Fin (Nat.twoTower (h + 1)))} {a : ℕ} {hi : Fin w.length}
    (hhi : w[hi] = .hash ∨ w[hi] = .bar)
    (hrem : w.extract a hi = encWord h i ++ encChunks h u xs₂) :
    ∃ q₀ : Fin w.length, (q₀ : ℕ) = a + (encWord h i).length ∧ q₀ ≤ hi ∧
      w.extract a q₀ = encWord h i ∧ (w[q₀] = .hash ∨ w[q₀] = .bar) ∧
      ((xs₂ = [] ∧ q₀ = hi) ∨
        ∃ j : Fin (Nat.twoTower (h + 1)), (q₀ : ℕ) + (h + 2) < hi ∧
          w.extract q₀ ((q₀ : ℕ) + (h + 2) + 1) = header (h + 1) (u.val.testBit j.val)) := by
  have htot := length_of_extract_eq hrem hi.isLt.le
  simp only [List.length_append] at htot
  have hq₀_le : a + (encWord h i).length ≤ hi := by grind
  let q₀ : Fin w.length := ⟨a + (encWord h i).length, lt_of_le_of_lt hq₀_le hi.isLt⟩
  have hex_enc : w.extract a q₀ = encWord h i :=
    extract_sub_middle (l := []) hrem (by grind) (by grind)
  cases xs₂ with
  | nil =>
    simp only [encChunks, List.flatMap_nil, List.length_nil, add_zero] at htot
    have hqhi : q₀ = hi := Fin.ext (by grind)
    exact ⟨q₀, rfl, hq₀_le, hex_enc, hqhi ▸ hhi, .inl ⟨rfl, hqhi⟩⟩
  | cons j xs₂' =>
    have hchunk : w.extract q₀ hi =
        header (h + 1) (u.val.testBit j.val) ++ (encWord h j ++ encChunks h u xs₂') := by
      have h1 := List.extract_append_extract w (a := a) (b := q₀) (c := hi) (by grind) hq₀_le
      rw [← h1, hex_enc] at hrem
      simpa only [encChunks, List.flatMap_cons, List.append_assoc] using
        List.append_cancel_left hrem
    have hlt : (q₀ : ℕ) + (h + 2) < hi := by
      have hc := length_of_extract_eq hchunk hi.isLt.le
      grind
    have hbar : w[q₀] = .bar := ((extract_cons_iff (by omega) hi.isLt.le).1 (by
      simpa only [header, delim, List.append_assoc, List.cons_append, List.nil_append] using
        hchunk)).1
    have hex_hb : w.extract q₀ ((q₀ : ℕ) + (h + 2) + 1) = header (h + 1) (u.val.testBit j.val) :=
      extract_sub_middle (l := []) hchunk (by grind) (by grind)
    exact ⟨q₀, rfl, hq₀_le, hex_enc, .inr hbar, .inr ⟨j, hlt, hex_hb⟩⟩

private theorem no_headerBar_in_encWord {h : ℕ} {w : List CounterSym}
    {i : Fin (Nat.twoTower (h + 1))} {a b z e : ℕ} {b' : Bool}
    (hb_lt : b < w.length) (hb_sym : w[b] = .hash ∨ w[b] = .bar)
    (hex : w.extract a b = encWord h i) (haz : a ≤ z) (hzb : z < b)
    (hex_z : w.extract z (e + 1) = header (h + 1) b') : False := by
  have hlen := congrArg List.length hex_z
  simp only [List.extract_eq_take_drop, List.length_take, List.length_drop, length_header] at hlen
  have he_lt_b : z + (h + 2) < b := by
    by_contra hge
    by_cases hbeq : b = z + (h + 2)
    · have hg := congrArg (·[h + 2]?) hex_z
      rw [List.getElem?_extract w (by omega), ← hbeq,
        List.getElem?_eq_getElem hb_lt, header, List.getElem?_append_right (by grind),
        length_delim, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hg
      rcases hb_sym with hh | hh <;> simp [hh, Ne.symm] at hg
    · have hg := congrArg (·[b - z]?) hex_z
      rw [List.getElem?_extract w (by omega), Nat.add_sub_cancel' hzb.le,
        List.getElem?_eq_getElem hb_lt, header, List.getElem?_append_left (by grind),
        getElem?_delim_mark (by omega) (by omega), Option.some.injEq] at hg
      rcases hb_sym with hh | hh <;> simp [hh] at hg
  have hbar_rep : w.extract z (z + (h + 2)) = delim (h + 1) :=
    extract_sub_middle (l := []) (m := delim (h + 1)) (r := [bitSym b']) hex_z (by grind) (by grind)
  have hsplit : w.extract a b = w.extract a z ++ delim (h + 1) ++ w.extract (z + (h + 2)) b := by
    rw [← hbar_rep, List.append_assoc,
      List.extract_append_extract w (by omega) (by omega),
      List.extract_append_extract w haz hzb.le]
  exact (noDelim_encWord le_rfl i).2 ⟨w.extract a z, w.extract (z + (h + 2)) b, hex ▸ hsplit.symm⟩

private theorem isChildSpan_sound {h : ℕ} {w : List CounterSym} {u : Fin (Nat.twoTower (h + 2))}
    {m : ℕ} {lo hi p q : Fin m} {xs : Fin m → Fin w.length} {V : Fin 0 → Set (Fin w.length)}
    (hlo : w[xs lo] = .hash ∨ ∃ b, w[xs lo] = bitSym b)
    (hhi : w[xs hi] = .hash ∨ w[xs hi] = .bar)
    (hex : w.extract ((xs lo : ℕ) + 1) (xs hi) = encWord (h + 1) u)
    (hspan : (isChildSpan (h + 1) lo hi p q).Realize (fun i : Fin w.length => w[i]) xs V) :
    ∃ i : Fin (Nat.twoTower (h + 1)),
      w[xs p] = bitSym (u.val.testBit i.val) ∧ (w[xs q] = .hash ∨ w[xs q] = .bar) ∧
      w.extract ((xs p : ℕ) + 1) (xs q) = encWord h i := by
  simp only [isChildSpan, Formula.realize_and, Formula.realize_lt, Formula.realize_not,
    Formula.realize_or, Formula.realize_eq, Formula.realize_all, Formula.realize_imp,
    Fin.snoc_last, Fin.snoc_castSucc, Fin.lt_def, realize_isHeaderBit, realize_isHeaderBar]
    at hspan
  rcases hspan with ⟨hlop, hpq, hqhi, ⟨s, b, hsp, hex_p⟩, hqend, hno⟩
  have hsl : (xs lo : ℕ) + 1 ≤ s := by
    by_contra hlt
    have hmem : w[xs lo] = .bar ∨ w[xs lo] = .mark :=
      mem_delim_of_lt_header hsp hex_p (by omega) hlop (xs lo).isLt
    rcases hlo with hh | ⟨c, hh⟩ <;> rcases hmem with hm | hm <;> simp [hh, Ne.symm] at hm
  have hbit_p : w[xs p] = bitSym b :=
    ((extract_append_singleton_iff (by omega) (xs p).isLt).1 hex_p).2
  have hsplit' : w.extract ((xs lo : ℕ) + 1) s ++ delim (h + 1) ++
      ([bitSym b] ++ w.extract ((xs p : ℕ) + 1) (xs hi)) =
      encChunks h u (List.finRange _) := by
    have h1 : encChunks h u (List.finRange _) =
        w.extract ((xs lo : ℕ) + 1) s ++ header (h + 1) b ++
          w.extract ((xs p : ℕ) + 1) (xs hi) := by
      rw [← encWord_succ, ← hex, ← hex_p, List.append_assoc,
        List.extract_append_extract w (by omega) (by omega),
        List.extract_append_extract w hsl (by omega)]
    simpa only [header, List.append_assoc] using h1.symm
  obtain ⟨_, i, xs₂, _, _, hrem⟩ := encChunks_split h u (List.finRange _) hsplit'
  obtain ⟨hbit_eq, hrem_eq⟩ := List.cons.inj (by simpa only [List.cons_append, List.nil_append]
    using hrem)
  obtain ⟨q₀, hq₀_val, _, hex_pq₀, hwq₀, hbd⟩ := extract_after_encWord_boundary hhi hrem_eq
  have hq_eq : xs q = q₀ := Fin.ext <| le_antisymm
    (by
      by_contra hgt
      rcases hbd with ⟨_, rfl⟩ | ⟨j, hlt_j, hex_hb⟩
      · omega
      · exact hno q₀ ⟨by grind, by omega⟩
          ⟨⟨(q₀ : ℕ) + (h + 2), lt_trans hlt_j (xs hi).isLt⟩, u.val.testBit j.val, rfl, hex_hb⟩)
    (by
      by_contra hlt
      rcases hqend with hq_hi | ⟨_, ⟨_, _, _, hex_q⟩⟩
      · exact absurd (congrArg Fin.val hq_hi) (by omega)
      · exact no_headerBar_in_encWord q₀.isLt hwq₀ hex_pq₀ (by omega) (by omega) hex_q)
  exact ⟨i, hbit_p.trans hbit_eq, hq_eq ▸ hwq₀, hq_eq ▸ hex_pq₀⟩

private theorem isChildSpan_complete {h : ℕ} {w : List CounterSym} {u : Fin (Nat.twoTower (h + 2))}
    {m : ℕ} {lo hi : Fin m} {xs : Fin m → Fin w.length} {V : Fin 0 → Set (Fin w.length)}
    (hhi : w[xs hi] = .hash ∨ w[xs hi] = .bar)
    (hex : w.extract ((xs lo : ℕ) + 1) (xs hi) = encWord (h + 1) u)
    (i : Fin (Nat.twoTower (h + 1))) :
    ∃ p q : Fin w.length,
      (∀ {m' : ℕ} (lo' hi' p' q' : Fin m') (xs' : Fin m' → Fin w.length),
        xs' lo' = xs lo → xs' hi' = xs hi → xs' p' = p → xs' q' = q →
        (isChildSpan (h + 1) lo' hi' p' q').Realize (fun j : Fin w.length => w[j]) xs' V) ∧
      w[p] = bitSym (u.val.testBit i.val) ∧ (w[q] = .hash ∨ w[q] = .bar) ∧
      w.extract ((p : ℕ) + 1) q = encWord h i := by
  obtain ⟨xs₁, xs₂, hfr⟩ := List.append_of_mem (List.mem_finRange i)
  have hex' : w.extract ((xs lo : ℕ) + 1) (xs hi) =
      encChunks h u xs₁ ++ header (h + 1) (u.val.testBit i.val) ++
        (encWord h i ++ encChunks h u xs₂) := by
    rw [hex, encWord_split_at_mem hfr u, List.append_assoc]
  have htot := length_of_extract_eq hex' (xs hi).isLt.le
  let s : ℕ := (xs lo : ℕ) + 1 + (encChunks h u xs₁).length
  let p_nat : ℕ := s + (h + 2)
  have hp_lt_hi : p_nat < xs hi := by grind
  let p : Fin w.length := ⟨p_nat, lt_trans hp_lt_hi (xs hi).isLt⟩
  have hex_hdr : w.extract s (p_nat + 1) = header (h + 1) (u.val.testBit i.val) :=
    extract_sub_middle hex' (by grind) (by grind)
  have hrem_eq : w.extract (p_nat + 1) (xs hi) = encWord h i ++ encChunks h u xs₂ :=
    extract_sub_middle (l := encChunks h u xs₁ ++ header (h + 1) (u.val.testBit i.val))
      (m := encWord h i ++ encChunks h u xs₂) (r := []) (by simpa using hex')
      (by grind) (by grind)
  obtain ⟨q, hq_val, hq_le_hi, hex_enc, hwq, hbd⟩ := extract_after_encWord_boundary hhi hrem_eq
  have hwp : w[p] = bitSym (u.val.testBit i.val) :=
    ((extract_append_singleton_iff (by grind) p.isLt).1 hex_hdr).2
  refine ⟨p, q, ?_, hwp, hwq, hex_enc⟩
  intro m' lo' hi' p' q' xs' hlo' hhi' hp' hq'
  simp only [isChildSpan, Formula.realize_and, Formula.realize_lt, Formula.realize_not,
    Formula.realize_or, Formula.realize_eq, Formula.realize_all, Formula.realize_imp,
    Fin.snoc_last, Fin.snoc_castSucc, Fin.lt_def, realize_isHeaderBit, realize_isHeaderBar,
    hlo', hhi', hp', hq']
  refine ⟨by grind, by grind, not_lt.2 hq_le_hi, ⟨s, u.val.testBit i.val, rfl, hex_hdr⟩, ?_, ?_⟩
  · rcases hbd with ⟨_, hqi⟩ | ⟨j, hlt_j, hex_hb⟩
    · exact .inl hqi
    · exact .inr ⟨by omega,
        ⟨⟨(q : ℕ) + (h + 2), lt_trans hlt_j (xs hi).isLt⟩, u.val.testBit j.val, rfl, hex_hb⟩⟩
  · intro z ⟨hpz, hzq⟩ ⟨_, _, _, hex_z⟩
    exact no_headerBar_in_encWord q.isLt hwq hex_enc (by grind) hzq hex_z

/-! ### Exact `eqFO` and `foCounterSentence` semantics and state bounds -/

private theorem exists_bit1_in_encWord_zero {w : List CounterSym} {u : Fin (Nat.twoTower 1)}
    {lo hi : Fin w.length} (hex : w.extract ((lo : ℕ) + 1) hi = encWord 0 u) :
    (∃ k : Fin w.length, (lo : ℕ) < k ∧ (k : ℕ) < hi ∧ w[k] = .bit1) ↔
      u.val.testBit 0 = true := by
  have hmem : CounterSym.bit1 ∈ w.extract ((lo : ℕ) + 1) hi ↔ u.val.testBit 0 = true := by
    rw [hex, encWord, List.mem_singleton]
    cases u.val.testBit 0 <;> decide
  rw [← hmem, List.mem_extract_iff_getElem?]
  refine ⟨fun ⟨k, h1, h2, h3⟩ => ⟨k, by omega, h2, by
      simpa [List.getElem?_eq_getElem k.isLt] using h3⟩,
    fun ⟨i, h1, h2, h3⟩ => ⟨⟨i, lt_trans h2 hi.isLt⟩, Nat.lt_of_succ_le h1, h2, ?_⟩⟩
  simpa [List.getElem?_eq_getElem (lt_trans h2 hi.isLt)] using h3

private theorem realize_eqFO :
    ∀ (k : ℕ) {w : List CounterSym} (u v : Fin (Nat.twoTower (k + 1)))
      {m : ℕ} (lo₁ hi₁ lo₂ hi₂ : Fin m) (xs : Fin m → Fin w.length)
      (V : Fin 0 → Set (Fin w.length)),
      (w[xs lo₁] = .hash ∨ ∃ b, w[xs lo₁] = bitSym b) →
      (w[xs hi₁] = .hash ∨ w[xs hi₁] = .bar) →
      (w[xs lo₂] = .hash ∨ ∃ b, w[xs lo₂] = bitSym b) →
      (w[xs hi₂] = .hash ∨ w[xs hi₂] = .bar) →
      w.extract ((xs lo₁ : ℕ) + 1) (xs hi₁) = encWord k u →
      w.extract ((xs lo₂ : ℕ) + 1) (xs hi₂) = encWord k v →
      ((eqFO k lo₁ hi₁ lo₂ hi₂).Realize (fun i : Fin w.length => w[i]) xs V ↔ u = v)
  | 0, w, u, v, _, lo₁, hi₁, lo₂, hi₂, xs, V, _, _, _, _, hex₁, hex₂ => by
    rw [eqFO_zero, ← testBit_zero_eq_iff]
    simp only [hasBitOne, Formula.realize_and, Formula.realize_imp, Formula.realize_ex,
      Formula.realize_lt, Formula.realize_letter, Fin.snoc_last, Fin.snoc_castSucc, Fin.lt_def,
      exists_bit1_in_encWord_zero hex₁, exists_bit1_in_encWord_zero hex₂]
    cases u.val.testBit 0 <;> cases v.val.testBit 0 <;> decide
  | h + 1, w, u, v, m, lo₁, hi₁, lo₂, hi₂, xs, V, hlo₁, hhi₁, hlo₂, hhi₂, hex₁, hex₂ => by
    rw [eqFO_succ]
    simp only [Formula.realize_not, Formula.realize_ex, Formula.realize_and, Formula.realize_or,
      Formula.realize_letter]
    constructor
    · intro hnot
      by_contra hne
      obtain ⟨i, hi⟩ := exists_testBit_ne_of_ne hne
      obtain ⟨p₁, q₁, hsp₁, hwp₁, hwq₁, hexp₁⟩ := isChildSpan_complete hhi₁ hex₁ i (V := V)
      obtain ⟨p₂, q₂, hsp₂, hwp₂, hwq₂, hexp₂⟩ := isChildSpan_complete hhi₂ hex₂ i (V := V)
      let xs' : Fin (m + 4) → Fin w.length :=
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs p₁) q₁) p₂) q₂
      refine hnot ⟨p₁, q₁, p₂, q₂,
        hsp₁ _ _ _ _ xs' (by simp [xs']) (by simp [xs']) (by simp [xs']) (by simp [xs']),
        hsp₂ _ _ _ _ xs' (by simp [xs']) (by simp [xs']) (by simp [xs']) (by simp [xs']), ?_,
        (realize_eqFO h i i _ _ _ _ xs' V
          (.inr ⟨_, by simpa [xs'] using hwp₁⟩) (by simpa [xs'] using hwq₁)
          (.inr ⟨_, by simpa [xs'] using hwp₂⟩) (by simpa [xs'] using hwq₂)
          (by simpa [xs'] using hexp₁) (by simpa [xs'] using hexp₂)).2 rfl⟩
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hwp₁, hwp₂]
      cases hu : u.val.testBit i.val <;> cases hv : v.val.testBit i.val <;>
        first | exact absurd (hu.trans hv.symm) hi | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩
    · rintro rfl ⟨p₁, q₁, p₂, q₂, hsp₁, hsp₂, hdiff, heq_sub⟩
      let xs' : Fin (m + 4) → Fin w.length :=
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs p₁) q₁) p₂) q₂
      obtain ⟨i, hwp₁, hwq₁, hexp₁⟩ := isChildSpan_sound
        (by simpa [xs'] using hlo₁) (by simpa [xs'] using hhi₁) (by simpa [xs'] using hex₁) hsp₁
      obtain ⟨j, hwp₂, hwq₂, hexp₂⟩ := isChildSpan_sound
        (by simpa [xs'] using hlo₂) (by simpa [xs'] using hhi₂) (by simpa [xs'] using hex₂) hsp₂
      have hij : i = j := (realize_eqFO h i j _ _ _ _ xs' V (.inr ⟨_, hwp₁⟩) hwq₁
        (.inr ⟨_, hwp₂⟩) hwq₂ hexp₁ hexp₂).1 heq_sub
      subst hij
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hwp₁ hwp₂ hdiff
      rw [hwp₁, hwp₂] at hdiff
      rcases hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.symm.trans h2) (by decide)

/-- The explicit `O(k²)` `FO[<]` sentence `foCounterSentence k` accepts
`counterLeft k u ++ counterRight k v` if and only if `u = v`. -/
theorem mem_foCounterSentence_iff (k : ℕ) (u v : Fin (Nat.twoTower (k + 1))) :
    (counterLeft k u ++ counterRight k v) ∈ (foCounterSentence k).language ↔ u = v := by
  let w := counterLeft k u ++ counterRight k v
  have hw : w = [.hash] ++ encWord k u ++ [.hash] ++ encWord k v ++ [.hash] := by
    simp only [w, counterLeft, counterRight, List.append_assoc]
  have hlen : w.length = 3 + (encWord k u).length + (encWord k v).length := by grind
  let q₀ : Fin w.length := ⟨0, by omega⟩
  let q₁ : Fin w.length := ⟨1 + (encWord k u).length, by omega⟩
  let q₂ : Fin w.length := ⟨2 + (encWord k u).length + (encWord k v).length, by omega⟩
  have hwq₀ : w[q₀] = .hash := getElem_append_singleton (l := [])
    (r := encWord k u ++ [.hash] ++ encWord k v ++ [.hash]) (by simp [hw, List.append_assoc]) rfl
  have hwq₁ : w[q₁] = .hash := getElem_append_singleton (l := [.hash] ++ encWord k u)
    (r := encWord k v ++ [.hash]) (by simp [hw, List.append_assoc]) (by grind)
  have hwq₂ : w[q₂] = .hash := getElem_append_singleton
    (l := [.hash] ++ encWord k u ++ [.hash] ++ encWord k v) (r := []) (by simp [hw]) (by grind)
  have hex₁ : w.extract ((q₀ : ℕ) + 1) q₁ = encWord k u := extract_eq_middle (l := [.hash])
    (r := [.hash] ++ encWord k v ++ [.hash]) (by simp [hw, List.append_assoc]) rfl (by grind)
  have hex₂ : w.extract ((q₁ : ℕ) + 1) q₂ = encWord k v := extract_eq_middle
    (l := [.hash] ++ encWord k u ++ [.hash]) (r := [.hash])
    (by simp [hw, List.append_assoc]) (by grind) (by grind)
  change (foCounterSentence k).Realize (fun i : Fin w.length => w[i]) Fin.elim0 Fin.elim0 ↔ u = v
  simp only [foCounterSentence, Formula.realize_ex, Formula.realize_and, Formula.realize_first,
    Formula.realize_last, Formula.realize_lt, Formula.realize_letter, Formula.realize_all,
    Formula.realize_imp, Formula.realize_or, Formula.realize_eq, Fin.snoc_last, Fin.snoc_castSucc,
    Fin.lt_def]
  constructor
  · rintro ⟨p₀, p₁, p₂, hp₀, hp₂, -, -, hwp₀, hwp₁, hwp₂, hall, heq⟩
    have h0 : p₀ = q₀ := Fin.ext hp₀
    have h2 : p₂ = q₂ := Fin.ext (by grind)
    have h1 : p₁ = q₁ := by
      rcases hall q₁ hwq₁ with hm | hm | hm
      · exact absurd (congrArg Fin.val hm) (by grind)
      · exact hm.symm
      · exact absurd (congrArg Fin.val hm) (by grind)
    subst h0 h1 h2
    exact (realize_eqFO k u v _ _ _ _ _ Fin.elim0
      (.inl hwp₀) (.inl hwp₁) (.inl hwp₁) (.inl hwp₂) hex₁ hex₂).1 heq
  · rintro rfl
    refine ⟨q₀, q₁, q₂, rfl, by grind, by grind, by grind, hwq₀, hwq₁, hwq₂, ?_,
      (realize_eqFO k u u _ _ _ _ _ Fin.elim0
        (.inl hwq₀) (.inl hwq₁) (.inl hwq₁) (.inl hwq₂) hex₁ hex₂).2 rfl⟩
    intro z hzw
    by_contra hnot
    have hne : (z : ℕ) ≠ 0 ∧ (z : ℕ) ≠ q₁ ∧ (z : ℕ) ≠ q₂ := by grind [Fin.ext_iff]
    have hget : w[(z : ℕ)]? = some .hash := by
      simpa [List.getElem?_eq_getElem z.isLt] using hzw
    by_cases hzu : (z : ℕ) < q₁
    · exact hash_notMem_encWord k u
        (hex₁ ▸ List.mem_extract_iff_getElem?.2 ⟨z, by grind, hzu, hget⟩)
    · exact hash_notMem_encWord k u
        (hex₂ ▸ List.mem_extract_iff_getElem?.2 ⟨z, by grind, by grind, hget⟩)

/-- The language of `foCounterSentence k` is `FO[<]`-definable. -/
theorem foDefinable_foCounter (k : ℕ) : FODefinable (foCounterSentence k).language :=
  ⟨foCounterSentence k, isFO_foCounterSentence k, rfl⟩

/-- Mathlib `wordLanguage` sentence whose language equals `(foCounterSentence k).language`. -/
theorem wordFO_foCounter_language (k : ℕ) :
    WordFO.language (foCounterSentence k).toWordFO = (foCounterSentence k).language :=
  Formula.language_toWordFO (isFO_foCounterSentence k)

/-- **First-order-to-NFA non-elementary lower bound:** every finite-state NFA recognizing
`(foCounterSentence k).language` has at least `Nat.twoTower (k + 1)` states. -/
theorem foCounterSentence_nfa_card_ge {k : ℕ} {Q : Type*} [Fintype Q]
    (na : Cslib.Automata.NA.FinAcc Q CounterSym)
    (hna : Cslib.Automata.Acceptor.language na = (foCounterSentence k).language) :
    Nat.twoTower (k + 1) ≤ Fintype.card Q :=
  card_ge_twoTower_of_counter_iff (mem_foCounterSentence_iff k) na hna

/-- **First-order-to-DFA non-elementary lower bound:** every finite-state DFA recognizing
`(foCounterSentence k).language` has at least `Nat.twoTower (k + 1)` states. -/
theorem foCounterSentence_dfa_card_ge {k : ℕ} {Q : Type*} [Fintype Q]
    (dfa : Cslib.Automata.DA.FinAcc Q CounterSym)
    (hdfa : Cslib.Automata.Acceptor.language dfa = (foCounterSentence k).language) :
    Nat.twoTower (k + 1) ≤ Fintype.card Q :=
  foCounterSentence_nfa_card_ge dfa.toNAFinAcc
    ((Cslib.Automata.DA.FinAcc.toNAFinAcc_language_eq).trans hdfa)

end Cslib.Logic.WordMSO
