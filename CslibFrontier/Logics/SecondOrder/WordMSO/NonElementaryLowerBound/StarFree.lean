/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.StarFree
public import CslibFrontier.Logics.SecondOrder.WordMSO.NonElementaryLowerBound.CounterWord
import Cslib.Computability.Automata.DA.ToNA
import Cslib.Computability.Languages.Language
import CslibFrontier.Logics.SecondOrder.WordMSO.NonElementaryLowerBound.Internal

/-!
# Quadratic-size star-free expressions with `twoTower (k + 1)` state lower bound

Explicit `O(k²)`-size star-free expression family `sfCounterExpr k` over `CounterSym` accepting
`counterLeft k u ++ counterRight k v` iff `u = v` [Stockmeyer–Meyer][StockmeyerMeyer1973],
[Reinhardt][Reinhardt2002], [Frick–Grohe][FrickGrohe2004], yielding `Nat.twoTower (k + 1)` NFA and
DFA state lower bounds.
-/

public section

namespace Cslib.Language

/-- Structural AST size of a star-free expression. -/
@[expose] def StarFreeExpression.size {α : Type*} : StarFreeExpression α → ℕ
  | .zero => 1
  | .char _ => 1
  | .plus e f => e.size + f.size + 1
  | .compl e => e.size + 1
  | .comp e f => e.size + f.size + 1

end Cslib.Language

namespace Cslib.Logic.WordMSO

open Cslib.Language NonElementaryInternal
open scoped Cslib.Logic.WordMSO.NonElementaryInternal
open StarFreeExpression (zero char plus compl comp)

/-- Union of all five letters of `CounterSym`. -/
@[expose] def sfSigma : StarFreeExpression CounterSym :=
  plus (char .bit0) (plus (char .bit1) (plus (char .bar) (plus (char .mark) (char .hash))))

/-- Star-free expression matching every finite word over `CounterSym`. -/
@[expose] def sfTop : StarFreeExpression CounterSym := compl zero

/-- Star-free expression matching only the empty word `[]`. -/
@[expose] def sfOne : StarFreeExpression CounterSym := compl (comp sfTop sfSigma)

/-- Intersection of two star-free expressions via De Morgan duality. -/
@[expose] def sfInter (e f : StarFreeExpression CounterSym) : StarFreeExpression CounterSym :=
  compl (plus (compl e) (compl f))

/-- Star-free expression matching `r` consecutive `.mark` symbols. -/
@[expose] def sfRepMark (r : ℕ) : StarFreeExpression CounterSym :=
  Nat.rec sfOne (fun _ e => comp (char .mark) e) r

/-- Star-free expression matching a level-`r` header `[.bar] ++ replicate r .mark ++ [bitSym b]`.
-/
@[expose] def sfHeader (r : ℕ) (b : Bool) : StarFreeExpression CounterSym :=
  comp (char .bar) (comp (sfRepMark r) (char (bitSym b)))

/-- Star-free expression matching words containing no `.hash` and no level-`≥ (h + 1)`
`.bar`-marker delimiter. -/
@[expose] def sfNoDelim (h : ℕ) : StarFreeExpression CounterSym :=
  compl (comp sfTop (comp (plus (char .hash) (comp (char .bar) (sfRepMark (h + 1)))) sfTop))

/-- Star-free expression asserting that two `encWord (h + 1)`-level chunks disagree on the bit of
some level-`h` subblock. -/
@[expose] def sfBitsDiff (h : ℕ) : StarFreeExpression CounterSym :=
  plus
    (sfInter (comp (char .bit0) sfTop) (comp sfTop (comp (sfHeader (h + 1) true) (sfNoDelim h))))
    (sfInter (comp (char .bit1) sfTop) (comp sfTop (comp (sfHeader (h + 1) false) (sfNoDelim h))))

/-- Star-free subexpression detecting a mismatch between two `encWord h` blocks separated by a
level-`≥ (h + 1)` delimiter. -/
@[expose] def sfMismatch : ℕ → StarFreeExpression CounterSym
  | 0 =>
    plus (comp (char .bit0) (comp sfTop (char .bit1))) (comp (char .bit1) (comp sfTop (char .bit0)))
  | h + 1 =>
    let A := comp (sfNoDelim (h + 1)) (comp (char .bar) (sfRepMark (h + 1)))
    let C := sfInter (plus sfOne (comp (comp (char .bar) (sfRepMark (h + 1))) sfTop))
      (sfNoDelim (h + 1))
    let sameTail := comp (plus (char .bit0) (char .bit1)) (compl (sfMismatch h))
    comp A (comp (sfInter (sfBitsDiff h) sameTail) C)

/-- Base case of `sfMismatch` at level `0`. -/
theorem sfMismatch_zero :
    sfMismatch 0 =
      plus (comp (char .bit0) (comp sfTop (char .bit1)))
        (comp (char .bit1) (comp sfTop (char .bit0))) := rfl

/-- Recursive step of `sfMismatch` at level `h + 1`. -/
theorem sfMismatch_succ (h : ℕ) :
    sfMismatch (h + 1) =
      let A := comp (sfNoDelim (h + 1)) (comp (char .bar) (sfRepMark (h + 1)))
      let C := sfInter (plus sfOne (comp (comp (char .bar) (sfRepMark (h + 1))) sfTop))
        (sfNoDelim (h + 1))
      let sameTail := comp (plus (char .bit0) (char .bit1)) (compl (sfMismatch h))
      comp A (comp (sfInter (sfBitsDiff h) sameTail) C) := rfl

/-- **Explicit `O(k²)` star-free expression** recognizing equal level-`k` counter words
`[#] ++ encWord k u ++ [#] ++ encWord k u ++ [#]` (and rejecting off-diagonals `u ≠ v`). -/
@[expose] def sfCounterExpr (k : ℕ) : StarFreeExpression CounterSym :=
  comp (char .hash) (comp (compl (sfMismatch k)) (char .hash))

/-! ### Membership characterization and quadratic AST size -/

private theorem sfRepMark_succ (r : ℕ) :
    sfRepMark (r + 1) = comp (char .mark) (sfRepMark r) := rfl

private theorem mem_mul_singleton_left {a : CounterSym} {L : _root_.Language CounterSym}
    {w : List CounterSym} :
    w ∈ ({[a]} : _root_.Language CounterSym) * L ↔ ∃ v ∈ L, a :: v = w := by
  simp [_root_.Language.mem_mul, _root_.Language.mem_singleton]

private theorem mem_mul_singleton_right {a : CounterSym} {L : _root_.Language CounterSym}
    {w : List CounterSym} :
    w ∈ L * ({[a]} : _root_.Language CounterSym) ↔ ∃ u ∈ L, u ++ [a] = w := by
  simp [_root_.Language.mem_mul, _root_.Language.mem_singleton]

@[local simp]
private theorem mem_sfTop (w : List CounterSym) : w ∈ sfTop.matches' :=
  _root_.Language.notMem_zero w

private theorem mem_mul_sfTop_left {L : _root_.Language CounterSym} {w : List CounterSym} :
    w ∈ sfTop.matches' * L ↔ ∃ u v, v ∈ L ∧ u ++ v = w := by
  simp [_root_.Language.mem_mul]

private theorem mem_mul_sfTop_right {L : _root_.Language CounterSym} {w : List CounterSym} :
    w ∈ L * sfTop.matches' ↔ ∃ u v, u ∈ L ∧ u ++ v = w := by
  simp [_root_.Language.mem_mul]

private theorem mem_sfOne (w : List CounterSym) : w ∈ sfOne.matches' ↔ w = [] := by
  change w ∉ sfTop.matches' * sfSigma.matches' ↔ w = []
  simp only [mem_mul_sfTop_left]
  constructor
  · intro h
    rcases w.eq_nil_or_concat with rfl | ⟨u, c, hw⟩
    · rfl
    · refine absurd ⟨u, [c], ?_, hw ▸ List.concat_eq_append.symm⟩ h
      cases c <;> simp [sfSigma, _root_.Language.mem_add]
  · rintro rfl ⟨_, y, hy, hxy⟩
    rw [(List.append_eq_nil_iff.1 hxy).2] at hy
    simp [sfSigma, _root_.Language.mem_add] at hy

private theorem mem_sfInter {e f : StarFreeExpression CounterSym} {w : List CounterSym} :
    w ∈ (sfInter e f).matches' ↔ w ∈ e.matches' ∧ w ∈ f.matches' := by
  change ¬ (w ∉ e.matches' ∨ w ∉ f.matches') ↔ w ∈ e.matches' ∧ w ∈ f.matches'
  tauto

private theorem mem_sfRepMark : ∀ (r : ℕ) (w : List CounterSym),
    w ∈ (sfRepMark r).matches' ↔ w = List.replicate r .mark
  | 0, w => mem_sfOne w
  | r + 1, w => by
    simp only [sfRepMark_succ, StarFreeExpression.matches'_comp, StarFreeExpression.matches'_char,
      mem_mul_singleton_left, mem_sfRepMark r, exists_eq_left, List.replicate_succ, eq_comm]

private theorem mem_sfHeader (r : ℕ) (b : Bool) (w : List CounterSym) :
    w ∈ (sfHeader r b).matches' ↔ w = header r b := by
  simp only [sfHeader, header, delim, StarFreeExpression.matches'_comp,
    StarFreeExpression.matches'_char, mem_mul_singleton_left, mem_mul_singleton_right,
    mem_sfRepMark, exists_eq_left, List.cons_append, List.nil_append, eq_comm]

private theorem mem_sfNoDelim (h : ℕ) (w : List CounterSym) :
    w ∈ (sfNoDelim h).matches' ↔ NoDelim h w := by
  change w ∉ sfTop.matches' *
    (((char .hash).matches' + (comp (char .bar) (sfRepMark (h + 1))).matches') *
      sfTop.matches') ↔ NoDelim h w
  simp only [NoDelim, delim, StarFreeExpression.matches'_comp, StarFreeExpression.matches'_char,
    mem_mul_sfTop_left, mem_mul_sfTop_right, _root_.Language.mem_add, _root_.Language.mem_singleton,
    mem_mul_singleton_left, mem_sfRepMark, exists_eq_left]
  constructor
  · intro hw
    refine ⟨fun hmem => ?_, fun ⟨l, r, heq⟩ => hw ⟨l, (.bar :: List.replicate (h + 1) .mark) ++ r,
      ⟨.bar :: List.replicate (h + 1) .mark, r, .inr rfl, rfl⟩,
      by simpa only [List.append_assoc, List.singleton_append] using heq⟩⟩
    obtain ⟨l, r, rfl⟩ := List.mem_iff_append.1 hmem
    exact hw ⟨l, [.hash] ++ r, ⟨[.hash], r, .inl rfl, rfl⟩, rfl⟩
  · rintro ⟨hh, hbar⟩ ⟨l, _, ⟨m, r, rfl | rfl, rfl⟩, rfl⟩
    · exact hh (by simp)
    · exact hbar ⟨l, r, by simp only [List.append_assoc, List.singleton_append]⟩

private theorem mem_sfBitsDiff (h : ℕ) (w : List CounterSym) :
    w ∈ (sfBitsDiff h).matches' ↔
      ∃ (c₁ c₂ : Bool) (u p t : List CounterSym), c₁ ≠ c₂ ∧ bitSym c₁ :: u = w ∧
        w = p ++ header (h + 1) c₂ ++ t ∧ NoDelim h t := by
  simp only [sfBitsDiff, StarFreeExpression.matches'_plus, _root_.Language.mem_add, mem_sfInter,
    StarFreeExpression.matches'_comp, StarFreeExpression.matches'_char, mem_mul_singleton_left,
    mem_mul_sfTop_left, mem_sfTop, true_and]
  simp only [_root_.Language.mem_mul, mem_sfHeader, mem_sfNoDelim, exists_eq_left]
  constructor
  · rintro (⟨⟨u, hu⟩, ⟨p, _, ⟨t, ht, rfl⟩, heq⟩⟩ | ⟨⟨u, hu⟩, ⟨p, _, ⟨t, ht, rfl⟩, heq⟩⟩)
    · exact ⟨false, true, u, p, t, by decide, hu, by simp [← heq, List.append_assoc], ht⟩
    · exact ⟨true, false, u, p, t, by decide, hu, by simp [← heq, List.append_assoc], ht⟩
  · rintro ⟨c₁, c₂, u, p, t, hne, rfl, heq, ht⟩
    cases c₁ <;> cases c₂ <;> first | exact absurd rfl hne |
      exact .inl ⟨⟨u, rfl⟩, ⟨p, _, ⟨t, ht, rfl⟩, by rw [← List.append_assoc, ← heq]⟩⟩ |
      exact .inr ⟨⟨u, rfl⟩, ⟨p, _, ⟨t, ht, rfl⟩, by rw [← List.append_assoc, ← heq]⟩⟩

private theorem sfRepMark_size (r : ℕ) : (sfRepMark r).size = 13 + 2 * r := by
  induction r with
  | zero => decide
  | succ r ih =>
    simp only [sfRepMark_succ, StarFreeExpression.size, ih]
    omega

/-- The star-free mismatch expression `sfMismatch k` has quadratic AST size `O(k²)`. -/
theorem sfMismatch_size_le (k : ℕ) : (sfMismatch k).size ≤ 250 * (k + 1) ^ 2 := by
  induction k with
  | zero => decide
  | succ h ih =>
    have hstep : (sfMismatch (h + 1)).size ≤ (sfMismatch h).size + 250 + 16 * h := by
      rw [sfMismatch_succ]
      simp only [sfBitsDiff, sfHeader, sfNoDelim, sfInter, sfOne, sfSigma, sfTop,
        StarFreeExpression.size, sfRepMark_size]
      omega
    nlinarith

/-- The star-free expression `sfCounterExpr k` has quadratic AST size `O(k²)`. -/
theorem sfCounterExpr_size_le (k : ℕ) : (sfCounterExpr k).size ≤ 255 * (k + 1) ^ 2 := by
  have h := sfMismatch_size_le k
  simp only [sfCounterExpr, StarFreeExpression.size]
  nlinarith [Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)]

/-! ### Boundary separation and exact chunk parsing -/

private def HasLeftSep (h : ℕ) (w : List CounterSym) : Prop :=
  ([.hash] <+: w) ∨ (∃ r, h + 1 ≤ r ∧ delim r <+: w)

private def HasRightSep (h : ℕ) (w : List CounterSym) : Prop :=
  ([.hash] <:+ w) ∨ (∃ r b, h + 1 ≤ r ∧ header r b <:+ w)

private theorem hasLeftSep_append_of_empty {h : ℕ} {a b : List CounterSym}
    (ha : a = [] → HasLeftSep h b) (hne : a ≠ [] → HasLeftSep h a) : HasLeftSep h (a ++ b) := by
  by_cases h0 : a = []
  · simpa [h0] using ha h0
  · rcases hne h0 with ⟨p, hp⟩ | ⟨r, hr, p, hp⟩
    · exact .inl ⟨p ++ b, by rw [← List.append_assoc, hp]⟩
    · exact .inr ⟨r, hr, p ++ b, by rw [← List.append_assoc, hp]⟩

private theorem hasSep_childMid {h : ℕ} {u v : Fin (Nat.twoTower (h + 2))}
    {xs₂ ys₁ : List (Fin (Nat.twoTower (h + 1)))} {mid : List CounterSym} {c : Bool}
    (hl : HasLeftSep (h + 1) mid) :
    let m := encChunks h u xs₂ ++ mid ++ encChunks h v ys₁ ++ header (h + 1) c
    HasLeftSep h m ∧ HasRightSep h m := by
  refine ⟨?_, .inr ⟨h + 1, c, le_rfl, encChunks h u xs₂ ++ mid ++ encChunks h v ys₁, rfl⟩⟩
  have hmid_ne : mid ≠ [] := by
    rcases hl with ⟨p, hp⟩ | ⟨r, _, p, hp⟩ <;> intro h0 <;> simp [h0, delim] at hp
  have hrest : HasLeftSep h (mid ++ (encChunks h v ys₁ ++ header (h + 1) c)) :=
    hasLeftSep_append_of_empty (fun h0 => absurd h0 hmid_ne)
      (fun _ => hl.elim Or.inl fun ⟨r, hr, hp⟩ => .inr ⟨r, by omega, hp⟩)
  simpa only [List.append_assoc] using hasLeftSep_append_of_empty (fun _ => hrest) fun hne => by
    obtain ⟨r', hr'⟩ := (encChunks_eq_nil_or_delim h u xs₂).resolve_left hne
    exact .inr ⟨h + 1, le_rfl, r', hr'⟩

private theorem append_split_of_le_length {α : Type*} {a b c d : List α}
    (h : a ++ b = c ++ d) (hle : a.length ≤ c.length) :
    ∃ s, c = a ++ s ∧ b = s ++ d := by
  rcases List.append_eq_append_iff.1 h with ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩
  · exact ⟨s, hs1, hs2⟩
  · obtain rfl : s = [] := List.eq_nil_of_length_eq_zero (by grind)
    exact ⟨[], by simpa using hs1.symm, by simpa using hs2.symm⟩

private theorem length_le_of_noDelim_append {k : ℕ} {a b c d : List CounterSym}
    (ha : NoDelim k a) (hb : b = [] ∨ ∃ b', delim (k + 1) ++ b' = b)
    (hd : d = [] ∨ ∃ d', delim (k + 1) ++ d' = d) (heq : a ++ b = c ++ d) :
    a.length ≤ c.length := by
  by_contra hlt
  obtain ⟨s, haeq, hdeq⟩ := append_split_of_le_length heq.symm (Nat.lt_of_not_le hlt).le
  have hsne : s ≠ [] := fun h0 => by grind
  rcases hd with rfl | ⟨d', hd'⟩
  · exact absurd hdeq.symm (List.append_ne_nil_of_left_ne_nil hsne _)
  · exact noDelim_split_delim_prefix (haeq ▸ ha) hsne hb (hdeq.symm.trans hd'.symm)

private theorem encChunks_split_exact (k : ℕ) (x : Fin (Nat.twoTower (k + 2)))
    (xs : List (Fin (Nat.twoTower (k + 1)))) {l t r : List CounterSym} {c : Bool}
    (ht : NoDelim k t) (hr : r = [] ∨ ∃ r', delim (k + 1) ++ r' = r)
    (h : l ++ header (k + 1) c ++ t ++ r = encChunks k x xs) :
    ∃ xs₁ i xs₂, xs = xs₁ ++ [i] ++ xs₂ ∧ c = x.val.testBit i.val ∧
      l = encChunks k x xs₁ ∧ t = encWord k i ∧ r = encChunks k x xs₂ := by
  obtain ⟨xs₁, i, xs₂, rfl, rfl, hrest⟩ := encChunks_split k x xs
    (by simpa only [header, List.append_assoc] using h)
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hrest
  obtain ⟨hc, htr⟩ := hrest
  obtain rfl : c = x.val.testBit i.val := bitSym_inj hc
  have hxs₂ := encChunks_eq_nil_or_delim k x xs₂
  have hlen : t.length = (encWord k i).length := le_antisymm
    (length_le_of_noDelim_append ht hr hxs₂ htr)
    (length_le_of_noDelim_append (noDelim_encWord le_rfl i) hxs₂ hr htr.symm)
  exact ⟨xs₁, i, xs₂, rfl, rfl, rfl, List.append_inj htr hlen⟩

private theorem noDelim_append_not_delim {h r : ℕ} {tail C d rest : List CounterSym}
    (hr : h + 2 ≤ r) (ht : NoDelim h tail) (hC : NoDelim (h + 1) C)
    (hC_start : C = [] ∨ ∃ C', delim (h + 1) ++ C' = C)
    (heq : tail ++ C = d ++ delim r ++ rest) : False := by
  have htc : tail ++ C = d ++ .bar :: (List.replicate (h + 2) .mark ++
      List.replicate (r - (h + 2)) .mark ++ rest) := by
    rw [delim_split_add hr] at heq
    simpa only [delim, List.append_assoc, List.cons_append, List.nil_append] using heq
  rcases split_append_cons htc with ⟨t', htail, hCeq⟩ | ⟨d'', _, hCeq⟩
  · refine noDelim_split_delim_prefix (a := d) (s := .bar :: t')
      (r' := [.mark] ++ List.replicate (r - (h + 2)) .mark ++ rest)
      (by simpa [htail] using ht) (List.cons_ne_nil _ _) hC_start ?_
    rw [List.replicate_succ'] at hCeq
    simpa only [delim, List.cons_append, List.nil_append, List.append_assoc] using
      congrArg (CounterSym.bar :: ·) hCeq.symm
  · exact hC.2 ⟨d'', List.replicate (r - (h + 2)) .mark ++ rest,
      by simpa only [delim, List.append_assoc, List.cons_append, List.nil_append] using hCeq.symm⟩

private theorem not_split_prefix_cross_left {h : ℕ} {u v : Fin (Nat.twoTower (h + 2))}
    {A₀ mid rest : List CounterSym} {c : Bool}
    (hA : NoDelim (h + 1) A₀) (hmid : HasLeftSep (h + 1) mid)
    (heq : A₀ ++ header (h + 1) c ++ rest = encWord (h + 1) u ++ mid ++ encWord (h + 1) v) :
    (A₀ ++ header (h + 1) c).length ≤ (encWord (h + 1) u).length := by
  by_contra hgt
  set P := header (h + 1) c
  set U := encWord (h + 1) u
  have hgt' : U.length < (A₀ ++ P).length := Nat.lt_of_not_le hgt
  have hheq : (A₀ ++ P) ++ rest = U ++ (mid ++ encWord (h + 1) v) := by
    simpa only [P, U, List.append_assoc] using heq
  rcases hmid with ⟨p, hp⟩ | ⟨r, hr, p, hp⟩
  · have hget := congrArg (·[U.length]?) hheq
    rw [List.getElem?_append_left hgt', List.getElem?_append_right le_rfl, Nat.sub_self,
      ← hp, List.append_assoc, List.singleton_append, List.getElem?_cons_zero] at hget
    have hmem : CounterSym.hash ∈ A₀ ++ P := List.mem_of_getElem? hget
    simp only [List.mem_append, P, hash_notMem_header, or_false] at hmem
    exact hA.1 hmem
  · rcases lt_trichotomy A₀.length U.length with hlt | hlen_eq | hgtU
    · have hget := congrArg (·[U.length]?) hheq
      rw [List.append_assoc, List.getElem?_append_right hlt.le,
        List.getElem?_append_left (by grind), List.getElem?_append_right le_rfl, Nat.sub_self,
        ← hp, delim, List.append_assoc, List.append_assoc, List.singleton_append,
        List.getElem?_cons_zero] at hget
      exact getElem?_header_ne_bar (by omega) hget
    · obtain ⟨_, htail⟩ := List.append_inj (by simpa only [List.append_assoc] using hheq) hlen_eq
      rw [← hp, List.append_assoc] at htail
      exact header_append_ne_delim_append htail (by omega)
    · by_cases hA_gt : U.length + (h + 3) ≤ A₀.length
      · rw [← hp, delim_split_add (by omega : h + 2 ≤ r)] at hheq
        obtain ⟨s, hs, _⟩ := append_split_of_le_length (a := U ++ delim (h + 2)) (c := A₀)
          (by simpa only [List.append_assoc] using hheq.symm) (by grind)
        exact hA.2 ⟨U, s, hs.symm⟩
      · have hget := congrArg (·[A₀.length]?) hheq
        rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_append_left (by grind), List.getElem?_append_right hgtU.le, ← hp,
          List.append_assoc, List.getElem?_append_left (by grind),
          getElem?_delim_mark (by omega) (by omega)] at hget
        simp [P, header, delim] at hget

private theorem not_split_suffix_cross_right {h : ℕ} {u v : Fin (Nat.twoTower (h + 2))}
    {pref tail C mid : List CounterSym} {c : Bool}
    (ht : NoDelim h tail) (hC : NoDelim (h + 1) C)
    (hC_start : C = [] ∨ ∃ C', delim (h + 1) ++ C' = C)
    (hmid : HasRightSep (h + 1) mid)
    (heq : pref ++ header (h + 1) c ++ tail ++ C = encWord (h + 1) u ++ mid ++ encWord (h + 1) v) :
    (encWord (h + 1) u ++ mid).length ≤ pref.length := by
  by_contra hlt
  set P := header (h + 1) c
  have hlt' : pref.length < (encWord (h + 1) u ++ mid).length := Nat.lt_of_not_le hlt
  have hheq : pref ++ (P ++ tail ++ C) = (encWord (h + 1) u ++ mid) ++ encWord (h + 1) v := by
    simpa only [P, List.append_assoc] using heq
  rcases hmid with ⟨p, hp⟩ | ⟨r, b, hr, p, hp⟩
  · rw [← hp] at hheq
    have hget := congrArg (·[(encWord (h + 1) u ++ p).length]?)
      (by simpa only [List.append_assoc, List.singleton_append] using hheq :
        pref ++ (P ++ tail ++ C) = (encWord (h + 1) u ++ p) ++ .hash :: encWord (h + 1) v)
    rw [List.getElem?_append_right (by grind), List.getElem?_append_right le_rfl, Nat.sub_self,
      List.getElem?_cons_zero] at hget
    have hmem := List.mem_of_getElem? hget
    simp only [List.mem_append, P, hash_notMem_header, false_or] at hmem
    exact hmem.elim ht.1 hC.1
  · set M := encWord (h + 1) u ++ p
    have hsplit : M ++ (header r b ++ encWord (h + 1) v) = pref ++ (P ++ tail ++ C) := by
      rw [← hp] at hheq
      simpa only [M, List.append_assoc] using hheq.symm
    rcases le_or_gt pref.length M.length with hle | hgt
    · obtain ⟨d, _, hd_eq⟩ := append_split_of_le_length hsplit.symm hle
      have hd_eq' : P ++ (tail ++ C) =
          d ++ .bar :: (List.replicate r .mark ++ [bitSym b] ++ encWord (h + 1) v) := by
        simpa only [header, delim, List.append_assoc, List.cons_append, List.nil_append] using hd_eq
      rcases split_append_cons hd_eq' with ⟨_, hPt, _⟩ | ⟨d', _, htc⟩
      · obtain rfl := header_split_bar_eq_nil hPt
        exact header_append_ne_delim_append
          (by simpa only [P, header, List.nil_append, List.append_assoc] using hd_eq) (by omega)
      · exact noDelim_append_not_delim hr ht hC hC_start
          (by simpa only [delim, List.append_assoc, List.cons_append, List.nil_append] using htc)
    · have hget := congrArg (·[pref.length]?) hsplit
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_append_right hgt.le,
        List.getElem?_append_left (by grind)] at hget
      simp only [P, header, delim, List.append_assoc, List.cons_append,
        List.getElem?_cons_zero] at hget
      exact getElem?_header_ne_bar (by omega) hget

/-! ### Exact mismatch characterization and state lower bounds -/

private theorem mem_sfMismatch_succ (h : ℕ) (w : List CounterSym) :
    w ∈ (sfMismatch (h + 1)).matches' ↔
      ∃ (A₀ B_inner pB tailB C : List CounterSym) (c₁ c₂ : Bool),
        NoDelim (h + 1) A₀ ∧ NoDelim (h + 1) C ∧ NoDelim h tailB ∧ c₁ ≠ c₂ ∧
        B_inner ∉ (sfMismatch h).matches' ∧
        (C = [] ∨ ∃ C', delim (h + 1) ++ C' = C) ∧
        w = A₀ ++ header (h + 1) c₁ ++ B_inner ++ C ∧
        [bitSym c₁] ++ B_inner = pB ++ header (h + 1) c₂ ++ tailB := by
  rw [sfMismatch_succ]
  dsimp only
  simp only [StarFreeExpression.matches'_comp, StarFreeExpression.matches'_plus,
    StarFreeExpression.matches'_compl, StarFreeExpression.matches'_char, mem_sfInter,
    mem_sfNoDelim, mem_sfBitsDiff, mem_sfOne, _root_.Language.mem_mul, _root_.Language.mem_add,
    _root_.Language.mem_singleton, mem_sfTop, mem_sfRepMark, true_and, exists_eq_left,
    exists_eq_left']
  constructor
  · rintro ⟨_, ⟨A₀, hA₀, rfl⟩, _, ⟨B, ⟨⟨c₁, c₂, B_tail, pB, tailB, hcne, hB1, hB2, htailB⟩,
      ⟨b₁, hb₁, B_inner, hBinner, hBeq⟩⟩, C, ⟨hCstart, hCno⟩, rfl⟩, rfl⟩
    obtain rfl : B_inner = B_tail := by
      rcases hb₁ with rfl | rfl <;> exact (List.cons.inj (hBeq.trans hB1.symm)).2
    refine ⟨A₀, B_inner, pB, tailB, C, c₁, c₂, hA₀, hCno, htailB, hcne, hBinner, hCstart,
      by simp [← hB1, header, delim, List.append_assoc],
      by simpa only [List.singleton_append, hB1] using hB2⟩
  · rintro ⟨A₀, B_inner, pB, tailB, C, c₁, c₂, hA₀, hCno, htailB, hcne, hBinner, hCstart, rfl, hB2⟩
    refine ⟨A₀ ++ delim (h + 1), ⟨A₀, hA₀, rfl⟩, ([bitSym c₁] ++ B_inner) ++ C,
      ⟨[bitSym c₁] ++ B_inner, ⟨⟨c₁, c₂, B_inner, pB, tailB, hcne, rfl, hB2, htailB⟩,
        ⟨[bitSym c₁], by cases c₁ <;> simp [bitSym], B_inner, hBinner, rfl⟩⟩,
      C, ⟨hCstart, hCno⟩, rfl⟩, by simp only [header, List.append_assoc]⟩

private theorem mem_sfMismatch_zero (u v : Fin (Nat.twoTower 1)) (mid : List CounterSym) :
    (encWord 0 u ++ mid ++ encWord 0 v) ∈ (sfMismatch 0).matches' ↔ u ≠ v := by
  have hpair (c d : CounterSym) :
      (∃ v₁, (∃ m, m ++ [d] = v₁) ∧ c :: v₁ = encWord 0 u ++ mid ++ encWord 0 v) ↔
        c = bitSym (u.val.testBit 0) ∧ d = bitSym (v.val.testBit 0) := by
    refine ⟨fun ⟨_, ⟨m, rfl⟩, hm⟩ => ?_, fun ⟨hc, hd⟩ => ⟨mid ++ [d], ⟨mid, rfl⟩, by
      simp [encWord, hc, hd]⟩⟩
    simp only [encWord, List.cons_append, List.nil_append, List.cons.injEq] at hm
    have hrev := congrArg List.reverse hm.2
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons.injEq] at hrev
    exact ⟨hm.1, hrev.1⟩
  simp only [sfMismatch_zero, StarFreeExpression.matches'_plus, StarFreeExpression.matches'_comp,
    StarFreeExpression.matches'_char, _root_.Language.mem_add, mem_mul_singleton_left,
    mem_mul_singleton_right, mem_sfTop, true_and, hpair, ne_eq, ← testBit_zero_eq_iff]
  cases u.val.testBit 0 <;> cases v.val.testBit 0 <;> decide

private theorem mem_sfMismatch_sep :
    ∀ (h : ℕ) (u v : Fin (Nat.twoTower (h + 1))) {mid : List CounterSym},
      HasLeftSep h mid → HasRightSep h mid →
      ((encWord h u ++ mid ++ encWord h v) ∈ (sfMismatch h).matches' ↔ u ≠ v)
  | 0, u, v, mid, _, _ => mem_sfMismatch_zero u v mid
  | h + 1, u, v, mid, hl, hr => by
    rw [mem_sfMismatch_succ]
    constructor
    · rintro ⟨A₀, B_inner, pB, tailB, C, c₁, c₂, hA₀, hCno, htailB, hcne, hBinner, hCstart,
        heq, hB2⟩
      have hleft_le := not_split_prefix_cross_left (v := v) (rest := B_inner ++ C) hA₀ hl
        (by simpa only [List.append_assoc] using heq.symm)
      obtain ⟨u_suf, hu_eq, hu_rem⟩ := append_split_of_le_length
        (by simpa only [List.append_assoc] using heq.symm) hleft_le
      obtain ⟨_, i, xs₂, _, _, hu_suf_eq⟩ := encChunks_split h u (List.finRange _)
        (by simpa only [← encWord_succ, header, List.append_assoc] using hu_eq.symm)
      obtain ⟨hc₁, rfl⟩ := List.cons.inj (by simpa only [List.cons_append, List.nil_append] using
        hu_suf_eq)
      have hheq2 : (A₀ ++ delim (h + 1) ++ pB) ++ (header (h + 1) c₂ ++ tailB ++ C) =
          (encWord (h + 1) u ++ mid) ++ encWord (h + 1) v := by
        rw [heq, show A₀ ++ header (h + 1) c₁ ++ B_inner ++ C =
            A₀ ++ delim (h + 1) ++ ([bitSym c₁] ++ B_inner) ++ C by
          simp only [header, List.append_assoc], hB2]
        simp only [List.append_assoc]
      have hright_ge := not_split_suffix_cross_right (pref := A₀ ++ delim (h + 1) ++ pB)
        htailB hCno hCstart hr (by simpa only [List.append_assoc] using hheq2)
      obtain ⟨pref_v, _, hv_eq⟩ := append_split_of_le_length hheq2.symm hright_ge
      obtain ⟨ys₁, j, ys₂, _, hc₂, rfl, rfl, rfl⟩ := encChunks_split_exact h v (List.finRange _)
        htailB hCstart (by simpa only [← encWord_succ, List.append_assoc] using hv_eq.symm)
      set mid' := encChunks h u xs₂ ++ mid ++ encChunks h v ys₁ ++ header (h + 1) c₂
      have hB_mid : B_inner = encWord h i ++ mid' ++ encWord h j :=
        List.append_cancel_right (by
          rw [hv_eq] at hu_rem
          simpa only [mid', List.append_assoc] using hu_rem)
      obtain ⟨hl', hr'⟩ := hasSep_childMid (u := u) (v := v) (xs₂ := xs₂) (ys₁ := ys₁) (c := c₂) hl
      rw [hB_mid, mem_sfMismatch_sep h i j hl' hr', not_not] at hBinner
      subst hBinner
      rintro rfl
      exact hcne ((bitSym_inj hc₁).trans hc₂.symm)
    · intro huv
      obtain ⟨i, hi⟩ := exists_testBit_ne_of_ne huv
      obtain ⟨xs₁, xs₂, hfr⟩ := List.append_of_mem (List.mem_finRange i)
      set B_mid := encChunks h u xs₂ ++ mid ++ encChunks h v xs₁ ++
        header (h + 1) (v.val.testBit i.val)
      obtain ⟨hl', hr'⟩ := hasSep_childMid (u := u) (v := v) (xs₂ := xs₂) (ys₁ := xs₁)
        (c := v.val.testBit i.val) hl
      refine ⟨encChunks h u xs₁, encWord h i ++ B_mid ++ encWord h i,
        [bitSym (u.val.testBit i.val)] ++ encWord h i ++ encChunks h u xs₂ ++ mid ++
          encChunks h v xs₁,
        encWord h i, encChunks h v xs₂, u.val.testBit i.val, v.val.testBit i.val,
        noDelim_encChunks le_rfl u xs₁, noDelim_encChunks le_rfl v xs₂, noDelim_encWord le_rfl i,
        hi, (mem_sfMismatch_sep h i i hl' hr').not.2 (not_not.2 rfl),
        encChunks_eq_nil_or_delim h v xs₂, ?_, by simp only [B_mid, List.append_assoc]⟩
      rw [encWord_split_at_mem hfr u, encWord_split_at_mem hfr v]
      simp only [B_mid, List.append_assoc]

/-- The explicit `O(k²)` star-free expression `sfCounterExpr k` accepts
`counterLeft k u ++ counterRight k v` if and only if `u = v`. -/
theorem mem_sfCounterExpr_iff (k : ℕ) (u v : Fin (Nat.twoTower (k + 1))) :
    (counterLeft k u ++ counterRight k v) ∈ (sfCounterExpr k).matches' ↔ u = v := by
  have hmid (b : List CounterSym) :
      .hash :: (b ++ [.hash]) = counterLeft k u ++ counterRight k v ↔
        b = encWord k u ++ [.hash] ++ encWord k v := by
    rw [show counterLeft k u ++ counterRight k v =
        .hash :: ((encWord k u ++ [.hash] ++ encWord k v) ++ [.hash]) by
      simp [counterLeft, counterRight, List.append_assoc]]
    simp only [List.cons.injEq, true_and, List.append_cancel_right_eq]
  simp only [sfCounterExpr, StarFreeExpression.matches'_comp, StarFreeExpression.matches'_char,
    StarFreeExpression.matches'_compl, mem_mul_singleton_left, mem_mul_singleton_right,
    exists_exists_and_eq_and, hmid, exists_eq_right]
  change (encWord k u ++ [.hash] ++ encWord k v) ∉ (sfMismatch k).matches' ↔ u = v
  rw [(mem_sfMismatch_sep k u v (mid := [.hash]) (.inl ⟨[], rfl⟩) (.inl ⟨[], rfl⟩)).not, not_not]

/-- **Star-free-to-NFA non-elementary lower bound:** every finite-state NFA recognizing
`(sfCounterExpr k).matches'` has at least `Nat.twoTower (k + 1)` states. -/
theorem sfCounterExpr_nfa_card_ge {k : ℕ} {Q : Type*} [Fintype Q]
    (na : Cslib.Automata.NA.FinAcc Q CounterSym)
    (hna : Cslib.Automata.Acceptor.language na = (sfCounterExpr k).matches') :
    Nat.twoTower (k + 1) ≤ Fintype.card Q :=
  card_ge_twoTower_of_counter_iff (mem_sfCounterExpr_iff k) na hna

/-- **Star-free-to-DFA non-elementary lower bound:** every finite-state DFA recognizing
`(sfCounterExpr k).matches'` has at least `Nat.twoTower (k + 1)` states. -/
theorem sfCounterExpr_dfa_card_ge {k : ℕ} {Q : Type*} [Fintype Q]
    (dfa : Cslib.Automata.DA.FinAcc Q CounterSym)
    (hdfa : Cslib.Automata.Acceptor.language dfa = (sfCounterExpr k).matches') :
    Nat.twoTower (k + 1) ≤ Fintype.card Q :=
  sfCounterExpr_nfa_card_ge dfa.toNAFinAcc
    ((Cslib.Automata.DA.FinAcc.toNAFinAcc_language_eq).trans hdfa)

end Cslib.Logic.WordMSO
