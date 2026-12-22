/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.KraftMaximal
public import CslibFrontier.Computability.Languages.Code.Synchronization
public import Mathlib.Order.Defs.Unbundled

import CslibFrontier.Foundations.Data.List.Append

/-!
# Finite maximal circular codes and finite maximal codes with finite deciphering delay

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §10, p. 582] call a language `L`
*`𝓛`-maximal* for a family `𝓛` of languages if `L ∈ 𝓛` and no `L' ∈ 𝓛` strictly contains `L`; this
is Mathlib's `Maximal (· ∈ 𝓛) L`. Theorem 10.1(e) and (f) say that a thin language is maximal
among the circular codes (respectively among the codes with finite deciphering delay, the right
decodable codes `𝓛_rdecodable` of Definition 4.4) if and only if it is such a code and a maximal
code. This file proves both statements for finite languages over any alphabet.

One direction is Lemma 10.1 (`IsMaximalCode.maximal`). For the other, a finite code that is not a
maximal code is not complete (`isMaximalCode_iff_isCompleteLanguage`), so there is a nonempty
unbordered word `y` that is not a factor of any message (`exists_unbordered_extension`). Every
occurrence of `y` in a message over `insert y X` is then one of the codewords `y` of its
factorization. Hence adding `y` keeps a circular code circular (cut both factorizations of the
circular word at an occurrence of `y`), and turns deciphering delay `d` into deciphering delay
`d + |y|` (`d + |y|` codewords after the first one reach past any occurrence of `y` that could
start inside them).

## Main results

* `Cslib.Language.IsMaximalCode.maximal`: [JurgensenKonstantinidis1997, Lemma 10.1] for a family
  of codes containing a maximal code.
* `Cslib.Language.maximal_isCircularCode_iff`: [JurgensenKonstantinidis1997, Theorem 10.1(e)] for
  finite languages.
* `Cslib.Language.maximal_hasDecipheringDelay_iff`: [JurgensenKonstantinidis1997, Theorem 10.1(f)]
  for finite languages.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
* [J. Berstel, D. Perrin, *Theory of Codes*][BerstelPerrin1985], 1985.
-/

public section

namespace Cslib.Language

open InformationTheory

variable {α : Type*}

/-- **[JurgensenKonstantinidis1997, Lemma 10.1]** for a family of codes: a maximal code that
belongs to a family `P` of codes is maximal in `P`. -/
theorem IsMaximalCode.maximal {P : Set (List α) → Prop} {C : Set (List α)} (h : IsMaximalCode C)
    (hC : P C) (hP : ∀ K, P K → IsUniquelyDecodable K) : Maximal P C :=
  ⟨hC, fun K hK hCK w hwK => by_contra fun hw =>
    h.2 w hw ((hP K hK).anti (Set.insert_subset hwK hCK))⟩

/-- Two occurrences of an unbordered word `y` in the same word cannot overlap without
coinciding. -/
private theorem false_of_overlap {y a b c e : List α}
    (hub : ∀ p : List α, p ≠ [] → p.length < y.length → p <+: y → ¬p <:+ y)
    (h : a ++ y ++ b = c ++ y ++ e) (hlt : a.length < c.length)
    (hlt' : c.length < a.length + y.length) : False := by
  simp only [List.append_assoc] at h
  obtain ⟨t, rfl, ht⟩ := (List.append_eq_append_iff.mp h).resolve_right
    fun ⟨_, h', _⟩ => by grind [List.length_append]
  obtain ⟨s, hys, hs⟩ := (List.append_eq_append_iff.mp ht).resolve_left
    fun ⟨_, h', _⟩ => by grind [List.length_append]
  have hslen : s.length + t.length = y.length := by grind [List.length_append]
  refine hub s (fun h0 => by grind [List.length_nil]) (by grind [List.length_append])
    (List.prefix_of_prefix_length_le ⟨b, hs.symm⟩ (List.prefix_append y e) (by omega))
    ⟨t, hys.symm⟩

/-- Every occurrence of a nonempty unbordered word `y` that is not a factor of any message over
`X` in a message over `insert y X` is one of the codewords of the factorization. -/
private theorem exists_eq_append_cons {X : Set (List α)} {y : List α}
    (hnf : ∀ L : List (List α), (∀ z ∈ L, z ∈ X) → ¬y <:+: L.flatten)
    (hub : ∀ p : List α, p ≠ [] → p.length < y.length → p <+: y → ¬p <:+ y)
    (Z : List (List α)) (hZ : ∀ z ∈ Z, z ∈ insert y X) (p q : List α)
    (h : Z.flatten = p ++ y ++ q) : ∃ A B, Z = A ++ y :: B ∧ A.flatten = p := by
  induction hn : Z.length using Nat.strong_induction_on generalizing Z p q with
  | ind n ih =>
  by_cases hyZ : y ∈ Z
  swap
  · exact (hnf Z (fun z hz => (hZ z hz).resolve_left fun h' => hyZ (h' ▸ hz))
      ⟨p, q, h.symm⟩).elim
  obtain ⟨M, N, rfl⟩ := List.append_of_mem hyZ
  have hM : ∀ z ∈ M, z ∈ insert y X := fun z hz => hZ z (by simp [hz])
  have hN : ∀ z ∈ N, z ∈ insert y X := fun z hz => hZ z (by simp [hz])
  have h' : M.flatten ++ y ++ N.flatten = p ++ y ++ q := by simpa [List.append_assoc] using h
  rcases lt_trichotomy M.flatten.length p.length with hlt | heq | hlt
  · by_cases hfit : p.length < M.flatten.length + y.length
    · exact (false_of_overlap hub h' hlt hfit).elim
    obtain ⟨p', rfl⟩ : M.flatten ++ y <+: p := List.prefix_of_prefix_length_le
      (h' ▸ List.prefix_append (M.flatten ++ y) N.flatten) ⟨y ++ q, by simp⟩
      (by simp only [List.length_append]; omega)
    have hp' : N.flatten = p' ++ y ++ q := by
      simpa only [List.append_assoc, List.append_cancel_left_eq] using h'
    obtain ⟨A, B, rfl, hA⟩ :=
      ih N.length (by rw [← hn, List.length_append, List.length_cons]; omega) N hN p' q hp' rfl
    exact ⟨M ++ y :: A, B, by simp, by simp [hA, List.append_assoc]⟩
  · exact ⟨M, N, rfl, List.append_inj (by simpa [List.append_assoc] using h') heq |>.1⟩
  · by_cases hfit : M.flatten.length < p.length + y.length
    · exact (false_of_overlap hub h'.symm hlt hfit).elim
    obtain ⟨q', hq'⟩ : p ++ y <+: M.flatten := List.prefix_of_prefix_length_le
      ⟨q, h'.symm⟩ ⟨y ++ N.flatten, by simp⟩ (by simp only [List.length_append]; omega)
    obtain ⟨A, B, rfl, hA⟩ :=
      ih M.length (by rw [← hn, List.length_append, List.length_cons]; omega) M hM p q' hq'.symm rfl
    exact ⟨A, B ++ y :: N, by simp, hA⟩

/-- A finite code that is not a maximal code admits a nonempty unbordered word that is not a
factor of any of its messages. -/
private theorem exists_unbordered_of_not_isMaximalCode {S : Finset (List α)}
    (hud : IsUniquelyDecodable (S : Set (List α))) (h : ¬IsMaximalCode (S : Set (List α))) :
    ∃ y : List α, y ≠ [] ∧
      (∀ L : List (List α), (∀ z ∈ L, z ∈ (S : Set (List α))) → ¬y <:+: L.flatten) ∧
      ∀ p : List α, p ≠ [] → p.length < y.length → p <+: y → ¬p <:+ y := by
  by_cases hnt : Nontrivial α
  · obtain ⟨z, hz⟩ : ∃ z : List α, ∀ L : List (List α), (∀ w ∈ L, w ∈ (S : Set (List α))) →
        ¬z <:+: L.flatten := by
      by_contra hcon
      push Not at hcon
      refine h ((isMaximalCode_iff_isCompleteLanguage hud).mpr fun z => ?_)
      obtain ⟨L, hL, hinf⟩ := hcon z
      exact ⟨L.flatten, mem_submonoidOfLanguage_iff.mpr ⟨L, rfl, hL⟩, hinf⟩
    obtain ⟨y, hy0, hzy, hub⟩ := exists_unbordered_extension z
    exact ⟨y, hy0, fun L hL hy => hz L hL (hzy.trans hy), hub⟩
  rw [not_nontrivial_iff_subsingleton] at hnt
  obtain ⟨x, hx⟩ | hS := S.eq_empty_or_nonempty.symm
  · refine (h ⟨hud, fun w hw hins => ?_⟩).elim
    have hw0 : w ≠ [] := fun h0 => hins.epsilon_notMem (h0 ▸ Set.mem_insert w _)
    have := hins [x, w] [w, x] (by simp [hx]) (by simp [hx])
      (List.ext_getElem (by simp [add_comm]) fun _ _ _ => Subsingleton.elim _ _)
    exact hw (Finset.mem_coe.mpr ((List.cons.inj this).1 ▸ hx))
  rcases isEmpty_or_nonempty α with _ | ⟨⟨a⟩⟩
  · exact (h ((isMaximalCode_iff_isCompleteLanguage hud).mpr fun
      | [] => ⟨[], Submonoid.one_mem _, List.infix_refl []⟩
      | a :: _ => isEmptyElim a)).elim
  refine ⟨[a], List.cons_ne_nil _ _, fun L hL hinf => ?_, fun p hp hlt _ _ => ?_⟩
  · obtain rfl : L = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun z hz => by simpa [hS] using hL z hz
    simpa using hinf.length_le
  · exact hp (List.length_eq_zero_iff.mp (by simpa using hlt))

/-- A language of nonempty words with finite deciphering delay is a code. -/
private theorem HasDecipheringDelay.isUniquelyDecodable {K : Set (List α)} {d : ℕ}
    (h : HasDecipheringDelay K d) (hK : [] ∉ K) : IsUniquelyDecodable K := by
  rcases isEmpty_or_nonempty α with _ | ⟨⟨a⟩⟩
  · have hL : ∀ L : List (List α), (∀ z ∈ L, z ∈ K) → L = [] := fun
      | [], _ => rfl
      | [] :: _, hL => (hK (hL _ List.mem_cons_self)).elim
      | (b :: _) :: _, _ => isEmptyElim b
    exact fun L₁ L₂ h₁ h₂ _ => (hL L₁ h₁).trans (hL L₂ h₂).symm
  · have : Inhabited α := ⟨a⟩
    exact (h.isOmegaCode hK).isUniquelyDecodable

section Insertion

variable {X : Set (List α)} {y : List α}

/-- A message over `insert y X` in which `y` does not occur as a factor is a message over
`X`. -/
private theorem forall_mem_of_not_infix {Z : List (List α)} (hZ : ∀ z ∈ Z, z ∈ insert y X)
    (h : ¬y <:+: Z.flatten) : ∀ z ∈ Z, z ∈ X := fun z hz =>
  (hZ z hz).resolve_left fun hzy => h (hzy ▸ List.infix_of_mem_flatten hz)

/-- `isUniquelyDecodable_insert_unbordered` with non-factors stated on factorizations. -/
private theorem isUniquelyDecodable_insert (hX : IsUniquelyDecodable X)
    (hnf : ∀ L : List (List α), (∀ z ∈ L, z ∈ X) → ¬y <:+: L.flatten)
    (hub : ∀ p : List α, p ≠ [] → p.length < y.length → p <+: y → ¬p <:+ y) :
    IsUniquelyDecodable (insert y X) :=
  isUniquelyDecodable_insert_unbordered hX (fun z hz hinf => by
    obtain ⟨L, hL, hLX⟩ := mem_submonoidOfLanguage_iff.mp hz
    exact hnf L hLX (by simpa [← hL] using hinf)) hub

/-- **Adding an uncompletable unbordered word keeps a code circular**: if `X` is a circular code
of nonempty words, and `y` is an unbordered word that is not a factor of any message over `X`,
then `insert y X` is circular. -/
private theorem isCircularCode_insert (hX : IsCircularCode X) (hX0 : [] ∉ X)
    (hnf : ∀ L : List (List α), (∀ z ∈ L, z ∈ X) → ¬y <:+: L.flatten)
    (hub : ∀ p : List α, p ≠ [] → p.length < y.length → p <+: y → ¬p <:+ y) :
    IsCircularCode (insert y X) := by
  have hY := isUniquelyDecodable_insert (hX.isUniquelyDecodable hX0) hnf hub
  intro U v₀ V hU hv₀ hV w hw hlt heq
  set P := v₀ :: V with hP
  have hPY : ∀ z ∈ P, z ∈ insert y X := fun z hz =>
    (List.mem_cons.mp hz).elim (· ▸ hv₀) (hV z)
  have heq' : w ++ U.flatten = P.flatten ++ w := by simpa [hP] using heq
  obtain ⟨t, hPt⟩ : w <+: P.flatten := List.prefix_of_prefix_length_le
    (heq' ▸ List.prefix_append w U.flatten) (List.prefix_append _ _)
    (by simp only [hP, List.flatten_cons, List.length_append]; omega)
  have hUt : U.flatten = t ++ w := by
    rw [← hPt, List.append_assoc] at heq'
    exact List.append_cancel_left heq'
  by_cases hyP : y ∈ P
  · obtain ⟨M, N, hMN⟩ := List.append_of_mem hyP
    have hUU : (U ++ U).flatten = t ++ M.flatten ++ y ++ (N.flatten ++ w) := by
      have : w ++ t = M.flatten ++ y ++ N.flatten := by rw [hPt, hMN]; simp
      rw [List.flatten_append, hUt]
      simp only [List.append_assoc] at this ⊢
      rw [← List.append_assoc w, this]
      simp
    obtain ⟨A, B, hAB, hA⟩ := exists_eq_append_cons hnf hub (U ++ U)
      (fun z hz => (List.mem_append.mp hz).elim (hU z) (hU z)) _ _ hUU
    have hB : B.flatten = N.flatten ++ w := by
      rw [hAB] at hUU
      simpa [hA, List.append_assoc] using hUU
    have hABY : ∀ z ∈ B ++ A, z ∈ insert y X := fun z hz =>
      have := List.mem_append.mpr
        ((List.mem_append.mp hz).symm.imp_right (List.mem_cons_of_mem y))
      (List.mem_append.mp (hAB ▸ this : z ∈ U ++ U)).elim (hU z) (hU z)
    have hNPM := hY (B ++ A) (N ++ P ++ M) hABY (fun z hz => by
      rcases List.mem_append.mp hz with hz | hz
      · rcases List.mem_append.mp hz with hz | hz
        · exact hPY z (hMN ▸ by simp [hz])
        · exact hPY z hz
      · exact hPY z (hMN ▸ by simp [hz])) (by
      rw [List.flatten_append, hB, hA, List.flatten_append, List.flatten_append, ← hPt]
      simp)
    rw [List.append_assoc, hP, List.cons_append] at hNPM
    exact not_flatten_length_eq hNPM hw hlt (by simp [hB])
  have hPX : ∀ z ∈ P, z ∈ X := fun z hz => (hPY z hz).resolve_left fun h => hyP (h ▸ hz)
  by_cases hyU : y ∈ U
  · obtain ⟨M, N, rfl⟩ := List.append_of_mem hyU
    refine hnf (P ++ P) (fun z hz => (List.mem_append.mp hz).elim (hPX z) (hPX z))
      ⟨w ++ M.flatten, N.flatten ++ t, ?_⟩
    have : M.flatten ++ y ++ N.flatten = t ++ w := by simpa [List.append_assoc] using hUt
    rw [List.flatten_append, ← hPt, show w ++ M.flatten ++ y ++ (N.flatten ++ t) =
      w ++ (M.flatten ++ y ++ N.flatten) ++ t by simp only [List.append_assoc], this]
    simp only [List.append_assoc]
  exact hX U v₀ V (fun z hz => (hU z hz).resolve_left fun h => hyU (h ▸ hz))
    (hPX v₀ List.mem_cons_self) (fun z hz => hPX z (List.mem_cons_of_mem _ hz)) w hw hlt heq

/-- **Adding an uncompletable unbordered word keeps the deciphering delay finite**: if a code `X`
of nonempty words has deciphering delay `d`, and `y` is an unbordered word that is not a factor
of any message over `X`, then `insert y X` has deciphering delay `d + |y|`. -/
private theorem hasDecipheringDelay_insert {d : ℕ} (hX : HasDecipheringDelay X d) (hX0 : [] ∉ X)
    (hnf : ∀ L : List (List α), (∀ z ∈ L, z ∈ X) → ¬y <:+: L.flatten)
    (hub : ∀ p : List α, p ≠ [] → p.length < y.length → p <+: y → ¬p <:+ y) :
    HasDecipheringDelay (insert y X) (d + y.length) := by
  have hY := isUniquelyDecodable_insert (hX.isUniquelyDecodable hX0) hnf hub
  intro u hu u' hu' v w hv hvY hwY ⟨r, hr⟩
  have hl : ∀ z ∈ u :: v, z ∈ insert y X := List.forall_mem_cons.mpr ⟨hu, hvY⟩
  have hr' : ∀ z ∈ u' :: w, z ∈ insert y X := List.forall_mem_cons.mpr ⟨hu', hwY⟩
  have hlr : (u' :: w).flatten = (u :: v).flatten ++ r := by simpa using hr.symm
  by_cases hyl : y <:+: (u :: v).flatten
  · obtain ⟨p, q, hpq⟩ := hyl
    obtain ⟨M, N, hMN, hM⟩ := exists_eq_append_cons hnf hub _ hl p q hpq.symm
    obtain ⟨A, B, hAB, hA⟩ := exists_eq_append_cons hnf hub _ hr' p (q ++ r)
      (by rw [hlr, ← hpq]; simp)
    have hMA : M = A := hY M A (fun z hz => hl z (hMN ▸ by simp [hz]))
      (fun z hz => hr' z (hAB ▸ by simp [hz])) (hM.trans hA.symm)
    subst hMA
    cases M <;> exact (List.cons.inj hMN).1.trans (List.cons.inj hAB).1.symm
  have hlX := forall_mem_of_not_infix hl hyl
  have hvd : y.length ≤ (v.drop d).flatten.length := by
    rw [List.length_flatten]
    refine (List.length_drop ▸ hv ▸ (by omega : y.length ≤ d + y.length - d)).trans
      (List.length_map (f := List.length) ▸ List.length_le_sum_of_one_le _ fun n hn => ?_)
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hn
    exact List.length_pos_of_ne_nil fun h0 =>
      hX0 (h0 ▸ hlX z (List.mem_cons_of_mem _ (List.mem_of_mem_drop hz)))
  have hsplit : (u :: v).flatten = (u :: v.take d).flatten ++ (v.drop d).flatten := by
    rw [List.flatten_cons, List.flatten_cons, List.append_assoc, ← List.flatten_append,
      List.take_append_drop]
  obtain ⟨a, A, ha, hAX, hpre⟩ : ∃ a A, u' = a ∧ (∀ z ∈ a :: A, z ∈ X) ∧
      (u :: v.take d).flatten <+: (a :: A).flatten := by
    by_cases hyr : y ∈ u' :: w
    swap
    · refine ⟨u', w, rfl, fun z hz => (hr' z hz).resolve_left fun h => hyr (h ▸ hz), ?_⟩
      rw [hlr, hsplit, List.append_assoc]
      exact List.prefix_append _ _
    obtain ⟨A, b, B, hAB, rfl, hA⟩ :=
      List.exists_eq_append_cons_of_exists_mem (p := (· = y)) ⟨y, hyr, rfl⟩
    have hword : A.flatten ++ b ++ B.flatten = (u :: v).flatten ++ r := by
      rw [← hlr, hAB]
      simp
    have hlen : (u :: v.take d).flatten.length < A.flatten.length := by
      by_contra hge
      obtain ⟨t, ht⟩ : A.flatten ++ b <+: (u :: v).flatten :=
        List.prefix_of_prefix_length_le ⟨B.flatten, hword⟩ (List.prefix_append _ _)
          (by rw [hsplit]; simp only [List.length_append] at hge ⊢; omega)
      exact hyl ⟨A.flatten, t, ht⟩
    have hpA : (u :: v.take d).flatten <+: A.flatten := List.prefix_of_prefix_length_le
      ⟨(v.drop d).flatten ++ r, by rw [← List.append_assoc, ← hsplit]⟩
      ⟨b ++ B.flatten, by rw [← List.append_assoc, hword]⟩ hlen.le
    cases A with
    | nil => simp at hlen
    | cons a A =>
      exact ⟨a, A, (List.cons.inj hAB).1, fun z hz => (hr' z (by
        rw [hAB]; exact List.mem_append_left _ hz)).resolve_left (hA z hz), hpA⟩
  exact (hX u (hlX u List.mem_cons_self) a (hAX a List.mem_cons_self) (v.take d) A
    (by simp [hv]) (fun z hz => hlX z (List.mem_cons_of_mem _ (List.mem_of_mem_take hz)))
    (fun z hz => hAX z (List.mem_cons_of_mem _ hz)) hpre).trans ha.symm

end Insertion

/-- A family `P` of codes of nonempty words that is closed under adding a nonempty unbordered
word that is not a factor of any message: a finite language is maximal in `P` if and only if it
belongs to `P` and is a maximal code. -/
private theorem maximal_iff_isMaximalCode {P : Set (List α) → Prop} {S : Finset (List α)}
    (hP : ∀ K, P K → IsUniquelyDecodable K)
    (hins : ∀ K y, P K → y ≠ [] → (∀ L : List (List α), (∀ z ∈ L, z ∈ K) → ¬y <:+: L.flatten) →
      (∀ p : List α, p ≠ [] → p.length < y.length → p <+: y → ¬p <:+ y) → P (insert y K)) :
    Maximal P (S : Set (List α)) ↔ P S ∧ IsMaximalCode (S : Set (List α)) := by
  refine ⟨fun h => ⟨h.1, by_contra fun hm => ?_⟩, fun ⟨hS, hm⟩ => hm.maximal hS hP⟩
  obtain ⟨y, hy0, hnf, hub⟩ := exists_unbordered_of_not_isMaximalCode (hP _ h.1) hm
  have hyS := h.2 (hins _ y h.1 hy0 hnf hub) (Set.subset_insert y _) (Set.mem_insert y _)
  exact hnf [y] (by simpa using hyS) (by simp)

/-- Adding a nonempty word keeps `[]` out of a language. -/
private theorem notMem_insert {K : Set (List α)} {y : List α} (hy0 : y ≠ []) (hK : [] ∉ K) :
    [] ∉ insert y K := fun h0 => (Set.mem_insert_iff.mp h0).elim (fun e => hy0 e.symm) hK

/-- **[JurgensenKonstantinidis1997, Theorem 10.1(e)]** for finite languages, over any alphabet:
a finite language is maximal among the circular codes (circular languages of nonempty words) if
and only if it is a circular code and a maximal code. (The source states this for thin languages
over an alphabet with at least two letters.) -/
theorem maximal_isCircularCode_iff {S : Finset (List α)} :
    Maximal (fun K : Set (List α) => [] ∉ K ∧ IsCircularCode K) (S : Set (List α)) ↔
      IsCircularCode (S : Set (List α)) ∧ IsMaximalCode (S : Set (List α)) :=
  (maximal_iff_isMaximalCode (fun _ hK => hK.2.isUniquelyDecodable hK.1) fun _ _ hK hy0 hnf hub =>
    ⟨notMem_insert hy0 hK.1, isCircularCode_insert hK.2 hK.1 hnf hub⟩).trans
    ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1.epsilon_notMem, h.1⟩, h.2⟩⟩

/-- **[JurgensenKonstantinidis1997, Theorem 10.1(f)]** for finite languages, over any alphabet:
a finite language is maximal among the right decodable codes (languages of nonempty words with
finite deciphering delay, `𝓛_rdecodable` of Definition 4.4 for the noiseless channel) if and only
if it has finite deciphering delay and is a maximal code. (The source states this for thin
languages over an alphabet with at least two letters.) -/
theorem maximal_hasDecipheringDelay_iff {S : Finset (List α)} :
    Maximal (fun K : Set (List α) => [] ∉ K ∧ ∃ d, HasDecipheringDelay K d) (S : Set (List α)) ↔
      (∃ d, HasDecipheringDelay (S : Set (List α)) d) ∧ IsMaximalCode (S : Set (List α)) :=
  (maximal_iff_isMaximalCode (fun _ ⟨hK, _, hd⟩ => hd.isUniquelyDecodable hK)
    fun _ _ ⟨hK, _, hd⟩ hy0 hnf hub =>
      ⟨notMem_insert hy0 hK, _, hasDecipheringDelay_insert hd hK hnf hub⟩).trans
    ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1.epsilon_notMem, h.1⟩, h.2⟩⟩

end Cslib.Language
