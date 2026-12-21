/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextualGrammar
public import Mathlib.Computability.DFA
import Cslib.Computability.Languages.Language
import CslibFrontier.Computability.Languages.RegularLanguage
import CslibFrontier.Foundations.Data.List.Append

/-!
# Cross-serial dependencies as an internal contextual grammar

Cross-serial dependencies of the form `{aⁿ bᵐ cⁿ dᵐ | n ≥ 1, m ≥ 1}` are a standard
non-context-free syntactic benchmark in the literature on Marcus contextual grammars and natural
languages ([Marcus][Marcus1997]; [Ehrenfeucht, Păun and
Rozenberg][EhrenfeuchtPaunRozenberg1997]).

Working directly in the contextual-grammar framework of `ContextualGrammar` (without claiming a
specific numbered grammar or theorem locator from the paywalled Handbook chapters), this module
defines a two-rule regular-selector contextual grammar `Cslib.ContextualGrammar.crossSerial` over
an arbitrary alphabet `T` and four symbols `a, b, c, d : T`:

* **Axiom:** `[a, b, c, d]`.
* **Rule 1:** selector `{[a]} * ({[b]} * {[b]}∗) * {[c]}` (`a b⁺ c`) with context `(a, c)`.
* **Rule 2:** selector `{[b]} * ({[c]} * {[c]}∗) * {[d]}` (`b c⁺ d`) with context `(b, d)`.

Both selectors are regular (`hasSelectorFamily_crossSerial_isRegular`), and in internal mode the
grammar generates `Cslib.Language.crossSerial a b c d` unconditionally—without any distinctness
assumption on `a, b, c, d` (`language_crossSerial_internal`). By contrast, its external language
collapses to `{[a, b, c, d]}` whenever `b ≠ c ∨ (a ≠ b ∧ c ≠ d)`
(`language_crossSerial_external_eq_singleton_iff`), and is strictly smaller than its internal
language exactly when the four symbols are not all equal
(`language_crossSerial_external_lt_internal_iff`). Finally, the language is regular if and
only if all four symbols coincide (`Cslib.Language.isRegular_crossSerial_iff`), showing that
internal contextual grammars with regular selectors strictly go beyond regular languages.

## Main definitions

* `Cslib.Language.crossSerial`: the cross-serial dependency language
  `{aⁿ bᵐ cⁿ dᵐ | n ≥ 1, m ≥ 1}`.
* `Cslib.ContextualGrammar.crossSerial`: the two-rule regular-selector contextual grammar
  generating `Cslib.Language.crossSerial` in internal mode.

## Main results

* `Cslib.Language.reverse_crossSerial`: reversing `crossSerial a b c d` yields
  `crossSerial d c b a`.
* `Cslib.ContextualGrammar.hasSelectorFamily_crossSerial_isRegular`: every selector of
  `ContextualGrammar.crossSerial` is regular.
* `Cslib.ContextualGrammar.language_crossSerial_internal`: the internal language of
  `ContextualGrammar.crossSerial a b c d` equals `Language.crossSerial a b c d`.
* `Cslib.ContextualGrammar.isContextualLanguage_crossSerial`: `Language.crossSerial a b c d` is an
  internal contextual language with regular selectors.
* `Cslib.ContextualGrammar.language_crossSerial_reverse`: reversing the language of
  `ContextualGrammar.crossSerial a b c d` equals the language of `crossSerial d c b a` in either
  mode.
* `Cslib.ContextualGrammar.language_crossSerial_external_eq_singleton_iff`: exact characterization
  of when the external language collapses to the single axiom `[a, b, c, d]`.
* `Cslib.ContextualGrammar.language_crossSerial_external_lt_internal_iff`: exact
  characterization of strict separation between external and internal modes on `crossSerial`.
* `Cslib.Language.isRegular_crossSerial_iff`: `Language.crossSerial a b c d` is regular iff
  `a = b ∧ b = c ∧ c = d`.

## References

* [S. Marcus, *Contextual Grammars and Natural Languages*][Marcus1997]
* [A. Ehrenfeucht, G. Păun and G. Rozenberg, *Contextual Grammars and Formal
  Languages*][EhrenfeuchtPaunRozenberg1997]
-/

public section

namespace Cslib

open scoped Computability

namespace Language

variable {T : Type*}

/-- The cross-serial dependency language `{aⁿ bᵐ cⁿ dᵐ | n ≥ 1, m ≥ 1}`. -/
@[expose] def crossSerial (a b c d : T) : _root_.Language T :=
  {w | ∃ n m, 1 ≤ n ∧ 1 ≤ m ∧
    w = List.replicate n a ++ List.replicate m b ++ List.replicate n c ++ List.replicate m d}

/-- Reversing `crossSerial a b c d` reverses the four symbols. -/
theorem reverse_crossSerial (a b c d : T) :
    (crossSerial a b c d).reverse = crossSerial d c b a := by
  ext w
  exact ⟨fun ⟨n, m, hn, hm, h⟩ =>
      ⟨m, n, hm, hn, by simpa [List.append_assoc] using congrArg List.reverse h⟩,
    fun ⟨m, n, hm, hn, h⟩ =>
      ⟨n, m, hn, hm, by simpa [List.append_assoc] using congrArg List.reverse h⟩⟩

private theorem not_isRegular_crossSerial_of_ne_left {a b c d : T} (hab : a ≠ b) :
    ¬ (crossSerial a b c d).IsRegular :=
  IsRegular.not_of_distinguishing
    (fun n => List.replicate (n + 1) a) (fun n => [b] ++ List.replicate (n + 1) c ++ [d])
    (fun k => ⟨k + 1, 1, by omega, by omega, by simp [List.append_assoc]⟩)
    (fun k j hkj ⟨n, m, _, hm, hword⟩ => by
      classical
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
      have h1 := congrArg (List.idxOf b) hword
      have h2 := congrArg List.length hword
      rw [List.replicate_succ (n := m') (a := b)] at h1
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        List.idxOf_replicate_append_cons_of_ne hab, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil] at h1 h2
      omega)

private theorem not_isRegular_crossSerial_two {a c : T} (hac : a ≠ c) :
    ¬ (crossSerial a a c c).IsRegular :=
  IsRegular.not_of_distinguishing
    (fun n => List.replicate (n + 2) a) (fun n => List.replicate (n + 2) c)
    (fun k => ⟨k + 1, 1, by omega, by omega, by simp [List.replicate_succ', List.append_assoc]⟩)
    (fun k j hkj ⟨n, m, hn, hm, hword⟩ => by
      classical
      have h1 := congrArg (List.idxOf c) hword
      have h2 := congrArg List.length hword
      rw [← List.replicate_add, List.append_assoc, ← List.replicate_add,
        show n + m = n + m - 1 + 1 by omega, List.replicate_succ (n := n + m - 1) (a := c),
        List.replicate_succ (n := k + 1) (a := c)] at h1
      simp only [List.idxOf_replicate_append_cons_of_ne hac, List.length_append,
        List.length_replicate] at h1 h2
      omega)

/-- The cross-serial dependency language `{aⁿ bᵐ cⁿ dᵐ | n ≥ 1, m ≥ 1}` is regular if and only if
all four symbols are equal. -/
theorem isRegular_crossSerial_iff (a b c d : T) :
    (crossSerial a b c d).IsRegular ↔ a = b ∧ b = c ∧ c = d := by
  constructor
  · intro hreg
    have hab : a = b := by_contra fun h => not_isRegular_crossSerial_of_ne_left h hreg
    have hcd : c = d := by_contra fun h => not_isRegular_crossSerial_of_ne_left (Ne.symm h)
      (reverse_crossSerial a b c d ▸ Cslib.Language.IsRegular.reverse hreg)
    subst hab hcd
    exact ⟨rfl, by_contra fun h => not_isRegular_crossSerial_two h hreg, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have hrep (k : ℕ) : [a, a, a, a] ++ (List.replicate k [a, a]).flatten =
        List.replicate (2 * k + 4) a := by
      change List.replicate 4 a ++ (List.replicate k (List.replicate 2 a)).flatten = _
      simp only [List.flatten_replicate_replicate, ← List.replicate_add]
      exact congrArg (List.replicate · a) (by omega)
    have heq : crossSerial a a a a = {[a, a, a, a]} * {[a, a]}∗ := by
      ext w
      simp only [_root_.Language.mem_mul, _root_.Language.mem_singleton, mem_kstar_singleton_iff]
      refine ⟨fun ⟨n, m, hn, hm, hw⟩ => ⟨_, rfl, _, ⟨n + m - 2, rfl⟩, ?_⟩,
        fun ⟨_, hu, _, ⟨k, hv⟩, hw⟩ => ⟨k + 1, 1, by omega, by omega, ?_⟩⟩
      · simp only [hrep, ← List.replicate_add] at hw ⊢
        exact (congrArg (List.replicate · a) (by omega)).trans hw.symm
      · simp only [hu, hv, hrep, ← List.replicate_add] at hw ⊢
        exact hw.symm.trans (congrArg (List.replicate · a) (by omega))
    exact heq ▸ Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.singleton _)
      (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.singleton _))

end Language

namespace ContextualGrammar

variable {T : Type*}

/-- A two-rule regular-selector contextual grammar for cross-serial dependencies, formalized
directly in the framework of [Marcus][Marcus1997] and [Ehrenfeucht, Păun and
Rozenberg][EhrenfeuchtPaunRozenberg1997] (without claiming a specific numbered grammar from the
paywalled chapters): axiom `[a, b, c, d]`, rule 1 with selector `a b⁺ c` and context `(a, c)`,
and rule 2 with selector `b c⁺ d` and context `(b, d)`. -/
@[expose] def crossSerial (a b c d : T) : ContextualGrammar T where
  axioms := [[a, b, c, d]]
  rules :=
    [ ⟨{[a]} * ({[b]} * {[b]}∗) * {[c]}, ⟨[a], [c]⟩⟩,
      ⟨{[b]} * ({[c]} * {[c]}∗) * {[d]}, ⟨[b], [d]⟩⟩ ]

/-- Every rule selector of `ContextualGrammar.crossSerial` is regular. -/
theorem hasSelectorFamily_crossSerial_isRegular (a b c d : T) :
    (crossSerial a b c d).HasSelectorFamily _root_.Language.IsRegular := by
  intro r hr
  simp only [crossSerial, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;>
    exact Cslib.Language.IsRegular.mul
      (Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.char _)
        (Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.char _)
          (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char _))))
      (Cslib.Language.IsRegular.char _)

private theorem mem_selector_iff (x y z : T) (w : List T) :
    w ∈ ({[x]} * ({[y]} * {[y]}∗) * {[z]} : _root_.Language T) ↔
      ∃ k : ℕ, w = [x] ++ List.replicate (k + 1) y ++ [z] := by
  constructor
  · rintro ⟨_, ⟨_, hx, _, ⟨_, hy, w₂, hw₂, rfl⟩, rfl⟩, _, hz, rfl⟩
    obtain ⟨k, rfl⟩ := Cslib.Language.mem_kstar_singleton_iff.mp hw₂
    exact ⟨k, by
      rw [show _ = [x] from hx, show _ = [y] from hy, show _ = [z] from hz]
      simp [List.replicate_succ]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨_, ⟨[x], rfl, _, ⟨[y], rfl, List.replicate k y,
      Cslib.Language.mem_kstar_singleton_iff.mpr ⟨k, by simp⟩, rfl⟩, rfl⟩,
      [z], rfl, by simp [List.replicate_succ]⟩

private theorem crossSerial_rule1_closed {a b c d : T} {p s : List T} {k n m : ℕ}
    (heq : p ++ [a] ++ List.replicate (k + 1) b ++ [c] ++ s =
      List.replicate n a ++ List.replicate m b ++ List.replicate n c ++ List.replicate m d) :
    p ++ [a, a] ++ List.replicate (k + 1) b ++ [c, c] ++ s =
      List.replicate (n + 1) a ++ List.replicate m b ++ List.replicate (n + 1) c ++
        List.replicate m d := by
  let four (n' r : ℕ) : T :=
    if r < n' then a else if r < n' + m then b else if r < n' + m + n' then c else d
  have hfour (n' r : ℕ) (hr : r < n' + m + n' + m) :
      (List.replicate n' a ++ List.replicate m b ++ List.replicate n' c ++
        List.replicate m d)[r]'(by grind [List.length_append, List.length_replicate]) =
        four n' r := by
    dsimp only [four]
    split_ifs <;> simp only [List.getElem_append, List.length_append, List.length_replicate,
      List.getElem_replicate] <;> grind
  have hlen : p.length + 1 + (k + 1) + 1 + s.length = n + m + n + m := by
    simpa only [List.length_append, List.length_singleton, List.length_replicate] using
      congrArg List.length heq
  have hlhs (q r : ℕ) (hr : r < p.length + q + (k + 1) + q + s.length) :
      (p ++ List.replicate q a ++ List.replicate (k + 1) b ++ List.replicate q c ++
        s)[r]'(by grind [List.length_append, List.length_replicate]) =
        if _ : r < p.length then p[r] else if r < p.length + q then a
        else if r < p.length + q + (k + 1) then b
        else if _ : r < p.length + q + (k + 1) + q then c
        else s[r - (p.length + q + (k + 1) + q)]'(by omega) := by
    split_ifs <;> simp only [List.getElem_append, List.length_append, List.length_replicate,
      List.getElem_replicate] <;> grind
  have hat (r : ℕ) (hr : r < n + m + n + m) :=
    (hlhs 1 r (by omega)).symm.trans ((List.getElem_of_eq heq _).trans (hfour n r hr))
  have h1 : a = four n p.length := by grind [hat p.length (by omega)]
  have h2 : b = four n (p.length + 1) := by grind [hat (p.length + 1) (by omega)]
  have h3 : b = four n (p.length + 1 + k) := by grind [hat (p.length + 1 + k) (by omega)]
  have h4 : c = four n (p.length + 1 + (k + 1)) := by
    grind [hat (p.length + 1 + (k + 1)) (by omega)]
  change p ++ List.replicate 2 a ++ List.replicate (k + 1) b ++ List.replicate 2 c ++ s = _
  refine List.ext_getElem (by grind [List.length_append, List.length_replicate]) fun t ht _ => ?_
  have ht' : t < (n + 1) + m + (n + 1) + m := by
    grind [List.length_append, List.length_replicate]
  rw [hlhs 2 t (by omega), hfour (n + 1) t ht']
  clear heq hfour hlhs
  split_ifs
  on_goal 1 =>
    have hp1 := hat t (by omega)
    split_ifs at hp1
    rw [hp1]
  on_goal 3 =>
    have hb3 := hat (t - 1) (by omega)
    split_ifs at hb3 <;> try omega
  on_goal 5 =>
    have hs5 := hat (t - 2) (by omega)
    split_ifs at hs5 <;> try omega
    rw [show s[t - (p.length + 2 + (k + 1) + 2)]'(by omega) = four n (t - 2) by
      simpa [show t - 2 - (p.length + 1 + (k + 1) + 1) =
        t - (p.length + 2 + (k + 1) + 2) by omega] using hs5]
  all_goals clear hat
  all_goals dsimp only [four] at *
  all_goals grind

/-- Reversing the language of `ContextualGrammar.crossSerial a b c d` yields the language of
`ContextualGrammar.crossSerial d c b a`, in either derivation mode. -/
theorem language_crossSerial_reverse (a b c d : T) (m : ContextualMode) :
    ((crossSerial a b c d).language m).reverse = (crossSerial d c b a).language m := by
  rw [← language_reverse]
  have hrev_sel (x y z : T) :
      ({[x]} * ({[y]} * {[y]}∗) * {[z]} : _root_.Language T).reverse =
        {[z]} * ({[y]} * {[y]}∗) * {[x]} := by
    simp [_root_.Language.reverse_mul, _root_.Language.reverse_kstar,
      show ∀ u : T, ({[u]} : _root_.Language T).reverse = {[u]} from
        fun _ => _root_.Language.ext fun _ => by simp,
      _root_.Language.mul_self_kstar_comm, mul_assoc]
  have hstep_ext :
      (crossSerial a b c d).reverse.ExternalStep = (crossSerial d c b a).ExternalStep :=
    funext fun _ => funext fun _ => propext (exists_congr fun _ => and_congr (by
      simp [ContextualGrammar.reverse, crossSerial, ContextualRule.reverse, WordContext.reverse,
        hrev_sel, or_comm]) Iff.rfl)
  have hstep : (crossSerial a b c d).reverse.Step m = (crossSerial d c b a).Step m := by
    funext _ _
    cases m <;> simp [Step, InternalStep, hstep_ext]
  ext w
  simp only [language, Derives, hstep]
  simp [ContextualGrammar.reverse, crossSerial]

/-- The internal language of `ContextualGrammar.crossSerial a b c d` equals
`Language.crossSerial a b c d`, with no distinctness hypotheses on `a, b, c, d`. -/
theorem language_crossSerial_internal (a b c d : T) :
    (crossSerial a b c d).language .internal = Cslib.Language.crossSerial a b c d := by
  ext w
  constructor
  · intro hw
    refine (crossSerial a b c d).language_ind
      (fun _ hax => ⟨1, 1, le_rfl, le_rfl, by simpa [crossSerial] using hax⟩)
      (fun u v _ hstep ⟨n, m, hn, hm, hu'⟩ => ?_) hw
    subst hu'
    obtain ⟨p, x, s, hu, r, hr, hsel, rfl⟩ := (crossSerial a b c d).internalStep_iff.mp hstep
    simp only [crossSerial, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · obtain ⟨k, rfl⟩ := (mem_selector_iff a b c x).mp hsel
      exact ⟨n + 1, m, by omega, hm, by
        simpa [WordContext.adjoin, List.append_assoc] using
          crossSerial_rule1_closed (by simpa [List.append_assoc] using hu.symm)⟩
    · obtain ⟨k, rfl⟩ := (mem_selector_iff b c d x).mp hsel
      exact ⟨n, m + 1, hn, by omega, by
        simpa [WordContext.adjoin, List.append_assoc] using
          congrArg List.reverse (crossSerial_rule1_closed (a := d) (b := c) (c := b) (d := a)
            (p := s.reverse) (s := p.reverse)
            (by simpa [List.append_assoc] using congrArg List.reverse hu.symm))⟩
  · let cs (a b c d : T) (n m : ℕ) :=
      List.replicate (n + 1) a ++ List.replicate (m + 1) b ++
        List.replicate (n + 1) c ++ List.replicate (m + 1) d
    have hinc {a b c d : T} {n m : ℕ}
        (hw : cs a b c d n m ∈ (crossSerial a b c d).language .internal) :
        cs a b c d (n + 1) m ∈ (crossSerial a b c d).language .internal :=
      mem_language_of_step _ hw ((crossSerial a b c d).internalStep_iff.mpr
        ⟨List.replicate n a, [a] ++ List.replicate (m + 1) b ++ [c],
          List.replicate n c ++ List.replicate (m + 1) d,
          by simp [cs, List.replicate_succ' (a := a), List.replicate_succ (a := c),
            List.append_assoc],
          _, List.mem_cons_self, (mem_selector_iff a b c _).mpr ⟨m, rfl⟩,
          by simp [cs, WordContext.adjoin, List.replicate_succ' (a := a),
            List.replicate_succ (a := c), List.append_assoc]⟩)
    have hsteps {a b c d : T} {m : ℕ}
        (h0 : cs a b c d 0 m ∈ (crossSerial a b c d).language .internal) (n : ℕ) :
        cs a b c d n m ∈ (crossSerial a b c d).language .internal :=
      Nat.rec h0 (fun _ => hinc) n
    rintro ⟨n, m, hn, hm, rfl⟩
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    refine hsteps ?_ n'
    rw [← language_crossSerial_reverse d c b a .internal, _root_.Language.mem_reverse]
    simpa [cs, List.append_assoc] using
      hsteps (a := d) (b := c) (c := b) (d := a) (m := 0)
        (mem_language_of_mem_axioms _ (by simp [cs, crossSerial])) m'

/-- `Language.crossSerial a b c d` is an internal contextual language with regular selectors. -/
theorem isContextualLanguage_crossSerial (a b c d : T) :
    IsContextualLanguage .internal _root_.Language.IsRegular (Cslib.Language.crossSerial a b c d) :=
  ⟨crossSerial a b c d, hasSelectorFamily_crossSerial_isRegular a b c d,
    language_crossSerial_internal a b c d⟩

private theorem crossSerial_axiom_externalStep_iff (a b c d : T) (v : List T) :
    (crossSerial a b c d).ExternalStep [a, b, c, d] v ↔
      (b = c ∧ c = d ∧ v = [a, a, b, c, d, c]) ∨ (a = b ∧ b = c ∧ v = [b, a, b, c, d, d]) := by
  constructor
  · rintro ⟨r, hr, hsel, rfl⟩
    simp only [crossSerial, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
      · obtain ⟨_ | _ | k, hk⟩ := (mem_selector_iff _ _ _ [a, b, c, d]).mp hsel
        · simp at hk
        · simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
            List.cons.injEq, and_true, true_and] at hk
          simp [WordContext.adjoin]
          tauto
        · simp [List.replicate_succ] at hk
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨_, List.mem_cons_self, (mem_selector_iff a b b _).mpr ⟨1, rfl⟩, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
        (mem_selector_iff a a d _).mpr ⟨1, rfl⟩, rfl⟩

/-- The external language of `ContextualGrammar.crossSerial a b c d` collapses to the single axiom
`{[a, b, c, d]}` if and only if `b ≠ c ∨ (a ≠ b ∧ c ≠ d)`. -/
theorem language_crossSerial_external_eq_singleton_iff (a b c d : T) :
    (crossSerial a b c d).language .external = {[a, b, c, d]} ↔ b ≠ c ∨ (a ≠ b ∧ c ≠ d) := by
  have hex : (∃ v, (crossSerial a b c d).ExternalStep [a, b, c, d] v) ↔
      b = c ∧ (a = b ∨ c = d) := by
    simp only [crossSerial_axiom_externalStep_iff, exists_or, exists_and_left, exists_eq, and_true]
    tauto
  rw [show (b ≠ c ∨ (a ≠ b ∧ c ≠ d)) ↔ ¬ (b = c ∧ (a = b ∨ c = d)) by tauto, ← hex]
  refine ⟨fun heq ⟨v, hstep⟩ => ?_, fun hno => Set.Subset.antisymm (fun w hw =>
    (crossSerial a b c d).language_ind (P := (· = [a, b, c, d]))
      (fun _ h => by simpa [crossSerial] using h)
      (fun _ v _ hstep ih => absurd ⟨v, ih ▸ hstep⟩ hno) hw)
    fun w hw => hw ▸ mem_language_of_mem_axioms _ (by simp [crossSerial])⟩
  have hv : v ∈ ({[a, b, c, d]} : _root_.Language T) :=
    heq ▸ mem_language_of_step _ (mem_language_of_mem_axioms _ (by simp [crossSerial])) hstep
  simp [show v = [a, b, c, d] from hv, crossSerial_axiom_externalStep_iff] at hstep

/-- On `ContextualGrammar.crossSerial a b c d`, external mode generates a strictly smaller
language than internal mode if and only if the four symbols are not all equal. -/
theorem language_crossSerial_external_lt_internal_iff (a b c d : T) :
    (crossSerial a b c d).language .external < (crossSerial a b c d).language .internal ↔
      ¬ (a = b ∧ b = c ∧ c = d) := by
  rw [lt_iff_le_not_ge]
  constructor
  · rintro ⟨_, hnot⟩ ⟨rfl, rfl, rfl⟩
    apply hnot
    rw [language_crossSerial_internal]
    have hwrap (r : ℕ) : List.replicate (r + 2) a = [a] ++ List.replicate r a ++ [a] :=
      (List.replicate_succ' (n := r + 1) (a := a)).trans
        (congrArg (· ++ [a]) (List.replicate_succ (n := r) (a := a)))
    have hpow (k : ℕ) : List.replicate (2 * k + 4) a ∈ (crossSerial a a a a).language .external :=
      Nat.rec (mem_language_of_mem_axioms _ (by simp [crossSerial]))
        (fun k ih => mem_language_of_step _ ih
          ⟨_, List.mem_cons_self, (mem_selector_iff a a a _).mpr ⟨2 * k + 1, hwrap (2 * k + 2)⟩,
            hwrap (2 * k + 4)⟩) k
    rintro _ ⟨n, m, hn, hm, rfl⟩
    simp only [← List.replicate_add]
    exact (congrArg (List.replicate · a) (show 2 * (n + m - 2) + 4 = n + m + n + m by omega)) ▸
      hpow (n + m - 2)
  · intro hne
    refine ⟨external_language_le_internal (crossSerial a b c d), fun hsub => hne ?_⟩
    have hstep_len {u v : List T} :
        (crossSerial a b c d).ExternalStep u v → v.length = u.length + 2 := by
      rintro ⟨r, hr, -, rfl⟩
      simp only [crossSerial, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [WordContext.adjoin]
    have hlen6 {w : List T} (hw : w ∈ (crossSerial a b c d).language .external)
        (hl : w.length = 6) : (crossSerial a b c d).ExternalStep [a, b, c, d] w := by
      obtain ⟨u₀, hax, hder⟩ := hw
      obtain rfl : u₀ = [a, b, c, d] := by simpa [crossSerial] using hax
      rcases Relation.ReflTransGen.cases_head hder with rfl | ⟨u, hstep, hrest⟩
      · simp at hl
      · rcases Relation.ReflTransGen.cases_head hrest with rfl | ⟨v, hstep2, hrest2⟩
        · exact hstep
        · grind [hstep_len hstep, hstep_len hstep2,
            (crossSerial a b c d).length_le_of_derives hrest2]
    have h1 := (crossSerial_axiom_externalStep_iff a b c d [a, a, b, c, c, d]).mp <| hlen6
      (hsub ((language_crossSerial_internal a b c d).symm.le ⟨2, 1, by omega, by omega, rfl⟩)) rfl
    have h2 := (crossSerial_axiom_externalStep_iff a b c d [a, b, b, c, d, d]).mp <| hlen6
      (hsub ((language_crossSerial_internal a b c d).symm.le ⟨1, 2, by omega, by omega, rfl⟩)) rfl
    grind

end ContextualGrammar

end Cslib
