/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Languages.ControlledGrammar.RegularControl
public import CslibFrontier.Computability.Languages.ET0L
public import CslibFrontier.Computability.Languages.GrammarSystems.Basic
import CslibFrontier.Computability.Languages.GrammarSystems.TerminalMode
import CslibFrontier.Computability.Languages.RegularLanguage

/-!
# Matrix grammar upper bounds for cooperating distributed grammar systems

This module proves the matrix and regularly controlled grammar upper bounds for cooperating
distributed (`CD`) grammar systems [DassowPaunRozenberg1997, §3.3] via `L(rC, CF) = L(M, CF)` and
`L(rC, CF, ac) = L(M, CF, ac)` [DassowPaunSalomaa1997; DassowPaun1989]:

* For every non-terminal mode `f ∈ {*, =k, ≤k, ≥k}` (including `k = 0` and `degree = 0`),
  `CD_n(f) ⊆ CD_∞(f) ⊆ L(rC, CF) = L(M, CF)`.
* In terminal (`t`) mode, `CD_∞(t) ⊆ L(rC, CF, ac) = L(M, CF, ac)`.
* Combined with `CD_∞(t) = ET0L`, this gives `ET0L ⊆ L(M, CF, ac)`.

## Main definitions

* `Cslib.CDGrammarSystem.toLabeledGrammar`: context-free `LabeledGrammar` indexing rules by pairs
  `(i, j)` with `i : Fin Γ.degree` and `j : Fin (Γ.components i).card`.
* `Cslib.CDGrammarSystem.toTerminalRegularControlled`: context-free `RegularControlledGrammar`
  with appearance checking simulating a `CD` grammar system in `t`-mode.

## Main results

* `Cslib.CDGrammarSystem.isRegularControlledCF_language`,
  `Cslib.CDGrammarSystem.isMatrixCF_language`,
  `Cslib.cdLanguageClass_subset_isMatrixCF`, `Cslib.cdLanguageClassInf_subset_isMatrixCF`:
  non-terminal-mode `CD` languages lie in `L(rC, CF) = L(M, CF)`.
* `Cslib.CDGrammarSystem.toTerminalRegularControlled_language`,
  `Cslib.CDGrammarSystem.isRegularControlledCFAC_language_terminal`,
  `Cslib.CDGrammarSystem.isMatrixCFAC_language_terminal`,
  `Cslib.cdLanguageClassInf_terminal_subset_isMatrixCFAC`:
  `t`-mode `CD` languages lie in `L(rC, CF, ac) = L(M, CF, ac)`.
* `Cslib.Language.IsET0L.isMatrixCFAC`: `ET0L ⊆ L(M, CF, ac)`.

## References

* [J. Dassow and G. Păun, *Regulated Rewriting in Formal Language Theory*][DassowPaun1989]
* [J. Dassow, G. Păun, and G. Rozenberg, *Grammar Systems*, Handbook of Formal Languages,
  Vol. 2, Ch. 4][DassowPaunRozenberg1997]
* [J. Dassow, G. Păun, and A. Salomaa, *Grammars with Controlled Derivations*, Handbook of Formal
  Languages, Vol. 2, Ch. 3, pp. 101–154][DassowPaunSalomaa1997]
-/

public section

namespace Cslib

open Cslib.Language Cslib.PostCorrespondence
open Cslib.ForMathlib.Symbol Cslib.ForMathlib.ContextFreeRule
open scoped Computability

variable {T : Type*}

/-! ### Regular-language and LTS Kleene-star helpers -/

section Helpers

private theorem isRegular_pow {α : Type*} {L : _root_.Language α} (hL : L.IsRegular) :
    ∀ n : ℕ, (L ^ n).IsRegular
  | 0 => by simpa only [pow_zero] using Language.IsRegular.one
  | n + 1 => by simpa only [pow_succ] using Language.IsRegular.mul (isRegular_pow hL n) hL

private theorem isRegular_iSup {ι α : Type*} [Finite ι] {L : ι → _root_.Language α}
    (hL : ∀ i, (L i).IsRegular) : (⨆ i, L i).IsRegular := by
  simpa only [Set.mem_univ, iSup_pos] using
    Language.IsRegular.iSup (s := Set.univ) (l := L) fun i _ => hL i

private theorem append_mem_kstar {α : Type*} {L : _root_.Language α} {a b : List α}
    (ha : a ∈ L) (hb : b ∈ L∗) : a ++ b ∈ L∗ :=
  (mul_kstar_le_kstar : L * L∗ ≤ L∗) (_root_.Language.append_mem_mul ha hb)

private theorem mem_pow_mul_kstar_iff {α : Type*} {L : _root_.Language α} {k : ℕ} {π : List α} :
    π ∈ L ^ k * L∗ ↔ ∃ m, k ≤ m ∧ π ∈ L ^ m := by
  rw [_root_.Language.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨j, hj⟩ := _root_.Language.mem_iSup.mp (_root_.Language.kstar_eq_iSup_pow L ▸ hb)
    exact ⟨k + j, Nat.le_add_right k j, pow_add L k j ▸ _root_.Language.append_mem_mul ha hj⟩
  · rintro ⟨m, hkm, hm⟩
    rw [← Nat.add_sub_cancel' hkm, pow_add, _root_.Language.mem_mul] at hm
    obtain ⟨a, ha, b, hb, rfl⟩ := hm
    exact ⟨a, ha, b,
      _root_.Language.kstar_eq_iSup_pow L ▸ _root_.Language.mem_iSup.mpr ⟨m - k, hb⟩, rfl⟩

private theorem exists_mem_kstar_mtr_iff {S L : Type*} {lts : LTS S L}
    {P : _root_.Language L} {R : S → S → Prop}
    (hstep : ∀ u v, (∃ π ∈ P, lts.MTr u π v) ↔ R u v) {u v : S} :
    (∃ π ∈ P∗, lts.MTr u π v) ↔ Relation.ReflTransGen R u v := by
  constructor
  · rintro ⟨_, ⟨B, rfl, hB⟩, hmtr⟩
    induction B generalizing u with
    | nil => exact (LTS.MTr.nil_eq _ hmtr) ▸ .refl
    | cons p ps ih =>
      obtain ⟨w, hw, hrest⟩ := (LTS.MTr.append_iff _).mp hmtr
      exact Relation.ReflTransGen.head ((hstep u w).mp ⟨p, hB p List.mem_cons_self, hw⟩)
        (ih (fun q hq => hB q (List.mem_cons_of_mem _ hq)) hrest)
  · intro hder
    induction hder using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], _root_.Language.nil_mem_kstar P, .refl⟩
    | head hR _ ih =>
      obtain ⟨π₁, hπ₁, hmtr₁⟩ := (hstep _ _).mpr hR
      obtain ⟨π₂, hπ₂, hmtr₂⟩ := ih
      exact ⟨π₁ ++ π₂, append_mem_kstar hπ₁ hπ₂, hmtr₁.comp _ hmtr₂⟩

end Helpers

/-! ### Non-terminal modes: `CD_∞(f) ⊆ L(rC, CF) = L(M, CF)` -/

namespace CDGrammarSystem

section NonTerminalModes

variable (Γ : CDGrammarSystem T)

/-- View a cooperating distributed grammar system as a context-free `LabeledGrammar` whose labels
index component `i` and rule `j : Fin (Γ.components i).card` [DassowPaunRozenberg1997, §3.3]. -/
noncomputable abbrev toLabeledGrammar : LabeledGrammar T where
  NT := Γ.NT
  initial := Γ.initial
  Label := Σ i : Fin Γ.degree, Fin (Γ.components i).card
  finiteLabel := inferInstance
  rule ℓ := toDomino ((Γ.components ℓ.1).equivFin.symm ℓ.2).val
  hasNonterminal ℓ := ⟨((Γ.components ℓ.1).equivFin.symm ℓ.2).val.input, List.mem_singleton_self _⟩

/-- Every rule of `Γ.toLabeledGrammar` is context-free. -/
theorem toLabeledGrammar_isContextFree : Γ.toLabeledGrammar.IsContextFree :=
  fun ℓ => toDomino_isContextFree ((Γ.components ℓ.1).equivFin.symm ℓ.2).val

private def compLang (i : Fin Γ.degree) : _root_.Language Γ.toLabeledGrammar.Label :=
  Set.range fun j : Fin (Γ.components i).card => [⟨i, j⟩]

private theorem isRegular_compLang (i : Fin Γ.degree) : (Γ.compLang i).IsRegular :=
  Language.IsRegular.of_finite (Set.finite_range _)

private def phaseLang (mode : DerivationMode) (i : Fin Γ.degree) :
    _root_.Language Γ.toLabeledGrammar.Label :=
  match mode with
  | .star => (Γ.compLang i)∗
  | .terminal => 0
  | .exact k => (Γ.compLang i) ^ k
  | .atMost k => ⨆ m : Fin (k + 1), (Γ.compLang i) ^ m.val
  | .atLeast k => (Γ.compLang i) ^ k * (Γ.compLang i)∗

private theorem isRegular_phaseLang (mode : DerivationMode) (i : Fin Γ.degree) :
    (Γ.phaseLang mode i).IsRegular := by
  cases mode with
  | star => exact Language.IsRegular.kstar (Γ.isRegular_compLang i)
  | terminal => exact Language.IsRegular.zero
  | exact k => exact isRegular_pow (Γ.isRegular_compLang i) k
  | atMost k => exact isRegular_iSup fun m => isRegular_pow (Γ.isRegular_compLang i) m.val
  | atLeast k =>
    exact Language.IsRegular.mul (isRegular_pow (Γ.isRegular_compLang i) k)
      (Language.IsRegular.kstar (Γ.isRegular_compLang i))

private def modeControl (mode : DerivationMode) : _root_.Language Γ.toLabeledGrammar.Label :=
  (⨆ i : Fin Γ.degree, Γ.phaseLang mode i)∗

private theorem exists_mem_compLang_pow_mtr_iff (i : Fin Γ.degree)
    {u v : List (Symbol T Γ.NT)} {m : ℕ} :
    (∃ π ∈ (Γ.compLang i) ^ m, Γ.toLabeledGrammar.lts.MTr u π v) ↔
      Relation.RelatesInSteps (Γ.component i).Produces u v m := by
  induction m generalizing u with
  | zero =>
    simp only [pow_zero, _root_.Language.mem_one, exists_eq_left, LTS.MTr.nil_iff,
      Relation.RelatesInSteps.zero_iff]
  | succ m ih =>
    rw [pow_succ', Relation.RelatesInSteps.succ'_iff]
    constructor
    · rintro ⟨π, hπ, hmtr⟩
      obtain ⟨a, ⟨j, rfl⟩, b, hb, rfl⟩ := _root_.Language.mem_mul.mp hπ
      obtain ⟨w, htr, hrest⟩ := LTS.MTr.cons_iff.mp hmtr
      rw [LabeledGrammar.lts_tr_iff] at htr
      let r := (Γ.components i).equivFin.symm j
      exact ⟨w, ⟨r.val, r.property, (toDomino_rewrites_iff _).mp htr⟩,
        ih.mp ⟨b, hb, hrest⟩⟩
    · rintro ⟨w, ⟨r, hr, hrew⟩, hsteps⟩
      obtain ⟨b, hb, hrest⟩ := ih.mpr hsteps
      let j := (Γ.components i).equivFin ⟨r, hr⟩
      refine ⟨⟨i, j⟩ :: b,
        _root_.Language.append_mem_mul (l := Γ.compLang i) (a := [⟨i, j⟩]) ⟨j, rfl⟩ hb,
        .stepL ?_ hrest⟩
      rw [LabeledGrammar.lts_tr_iff]
      simpa [toLabeledGrammar, j] using (toDomino_rewrites_iff r).mpr hrew

private theorem exists_mem_phaseLang_mtr_iff {mode : DerivationMode} (hmode : mode ≠ .terminal)
    (i : Fin Γ.degree) {u v : List (Symbol T Γ.NT)} :
    (∃ π ∈ Γ.phaseLang mode i, Γ.toLabeledGrammar.lts.MTr u π v) ↔ Γ.PhaseStep mode i u v := by
  cases mode with
  | star =>
    simp only [phaseLang, _root_.Language.kstar_eq_iSup_pow, _root_.Language.mem_iSup]
    exact ⟨fun ⟨π, ⟨m, hm⟩, hmtr⟩ =>
        ((Γ.exists_mem_compLang_pow_mtr_iff i).mp ⟨π, hm, hmtr⟩).reflTransGen,
      fun hder => let ⟨m, hm⟩ := hder.relatesInSteps
        let ⟨π, hπ, hmtr⟩ := (Γ.exists_mem_compLang_pow_mtr_iff i).mpr hm
        ⟨π, ⟨m, hπ⟩, hmtr⟩⟩
  | terminal => exact (hmode rfl).elim
  | exact k => exact Γ.exists_mem_compLang_pow_mtr_iff i
  | atMost k =>
    simp only [phaseLang, _root_.Language.mem_iSup]
    exact ⟨fun ⟨π, ⟨m, hm⟩, hmtr⟩ => ⟨m.val, Nat.lt_succ_iff.mp m.isLt,
        (Γ.exists_mem_compLang_pow_mtr_iff i).mp ⟨π, hm, hmtr⟩⟩,
      fun ⟨m, hmk, hm⟩ => let ⟨π, hπ, hmtr⟩ := (Γ.exists_mem_compLang_pow_mtr_iff i).mpr hm
        ⟨π, ⟨⟨m, Nat.lt_succ_of_le hmk⟩, hπ⟩, hmtr⟩⟩
  | atLeast k =>
    simp only [phaseLang, mem_pow_mul_kstar_iff]
    exact ⟨fun ⟨π, ⟨m, hkm, hm⟩, hmtr⟩ =>
        ⟨m, hkm, (Γ.exists_mem_compLang_pow_mtr_iff i).mp ⟨π, hm, hmtr⟩⟩,
      fun ⟨m, hkm, hm⟩ => let ⟨π, hπ, hmtr⟩ := (Γ.exists_mem_compLang_pow_mtr_iff i).mpr hm
        ⟨π, ⟨m, hkm, hπ⟩, hmtr⟩⟩

/-- Every non-terminal-mode language of a `CD` grammar system is regularly controlled context-free
without appearance checking [DassowPaunRozenberg1997, §3.3]. -/
theorem isRegularControlledCF_language {mode : DerivationMode} (hmode : mode ≠ .terminal) :
    IsRegularControlledCF (Γ.language mode) := by
  refine ⟨⟨Γ.toLabeledGrammar, Γ.modeControl mode,
      Language.IsRegular.kstar (isRegular_iSup (Γ.isRegular_phaseLang mode)), ∅⟩,
    Γ.toLabeledGrammar_isContextFree, rfl, ?_⟩
  ext w
  change (∃ π ∈ Γ.modeControl mode,
      Γ.toLabeledGrammar.lts.MTr [.nonterminal Γ.initial] π (w.map Symbol.terminal)) ↔
    Γ.Derives mode [.nonterminal Γ.initial] (w.map Symbol.terminal)
  exact exists_mem_kstar_mtr_iff fun u v => by
    simp only [_root_.Language.mem_iSup, Step]
    exact ⟨fun ⟨π, ⟨i, hi⟩, hmtr⟩ =>
        ⟨i, (Γ.exists_mem_phaseLang_mtr_iff hmode i).mp ⟨π, hi, hmtr⟩⟩,
      fun ⟨i, hi⟩ => let ⟨π, hπ, hmtr⟩ := (Γ.exists_mem_phaseLang_mtr_iff hmode i).mpr hi
        ⟨π, ⟨i, hπ⟩, hmtr⟩⟩

/-- Every non-terminal-mode language of a `CD` grammar system is a context-free matrix language
without appearance checking [DassowPaunRozenberg1997, §3.3]. -/
theorem isMatrixCF_language {mode : DerivationMode} (hmode : mode ≠ .terminal) :
    IsMatrixCF (Γ.language mode) :=
  isRegularControlledCF_iff_isMatrixCF.mp (Γ.isRegularControlledCF_language hmode)

end NonTerminalModes

/-! ### Terminal mode: `CD_∞(t) ⊆ L(rC, CF, ac) = L(M, CF, ac)` and `ET0L ⊆ L(M, CF, ac)` -/

section TerminalMode

variable (Γ : CDGrammarSystem T)

private abbrev TermLabel : Type :=
  Bool × Σ i : Fin Γ.degree, Fin (Γ.components i).card

private noncomputable abbrev termRuleOf (ℓ : Γ.TermLabel) : ContextFreeRule T Γ.NT :=
  ((Γ.components ℓ.2.1).equivFin.symm ℓ.2.2).val

private noncomputable def termRule (ℓ : Γ.TermLabel) : Domino (Symbol T (Option Γ.NT)) :=
  if ℓ.1 then
    ⟨[.nonterminal (some (Γ.termRuleOf ℓ).input)], [.nonterminal none]⟩
  else
    (toDomino (Γ.termRuleOf ℓ)).map (mapNT some)

private theorem termRule_top (ℓ : Γ.TermLabel) :
    (Γ.termRule ℓ).top = [.nonterminal (some (Γ.termRuleOf ℓ).input)] := by
  rcases ℓ with ⟨b, i, j⟩
  cases b <;> rfl

private def termCompLang (i : Fin Γ.degree) : _root_.Language Γ.TermLabel :=
  Set.range fun j : Fin (Γ.components i).card => [(false, ⟨i, j⟩)]

private def checkWord (i : Fin Γ.degree) : List Γ.TermLabel :=
  (List.finRange (Γ.components i).card).map fun j => (true, ⟨i, j⟩)

private def termControl : _root_.Language Γ.TermLabel :=
  (⨆ i : Fin Γ.degree, (Γ.termCompLang i)∗ * {Γ.checkWord i})∗

/-- Translate a `CD` grammar system in `t`-mode into an equivalent context-free regularly
controlled grammar with appearance checking [DassowPaunRozenberg1997, §3.3]: nonterminals lift to
`Option Γ.NT` with `none` as a dead trap, and each phase ends with an appearance-checked trap block
enumerating every rule of the active component. -/
noncomputable def toTerminalRegularControlled : RegularControlledGrammar T where
  grammar := {
    NT := Option Γ.NT
    initial := some Γ.initial
    Label := Γ.TermLabel
    finiteLabel := inferInstance
    rule := Γ.termRule
    hasNonterminal ℓ := ⟨some (Γ.termRuleOf ℓ).input,
      (Γ.termRule_top ℓ).symm ▸ List.mem_singleton_self _⟩
  }
  control := Γ.termControl
  isRegular_control :=
    Language.IsRegular.kstar (isRegular_iSup fun _ =>
      Language.IsRegular.mul
        (Language.IsRegular.kstar (Language.IsRegular.of_finite (Set.finite_range _)))
        (Language.IsRegular.singleton _))
  ac := {ℓ | ℓ.1 = true}

/-- Every rule of `Γ.toTerminalRegularControlled` is context-free. -/
theorem toTerminalRegularControlled_isContextFree : Γ.toTerminalRegularControlled.IsContextFree :=
  fun ℓ => ⟨some (Γ.termRuleOf ℓ).input, Γ.termRule_top ℓ⟩

private noncomputable abbrev termLTS : LTS (List (Symbol T (Option Γ.NT))) Γ.TermLabel :=
  Γ.toTerminalRegularControlled.grammar.acLTS Γ.toTerminalRegularControlled.ac

private theorem notMem_trap_mapNT (u : List (Symbol T Γ.NT)) :
    Symbol.nonterminal (none : Option Γ.NT) ∉ u.map (mapNT some) := by
  intro h
  obtain ⟨s, -, hs⟩ := List.mem_map.mp h
  cases s <;> cases hs

private theorem term_trap_preserved {x y : List (Symbol T (Option Γ.NT))} {π : List Γ.TermLabel}
    (hmtr : Γ.termLTS.MTr x π y) (hx : Symbol.nonterminal none ∈ x) :
    Symbol.nonterminal none ∈ y :=
  LTS.mtrInv_of_trInv (fun _ ℓ _ htr hmem => by
    rcases htr with hrew | ⟨-, -, rfl⟩
    · exact hrew.mem_of_notMem_top (by simp [toTerminalRegularControlled, Γ.termRule_top]) hmem
    · exact hmem) x π y hmtr hx

private theorem exists_mem_termCompLang_mtr_iff (i : Fin Γ.degree)
    {u : List (Symbol T Γ.NT)} {y : List (Symbol T (Option Γ.NT))} :
    (∃ π ∈ (Γ.termCompLang i)∗, Γ.termLTS.MTr (u.map (mapNT some)) π y) ↔
      ∃ v, (Γ.component i).Derives u v ∧ y = v.map (mapNT some) := by
  have hinj := mapNT_injective (T := T) (Option.some_injective (α := Γ.NT))
  constructor
  · rintro ⟨_, ⟨B, rfl, hB⟩, hmtr⟩
    induction B generalizing u with
    | nil => exact ⟨u, .refl _, (LTS.MTr.nil_eq _ hmtr).symm⟩
    | cons p ps ih =>
      obtain ⟨j, rfl⟩ := hB p List.mem_cons_self
      obtain ⟨z, htr, hrest⟩ := LTS.MTr.cons_iff.mp hmtr
      rcases htr with hrew | ⟨hf, -⟩
      · obtain ⟨u₁, hu₁, rfl⟩ := (Domino.rewrites_map_iff hinj).mp hrew
        obtain ⟨v, hv, rfl⟩ := ih (fun q hq => hB q (List.mem_cons_of_mem _ hq)) hrest
        let r := (Γ.components i).equivFin.symm j
        exact ⟨v, Relation.ReflTransGen.head
          ⟨r.val, r.property, (toDomino_rewrites_iff _).mp hu₁⟩ hv, rfl⟩
      · cases hf
  · rintro ⟨v, hder, rfl⟩
    induction hder using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], _root_.Language.nil_mem_kstar _, .refl⟩
    | head hp _ ih =>
      obtain ⟨r, hr, hrew⟩ := hp
      obtain ⟨π, hπ, hmtr⟩ := ih
      let j := (Γ.components i).equivFin ⟨r, hr⟩
      refine ⟨(false, ⟨i, j⟩) :: π,
        append_mem_kstar (L := Γ.termCompLang i) (a := [(false, ⟨i, j⟩)]) ⟨j, rfl⟩ hπ,
        .stepL (Or.inl ?_) hmtr⟩
      simpa [toTerminalRegularControlled, termRule, termRuleOf, j] using
        ((toDomino_rewrites_iff r).mpr hrew).map (mapNT some)

private theorem checkList_mtr_iff {cs : List Γ.TermLabel} (hcs : ∀ ℓ ∈ cs, ℓ.1 = true)
    {u : List (Symbol T Γ.NT)} {y : List (Symbol T (Option Γ.NT))}
    (hno : Symbol.nonterminal none ∉ y) :
    Γ.termLTS.MTr (u.map (mapNT some)) cs y ↔
      y = u.map (mapNT some) ∧ ∀ ℓ ∈ cs, Symbol.nonterminal (Γ.termRuleOf ℓ).input ∉ u := by
  have hinj := mapNT_injective (T := T) (Option.some_injective (α := Γ.NT))
  induction cs with
  | nil => simp [LTS.MTr.nil_iff, eq_comm]
  | cons ℓ cs ih =>
    have hℓ : ℓ.1 = true := hcs ℓ List.mem_cons_self
    have htail : ∀ ℓ' ∈ cs, ℓ'.1 = true := fun ℓ' hℓ' => hcs ℓ' (List.mem_cons_of_mem _ hℓ')
    have hinf : (Γ.termRule ℓ).top.IsInfix (u.map (mapNT some)) ↔
        Symbol.nonterminal (Γ.termRuleOf ℓ).input ∈ u := by
      have htop : (Γ.termRule ℓ).top = ((toDomino (Γ.termRuleOf ℓ)).map (mapNT some)).top :=
        Γ.termRule_top ℓ
      rw [htop, Domino.isInfix_map_iff hinj, toDomino_top, List.singleton_infix_iff]
    constructor
    · intro hmtr
      obtain ⟨z, htr, hrest⟩ := LTS.MTr.cons_iff.mp hmtr
      rcases htr with ⟨p, s, -, rfl⟩ | ⟨-, hni, rfl⟩
      · have hbot : (Γ.toTerminalRegularControlled.grammar.rule ℓ).bottom =
            [.nonterminal none] := by
          simp [toTerminalRegularControlled, termRule, hℓ]
        have htrap : Symbol.nonterminal (none : Option Γ.NT) ∈
            p ++ (Γ.toTerminalRegularControlled.grammar.rule ℓ).bottom ++ s :=
          hbot ▸ List.mem_append_left s (List.mem_append_right p List.mem_cons_self)
        exact (hno (Γ.term_trap_preserved hrest htrap)).elim
      · obtain ⟨rfl, hrest'⟩ := (ih htail).mp hrest
        exact ⟨rfl, fun ℓ' hℓ' =>
          (List.mem_cons.mp hℓ').elim (fun heq hu => hni (hinf.mpr (heq ▸ hu))) (hrest' ℓ')⟩
    · rintro ⟨rfl, hall⟩
      exact .stepL (Or.inr ⟨hℓ, fun hi => hall ℓ List.mem_cons_self (hinf.mp hi), rfl⟩)
        ((ih htail).mpr ⟨rfl, fun ℓ' hℓ' => hall ℓ' (List.mem_cons_of_mem _ hℓ')⟩)

private theorem checkWord_mtr_iff (i : Fin Γ.degree)
    {u : List (Symbol T Γ.NT)} {y : List (Symbol T (Option Γ.NT))}
    (hno : Symbol.nonterminal none ∉ y) :
    Γ.termLTS.MTr (u.map (mapNT some)) (Γ.checkWord i) y ↔
      y = u.map (mapNT some) ∧ Relation.Normal (Γ.component i).Produces u := by
  have hcs : ∀ ℓ ∈ Γ.checkWord i, ℓ.1 = true := fun _ hℓ =>
    let ⟨_, _, heq⟩ := List.mem_map.mp hℓ
    heq ▸ rfl
  rw [Γ.checkList_mtr_iff hcs hno, Γ.normal_component_produces_iff]
  refine and_congr_right fun _ => ⟨fun h r hr => ?_, fun h ℓ hℓ => ?_⟩
  · let j := (Γ.components i).equivFin ⟨r, hr⟩
    simpa [termRuleOf, j] using h (true, ⟨i, j⟩) (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hℓ
    exact h _ ((Γ.components i).equivFin.symm j).property

private theorem termControl_mtr_iff {u : List (Symbol T Γ.NT)}
    {y : List (Symbol T (Option Γ.NT))} (hno : Symbol.nonterminal none ∉ y) :
    (∃ π ∈ Γ.termControl, Γ.termLTS.MTr (u.map (mapNT some)) π y) ↔
      ∃ v, Γ.Derives .terminal u v ∧ y = v.map (mapNT some) := by
  constructor
  · rintro ⟨_, ⟨B, rfl, hB⟩, hmtr⟩
    induction B generalizing u with
    | nil => exact ⟨u, .refl, (LTS.MTr.nil_eq _ hmtr).symm⟩
    | cons p ps ih =>
      obtain ⟨i, hi⟩ := _root_.Language.mem_iSup.mp (hB p List.mem_cons_self)
      obtain ⟨p₁, hp₁, _, rfl, rfl⟩ := _root_.Language.mem_mul.mp hi
      obtain ⟨z₂, hp_mtr, hrest⟩ := (LTS.MTr.append_iff _).mp hmtr
      obtain ⟨z₁, hmtr₁, hmtr₂⟩ := (LTS.MTr.append_iff _).mp hp_mtr
      obtain ⟨u₁, hu₁, rfl⟩ := (Γ.exists_mem_termCompLang_mtr_iff i).mp ⟨p₁, hp₁, hmtr₁⟩
      obtain ⟨rfl, hnorm⟩ := (Γ.checkWord_mtr_iff i fun h =>
        hno (Γ.term_trap_preserved hrest h)).mp hmtr₂
      obtain ⟨v, hv, rfl⟩ := ih (fun q hq => hB q (List.mem_cons_of_mem _ hq)) hrest
      exact ⟨v, Relation.ReflTransGen.head ⟨i, hu₁, hnorm⟩ hv, rfl⟩
  · rintro ⟨v, hder, rfl⟩
    induction hder using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], _root_.Language.nil_mem_kstar _, .refl⟩
    | head hstep _ ih =>
      obtain ⟨i, hcomp, hnorm⟩ := hstep
      obtain ⟨π₁, hπ₁, hmtr₁⟩ := (Γ.exists_mem_termCompLang_mtr_iff i).mpr ⟨_, hcomp, rfl⟩
      have hmtr₂ := (Γ.checkWord_mtr_iff i (Γ.notMem_trap_mapNT _)).mpr ⟨rfl, hnorm⟩
      obtain ⟨π₂, hπ₂, hmtr₃⟩ := ih
      exact ⟨(π₁ ++ Γ.checkWord i) ++ π₂,
        append_mem_kstar
          (_root_.Language.mem_iSup.mpr ⟨i, _root_.Language.append_mem_mul hπ₁ rfl⟩) hπ₂,
        (hmtr₁.comp _ hmtr₂).comp _ hmtr₃⟩

/-- `toTerminalRegularControlled` generates the `t`-mode language of `Γ`
[DassowPaunRozenberg1997, §3.3]. -/
@[simp] theorem toTerminalRegularControlled_language :
    Γ.toTerminalRegularControlled.language = Γ.language .terminal := by
  ext w
  rw [CDGrammarSystem.mem_language_iff]
  change (∃ π ∈ Γ.termControl,
    Γ.termLTS.MTr ([.nonterminal Γ.initial].map (mapNT some)) π (w.map Symbol.terminal)) ↔ _
  rw [Γ.termControl_mtr_iff (by simp)]
  have hinj := mapNT_injective (T := T) (Option.some_injective (α := Γ.NT))
  exact ⟨fun ⟨v, hv, hmap⟩ =>
      (List.map_injective_iff.mpr hinj ((map_mapNT_terminal some w).trans hmap)).symm ▸ hv,
    fun hw => ⟨w.map Symbol.terminal, hw, (map_mapNT_terminal some w).symm⟩⟩

/-- Every `t`-mode `CD` language is regularly controlled context-free with appearance checking
[DassowPaunRozenberg1997, §3.3]. -/
theorem isRegularControlledCFAC_language_terminal :
    IsRegularControlledCFAC (Γ.language .terminal) :=
  ⟨Γ.toTerminalRegularControlled, Γ.toTerminalRegularControlled_isContextFree,
    Γ.toTerminalRegularControlled_language⟩

/-- Every `t`-mode `CD` language is a context-free matrix language with appearance checking
[DassowPaunRozenberg1997, §3.3]. -/
theorem isMatrixCFAC_language_terminal : IsMatrixCFAC (Γ.language .terminal) :=
  isRegularControlledCFAC_iff_isMatrixCFAC.mp Γ.isRegularControlledCFAC_language_terminal

end TerminalMode

end CDGrammarSystem

/-! ### Language-class inclusions and `ET0L ⊆ L(M, CF, ac)` -/

/-- For every non-terminal mode `mode` and degree `n`, `CD_n(mode) ⊆ L(M, CF)`
[DassowPaunRozenberg1997, §3.3]. -/
theorem cdLanguageClass_subset_isMatrixCF {n : ℕ} {mode : DerivationMode}
    (hmode : mode ≠ .terminal) :
    CDLanguageClass T n mode ⊆ { L : _root_.Language T | IsMatrixCF L } := by
  rintro L ⟨Γ, -, rfl⟩
  exact Γ.isMatrixCF_language hmode

/-- For every non-terminal mode `mode`, `CD_∞(mode) ⊆ L(M, CF)` [DassowPaunRozenberg1997, §3.3]. -/
theorem cdLanguageClassInf_subset_isMatrixCF {mode : DerivationMode}
    (hmode : mode ≠ .terminal) :
    CDLanguageClassInf T mode ⊆ { L : _root_.Language T | IsMatrixCF L } := by
  rintro L ⟨Γ, rfl⟩
  exact Γ.isMatrixCF_language hmode

/-- In `t`-mode, `CD_∞(t) ⊆ L(M, CF, ac)` [DassowPaunRozenberg1997, §3.3]. -/
theorem cdLanguageClassInf_terminal_subset_isMatrixCFAC :
    CDLanguageClassInf T .terminal ⊆ { L : _root_.Language T | IsMatrixCFAC L } := by
  rintro L ⟨Γ, rfl⟩
  exact Γ.isMatrixCFAC_language_terminal

/-- Every `ET0L` language is a context-free matrix language with appearance checking
(`ET0L ⊆ L(M, CF, ac)`, [DassowPaunRozenberg1997, §3.3]). -/
theorem Language.IsET0L.isMatrixCFAC {L : _root_.Language T} (hL : Language.IsET0L L) :
    IsMatrixCFAC L :=
  cdLanguageClassInf_terminal_subset_isMatrixCFAC
    (cdLanguageClassInf_terminal_eq_isET0L.symm ▸ hL)

/-! ### Sanity checks -/

private abbrev twoStepCD : CDGrammarSystem Unit where
  NT := Bool
  initial := false
  degree := 2
  components i :=
    if i.val = 0 then {⟨false, [.nonterminal true]⟩} else {⟨true, [.terminal ()]⟩}

private example : [()] ∈ twoStepCD.toTerminalRegularControlled.language := by
  rw [twoStepCD.toTerminalRegularControlled_language, CDGrammarSystem.mem_language_iff]
  refine (Relation.ReflTransGen.single ⟨(0 : Fin 2),
    ContextFreeGrammar.Produces.single
      ⟨⟨false, [.nonterminal true]⟩, by simp [twoStepCD], .input_output⟩,
    (twoStepCD.normal_component_produces_iff (0 : Fin 2) _).mpr (by simp [twoStepCD])⟩).tail ?_
  exact ⟨(1 : Fin 2),
    ContextFreeGrammar.Produces.single
      ⟨⟨true, [.terminal ()]⟩, by simp [twoStepCD], .input_output⟩,
    (twoStepCD.normal_component_produces_iff (1 : Fin 2) _).mpr (by simp [twoStepCD])⟩

private example : ([] : List Unit) ∉
    (⟨Unit, (), 0, Fin.elim0⟩ : CDGrammarSystem Unit).toTerminalRegularControlled.language := by
  rw [CDGrammarSystem.toTerminalRegularControlled_language, CDGrammarSystem.mem_language_iff]
  intro h
  cases h using Relation.ReflTransGen.head_induction_on with
  | head hstep =>
    obtain ⟨i, -⟩ := hstep
    exact Fin.elim0 i

end Cslib
