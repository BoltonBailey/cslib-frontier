/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Dyck
public import Cslib.Computability.Languages.LanguageHom
public import Cslib.Computability.Languages.RegularLanguage
import CslibFrontier.Computability.Languages.ContextFreeLanguage
import CslibFrontier.Computability.Languages.RegularLanguage
import CslibFrontier.Foundations.Computability.ContextFreeGrammar

/-!
# The Chomsky–Schützenberger representation theorem

Every context-free language is a morphic image of the intersection of a Dyck language over a
finite bracket alphabet with a regular language, and conversely every such image is context-free
[Autebert, Berstel and Boasson, Section 4.2, Theorem 4.2][AutebertBerstelBoasson1997].

## Source-to-Lean mapping

In [Autebert, Berstel and Boasson, Section 4.2, Theorem 4.2][AutebertBerstelBoasson1997] (author
chapter copy `1997CFLPDA.pdf`, §4.2, pp. 26–27), the alphabet `A` is assumed finite, `T` is a
finite alphabet with paired copy `T̄`, `D_T^*` is the Dyck language over `T ∪ T̄`, `K` is a rational
(regular) language over `(T ∪ T̄)^*`, and `φ : (T ∪ T̄)^* → A^*` is a word morphism.

In Lean:
* The target alphabet `Symbol : Type*` is arbitrary (possibly infinite or empty), generalizing the
  source's finite alphabet because any `ContextFreeGrammar Symbol` mentions only finitely many
  terminals in its finite rule set.
* The bracket alphabet `B : Type` with `[Finite B]` plays the role of `T`, with `DyckSymbol B`
  modeling `T ∪ T̄` and `dyckLanguage B` modeling `D_T^*`.
* Regularity is `Language.IsRegular`, word morphisms are `Language.Hom (DyckSymbol B) Symbol`,
  and morphic images are `Language.image φ`.

## Proof overview

* **Converse (`←`)**: For finite `B`, `dyckLanguage B` is context-free
  (`isContextFree_dyckLanguage`), its intersection with any regular language `K` is context-free
  (`IsContextFree.inf_isRegular`), and the image under any `Language.Hom` (including erasing
  homomorphisms) is context-free (`IsContextFree.image`).
* **Forward (`→`)**: Rather than passing through Greibach normal form as in the Handbook text,
  we encode leftmost top-down derivations of an arbitrary `ContextFreeGrammar` directly on the
  single-stack `dyckMPDA` semantics. The finite bracket alphabet indexes the finitely many grammar
  symbols appearing in the start symbol and rules. The regular language `K` starts with the opening
  bracket of the start nonterminal followed by a Kleene star of finite blocks: each terminal `a`
  contributes `[closing a]` (emitting `a` under `φ`), and each rule `A → s₁ … sₖ` (including
  `ε`-productions `A → ε`) contributes `closing A :: [opening sₖ, …, opening s₁]` (erased under
  `φ`). Because every block begins with a closing bracket, `dyckMPDA` cannot continue past an empty
  stack, and valid bracket words in `K` correspond exactly to terminal derivations of the grammar.

## Main results

* `Cslib.Language.isContextFree_iff_exists_dyckLanguage_inf_isRegular`: **Chomsky–Schützenberger
  representation theorem** [Autebert, Berstel and Boasson, Section 4.2, Theorem 4.2]
  [AutebertBerstelBoasson1997].

## References

* [J.-M. Autebert, J. Berstel and L. Boasson, *Context-Free Languages and Pushdown Automata*]
  [AutebertBerstelBoasson1997]
-/

public section

namespace Cslib.Language

open Automata Acceptor
open scoped Computability

/-! ### Single-stack run helpers on `dyckMPDA` -/

section DyckStackHelpers

variable {α : Type*}

private theorem dyckMPDA_mTr_opening {σ τ : List α} {a : α} {w : List (DyckSymbol α)} :
    (dyckMPDA α).configLTS.MTr ⟨(), .single σ⟩ (DyckSymbol.toOpTrace (.opening a :: w))
      ⟨(), .single τ⟩ ↔
    (dyckMPDA α).configLTS.MTr ⟨(), .single (a :: σ)⟩ (DyckSymbol.toOpTrace w) ⟨(), .single τ⟩ := by
  simp only [DyckSymbol.toOpTrace_cons, LTS.MTr.cons_iff, MPDA.configLTS_tr, dyckMPDA,
    DyckSymbol.toStackOp, MPDA.Op.apply_push_single, true_and]
  exact ⟨fun ⟨⟨⟨⟩, _⟩, h, hr⟩ => h ▸ hr, fun hr => ⟨_, rfl, hr⟩⟩

private theorem dyckMPDA_mTr_closing {σ τ : List α} {a : α} {w : List (DyckSymbol α)} :
    (dyckMPDA α).configLTS.MTr ⟨(), .single σ⟩ (DyckSymbol.toOpTrace (.closing a :: w))
      ⟨(), .single τ⟩ ↔
    ∃ σ', σ = a :: σ' ∧
      (dyckMPDA α).configLTS.MTr ⟨(), .single σ'⟩ (DyckSymbol.toOpTrace w) ⟨(), .single τ⟩ := by
  simp only [DyckSymbol.toOpTrace_cons, LTS.MTr.cons_iff, MPDA.configLTS_tr, dyckMPDA,
    DyckSymbol.toStackOp, MPDA.Op.apply_pop_single, true_and]
  exact ⟨fun ⟨⟨⟨⟩, _⟩, ⟨σ', hσ, h⟩, hr⟩ => ⟨σ', hσ, h ▸ hr⟩,
    fun ⟨σ', hσ, hr⟩ => ⟨_, ⟨σ', hσ, rfl⟩, hr⟩⟩

private theorem dyckMPDA_mTr_map_opening {σ τ : List α} {xs : List α}
    {w : List (DyckSymbol α)} :
    (dyckMPDA α).configLTS.MTr ⟨(), .single σ⟩
      (DyckSymbol.toOpTrace (xs.map .opening ++ w)) ⟨(), .single τ⟩ ↔
    (dyckMPDA α).configLTS.MTr ⟨(), .single (xs.reverse ++ σ)⟩
      (DyckSymbol.toOpTrace w) ⟨(), .single τ⟩ := by
  induction xs generalizing σ with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.cons_append, dyckMPDA_mTr_opening, ih, List.reverse_cons,
      List.append_assoc, List.singleton_append]

end DyckStackHelpers

/-! ### Forward direction: top-down stack encoding of a context-free grammar -/

section Forward

variable {Symbol : Type*}

open Classical in
private noncomputable def usedSymbols (g : ContextFreeGrammar Symbol) :
    Finset (_root_.Symbol Symbol g.NT) :=
  insert (.nonterminal g.initial)
    (g.rules.biUnion fun r => insert (.nonterminal r.input) r.output.toFinset)

open Classical in
private theorem mem_usedSymbols_initial (g : ContextFreeGrammar Symbol) :
    _root_.Symbol.nonterminal g.initial ∈ usedSymbols g :=
  Finset.mem_insert_self _ _

open Classical in
private theorem mem_usedSymbols_input {g : ContextFreeGrammar Symbol}
    {r : ContextFreeRule Symbol g.NT} (hr : r ∈ g.rules) :
    _root_.Symbol.nonterminal r.input ∈ usedSymbols g :=
  Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_self _ _⟩)

open Classical in
private theorem mem_usedSymbols_output {g : ContextFreeGrammar Symbol}
    {r : ContextFreeRule Symbol g.NT} (hr : r ∈ g.rules)
    {s : _root_.Symbol Symbol g.NT} (hs : s ∈ r.output) :
    s ∈ usedSymbols g :=
  Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_of_mem (List.mem_toFinset.mpr hs)⟩)

private noncomputable abbrev BracketIdx (g : ContextFreeGrammar Symbol) : Type :=
  Fin (usedSymbols g).card

private noncomputable def bracketEquiv (g : ContextFreeGrammar Symbol) :
    {s : _root_.Symbol Symbol g.NT // s ∈ usedSymbols g} ≃ BracketIdx g :=
  (usedSymbols g).equivFin

private noncomputable def decodeSym (g : ContextFreeGrammar Symbol) (b : BracketIdx g) :
    _root_.Symbol Symbol g.NT :=
  ((bracketEquiv g).symm b).val

private noncomputable def encodeSym (g : ContextFreeGrammar Symbol)
    (s : _root_.Symbol Symbol g.NT) (hs : s ∈ usedSymbols g) : BracketIdx g :=
  bracketEquiv g ⟨s, hs⟩

private theorem decodeSym_encodeSym (g : ContextFreeGrammar Symbol)
    (s : _root_.Symbol Symbol g.NT) (hs : s ∈ usedSymbols g) :
    decodeSym g (encodeSym g s hs) = s := by
  simp [decodeSym, encodeSym]

private noncomputable def csHom (g : ContextFreeGrammar Symbol) :
    _root_.Language.Hom (DyckSymbol (BracketIdx g)) Symbol :=
  _root_.Language.Hom.lift fun
    | .opening _ => []
    | .closing b =>
      match decodeSym g b with
      | .terminal a => [a]
      | .nonterminal _ => []

private theorem csHom_cons_opening (g : ContextFreeGrammar Symbol) (b : BracketIdx g)
    (w : List (DyckSymbol (BracketIdx g))) :
    csHom g (.opening b :: w) = csHom g w := by
  simp [csHom, _root_.Language.Hom.lift_eq_flatMap]

private noncomputable def encodeOutput (g : ContextFreeGrammar Symbol)
    (r : ContextFreeRule Symbol g.NT) (hr : r ∈ g.rules) : List (BracketIdx g) :=
  r.output.attach.map fun ⟨s, hs⟩ => encodeSym g s (mem_usedSymbols_output hr hs)

private theorem map_decodeSym_encodeOutput (g : ContextFreeGrammar Symbol)
    (r : ContextFreeRule Symbol g.NT) (hr : r ∈ g.rules) :
    (encodeOutput g r hr).map (decodeSym g) = r.output := by
  simp [encodeOutput, Function.comp_def, decodeSym_encodeSym]

private noncomputable def ruleBlock (g : ContextFreeGrammar Symbol)
    (r : ContextFreeRule Symbol g.NT) (hr : r ∈ g.rules) :
    List (DyckSymbol (BracketIdx g)) :=
  .closing (encodeSym g (.nonterminal r.input) (mem_usedSymbols_input hr)) ::
    (encodeOutput g r hr).reverse.map .opening

private theorem csHom_ruleBlock (g : ContextFreeGrammar Symbol)
    (r : ContextFreeRule Symbol g.NT) (hr : r ∈ g.rules) :
    csHom g (ruleBlock g r hr) = [] := by
  simp [csHom, ruleBlock, _root_.Language.Hom.lift_eq_flatMap, decodeSym_encodeSym]

open Classical in
private noncomputable def csBlocks (g : ContextFreeGrammar Symbol) :
    Finset (List (DyckSymbol (BracketIdx g))) :=
  ((Finset.univ.filter fun b : BracketIdx g => ∃ a, decodeSym g b = .terminal a).image
      fun b => [.closing b]) ∪
  (g.rules.attach.image fun ⟨r, hr⟩ => ruleBlock g r hr)

private theorem mem_csBlocks {g : ContextFreeGrammar Symbol}
    {b : List (DyckSymbol (BracketIdx g))} :
    b ∈ csBlocks g ↔
      (∃ x : BracketIdx g, (∃ a, decodeSym g x = .terminal a) ∧ b = [.closing x]) ∨
      (∃ (r : ContextFreeRule Symbol g.NT) (hr : r ∈ g.rules), b = ruleBlock g r hr) := by
  classical
  simp only [csBlocks, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_attach, Subtype.exists, eq_comm]

private noncomputable abbrev csBlocksLang (g : ContextFreeGrammar Symbol) :
    _root_.Language (DyckSymbol (BracketIdx g)) :=
  (csBlocks g : Set (List (DyckSymbol (BracketIdx g))))

private noncomputable def csRegLang (g : ContextFreeGrammar Symbol) :
    _root_.Language (DyckSymbol (BracketIdx g)) :=
  {[.opening (encodeSym g (.nonterminal g.initial) (mem_usedSymbols_initial g))]} *
    (csBlocksLang g)∗

private theorem dyckMPDA_mTr_ruleBlock {g : ContextFreeGrammar Symbol}
    {r : ContextFreeRule Symbol g.NT} {hr : r ∈ g.rules}
    {σ τ : List (BracketIdx g)} {w : List (DyckSymbol (BracketIdx g))} :
    (dyckMPDA (BracketIdx g)).configLTS.MTr ⟨(), .single σ⟩
      (DyckSymbol.toOpTrace (ruleBlock g r hr ++ w)) ⟨(), .single τ⟩ ↔
    ∃ σ', σ = encodeSym g (.nonterminal r.input) (mem_usedSymbols_input hr) :: σ' ∧
      (dyckMPDA (BracketIdx g)).configLTS.MTr ⟨(), .single (encodeOutput g r hr ++ σ')⟩
        (DyckSymbol.toOpTrace w) ⟨(), .single τ⟩ := by
  rw [ruleBlock, List.cons_append, dyckMPDA_mTr_closing]
  simp only [dyckMPDA_mTr_map_opening, List.reverse_reverse]

private theorem derives_of_blocks_run {g : ContextFreeGrammar Symbol}
    {bs : List (List (DyckSymbol (BracketIdx g)))}
    (hbs : ∀ b ∈ bs, b ∈ csBlocks g) {σ : List (BracketIdx g)}
    (hrun : (dyckMPDA (BracketIdx g)).configLTS.MTr ⟨(), .single σ⟩
      (DyckSymbol.toOpTrace bs.flatten) ⟨(), .single []⟩) :
    g.Derives (σ.map (decodeSym g)) ((csHom g bs.flatten).map .terminal) := by
  induction bs generalizing σ with
  | nil =>
    obtain rfl : σ = [] :=
      MPDA.Stacks.eq_single_iff.mp (congrArg MPDA.Config.contents (LTS.MTr.nil_eq _ hrun))
    exact .refl []
  | cons b bs ih =>
    obtain ⟨hb, hbs'⟩ := List.forall_mem_cons.mp hbs
    rcases mem_csBlocks.mp hb with ⟨x, ⟨a, hxa⟩, rfl⟩ | ⟨r, hr, rfl⟩
    · obtain ⟨σ', rfl, hrest⟩ := dyckMPDA_mTr_closing.mp hrun
      simpa [csHom, _root_.Language.Hom.lift_eq_flatMap, hxa] using
        (ih hbs' hrest).append_left [.terminal a]
    · obtain ⟨σ', rfl, hrest⟩ := dyckMPDA_mTr_ruleBlock.mp hrun
      simpa [csHom_ruleBlock, decodeSym_encodeSym] using
        ContextFreeGrammar.Produces.trans_derives
          ⟨r, hr, .head (σ'.map (decodeSym g))⟩
          (by simpa [map_decodeSym_encodeOutput] using ih hbs' hrest)

private theorem exists_blocks_run_of_derives {g : ContextFreeGrammar Symbol}
    {σ ρ : List (BracketIdx g)} {w : List Symbol}
    (h : g.Derives (σ.map (decodeSym g)) (w.map .terminal)) :
    ∃ bs : List (List (DyckSymbol (BracketIdx g))), (∀ b ∈ bs, b ∈ csBlocks g) ∧
      (dyckMPDA (BracketIdx g)).configLTS.MTr ⟨(), .single (σ ++ ρ)⟩
        (DyckSymbol.toOpTrace bs.flatten) ⟨(), .single ρ⟩ ∧
      csHom g bs.flatten = w := by
  obtain ⟨n, hn⟩ := h.relatesInSteps
  clear h
  induction n using Nat.strong_induction_on generalizing σ ρ w with
  | _ n ih_n =>
    induction σ generalizing ρ w with
    | nil =>
      exact ⟨[], by simp, .refl,
        (List.map_eq_nil_iff.mp
          (ContextFreeGrammar.relatesInSteps_map_terminal_iff (w := []).mp hn).1).symm⟩
    | cons x σ' ih_σ =>
      obtain ⟨_, _, n₁, n₂, h1, h2, hsum, heq⟩ :=
        ContextFreeGrammar.relatesInSteps_append_split (u := [decodeSym g x])
          (v := σ'.map (decodeSym g)) hn
      obtain ⟨w₁, w₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp heq
      cases hx : decodeSym g x with
      | terminal a =>
        rw [hx] at h1
        obtain ⟨hw₁, rfl⟩ := ContextFreeGrammar.relatesInSteps_map_terminal_iff (w := [a]).mp h1
        obtain rfl : w₁ = [a] :=
          List.map_injective_iff.mpr (fun _ _ => _root_.Symbol.terminal.inj) hw₁
        obtain rfl : n₂ = n := by omega
        obtain ⟨bs, hbs, hrun, hhom⟩ := ih_σ h2
        exact ⟨[.closing x] :: bs,
          List.forall_mem_cons.mpr ⟨mem_csBlocks.mpr (.inl ⟨x, ⟨a, hx⟩, rfl⟩), hbs⟩,
          dyckMPDA_mTr_closing.mpr ⟨σ' ++ ρ, rfl, hrun⟩,
          by rw [List.flatten_cons, List.singleton_append, _root_.Language.Hom.map_cons,
            show csHom g [.closing x] = [a] by
              simp [csHom, _root_.Language.Hom.lift_eq_flatMap, hx],
            hhom, List.singleton_append]⟩
      | nonterminal A =>
        rw [hx] at h1
        rcases n₁ with _ | k₁
        · cases w₁ <;> simpa using h1.zero
        obtain ⟨_, hstep, hrest⟩ := h1.succ'
        obtain ⟨r, hr, rfl, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hstep
        obtain rfl : x = encodeSym g (.nonterminal r.input) (mem_usedSymbols_input hr) :=
          (bracketEquiv g).symm.injective (Subtype.ext (hx.trans (decodeSym_encodeSym g _ _).symm))
        obtain ⟨bs₁, hbs₁, hrun₁, hhom₁⟩ := ih_n k₁ (by omega) (ρ := σ' ++ ρ)
          (map_decodeSym_encodeOutput g r hr ▸ hrest)
        obtain ⟨bs₂, hbs₂, hrun₂, hhom₂⟩ := ih_n n₂ (by omega) (ρ := ρ) h2
        refine ⟨ruleBlock g r hr :: (bs₁ ++ bs₂),
          List.forall_mem_cons.mpr ⟨mem_csBlocks.mpr (.inr ⟨r, hr, rfl⟩),
            List.forall_mem_append.mpr ⟨hbs₁, hbs₂⟩⟩, ?_,
          by simp [csHom_ruleBlock, hhom₁, hhom₂]⟩
        rw [List.flatten_cons, dyckMPDA_mTr_ruleBlock]
        refine ⟨σ' ++ ρ, rfl, ?_⟩
        rw [List.flatten_append, DyckSymbol.toOpTrace_append]
        exact hrun₁.comp _ hrun₂

private theorem language_eq_dyck_inter_csRegLang (g : ContextFreeGrammar Symbol) :
    g.language = (dyckLanguage (BracketIdx g) ⊓ csRegLang g).image (csHom g) := by
  rw [dyckLanguage_eq_language_dyckMPDA]
  ext w
  rw [_root_.Language.mem_image]
  constructor
  · intro hw
    let init := encodeSym g (.nonterminal g.initial) (mem_usedSymbols_initial g)
    obtain ⟨bs, hbs, hrun, hhom⟩ := exists_blocks_run_of_derives (σ := [init]) (ρ := [])
      (by simpa [init, decodeSym_encodeSym] using (ContextFreeGrammar.mem_language_iff g w).mp hw)
    exact ⟨.opening init :: bs.flatten,
      ⟨accepts_dyckMPDA_iff.mpr (dyckMPDA_mTr_opening.mpr hrun),
        _root_.Language.mem_mul.mpr
          ⟨_, rfl, _, _root_.Language.mem_kstar.mpr ⟨bs, rfl, hbs⟩, rfl⟩⟩,
      by rw [csHom_cons_opening, hhom]⟩
  · rintro ⟨_, ⟨hxD, hxK⟩, rfl⟩
    obtain ⟨_, rfl, _, hv, rfl⟩ := _root_.Language.mem_mul.mp hxK
    obtain ⟨bs, rfl, hbs⟩ := _root_.Language.mem_kstar.mp hv
    have hder := derives_of_blocks_run hbs (dyckMPDA_mTr_opening.mp (accepts_dyckMPDA_iff.mp hxD))
    simpa [ContextFreeGrammar.mem_language_iff, csHom_cons_opening, decodeSym_encodeSym] using hder

end Forward

/-! ### Chomsky–Schützenberger representation theorem -/

/-- **Chomsky–Schützenberger representation theorem**
[Autebert, Berstel and Boasson, Section 4.2, Theorem 4.2][AutebertBerstelBoasson1997]:
a language `L` over an alphabet `Symbol` is context-free if and only if there exist a finite
bracket alphabet `B`, a regular language `K` over `DyckSymbol B`, and a language homomorphism
`φ : Language.Hom (DyckSymbol B) Symbol` such that `L = (dyckLanguage B ⊓ K).image φ`. -/
theorem isContextFree_iff_exists_dyckLanguage_inf_isRegular {Symbol : Type*}
    {L : _root_.Language Symbol} :
    L.IsContextFree ↔
      ∃ (B : Type) (_ : Finite B) (K : _root_.Language (DyckSymbol B))
        (φ : _root_.Language.Hom (DyckSymbol B) Symbol),
        K.IsRegular ∧ L = (dyckLanguage B ⊓ K).image φ :=
  ⟨fun ⟨g, hg⟩ => ⟨BracketIdx g, inferInstance, csRegLang g, csHom g,
      IsRegular.mul (IsRegular.singleton _)
        (IsRegular.kstar (IsRegular.of_finite (csBlocks g).finite_toSet)),
      hg ▸ language_eq_dyck_inter_csRegLang g⟩,
   fun ⟨B, _, _, φ, hK, hL⟩ =>
     hL ▸ IsContextFree.image (IsContextFree.inf_isRegular (isContextFree_dyckLanguage B) hK) φ⟩

/-! ### Checked boundary examples: empty word, erased letters, and non-members -/

-- Empty-word language `{[]}` over an empty alphabet is context-free and admits the representation.
private example :
    ∃ (B : Type) (_ : Finite B) (K : _root_.Language (DyckSymbol B))
      (φ : _root_.Language.Hom (DyckSymbol B) Empty),
      K.IsRegular ∧ (1 : _root_.Language Empty) = (dyckLanguage B ⊓ K).image φ := by
  refine isContextFree_iff_exists_dyckLanguage_inf_isRegular.mp ?_
  exact _root_.Language.IsContextFree.of_finite (Set.finite_singleton [])

-- An erasing homomorphism maps the nonempty Dyck word `[opening true, closing true]` to `[]`
-- while preserving `[opening false, closing false] ↦ [false]`, and non-Dyck words are excluded.
private example :
    let φ : _root_.Language.Hom (DyckSymbol Bool) Bool :=
      _root_.Language.Hom.lift fun
        | .opening _ => []
        | .closing b => if b then [] else [false]
    [] ∈ (dyckLanguage Bool ⊓ ⊤).image φ ∧
    [false] ∈ (dyckLanguage Bool ⊓ ⊤).image φ ∧
    [.opening true, .closing false] ∉ dyckLanguage Bool ∧
    [.closing true] ∉ dyckLanguage Bool := by
  intro φ
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨[.opening true, .closing true], ⟨IsDyck.wrap true .nil, trivial⟩,
      by simp [φ, _root_.Language.Hom.lift_eq_flatMap]⟩
  · exact ⟨[.opening false, .closing false], ⟨IsDyck.wrap false .nil, trivial⟩,
      by simp [φ, _root_.Language.Hom.lift_eq_flatMap]⟩
  · intro h
    rw [dyckLanguage_eq_language_dyckMPDA] at h
    have h' := dyckMPDA_mTr_opening.mp (accepts_dyckMPDA_iff.mp h)
    obtain ⟨_, heq, _⟩ := dyckMPDA_mTr_closing.mp h'
    simp at heq
  · intro h
    cases h

end Cslib.Language
