/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.PDA.Basic
public import Mathlib.Computability.ContextFreeGrammar
import CslibFrontier.Computability.Automata.MPDA.Underapprox
import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.List.ReduceOption

/-!
# Equivalence of context-free grammars and pushdown automata

This module proves both directions of the equivalence between Mathlib's `ContextFreeGrammar` and
nondeterministic pushdown automata (`Cslib.Automata.PDA`, `PDA.FinalState`, and `PDA.EmptyStack`),
formalizing [Autebert, Berstel, and Boasson, Section 5.1][AutebertBerstelBoasson1997] and
[Hopcroft, Motwani, and Ullman, Section 6.3][Hopcroft2006]:

* **Grammar to pushdown automaton (`ContextFreeGrammar.toPDA`):** compiles a `ContextFreeGrammar T`
  into a finite one-stack `PDA` over the finite subtype of active grammar symbols via the shared
  `PushdownRule.compileMPDA` and `MPDA.prependPush` infrastructure, simulating leftmost derivations
  top-down with ε-transitions for productions and terminal-matching pops for input letters.
* **Pushdown automaton to grammar (`PDA.toCFG`):** reuses `MPDA.WellNested` and
  `MPDA.wellNested_of_configLTS_mTr_one` to observe that every empty-to-empty run of a one-stack
  `MPDA` is well-nested, then constructs the standard state-pair grammar `Option (State × State)`
  generating the exact same language.
* **Characterization of context-free languages:** combines both translations with the
  acceptance-mode conversions in `CslibFrontier.Computability.Automata.PDA.Basic` to show that
  `L.IsContextFree` is equivalent to recognition by a finite `PDA`, a finite `PDA.FinalState`, or
  a finite `PDA.EmptyStack` (with `FiniteTransitions` over arbitrary alphabets, and without any
  transition finiteness side condition over finite alphabets).

## Main definitions

* `ContextFreeGrammar.ActiveSymbol`, `ContextFreeGrammar.toPDA`: translation from a context-free
  grammar to a finite one-stack `PDA`.
* `Cslib.Automata.PDA.toCFG`: translation from a finite-state, finite-transition `PDA` to a
  Mathlib `ContextFreeGrammar`.

## Main results

* `ContextFreeGrammar.language_toPDA`: exact language preservation for `CFG → PDA`.
* `Cslib.Automata.PDA.language_toCFG`: exact language preservation for `PDA → CFG`.
* `Language.isContextFree_iff_exists_pda`, `Language.isContextFree_iff_exists_pdaFinalState`,
  `Language.isContextFree_iff_exists_pdaEmptyStack`: equivalence over arbitrary alphabets.
* `Language.isContextFree_iff_exists_pda_of_finite`,
  `Language.isContextFree_iff_exists_pdaFinalState_of_finite`,
  `Language.isContextFree_iff_exists_pdaEmptyStack_of_finite`: equivalence over finite alphabets.

## References

* [J.-M. Autebert, J. Berstel, L. Boasson, *Context-Free Languages and Pushdown Automata*]
  [AutebertBerstelBoasson1997]
* [J. E. Hopcroft, R. Motwani, J. D. Ullman, *Introduction to Automata Theory, Languages, and
  Computation*][Hopcroft2006]
-/

public section

open Cslib Cslib.Automata

/-! ### Reindexing a one-stack PDA along equivalences -/

namespace Cslib.Automata.PDA

section Reindex

variable {State State' Symbol Γ Γ' : Type*}

private def mapOp (e : Γ → Γ') : MPDA.Op 1 Γ → MPDA.Op 1 Γ'
  | .nop => .nop
  | .push i γ => .push i (e γ)
  | .pop i γ => .pop i (e γ)

private theorem mapOp_apply_symm (e : Γ ≃ Γ') (op : MPDA.Op 1 Γ) :
    mapOp e.symm (mapOp e op) = op := by
  cases op <;> simp [mapOp]

private def mapStacks (e : Γ → Γ') (σ : MPDA.Stacks 1 Γ) : MPDA.Stacks 1 Γ' :=
  fun i => (σ i).map e

private theorem mapStacks_injective {e : Γ ≃ Γ'} : Function.Injective (mapStacks e) :=
  fun _ _ h => funext fun i => List.map_injective_iff.mpr e.injective (congrFun h i)

private theorem mapStacks_update (e : Γ → Γ') (σ : MPDA.Stacks 1 Γ) (i : Fin 1) (s : List Γ) :
    mapStacks e (Function.update σ i s) = Function.update (mapStacks e σ) i (s.map e) := by
  funext j
  by_cases h : j = i <;> simp [mapStacks, h]

private theorem mapOp_apply_iff (e : Γ ≃ Γ') {op : MPDA.Op 1 Γ} {σ σ' : MPDA.Stacks 1 Γ} :
    (mapOp e op).Apply (mapStacks e σ) (mapStacks e σ') ↔ op.Apply σ σ' := by
  cases op <;> simp [mapOp, ← (mapStacks_injective (e := e)).eq_iff, mapStacks_update, mapStacks]

/-- Reindex the control states and stack alphabet of a `PDA` along equivalences. -/
private def reindex (M : PDA State Symbol Γ) (eS : State ≃ State') (eΓ : Γ ≃ Γ') :
    PDA State' Symbol Γ' where
  Tr q μ q' := M.Tr (eS.symm q) (μ.1, mapOp eΓ.symm μ.2) (eS.symm q')
  start := eS '' M.start
  accept := eS '' M.accept

private theorem reindex_reindex_symm (M : PDA State Symbol Γ) (eS : State ≃ State')
    (eΓ : Γ ≃ Γ') : (M.reindex eS eΓ).reindex eS.symm eΓ.symm = M := by
  rcases M with ⟨⟨⟨Tr⟩, start, accept⟩⟩
  simp [reindex, Set.image_image, mapOp_apply_symm]

private theorem language_subset_reindex (M : PDA State Symbol Γ) (eS : State ≃ State')
    (eΓ : Γ ≃ Γ') : Acceptor.language M ≤ Acceptor.language (M.reindex eS eΓ) := by
  let rec hlift {c c' : MPDA.Config 1 State Γ} {μs} : M.configLTS.MTr c μs c' →
      (M.reindex eS eΓ).configLTS.MTr ⟨eS c.state, mapStacks eΓ c.contents⟩
        (μs.map fun μ => (μ.1, mapOp eΓ μ.2)) ⟨eS c'.state, mapStacks eΓ c'.contents⟩
    | .refl => .refl
    | .stepL htr hr => .stepL (MPDA.configLTS_tr.mpr
        ⟨by simpa [reindex, mapOp_apply_symm] using (MPDA.configLTS_tr.mp htr).1,
          (mapOp_apply_iff eΓ).mpr (MPDA.configLTS_tr.mp htr).2⟩) (hlift hr)
  intro xs hacc
  obtain ⟨s, hs, s', hs', μs, hred, hrun⟩ := (PDA.accepts_iff M xs).mp hacc
  exact (PDA.accepts_iff _ xs).mpr ⟨eS s, ⟨s, hs, rfl⟩, eS s', ⟨s', hs', rfl⟩,
    μs.map fun μ => (μ.1, mapOp eΓ μ.2), by simpa [Function.comp_def] using hred,
    by simpa [show mapStacks eΓ MPDA.Stacks.empty = MPDA.Stacks.empty from funext fun _ => rfl]
      using hlift hrun⟩

private theorem language_reindex (M : PDA State Symbol Γ) (eS : State ≃ State') (eΓ : Γ ≃ Γ') :
    Acceptor.language (M.reindex eS eΓ) = Acceptor.language M := by
  have h := language_subset_reindex (M.reindex eS eΓ) eS.symm eΓ.symm
  rw [reindex_reindex_symm] at h
  exact le_antisymm h (language_subset_reindex M eS eΓ)

private theorem reindex_finiteTransitions (M : PDA State Symbol Γ) (eS : State ≃ State')
    (eΓ : Γ ≃ Γ') (hfin : M.FiniteTransitions) : (M.reindex eS eΓ).FiniteTransitions :=
  (hfin.image fun t => ⟨eS t.src, t.symbol, mapOp eΓ t.op, eS t.dst⟩).subset
    fun ⟨src, sym, op, dst⟩ ht =>
      ⟨⟨eS.symm src, sym, mapOp eΓ.symm op, eS.symm dst⟩, ht, by cases op <;> simp [mapOp]⟩

end Reindex

end Cslib.Automata.PDA

/-! ### Part 1: Context-free grammar to pushdown automaton -/

namespace ContextFreeGrammar

variable {T : Type*}

/-- The grammar symbols (terminals and nonterminals) appearing as the start symbol or in some rule
of `g`. Because `g.rules` is a `Finset`, this type is always finite even when `T` or `g.NT` is
infinite. -/
abbrev ActiveSymbol (g : ContextFreeGrammar T) : Type _ :=
  {s : Symbol T g.NT // s = .nonterminal g.initial ∨
    ∃ r ∈ g.rules, s = .nonterminal r.input ∨ s ∈ r.output}

/-- `g.ActiveSymbol` is always finite. -/
instance (g : ContextFreeGrammar T) : Finite g.ActiveSymbol := by
  classical
  let syms : Finset (Symbol T g.NT) :=
    insert (.nonterminal g.initial)
      (g.rules.biUnion fun r => insert (.nonterminal r.input) r.output.toFinset)
  have hfin : ({s : Symbol T g.NT | s = .nonterminal g.initial ∨
      ∃ r ∈ g.rules, s = .nonterminal r.input ∨ s ∈ r.output}).Finite := by
    refine syms.finite_toSet.subset ?_
    intro s hs
    rcases hs with rfl | ⟨r, hr, rfl | hmem⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_self _ _⟩)
    · exact Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_insert_of_mem (List.mem_toFinset.mpr hmem)⟩)
  exact hfin.to_subtype

/-- Lift the right-hand side of a rule `r ∈ g.rules` into `g.ActiveSymbol`. -/
private def liftOutput (g : ContextFreeGrammar T) (r : ContextFreeRule T g.NT)
    (hr : r ∈ g.rules) : List g.ActiveSymbol :=
  r.output.attach.map fun ⟨s, hs⟩ => ⟨s, Or.inr ⟨r, hr, Or.inr hs⟩⟩

private theorem map_val_liftOutput (g : ContextFreeGrammar T) (r : ContextFreeRule T g.NT)
    (hr : r ∈ g.rules) : (g.liftOutput r hr).map Subtype.val = r.output := by
  simp [liftOutput]

/-- The stack-replacement rules simulating `g` top-down on a single-state stack:
* For each production `r ∈ g.rules`, pop `.nonterminal r.input` on ε and push `r.output`.
* For each active terminal `a`, pop `.terminal a` while reading `some a` and push `[]`. -/
def toPushdownRules (g : ContextFreeGrammar T) :
    Set (PushdownRule Unit T g.ActiveSymbol) :=
  {p | (∃ (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules),
      p = ⟨(), none, ⟨.nonterminal r.input, Or.inr ⟨r, hr, Or.inl rfl⟩⟩, (), g.liftOutput r hr⟩) ∨
    (∃ (a : T) (ha : ∃ r ∈ g.rules, Symbol.terminal a ∈ r.output),
      p = ⟨(), some a, ⟨.terminal a, Or.inr (let ⟨r, hr, h⟩ := ha; ⟨r, hr, Or.inr h⟩)⟩, (), []⟩)}

/-- Characterization of membership in `g.toPushdownRules`: a rule is either an ε-expansion of a
production `r ∈ g.rules` or a terminal-matching pop of an active terminal `a`. -/
theorem mem_toPushdownRules {g : ContextFreeGrammar T} {p : PushdownRule Unit T g.ActiveSymbol} :
    p ∈ g.toPushdownRules ↔
      (∃ r ∈ g.rules, p.label = none ∧ p.pop.val = .nonterminal r.input ∧
        p.push.map Subtype.val = r.output) ∨
      (∃ a : T, p.label = some a ∧ p.pop.val = .terminal a ∧ p.push = []) := by
  constructor
  · rintro (⟨r, hr, rfl⟩ | ⟨a, -, rfl⟩)
    · exact Or.inl ⟨r, hr, rfl, rfl, map_val_liftOutput g r hr⟩
    · exact Or.inr ⟨a, rfl, rfl, rfl⟩
  · rintro (⟨r, hr, hlab, hpop, hpush⟩ | ⟨a, hlab, hpop, hpush⟩)
    · exact Or.inl ⟨r, hr, PushdownRule.ext rfl hlab (Subtype.ext hpop) rfl
        (List.map_injective_iff.mpr Subtype.val_injective
          (hpush.trans (map_val_liftOutput g r hr).symm))⟩
    · exact Or.inr ⟨a, by rcases p.pop.property with h | ⟨r, hr, h | h⟩ <;> grind,
        PushdownRule.ext rfl hlab (Subtype.ext hpop) rfl hpush⟩

private theorem toPushdownRules_finite (g : ContextFreeGrammar T) : g.toPushdownRules.Finite := by
  let f₂ : g.ActiveSymbol → Set (PushdownRule Unit T g.ActiveSymbol)
    | ⟨.terminal a, ha⟩ => {⟨(), some a, ⟨.terminal a, ha⟩, (), []⟩}
    | ⟨.nonterminal _, _⟩ => ∅
  exact ((Set.finite_range fun r : g.rules =>
      (⟨(), none, ⟨.nonterminal r.val.input, Or.inr ⟨r.val, r.property, Or.inl rfl⟩⟩, (),
        g.liftOutput r.val r.property⟩ : PushdownRule Unit T g.ActiveSymbol)).union
    (Set.finite_iUnion (f := f₂) fun s => by rcases s with ⟨_ | _, _⟩ <;> simp [f₂])).subset fun
    | _, Or.inl ⟨r, hr, rfl⟩ => Or.inl ⟨⟨r, hr⟩, rfl⟩
    | _, Or.inr ⟨a, ⟨r, hr, h⟩, rfl⟩ =>
      Or.inr (Set.mem_iUnion.mpr ⟨⟨.terminal a, Or.inr ⟨r, hr, Or.inr h⟩⟩, rfl⟩)

/-- The subtype of pushdown rules of a context-free grammar is always finite. -/
instance (g : ContextFreeGrammar T) : Finite g.toPushdownRules :=
  g.toPushdownRules_finite.to_subtype

/-- The finite one-stack `PDA` simulating a context-free grammar `g` by top-down leftmost
expansion. -/
def toPDA (g : ContextFreeGrammar T) :
    PDA (Option (PushdownRule.SimState g.toPushdownRules)) T g.ActiveSymbol :=
  ⟨(PushdownRule.compileMPDA g.toPushdownRules {()} {()}).prependPush
    ⟨.nonterminal g.initial, Or.inl rfl⟩⟩

/-- `g.toPDA` always has finitely many transitions. -/
theorem toPDA_finiteTransitions (g : ContextFreeGrammar T) : g.toPDA.FiniteTransitions :=
  MPDA.prependPush_finiteTransitions
    (by simp) (PushdownRule.compileMPDA_finiteTransitions {()} {()} g.toPushdownRules_finite)

private theorem derives_of_replaceLTS_mTr {g : ContextFreeGrammar T}
    {c₁ c₂ : MPDA.Config 1 Unit g.ActiveSymbol} {νs : List (Option T)}
    (h : (PushdownRule.replaceLTS g.toPushdownRules).MTr c₁ νs c₂) :
    g.Derives ((c₁.contents 0).map Subtype.val)
      (νs.reduceOption.map Symbol.terminal ++ (c₂.contents 0).map Subtype.val) := by
  induction h with
  | refl => exact .refl _
  | stepL htr _ ih =>
    obtain ⟨p, hp, -, rfl, -, tail, htop, hnext⟩ := PushdownRule.replaceLTS_tr.mp htr
    rw [htop, List.map_cons]
    rw [hnext, List.map_append] at ih
    rcases mem_toPushdownRules.mp hp with ⟨r, hr, hlab, hpop, hout⟩ | ⟨b, hlab, hpop, hpush⟩
    · rw [hlab, hpop]
      exact (show g.Produces (.nonterminal r.input :: _) _ from ⟨r, hr, .head _⟩).trans_derives
        (hout ▸ ih)
    · simpa [hlab, hpop, hpush] using ih.append_left [.terminal b]

private theorem replaceLTS_mTr_of_derives {g : ContextFreeGrammar T}
    {σ : List g.ActiveSymbol} {w : List T}
    (h : g.Derives (σ.map Subtype.val) (w.map Symbol.terminal)) :
    ∃ νs : List (Option T), νs.reduceOption = w ∧
      (PushdownRule.replaceLTS g.toPushdownRules).MTr
        ⟨(), MPDA.Stacks.single σ⟩ νs ⟨(), MPDA.Stacks.single []⟩ := by
  obtain ⟨n, hn⟩ := h.relatesInSteps
  clear h
  induction n using Nat.strongRecOn generalizing σ w with
  | ind n ihn =>
    induction σ generalizing w with
    | nil =>
      exact ⟨[], (List.map_eq_nil_iff.mp (relatesInSteps_map_terminal_iff (w := []).mp hn).1).symm,
        .refl⟩
    | cons s tail ihσ =>
      obtain ⟨x, y, n₁, n₂, hx, hy, hsum, hxy⟩ :=
        relatesInSteps_append_split (u := [s.val]) (v := tail.map Subtype.val) hn
      rcases hs : s.val with a | A
      · obtain ⟨rfl, hn₁⟩ := relatesInSteps_map_terminal_iff (w := [a]).mp (hs ▸ hx)
        rcases w with _ | ⟨b, w'⟩
        · simp at hxy
        · obtain ⟨rfl, rfl⟩ : b = a ∧ w'.map Symbol.terminal = y := by simpa using hxy
          obtain ⟨νs, hred, hrun⟩ := ihσ (show n₂ = n by omega ▸ hy)
          exact ⟨some b :: νs, by simp [hred], .stepL (PushdownRule.replaceLTS_tr.mpr
            ⟨⟨(), some b, s, (), []⟩, mem_toPushdownRules.mpr (Or.inr ⟨b, rfl, hs, rfl⟩),
              rfl, rfl, rfl, tail, rfl, rfl⟩) hrun⟩
      · rcases n₁ with _ | m
        · exact absurd ((hs ▸ hx).zero.symm ▸ hxy) (by cases w <;> simp)
        · obtain ⟨v, hprod, hv⟩ := hx.succ'
          obtain ⟨r, hr, rfl, rfl⟩ := produces_nonterminal_iff.mp (hs ▸ hprod)
          obtain ⟨νs, hred, hrun⟩ := ihn (m + n₂) (by omega)
            (σ := g.liftOutput r hr ++ tail) (w := w)
            (by simpa [List.map_append, map_val_liftOutput, ← hxy] using
              ((hv.map (· ++ tail.map Subtype.val) (fun _ _ hp => hp.append_right _)).trans
                (hy.map (x ++ ·) (fun _ _ hp => hp.append_left _))))
          exact ⟨none :: νs, hred, .stepL (PushdownRule.replaceLTS_tr.mpr
            ⟨⟨(), none, s, (), g.liftOutput r hr⟩,
              mem_toPushdownRules.mpr (Or.inl ⟨r, hr, rfl, hs, map_val_liftOutput g r hr⟩),
              rfl, rfl, rfl, tail, rfl, rfl⟩) hrun⟩

/-- `ContextFreeGrammar.toPDA` generates the exact same language as `g`. -/
theorem language_toPDA (g : ContextFreeGrammar T) : Acceptor.language g.toPDA = g.language := by
  ext w
  simp only [Acceptor.mem_language, ContextFreeGrammar.mem_language_iff, Acceptor.Accepts, toPDA,
    MPDA.prependPush_start, MPDA.prependPush_accept, PushdownRule.compileMPDA_accept,
    Set.image_singleton, Set.mem_singleton_iff, exists_eq_left, MPDA.prependPush_inputLTS_sMTr_iff,
    PushdownRule.compileMPDA_start, PushdownRule.compileMPDA_sMTr_iff]
  rw [LTS.sMTr_map_some_iff]
  exact ⟨fun ⟨_, hred, hmtr⟩ =>
      (by simpa [hred, MPDA.Stacks.single, MPDA.Stacks.empty] using derives_of_replaceLTS_mTr hmtr),
    fun hder => let ⟨νs, hred, hmtr⟩ :=
        replaceLTS_mTr_of_derives (σ := [⟨.nonterminal g.initial, Or.inl rfl⟩]) hder
      ⟨νs, hred, by rwa [← MPDA.Stacks.empty_eq_single] at hmtr⟩⟩

end ContextFreeGrammar

/-! ### Part 2: Pushdown automaton to context-free grammar -/

namespace Cslib.Automata

namespace PDA

section ToCFG

variable {State : Type} {T Γ : Type*}

private def optTerm {N : Type*} (a : Option T) : List (Symbol T N) :=
  match a with
  | none => []
  | some b => [.terminal b]

open Classical in
/-- The finite rule set of `M.toCFG hfin`. -/
private noncomputable def toCFGRules (M : PDA State T Γ) [Finite State]
    (hfin : M.FiniteTransitions) : Finset (ContextFreeRule T (Option (State × State))) :=
  let Tfin := hfin.toFinset
  let Fstart : Finset (ContextFreeRule T (Option (State × State))) :=
    ((Set.toFinite M.start).prod (Set.toFinite M.accept)).toFinset.image
      fun ⟨s, t⟩ => ⟨none, [.nonterminal (some (s, t))]⟩
  let Frefl : Finset (ContextFreeRule T (Option (State × State))) :=
    (Set.toFinite (Set.univ : Set State)).toFinset.image
      fun p => ⟨some (p, p), []⟩
  let Fcomp : Finset (ContextFreeRule T (Option (State × State))) :=
    (Set.toFinite (Set.univ : Set (State × State × State))).toFinset.image
      fun ⟨p, q, r⟩ =>
        ⟨some (p, r), [.nonterminal (some (p, q)), .nonterminal (some (q, r))]⟩
  let Fnop : Finset (ContextFreeRule T (Option (State × State))) :=
    Tfin.biUnion fun t =>
      match t.op with
      | .nop => {⟨some (t.src, t.dst), optTerm t.symbol⟩}
      | _ => ∅
  let FpushPop : Finset (ContextFreeRule T (Option (State × State))) :=
    (Tfin ×ˢ Tfin).biUnion fun ⟨t₁, t₂⟩ =>
      match t₁.op, t₂.op with
      | .push 0 γ₁, .pop 0 γ₂ =>
        if γ₁ = γ₂ then
          {⟨some (t₁.src, t₂.dst),
            optTerm t₁.symbol ++ [.nonterminal (some (t₁.dst, t₂.src))] ++ optTerm t₂.symbol⟩}
        else ∅
      | _, _ => ∅
  Fstart ∪ Frefl ∪ Fcomp ∪ Fnop ∪ FpushPop

/-- The context-free grammar associated with a finite-state, finite-transition one-stack `PDA`.
Nonterminals are `none` (the start symbol) and `some (p, q)` (representing balanced runs from
control state `p` to control state `q`). -/
noncomputable def toCFG (M : PDA State T Γ) [Finite State] (hfin : M.FiniteTransitions) :
    ContextFreeGrammar T where
  NT := Option (State × State)
  initial := none
  rules := toCFGRules M hfin

private theorem mem_toCFG_rules {M : PDA State T Γ} [Finite State] (hfin : M.FiniteTransitions)
    {r : ContextFreeRule T (Option (State × State))} :
    r ∈ (M.toCFG hfin).rules ↔
      (∃ s ∈ M.start, ∃ t ∈ M.accept, r = ⟨none, [.nonterminal (some (s, t))]⟩) ∨
      (∃ p : State, r = ⟨some (p, p), []⟩) ∨
      (∃ p q r' : State,
        r = ⟨some (p, r'), [.nonterminal (some (p, q)), .nonterminal (some (q, r'))]⟩) ∨
      (∃ p q a, M.Tr p (a, .nop) q ∧ r = ⟨some (p, q), optTerm a⟩) ∨
      (∃ p₁ p₂ p₃ p₄ a b γ, M.Tr p₁ (a, .push 0 γ) p₂ ∧ M.Tr p₃ (b, .pop 0 γ) p₄ ∧
        r = ⟨some (p₁, p₄), optTerm a ++ [.nonterminal (some (p₂, p₃))] ++ optTerm b⟩) := by
  classical
  change r ∈ toCFGRules M hfin ↔ _
  dsimp only [toCFGRules]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_prod, Set.mem_univ, true_and, or_assoc]
  refine or_congr (by simp [Prod.exists, eq_comm, and_assoc])
    (or_congr (by simp [eq_comm]) (or_congr (by simp [Prod.exists, eq_comm]) (or_congr ?_ ?_)))
  · refine ⟨fun ⟨⟨p, a, op, q⟩, ht, h⟩ => ?_,
      fun ⟨p, q, a, ht, hr⟩ => ⟨⟨p, a, .nop, q⟩, (Set.Finite.mem_toFinset _).mpr ht, by simp [hr]⟩⟩
    cases op
    · exact ⟨p, q, a, (Set.Finite.mem_toFinset _).mp ht, Finset.mem_singleton.mp h⟩
    all_goals simp at h
  · refine ⟨fun ⟨⟨⟨p₁, a, op₁, p₂⟩, ⟨p₃, b, op₂, p₄⟩⟩, ⟨h₁, h₂⟩, h⟩ => ?_,
      fun ⟨p₁, p₂, p₃, p₄, a, b, γ, h₁, h₂, hr⟩ =>
        ⟨(⟨p₁, a, .push 0 γ, p₂⟩, ⟨p₃, b, .pop 0 γ, p₄⟩),
          ⟨(Set.Finite.mem_toFinset _).mpr h₁, (Set.Finite.mem_toFinset _).mpr h₂⟩, by simp [hr]⟩⟩
    rcases op₁, op₂ with ⟨_ | ⟨i₁, γ₁⟩ | _, _ | _ | ⟨i₂, γ₂⟩⟩
    case push.pop =>
      rcases Fin.eq_zero i₁, Fin.eq_zero i₂ with ⟨rfl, rfl⟩
      simp only at h
      split_ifs at h with hγ
      · exact ⟨p₁, p₂, p₃, p₄, a, b, γ₁, (Set.Finite.mem_toFinset _).mp h₁,
          hγ ▸ (Set.Finite.mem_toFinset _).mp h₂, by simpa [List.append_assoc] using h⟩
      · exact absurd h (Finset.notMem_empty _)
    all_goals simp at h

private theorem toCFG_produces_of_mem {M : PDA State T Γ} [Finite State]
    (hfin : M.FiniteTransitions) {A : Option (State × State)}
    {out : List (Symbol T (Option (State × State)))} (h : ⟨A, out⟩ ∈ (M.toCFG hfin).rules) :
    (M.toCFG hfin).Produces [.nonterminal A] out :=
  ⟨⟨A, out⟩, h, ContextFreeRule.Rewrites.input_output⟩

private theorem toCFG_produces_comp {M : PDA State T Γ} [Finite State]
    (hfin : M.FiniteTransitions) (p q r : State) :
    (M.toCFG hfin).Produces [.nonterminal (some (p, r))]
      [.nonterminal (some (p, q)), .nonterminal (some (q, r))] :=
  toCFG_produces_of_mem hfin ((mem_toCFG_rules hfin).mpr (Or.inr (Or.inr (Or.inl ⟨p, q, r, rfl⟩))))

private theorem derives_of_wellNested {M : PDA State T Γ} [Finite State]
    (hfin : M.FiniteTransitions) {w : List (Option T × MPDA.Op 1 Γ)} :
    MPDA.WellNested w → ∀ {p q : State}, M.MTr p w q →
      (M.toCFG hfin).Derives [.nonterminal (some (p, q))]
        ((w.map Prod.fst).reduceOption.map Symbol.terminal)
  | .nil, _, _, hm => LTS.MTr.nil_eq _ hm ▸
      (toCFG_produces_of_mem hfin ((mem_toCFG_rules hfin).mpr (Or.inr (Or.inl ⟨_, rfl⟩)))).single
  | .nop (a := a) hw, p, q, hm => by
    obtain ⟨p₁, htr, hrest⟩ := LTS.MTr.cons_iff.mp hm
    have h1 : (M.toCFG hfin).Derives [.nonterminal (some (p, p₁))] (optTerm a) :=
      (toCFG_produces_of_mem hfin ((mem_toCFG_rules hfin).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, p₁, a, htr, rfl⟩)))))).single
    have hcomb := (toCFG_produces_comp hfin p p₁ q).trans_derives
      (h1.append (derives_of_wellNested hfin hw hrest))
    cases a <;> simpa [optTerm] using hcomb
  | .pushPop (a := a) (b := b) (i := i) (γ := γ) hw₁ hw₂, p, q, hm => by
    obtain rfl := Fin.eq_zero i
    obtain ⟨p₁, hpush, hrest⟩ := LTS.MTr.cons_iff.mp hm
    obtain ⟨p₂, hm₁, hrest⟩ := LTS.MTr.split hrest
    obtain ⟨p₃, hpop, hm₂⟩ := LTS.MTr.cons_iff.mp hrest
    have hpp := toCFG_produces_of_mem hfin ((mem_toCFG_rules hfin).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, p₁, p₂, p₃, a, b, γ, hpush, hpop, rfl⟩)))))
    have hcomb := (toCFG_produces_comp hfin p p₃ q).trans_derives
      ((hpp.trans_derives
        (((derives_of_wellNested hfin hw₁ hm₁).append_left (optTerm a)).append_right
          (optTerm b))).append (derives_of_wellNested hfin hw₂ hm₂))
    cases a <;> cases b <;> simpa [optTerm, List.reduceOption, List.append_assoc] using hcomb

/-- Semantic interpretation of a single symbol of `M.toCFG`. -/
private def EvalSym (M : PDA State T Γ) : Symbol T (Option (State × State)) → List T → Prop
  | .terminal a, xs => xs = [a]
  | .nonterminal none, xs => Acceptor.Accepts M xs
  | .nonterminal (some (p, q)), xs =>
      M.inputLTS.SMTr ⟨p, MPDA.Stacks.empty⟩ (xs.map some) ⟨q, MPDA.Stacks.empty⟩

/-- Semantic interpretation of a sentential form of `M.toCFG`: concatenates the accepted /
balanced-run words of its symbols. -/
private def Eval (M : PDA State T Γ) :
    List (Symbol T (Option (State × State))) → List T → Prop
  | [], xs => xs = []
  | s :: u, xs => ∃ x y, xs = x ++ y ∧ EvalSym M s x ∧ Eval M u y

private theorem eval_map_terminal (M : PDA State T Γ) :
    ∀ xs : List T, Eval M (xs.map Symbol.terminal) xs
  | [] => rfl
  | a :: xs => ⟨[a], xs, rfl, rfl, eval_map_terminal M xs⟩

private theorem eval_append {M : PDA State T Γ} :
    ∀ {u v : List (Symbol T (Option (State × State)))} {xs : List T},
      Eval M (u ++ v) xs ↔ ∃ x y, xs = x ++ y ∧ Eval M u x ∧ Eval M v y
  | [], v, xs => by simp [Eval]
  | s :: u, v, xs => by
    simp only [List.cons_append, Eval, eval_append]
    exact ⟨fun ⟨x₁, _, hxs, hs, x₂, y, hys, hx₂, hy⟩ =>
        ⟨x₁ ++ x₂, y, by simp [hxs, hys], ⟨x₁, x₂, rfl, hs, hx₂⟩, hy⟩,
      fun ⟨_, y, hxs, ⟨x₁, x₂, hx, hs, hx₂⟩, hy⟩ =>
        ⟨x₁, x₂ ++ y, by simp [hxs, hx], hs, x₂, y, rfl, hx₂, hy⟩⟩

private theorem eval_optTerm_iff {M : PDA State T Γ} {a : Option T} {xs : List T} :
    Eval M (optTerm a) xs ↔ xs = Option.toList a := by
  cases a <;> simp [optTerm, Eval, EvalSym]

private theorem eval_of_rule {M : PDA State T Γ} [Finite State] (hfin : M.FiniteTransitions)
    {r : ContextFreeRule T (Option (State × State))} (hr : r ∈ (M.toCFG hfin).rules)
    {xs : List T} (h : Eval M r.output xs) : EvalSym M (.nonterminal r.input) xs := by
  rcases (mem_toCFG_rules hfin).mp hr with
    ⟨s, hs, t, ht, rfl⟩ | ⟨p, rfl⟩ | ⟨p, q, r', rfl⟩ | ⟨p, q, a, htr, rfl⟩ |
      ⟨p₁, p₂, p₃, p₄, a, b, γ, h₁, h₂, rfl⟩
  · exact ⟨s, hs, t, ht, by simpa [Eval, EvalSym] using h⟩
  · exact h ▸ LTS.SMTr.refl _ _
  · obtain ⟨_, _, rfl, h₁, _, _, rfl, h₂, rfl⟩ := h
    simpa [EvalSym] using h₁.comp h₂
  · exact eval_optTerm_iff.mp h ▸ MPDA.inputLTS_sMTr_iff.mpr ⟨[(a, .nop)], by cases a <;> rfl,
      .single _ (MPDA.configLTS_tr.mpr ⟨htr, MPDA.Op.apply_nop.mpr rfl⟩)⟩
  · obtain ⟨_, _, rfl, hxy, hz⟩ := eval_append.mp h
    obtain ⟨_, _, rfl, hx, hy⟩ := eval_append.mp hxy
    rcases eval_optTerm_iff.mp hx, eval_optTerm_iff.mp hz with ⟨rfl, rfl⟩
    obtain ⟨μs, hred, hrun⟩ := MPDA.inputLTS_sMTr_iff.mp (by simpa [Eval, EvalSym] using hy)
    exact MPDA.inputLTS_sMTr_iff.mpr ⟨(a, .push 0 γ) :: (μs ++ [(b, .pop 0 γ)]),
      by cases a <;> cases b <;> simp [List.reduceOption_append, hred],
      (MPDA.WellNested.pushPop (MPDA.wellNested_of_configLTS_mTr_one hrun) .nil).configLTS_mTr
        (.stepL h₁ ((MPDA.configLTS_mTr_state hrun).comp _ (.single _ h₂))) _⟩

private theorem eval_of_produces {M : PDA State T Γ} [Finite State] (hfin : M.FiniteTransitions)
    {u v : List (Symbol T (Option (State × State)))} (hp : (M.toCFG hfin).Produces u v)
    {xs : List T} (h : Eval M v xs) : Eval M u xs := by
  obtain ⟨r, hr, hrw⟩ := hp
  obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
  obtain ⟨_, _, rfl, hxy, hz⟩ := eval_append.mp h
  obtain ⟨x, y, rfl, hx, hy⟩ := eval_append.mp hxy
  exact eval_append.mpr ⟨x ++ y, _, rfl,
    eval_append.mpr ⟨x, y, rfl, hx, ⟨y, [], by simp, eval_of_rule hfin hr hy, rfl⟩⟩, hz⟩

/-- `PDA.toCFG` generates the exact same language as `M`. -/
theorem language_toCFG (M : PDA State T Γ) [Finite State] (hfin : M.FiniteTransitions) :
    (M.toCFG hfin).language = Acceptor.language M := by
  ext xs
  rw [ContextFreeGrammar.mem_language_iff, Acceptor.mem_language]
  refine ⟨fun hder => ?_, fun hacc => ?_⟩
  · simpa [Eval, EvalSym, toCFG] using
      hder.head_induction_on (motive := fun u _ => Eval M u xs) (eval_map_terminal M xs)
        (fun hp _ => eval_of_produces hfin hp)
  · obtain ⟨s, hs, t, ht, μs, hred, hrun⟩ := (PDA.accepts_iff M xs).mp hacc
    simpa [toCFG, hred] using (toCFG_produces_of_mem hfin
      ((mem_toCFG_rules hfin).mpr (Or.inl ⟨s, hs, t, ht, rfl⟩))).trans_derives
      (derives_of_wellNested hfin (MPDA.wellNested_of_configLTS_mTr_one hrun)
        (MPDA.configLTS_mTr_state hrun))

end ToCFG

/-- Every language accepted by a finite-state, finite-transition `PDA` (with states in any
universe) is context-free. -/
theorem isContextFree_language {State T Γ : Type*} [Finite State] (M : PDA State T Γ)
    (hfin : M.FiniteTransitions) : (Acceptor.language M).IsContextFree := by
  obtain ⟨nS, ⟨eS⟩⟩ := Finite.exists_equiv_fin State
  exact ⟨(M.reindex eS (Equiv.refl Γ)).toCFG (M.reindex_finiteTransitions eS (Equiv.refl Γ) hfin),
    by rw [language_toCFG, language_reindex]⟩

end PDA

end Cslib.Automata

/-! ### Equivalence theorems for context-free languages -/

section Equivalences

variable {T : Type*} {L : Language T}

/-- A language over an arbitrary alphabet is context-free if and only if it is accepted by a finite
`PDA` (final state and empty stack) with finitely many transitions. -/
theorem Language.isContextFree_iff_exists_pda :
    L.IsContextFree ↔
      ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ) (M : PDA State T Γ),
        M.FiniteTransitions ∧ Acceptor.language M = L := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨nS, ⟨eS⟩⟩ := Finite.exists_equiv_fin (Option (PushdownRule.SimState g.toPushdownRules))
    obtain ⟨nΓ, ⟨eΓ⟩⟩ := Finite.exists_equiv_fin g.ActiveSymbol
    exact ⟨Fin nS, Fin nΓ, inferInstance, inferInstance, g.toPDA.reindex eS eΓ,
      g.toPDA.reindex_finiteTransitions eS eΓ g.toPDA_finiteTransitions,
      by rw [PDA.language_reindex, ContextFreeGrammar.language_toPDA]⟩
  · rintro ⟨State, Γ, _, _, M, hfin, rfl⟩
    exact ⟨M.toCFG hfin, M.language_toCFG hfin⟩

/-- A language over an arbitrary alphabet is context-free if and only if it is accepted by a finite
`PDA.FinalState` (final state with arbitrary final stack) with finitely many transitions. -/
theorem Language.isContextFree_iff_exists_pdaFinalState :
    L.IsContextFree ↔
      ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ) (M : PDA.FinalState State T Γ),
        M.FiniteTransitions ∧ Acceptor.language M = L := by
  rw [Language.isContextFree_iff_exists_pda]
  exact ⟨fun ⟨S, Γ, _, _, M, hfin, hL⟩ => ⟨_, _, inferInstance, inferInstance, M.toFinalState,
      M.toFinalState_finiteTransitions (Set.toFinite _) (Set.toFinite _) hfin,
      hL ▸ M.language_toFinalState⟩,
    fun ⟨S, Γ, _, _, M, hfin, hL⟩ => ⟨_, _, inferInstance, inferInstance, M.toPDA,
      M.toPDA_finiteTransitions (Set.toFinite _) hfin, hL ▸ M.language_toPDA⟩⟩

/-- A language over an arbitrary alphabet is context-free if and only if it is accepted by a finite
`PDA.EmptyStack` (empty stack in any state, from an initial stack symbol) with finitely many
transitions. -/
theorem Language.isContextFree_iff_exists_pdaEmptyStack :
    L.IsContextFree ↔
      ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ) (M : PDA.EmptyStack State T Γ),
        M.FiniteTransitions ∧ Acceptor.language M = L := by
  rw [Language.isContextFree_iff_exists_pda]
  exact ⟨fun ⟨S, Γ, _, _, M, hfin, hL⟩ => ⟨_, _, inferInstance, inferInstance, M.toEmptyStack,
      M.toEmptyStack_finiteTransitions (Set.toFinite _) hfin, hL ▸ M.language_toEmptyStack⟩,
    fun ⟨S, Γ, _, _, M, hfin, hL⟩ => ⟨_, _, inferInstance, inferInstance, M.toPDA,
      M.toPDA_finiteTransitions (Set.toFinite _) hfin, hL ▸ M.language_toPDA⟩⟩

/-- Over a finite alphabet, a language is context-free if and only if it is accepted by a finite
`PDA` (final state and empty stack), as in [AutebertBerstelBoasson1997, Section 5.1] and
[Hopcroft2006, Sections 6.2–6.3]. -/
theorem Language.isContextFree_iff_exists_pda_of_finite [Finite T] :
    L.IsContextFree ↔
      ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ) (M : PDA State T Γ),
        Acceptor.language M = L := by
  rw [Language.isContextFree_iff_exists_pda]
  exact ⟨fun ⟨S, Γ, hS, hΓ, M, _, hL⟩ => ⟨S, Γ, hS, hΓ, M, hL⟩,
    fun ⟨S, Γ, hS, hΓ, M, hL⟩ => ⟨S, Γ, hS, hΓ, M, MPDA.FiniteTransitions.of_finite M.toMPDA, hL⟩⟩

/-- Over a finite alphabet, a language is context-free if and only if it is accepted by a finite
`PDA.FinalState` (final state with arbitrary final stack). -/
theorem Language.isContextFree_iff_exists_pdaFinalState_of_finite [Finite T] :
    L.IsContextFree ↔
      ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ) (M : PDA.FinalState State T Γ),
        Acceptor.language M = L := by
  rw [Language.isContextFree_iff_exists_pdaFinalState]
  exact ⟨fun ⟨S, Γ, hS, hΓ, M, _, hL⟩ => ⟨S, Γ, hS, hΓ, M, hL⟩,
    fun ⟨S, Γ, hS, hΓ, M, hL⟩ => ⟨S, Γ, hS, hΓ, M, MPDA.FiniteTransitions.of_finite M.toMPDA, hL⟩⟩

/-- Over a finite alphabet, a language is context-free if and only if it is accepted by a finite
`PDA.EmptyStack` (empty stack in any state, from an initial stack symbol). -/
theorem Language.isContextFree_iff_exists_pdaEmptyStack_of_finite [Finite T] :
    L.IsContextFree ↔
      ∃ (State Γ : Type) (_ : Finite State) (_ : Finite Γ) (M : PDA.EmptyStack State T Γ),
        Acceptor.language M = L := by
  rw [Language.isContextFree_iff_exists_pdaEmptyStack]
  exact ⟨fun ⟨S, Γ, hS, hΓ, M, _, hL⟩ => ⟨S, Γ, hS, hΓ, M, hL⟩,
    fun ⟨S, Γ, hS, hΓ, M, hL⟩ =>
      ⟨S, Γ, hS, hΓ, M, PDA.EmptyStack.FiniteTransitions.of_finite M, hL⟩⟩

end Equivalences
