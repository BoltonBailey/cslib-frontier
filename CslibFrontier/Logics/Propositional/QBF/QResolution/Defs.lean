/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.QBF
public import CslibFrontier.Logics.Propositional.Resolution
public import CslibFrontier.Logics.Propositional.CNF.Tautology

/-!
# Prenex CNF formulas, quantifier prefixes, and Q- and QU-Resolution derivations

Defines quantified Boolean formulas in prenex conjunctive normal form (`PCNF`), their quantifier
prefix metadata (`prefVarsList`, `prefVars`, `quantOf?`, `isEx`, `isAll`, `level`, `prefixQBF`,
`toQBF`, `WellFormed`), and line-based **Q-Resolution** (`allowUniv = false`,
[KleineBuningKarpinskiFlogel1995]) and **QU-Resolution** (`allowUniv = true`, [VanGelder2012])
derivations (`PCNF.IsProof`, `PCNF.RefutableInSize`), together with core structural invariants.

## Main definitions

* `Cslib.Logic.PL.QBF.PCNF`: prenex CNF formula with quantifier prefix and CNF matrix.
* `Cslib.Logic.PL.QBF.PCNF.IsProof`: Q-Resolution / QU-Resolution proof derivation.
* `Cslib.Logic.PL.QBF.PCNF.RefutableInSize`: size-bounded Q- and QU-Resolution refutability.

## References

* [H. Kleine Büning, M. Karpinski, A. Flögel, *Resolution for Quantified Boolean Formulas*]
  [KleineBuningKarpinskiFlogel1995]
* [A. Van Gelder, *Contributions to the Theory of Practical Quantified Boolean Formula Solving*]
  [VanGelder2012]
-/

public section

namespace Cslib.Logic.PL.QBF

open Cslib.Logic.PL

/-! ### Prenex CNF formulas and quantifier prefixes -/

/-- A quantified Boolean formula in prenex conjunctive normal form (`PCNF`): a list of quantifier
blocks `(isEx, vs)` ordered from outermost to innermost (`true` for `∃`, `false` for `∀`, matching
`QBF.blocks`) followed by a `CNF` matrix. -/
structure PCNF (V : Type*) where
  /-- Quantifier prefix blocks ordered from outermost to innermost (`true` = `∃`, `false` = `∀`). -/
  pref : List (Bool × List V)
  /-- Propositional matrix in conjunctive normal form. -/
  matrix : CNF V
  deriving DecidableEq

namespace PCNF

section Prefix

variable {V : Type*}

/-- Flattened list of variables occurring in a quantifier prefix. -/
@[expose] def prefVarsList (pref : List (Bool × List V)) : List V :=
  (pref.map Prod.snd).flatten

/-- All bound variables occurring in `Φ.pref`. -/
@[expose] def prefVars (Φ : PCNF V) : List V :=
  prefVarsList Φ.pref

/-- Embed a quantifier prefix around an arbitrary `QBF` body. -/
@[expose] def prefixQBF (pref : List (Bool × List V)) (ψ : QBF V) : QBF V :=
  pref.foldr (fun p acc => if p.1 then QBF.exs p.2 acc else QBF.alls p.2 acc) ψ

/-- Convert a prenex CNF `Φ` into a canonical `Cslib.Logic.PL.QBF`. -/
@[expose] def toQBF (Φ : PCNF V) : QBF V :=
  prefixQBF Φ.pref (QBF.ofCNF Φ.matrix)

/-- A `PCNF` is well-formed when all variables in its prefix are distinct and every matrix variable
is bound by the prefix. -/
@[expose] def WellFormed (Φ : PCNF V) : Prop :=
  Φ.prefVars.Nodup ∧ ∀ v ∈ Φ.matrix.vars, v ∈ Φ.prefVars

/-- The empty quantifier prefix binds no variables. -/
@[simp] theorem prefVarsList_nil : prefVarsList ([] : List (Bool × List V)) = [] := rfl

/-- Prepending a quantifier block prepends its variables to `prefVarsList`. -/
@[simp] theorem prefVarsList_cons (q : Bool) (vs : List V) (rest : List (Bool × List V)) :
    prefVarsList ((q, vs) :: rest) = vs ++ prefVarsList rest := rfl

/-- Concatenating two quantifier prefixes appends their flattened variable lists. -/
theorem prefVarsList_append (p₁ p₂ : List (Bool × List V)) :
    prefVarsList (p₁ ++ p₂) = prefVarsList p₁ ++ prefVarsList p₂ := by
  simp [prefVarsList]

/-- Embedding an empty prefix around `ψ` leaves `ψ` unchanged. -/
@[simp] theorem prefixQBF_nil (ψ : QBF V) : prefixQBF [] ψ = ψ := rfl

/-- Embedding an existential block applies `QBF.exs`. -/
@[simp] theorem prefixQBF_cons_true (vs : List V) (rest : List (Bool × List V)) (ψ : QBF V) :
    prefixQBF ((true, vs) :: rest) ψ = QBF.exs vs (prefixQBF rest ψ) := rfl

/-- Embedding a universal block applies `QBF.alls`. -/
@[simp] theorem prefixQBF_cons_false (vs : List V) (rest : List (Bool × List V)) (ψ : QBF V) :
    prefixQBF ((false, vs) :: rest) ψ = QBF.alls vs (prefixQBF rest ψ) := rfl

variable [DecidableEq V]

/-- Quantifier polarity (`true` = `∃`, `false` = `∀`) and 0-based block index of variable `v`
within prefix `pref`, returning the outermost occurrence if bound. -/
@[expose] def quantOf? : List (Bool × List V) → V → Option (Bool × ℕ)
  | [], _ => none
  | (q, vs) :: rest, v =>
      if v ∈ vs then some (q, 0)
      else (quantOf? rest v).map fun p => (p.1, p.2 + 1)

/-- Whether `v` is bound existentially in `Φ`. -/
@[expose] def isEx (Φ : PCNF V) (v : V) : Bool :=
  match quantOf? Φ.pref v with
  | some (true, _) => true
  | _ => false

/-- Whether `v` is bound universally in `Φ`. -/
@[expose] def isAll (Φ : PCNF V) (v : V) : Bool :=
  match quantOf? Φ.pref v with
  | some (false, _) => true
  | _ => false

/-- Block depth (0-based from outermost) of `v` in `Φ`, or `0` if unbound. -/
@[expose] def level (Φ : PCNF V) (v : V) : ℕ :=
  match quantOf? Φ.pref v with
  | some (_, k) => k
  | none => 0

/-- A variable appears in `prefVarsList pref` iff `quantOf? pref v` succeeds. -/
theorem mem_prefVarsList_iff_quantOf? {pref : List (Bool × List V)} {v : V} :
    v ∈ prefVarsList pref ↔ (quantOf? pref v).isSome := by
  induction pref with
  | nil => simp [quantOf?]
  | cons p rest ih =>
    rcases p with ⟨q, vs⟩
    by_cases hv : v ∈ vs <;> simp [quantOf?, hv, ih]

/-- Every prefix variable of `Φ` is either existential or universal. -/
theorem isEx_or_isAll_of_mem_prefVars {Φ : PCNF V} {v : V} (hv : v ∈ Φ.prefVars) :
    Φ.isEx v = true ∨ Φ.isAll v = true := by
  have hsome := mem_prefVarsList_iff_quantOf?.1 hv
  rcases hq : quantOf? Φ.pref v with _ | ⟨_ | _, _⟩ <;> simp [isEx, isAll, hq] at hsome ⊢

/-- An existential variable of `Φ` is not universal. -/
theorem not_isAll_of_isEx {Φ : PCNF V} {v : V} (h : Φ.isEx v = true) : Φ.isAll v = false := by
  rcases hq : quantOf? Φ.pref v with _ | ⟨_ | _, _⟩ <;> simp [isEx, isAll, hq] at h ⊢

/-- The free variables of `prefixQBF pref ψ` are those of `ψ` not bound in `pref`. -/
theorem freeVars_prefixQBF (pref : List (Bool × List V)) (ψ : QBF V) :
    (prefixQBF pref ψ).freeVars = ψ.freeVars \ (prefVarsList pref).toFinset := by
  induction pref with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨_ | _, vs⟩ <;>
      simp only [prefixQBF_cons_true, prefixQBF_cons_false, prefVarsList_cons,
        List.toFinset_append, QBF.freeVars_exs, QBF.freeVars_alls, ih] <;> ext v <;> simp <;> tauto

/-- Every well-formed `PCNF` represents a closed `QBF`. -/
theorem WellFormed.closed_toQBF {Φ : PCNF V} (hwf : Φ.WellFormed) : Φ.toQBF.Closed := by
  unfold QBF.Closed toQBF
  rw [freeVars_prefixQBF]
  ext v
  simp only [Finset.mem_sdiff, List.mem_toFinset, QBF.mem_freeVars_ofCNF, Finset.notMem_empty,
    iff_false, not_and]
  exact fun hv => not_not.2 (hwf.2 v hv)

/-- A clause is non-tautological iff it contains no literal together with its negation. -/
theorem isTautClause_eq_false_iff {c : Clause V} :
    CNF.isTautClause c = false ↔ ∀ l ∈ c, Std.Internal.Sat.Literal.negate l ∉ c := by
  simp [CNF.isTautClause]

end Prefix

end PCNF

/-! ### Q-Resolution and QU-Resolution proofs -/

section Proofs

variable {V : Type*} [DecidableEq V]

/-- A **Q-Resolution** (`allowUniv = false`, [KleineBuningKarpinskiFlogel1995]) or
**QU-Resolution** (`allowUniv = true`, [VanGelder2012]) derivation from `Φ`, listed from last line
to first. Tautological axioms and tautological resolvents are disallowed. -/
inductive PCNF.IsProof (allowUniv : Bool) (Φ : PCNF V) : List (Clause V) → Prop
  /-- The empty proof. -/
  | nil : PCNF.IsProof allowUniv Φ []
  /-- A non-tautological clause of `Φ.matrix`. -/
  | axiom_ {ls : List (Clause V)} {c : Clause V} (h : PCNF.IsProof allowUniv Φ ls)
      (hc : c ∈ Φ.matrix) (hnt : CNF.isTautClause c = false) :
      PCNF.IsProof allowUniv Φ (c :: ls)
  /-- Resolving two earlier clauses on `v` (existential in Q-Res; existential or universal in
  QU-Res), provided the resolvent is not tautological. -/
  | resolvent {ls : List (Clause V)} {c₁ c₂ : Clause V} (v : V)
      (h : PCNF.IsProof allowUniv Φ ls) (h₁ : c₁ ∈ ls) (h₂ : c₂ ∈ ls)
      (hv : Φ.isEx v = true ∨ (allowUniv = true ∧ Φ.isAll v = true))
      (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂)
      (hnt : CNF.isTautClause (c₁.resolvent c₂ v) = false) :
      PCNF.IsProof allowUniv Φ (c₁.resolvent c₂ v :: ls)
  /-- Universal reduction: remove literals of a universal variable `u` provided every existential
  variable occurring in `c` lies strictly outside `u` in `Φ.pref`. -/
  | univRed {ls : List (Clause V)} {c : Clause V} (u : V)
      (h : PCNF.IsProof allowUniv Φ ls) (hc : c ∈ ls) (hu : Φ.isAll u = true)
      (hred : ∀ l ∈ c, Φ.isEx l.1 = true → Φ.level l.1 < Φ.level u) :
      PCNF.IsProof allowUniv Φ (c.filter (fun l => decide (l.1 ≠ u)) :: ls)

/-- `Φ` has a `Q-Resolution` (`allowUniv = false`) or `QU-Resolution` (`allowUniv = true`)
refutation with at most `s` lines. -/
@[expose] def PCNF.RefutableInSize (allowUniv : Bool) (Φ : PCNF V) (s : ℕ) : Prop :=
  ∃ ls, Φ.IsProof allowUniv ls ∧ [] ∈ ls ∧ ls.length ≤ s

namespace PCNF

/-- Line-invariant induction principle for `Q-Resolution` and `QU-Resolution` derivations: any
clause property preserved by axioms, resolution, and universal reduction holds on every line. -/
theorem IsProof.forall_mem {allowUniv : Bool} {Φ : PCNF V} {ls : List (Clause V)}
    {P : Clause V → Prop} (h : Φ.IsProof allowUniv ls)
    (hax : ∀ {c}, c ∈ Φ.matrix → CNF.isTautClause c = false → P c)
    (hres : ∀ {ls' c₁ c₂} (v : V), Φ.IsProof allowUniv ls' → (∀ x ∈ ls', x ∈ ls) →
      c₁ ∈ ls' → c₂ ∈ ls' → (c₁.resolvent c₂ v ∈ ls) →
      (Φ.isEx v = true ∨ (allowUniv = true ∧ Φ.isAll v = true)) →
      (v, true) ∈ c₁ → (v, false) ∈ c₂ → CNF.isTautClause (c₁.resolvent c₂ v) = false →
      P c₁ → P c₂ → P (c₁.resolvent c₂ v))
    (huniv : ∀ {ls' c} (u : V), Φ.IsProof allowUniv ls' → c ∈ ls' → Φ.isAll u = true →
      (∀ l ∈ c, Φ.isEx l.1 = true → Φ.level l.1 < Φ.level u) →
      P c → P (c.filter fun l => decide (l.1 ≠ u))) :
    ∀ {c}, c ∈ ls → P c := by
  have hgo : ∀ {ls' : List (Clause V)}, Φ.IsProof allowUniv ls' → (∀ x ∈ ls', x ∈ ls) →
      ∀ {c}, c ∈ ls' → P c := by
    intro ls' h' hsub
    induction h' with
    | nil =>
      intro _ hc
      simp at hc
    | axiom_ _ hc hnt ih =>
      intro c hcm
      exact (List.mem_cons.1 hcm).elim (· ▸ hax hc hnt)
        (ih fun _ hx => hsub _ (List.mem_cons_of_mem _ hx))
    | resolvent v hp h₁ h₂ hv hv₁ hv₂ hnt ih =>
      intro c hcm
      have hsub' : ∀ x ∈ _, x ∈ ls := fun _ hx => hsub _ (List.mem_cons_of_mem _ hx)
      exact (List.mem_cons.1 hcm).elim
        (· ▸ hres v hp hsub' h₁ h₂ (hsub _ List.mem_cons_self) hv hv₁ hv₂ hnt (ih hsub' h₁)
          (ih hsub' h₂))
        (ih hsub')
    | univRed u hp hc hu hred ih =>
      intro c hcm
      have hsub' : ∀ x ∈ _, x ∈ ls := fun _ hx => hsub _ (List.mem_cons_of_mem _ hx)
      exact (List.mem_cons.1 hcm).elim (· ▸ huniv u hp hc hu hred (ih hsub' hc)) (ih hsub')
  intro c
  exact hgo h fun _ hx => hx

/-- Every `Q-Resolution` derivation is also a `QU-Resolution` derivation (`Q-Res ≤_p QU-Res`). -/
theorem IsProof.mono_allowUniv {Φ : PCNF V} {ls : List (Clause V)}
    (h : Φ.IsProof false ls) : Φ.IsProof true ls := by
  induction h with
  | nil => exact .nil
  | axiom_ _ hc hnt ih => exact .axiom_ ih hc hnt
  | resolvent v _ h₁ h₂ hv hv₁ hv₂ hnt ih =>
    exact .resolvent v ih h₁ h₂ (hv.elim Or.inl fun ⟨habs, _⟩ => Bool.noConfusion habs) hv₁ hv₂ hnt
  | univRed u _ hc hu hred ih => exact .univRed u ih hc hu hred

/-- `RefutableInSize` weakens monotonically from `Q-Resolution` to `QU-Resolution`. -/
theorem RefutableInSize.of_qRes {Φ : PCNF V} {s : ℕ} (h : Φ.RefutableInSize false s) :
    Φ.RefutableInSize true s :=
  let ⟨ls, hpf, hnil, hlen⟩ := h
  ⟨ls, hpf.mono_allowUniv, hnil, hlen⟩

/-- `RefutableInSize` is monotone in the size bound `s`. -/
theorem RefutableInSize.mono {allowUniv : Bool} {Φ : PCNF V} {s t : ℕ}
    (h : Φ.RefutableInSize allowUniv s) (hst : s ≤ t) : Φ.RefutableInSize allowUniv t :=
  let ⟨ls, hpf, hnil, hlen⟩ := h
  ⟨ls, hpf, hnil, hlen.trans hst⟩

/-- Every line of a `Q-Resolution` or `QU-Resolution` derivation is non-tautological. -/
theorem IsProof.isTautClause_eq_false {allowUniv : Bool} {Φ : PCNF V} {ls : List (Clause V)}
    (h : Φ.IsProof allowUniv ls) {c : Clause V} (hc : c ∈ ls) : CNF.isTautClause c = false :=
  h.forall_mem (fun _ hnt => hnt) (fun _ _ _ _ _ _ _ _ _ hnt _ _ => hnt)
    (fun _ _ _ _ _ ih => isTautClause_eq_false_iff.2 fun l hl hneg =>
      isTautClause_eq_false_iff.1 ih l (List.mem_filter.1 hl).1 (List.mem_filter.1 hneg).1) hc

/-- Every variable occurring in any line of `ls` occurs in `Φ.matrix`. -/
theorem IsProof.fst_mem_vars {allowUniv : Bool} {Φ : PCNF V} {ls : List (Clause V)}
    (h : Φ.IsProof allowUniv ls) {c : Clause V} (hc : c ∈ ls) {l : Literal V} (hl : l ∈ c) :
    l.1 ∈ Φ.matrix.vars :=
  h.forall_mem (P := fun d => ∀ l ∈ d, l.1 ∈ Φ.matrix.vars)
    (fun hc' _ _ hl' => List.mem_map.2 ⟨_, List.mem_flatten.2 ⟨_, hc', hl'⟩, rfl⟩)
    (fun _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ _ hl' =>
      (Clause.mem_resolvent.1 hl').elim (fun ⟨h1, _⟩ => ih₁ _ h1) (fun ⟨h2, _⟩ => ih₂ _ h2))
    (fun _ _ _ _ _ ih _ hl' => ih _ (List.mem_filter.1 hl').1) hc l hl

/-- Placing one proof on top of another from the same formula yields a proof. -/
theorem IsProof.append {allowUniv : Bool} {Φ : PCNF V} {ls ls' : List (Clause V)}
    (h : Φ.IsProof allowUniv ls) (h' : Φ.IsProof allowUniv ls') :
    Φ.IsProof allowUniv (ls ++ ls') := by
  induction h with
  | nil => exact h'
  | axiom_ _ hc hnt ih => exact .axiom_ ih hc hnt
  | resolvent v _ h₁ h₂ hv hv₁ hv₂ hnt ih =>
    exact .resolvent v ih (List.mem_append_left _ h₁) (List.mem_append_left _ h₂) hv hv₁ hv₂ hnt
  | univRed u _ hc hu hred ih =>
    exact .univRed u ih (List.mem_append_left _ hc) hu hred

end PCNF

end Proofs

end Cslib.Logic.PL.QBF
