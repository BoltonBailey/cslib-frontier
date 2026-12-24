/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.LRAT
public import CslibFrontier.Logics.Propositional.PseudoBoolean.Output
public import CslibFrontier.Logics.Propositional.PseudoBoolean.Text.Names

/-!
# OPB and DIMACS formula parsers for VeriPB

This module parses OPB constraints, objectives, preserved sets, labelled OPB instances
(`Cslib.Logic.PL.VeriPB.Text.parseOPBLabelled`, `Cslib.Logic.PL.VeriPB.Text.parseOPB`), and DIMACS
CNF formulas (`Cslib.Logic.PL.VeriPB.Text.parseDIMACS`) on top of the variable-name lexer in
`CslibFrontier.Logics.Propositional.PseudoBoolean.Text.Names`.
-/

public section

namespace Cslib.Logic.PL.VeriPB.Text

/-! ### Constraints -/

/-- The terms `a ℓ` of a constraint or an objective, up to the relation, `;` or `:`, as an integer
linear form and a constant: that contributed by negative literals (`a ¬x = a - a x`) and, in an
objective, a final constant term, with the literals read by `lit` (`Names.lit?` in a proof,
`Names.opbLit?` in an instance). Every literal requires an explicit integer coefficient, so bare
literals and non-linear product terms `a ℓ₁ ℓ₂` are rejected. A constraint never ends in `;` or `:`
before its relation, so `constr` still rejects a constant there. -/
@[expose] def terms (lit : String → Option (Literal ℕ)) :
    List String → List (ℕ × ℤ) → ℤ → Option (List (ℕ × ℤ) × ℤ × List String)
  | [], _, _ => none
  | t :: ts, L, k =>
    if t == ">=" || t == "<=" || t == "=" || t == ";" || t == ":" then some (L, k, t :: ts)
    else
      match int? t with
      | some a =>
        -- A coefficient and a literal; a coefficient before `;` or `:` is the constant of an
        -- objective.
        match ts with
        | u :: rest =>
          if u == ";" || u == ":" then some (L, k + a, u :: rest)
          else
            match lit u with
            | some (v, true) => terms lit rest (PBConstr.insertCoeff v a L) k
            | some (v, false) => terms lit rest (PBConstr.insertCoeff v (-a) L) (k + a)
            | none => none
        | [] => none
      | none => none

/-- A constraint `∑ aᵢ ℓᵢ ⋈ A`, its literals read by `lit`: one or two constraints `≥` (`=` gives
two), and the rest. -/
@[expose] def constr (lit : String → Option (Literal ℕ)) (ts : List String) :
    Option (List PBConstr × List String) :=
  match terms lit ts [] 0 with
  | some (L, k, rel :: d :: rest) =>
    match int? d with
    | none => none
    | some A =>
      let ge := PBConstr.fromLinear L (A - k)
      let le := PBConstr.fromLinear (L.map fun e => (e.1, -e.2)) (k - A)
      if rel == ">=" then some ([ge], rest)
      else if rel == "<=" then some ([le], rest)
      else if rel == "=" then some ([ge, le], rest)
      else none
  | _ => none

/-- A single constraint `∑ aᵢ ℓᵢ >= A`, as in proof steps. -/
@[expose] def geq (N : Names) (ts : List String) : Option (PBConstr × List String) :=
  match ts.head? with
  | none => none
  | some _ =>
    match constr N.lit? ts with
    | some ([c], rest) => some (c, rest)
    | _ => none

/-! ### Formulas -/

/-- **A constraint label** `@l` of an instance (§5 of the documentation; VeriPB 3.0.2 also
reads them in instances): `@` followed by one or more name characters
(`Cslib.Logic.PL.VeriPB.Text.isNameChar`). This is the rule `@[a-zA-Z0-9_\-\^\[\]\{\}]+` of
`OPBToken::Label` in `opb_token.rs` of `veripb-parser` 0.1.2. -/
@[expose] def isLabel (t : String) : Bool :=
  match t.toList with
  | '@' :: c :: cs => (c :: cs).all isNameChar
  | _ => false

/-- The constraints of OPB lines, given as token lists, with OPB names, and their labels, each
with the number of the constraint it names, the first constraint having the number `k`. A line
carries no label or one label for each constraint it stands for, in the order of the
constraints (two for an equality), as in `parse_opb_from_file_given_var_manager` of
`veripb-parser` 0.1.2. -/
@[expose] def opbLines (N : Names) (k : ℕ) :
    List (List String) → Option (List PBConstr × List (String × ℕ))
  | [] => some ([], [])
  | [] :: ls => opbLines N k ls
  | (t :: ts) :: ls =>
    if startsWithChar '*' t then opbLines N k ls
    else
      let (lb, body) := (t :: ts).span isLabel
      match constr N.opbLit? body with
      | some (cs, [";"]) =>
        if lb.isEmpty || lb.length == cs.length then
          (opbLines N (k + cs.length) ls).map fun (F, L) => (cs ++ F, lb.zipIdx k ++ L)
        else none
      | _ => none

/-- An objective `∑ wᵢ ℓᵢ [k]` with an optional constant `k`, its literals read by `lit`, up to
`;` or `:`, and the rest from there: the OPB objective syntax, which `obju` reuses (§5.9). -/
@[expose] def objTerms (lit : String → Option (Literal ℕ)) (ts : List String) :
    Option (Objective × List String) :=
  match terms lit ts [] 0 with
  | some (L, k, t :: rest) => if t == ";" || t == ":" then some (⟨L, k⟩, t :: rest) else none
  | _ => none

/-- An objective line `min: ∑ wᵢ ℓᵢ [k];`, given its tokens after `min:`, with an optional
constant `k` and OPB names. -/
@[expose] def objective (N : Names) (ts : List String) : Option Objective :=
  match objTerms N.opbLit? ts with
  | some (f, [";"]) => some f
  | _ => none

/-- The variables of a `preserved:` line, up to `;`, with OPB names. -/
@[expose] def presVars (N : Names) : List String → Option (List ℕ)
  | [";"] => some []
  | t :: ts =>
    (if isOPBName t then N.var? t else none).bind fun v => (presVars N ts).map (v :: ·)
  | [] => none

/-- **An OPB instance with the names `N`, and the labels of its constraints**
(`Cslib.Logic.PL.VeriPB.Instance`): comment lines starting with `*`, an optional objective line
`min: …;` and an optional preserved-set line `preserved: …;`, in either order, before the
constraints, and one constraint per line, which may start with labels
(`Cslib.Logic.PL.VeriPB.Text.isLabel`): none, or one for each constraint the line stands for.
Its variables have OPB names (`Cslib.Logic.PL.VeriPB.Text.isOPBName`, read by
`Cslib.Logic.PL.VeriPB.Text.Names.opbLit?`), so a name `$a` of an auxiliary variable is
rejected even when `N` knows it. The labels come in the order of the text, each with the
number of the constraint it names, the constraints being numbered from `1` (§5.1), so a later
label of the same name takes precedence, as in VeriPB. They do not change the instance; a proof
in the augmented format may refer to them (`Cslib.Logic.PL.VeriPB.Elab.checkAugmented`). CakePB
(CakeML `14856fcf`) reads an instance with any number of labels on a line, and ignores them. -/
@[expose] def parseOPBLabelled (N : Names) (s : String) :
    Option (Instance × List (String × ℕ)) :=
  match opbTokenLines s with
  | ("min:" :: ts) :: ("preserved:" :: ps) :: ls
  | ("preserved:" :: ps) :: ("min:" :: ts) :: ls =>
    (objective N ts).bind fun f => (presVars N ps).bind fun P =>
      (opbLines N 1 ls).map fun (F, L) => (⟨F, some f, some P⟩, L)
  | ("min:" :: ts) :: ls =>
    (objective N ts).bind fun f => (opbLines N 1 ls).map fun (F, L) => (⟨F, some f, none⟩, L)
  | ("preserved:" :: ps) :: ls =>
    (presVars N ps).bind fun P => (opbLines N 1 ls).map fun (F, L) => (⟨F, none, some P⟩, L)
  | ls => (opbLines N 1 ls).map fun (F, L) => (⟨F, none, none⟩, L)

/-- **An OPB instance with the names `N`** (`Cslib.Logic.PL.VeriPB.Text.parseOPBLabelled`,
without the labels). An input is read with its own names
(`Cslib.Logic.PL.VeriPB.Text.parseOPB`), an output formula with the names of its proof. -/
@[expose] def parseOPBWith (N : Names) (s : String) : Option Instance :=
  (parseOPBLabelled N s).map (·.1)

/-- **An OPB instance** (`Cslib.Logic.PL.VeriPB.Text.parseOPBWith`), read with its own names
(`Cslib.Logic.PL.VeriPB.Text.opbNames`): the variable `v` is named
`(opbNames s).name v`. An instance with standard names `xN` only has the variables `N - 1`. -/
@[expose] def parseOPB (s : String) : Option Instance := parseOPBWith (opbNames s) s

/-- **The labels do not change the instance**: an instance read with the labels of its
constraints (`Cslib.Logic.PL.VeriPB.Text.parseOPBLabelled`) is the one
`Cslib.Logic.PL.VeriPB.Text.parseOPB` reads. -/
theorem parseOPB_eq_some_of_parseOPBLabelled {s : String} {I : Instance}
    {L : List (String × ℕ)} (h : parseOPBLabelled (opbNames s) s = some (I, L)) :
    parseOPB s = some I := by
  simp [parseOPB, parseOPBWith, h]

/-- An OPB instance is read with the names of its own text. -/
theorem parseOPB_eq_parseOPBWith (s : String) : parseOPB s = parseOPBWith (opbNames s) s := rfl

/-- The clauses of a DIMACS body over the variables `1, …, V`: nonzero integers of magnitude at
most `V`, each clause ended by the exact token `"0"`. -/
@[expose] def dimacsClauses (V : ℕ) : List String → List ℤ → Option (CNF ℕ)
  | [], [] => some []
  | [], _ :: _ => none
  | t :: ts, cur =>
    if t == "0" then (dimacsClauses V ts []).map (Clause.ofDIMACS cur.reverse :: ·)
    else
      match int? t with
      | some i => if i ≠ 0 ∧ i.natAbs ≤ V then dimacsClauses V ts (i :: cur) else none
      | none => none

/-- The non-empty token lines of a DIMACS text, stopping before the first line whose first token
starts with `%` (SATLIB end-of-formula marker, covering leading whitespace) and dropping lines
whose first token starts with `c` (comment lines, covering leading whitespace). Uses `plainTokens`
so inline `%` in header or clause lines is preserved and rejected rather than stripped as a
comment. -/
@[expose] def dimacsTokenLines (s : String) : List (List String) :=
  (((lines s).map plainTokens).takeWhile fun l => l.head?.all (!startsWithChar '%' ·)).filter
    fun l => l.head?.any (!startsWithChar 'c' ·)

/-- **A DIMACS CNF formula**: blank lines and comment lines whose first token starts with `c` are
ignored, a line whose first token starts with `%` ends the formula (as in SATLIB), then the header
`p cnf V C` and exactly `C` clauses over the variables `1, …, V`. -/
@[expose] def parseDIMACS (s : String) : Option (CNF ℕ) :=
  match dimacsTokenLines s with
  | ["p", "cnf", V, C] :: body =>
    match nat? V, nat? C with
    | some V, some C =>
      (dimacsClauses V body.flatten []).bind fun φ => if φ.length = C then some φ else none
    | _, _ => none
  | _ => none

/-! ### Regression checks -/

private example :
    (parseOPB "+1 x1 +1 x2 >= 1;\n").isSome ∧
    parseOPB "+1 x1 x2 >= 1;\n" = none ∧
    parseOPB "-1 x1 x2 >= 0;\n" = none ∧
    parseOPB "x1 >= 1;\n" = none ∧
    parseOPB "~x1 >= 1;\n" = none ∧
    parseOPB "min: +2 x1 x2;\n" = none ∧
    parseOPBWith (opbNames "+1 x1 +1 x2 >= 1;\n") "+1 x1 x2 >= 1;\n" = none := by
  decide

private example :
    (parseOPB "+1 x1 >= 1;\n% +1 ~x1 >= 1;\n").isNone ∧
    (parseOPB "+1 x1 >= 1; % tail\n").isNone ∧
    (parseOPB "* % comment\n+1 x1 >= 1;\n").isSome ∧
    (parseOPB "+1 x1 >= +0;\n").isSome ∧
    (parseOPB "+1 x1 >= -0;\n").isSome ∧
    (parseOPB "min: +0 x1 -0;\n+0 x1 -0 x2 >= -0;\n").isSome := by
  decide

private example :
    parseDIMACS "\np cnf 1 2\n1 0\n-1 0\n" = some [[(0, true)], [(0, false)]] ∧
    parseDIMACS "cfoo\np cnf 1 2\n1 0\n-1 0\n" = some [[(0, true)], [(0, false)]] ∧
    parseDIMACS "  c indented\np cnf 1 2\n1 0\n-1 0\n  %\n0\n" =
      some [[(0, true)], [(0, false)]] ∧
    parseDIMACS "p cnf 1 2\n1 0\n-1 0\n%\n0\n" = some [[(0, true)], [(0, false)]] ∧
    parseDIMACS "p cnf 1 1\n1 % -1\n0\n" = none ∧
    parseDIMACS "p cnf 1 1\n1 0 % tail\n" = none ∧
    parseDIMACS "p cnf 1 1\n-0\n" = none ∧
    parseDIMACS "p cnf 1 1\n+0\n" = none ∧
    parseDIMACS "p cnf 1 1\n-00\n" = none ∧
    parseDIMACS "p cnf 1 1\n+00\n" = none ∧
    parseDIMACS "p cnf 1 1\n00\n" = none ∧
    parseDIMACS "p cnf 1 1\n1 -0\n" = none ∧
    parseDIMACS "p cnf 1 1\n1 +0\n" = none ∧
    parseDIMACS "p cnf 1 1\n1 -00\n" = none ∧
    parseDIMACS "p cnf 1 1\n1 +00\n" = none ∧
    parseDIMACS "p cnf 1 1\n1 00\n" = none ∧
    parseDIMACS "p cnf 1 1\n1 0\n-1\n" = none := by
  decide

end Cslib.Logic.PL.VeriPB.Text

end
