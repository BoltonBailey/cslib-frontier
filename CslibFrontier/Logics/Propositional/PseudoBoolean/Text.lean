/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Fast
public import CslibFrontier.Logics.Propositional.PseudoBoolean.Text.Proof

/-!
# A text front end for the VeriPB kernel-proof checker

Parsers for the input formats of VeriPB [Bogaerts, Gocht, McCreesh and
Nordström][BogaertsGochtMcCreeshNordstrom2023] and for a fragment of the kernel proof format,
extended as described below, producing the abstract syntax checked by
`Cslib.Logic.PL.VeriPB.checkRed`:

* an OPB instance (`Cslib.Logic.PL.VeriPB.Text.parseOPB`, `Cslib.Logic.PL.VeriPB.Instance`): an
  optional objective line `min: ∑ wᵢ ℓᵢ [k];`, with an optional constant `k`, and an optional
  preserved-set line `preserved: x₁ … xₙ;`, in either order, before the constraints
  (`Cslib.Logic.PL.VeriPB.Objective`), then one constraint `∑ aᵢ ℓᵢ ⋈ A;` per line with `⋈` one
  of `>=`, `<=`, `=`, an equality counting as the two constraints `≥` and `≤` in this order; lines
  starting with `*` are comments. A constraint line may start with labels `@l`, one for each
  constraint it stands for, as VeriPB 3.0.2 reads them; they name the constraints for a proof in
  the augmented format, and do not change the instance
  (`Cslib.Logic.PL.VeriPB.Text.parseOPBLabelled`);
* a DIMACS CNF formula (`Cslib.Logic.PL.VeriPB.Text.parseDIMACS`): the header `p cnf V C`, then
  exactly `C` clauses over the variables `1, …, V`, its clause `1 -2 3 0` read as the constraint
  `x1 + ~x2 + x3 >= 1` (`Cslib.Logic.PL.Clause.toPB`);
* a proof: the header `pseudo-Boolean proof version 3.0`, the line `f N;` checked against the
  number of constraints, the derivation steps, an output section (§4.2), `NONE` (for
  `Cslib.Logic.PL.VeriPB.Text.parseProof`) or a guarantee `DERIVABLE`, `EQUISATISFIABLE`,
  `EQUIOPTIMAL` or `EQUIENUMERABLE` with `FILE` or `IMPLICIT` (CakePB parses only `FILE`), a
  conclusion `UNSAT : id`, `SAT [: ρ]`,
  `BOUNDS lb : id ub [: ρ]` (§4.3, with `INF` for an infinite bound), `ENUMERATION_PARTIAL n`,
  `ENUMERATION_COMPLETE n : id` or `NONE`, and
  `end pseudo-Boolean proof;`.

**Supported fragment and extensions.** The parser accepts a fragment of the kernel format (§6.1 of
the VeriPB/CakePB documentation, 22 June 2026 edition), with extensions from the augmented format.
First, the line `f N;` is optional, as in the general format (§4.1). The kernel format requires it
as the first command after the header (§6.1), but a proof without it is accepted and checked against
the parsed formula. Second, `red`, `dom`, the checked `delc` and `obju` may omit their subproof, and
a goal is also autoproven when it is a constraint of the database up to the order of its terms
(`Cslib.Logic.PL.VeriPB.sameUpToOrder`). `preserved_add` and `preserved_rm` may also omit
`: subproof … qed;`, but then only a goal of degree `0` after normalization is autoproven, not one
that is a constraint up to order. The strict kernel format requires the subproof (§6.1). The `red`
steps of a specification must have their subproof, as in CakePB. Third, in `def_order` the `aux`
line and the `reflexivity` section are optional, a missing reflexivity proof leaving only
trivially true goals; the kernel format requires both (§6.1). The remaining extensions, `del id`
and `rup` without hints, are described under **Steps**. So a proof accepted here need not be a
kernel proof.

**Variables.** Variable names follow VeriPB 3.0.2 (§3.3 of the documentation). An instance and an
output formula have OPB names (`Cslib.Logic.PL.VeriPB.Text.isOPBName`): at least two characters,
an ASCII letter or `_` first, then letters, digits and `_ [ ] { } ^ -`, the rule of
`veripb-parser` 0.1.2, which VeriPB 3.0.2 locks. A proof may also name the auxiliary variables of
an order `$a`, a `$` followed by those characters (§5.3; `Cslib.Logic.PL.VeriPB.Text.isName`), as
VeriPB's proof lexer does; the parser of instances rejects them, as VeriPB does (CakePB accepts
the constraint `1 $a >= 1` in an instance). A standard name `xN`, with `N ≥ 1` written without
leading zeros, is the variable `N - 1`, as in `Cslib.Logic.PL.Literal.ofDIMACS`, so a DIMACS
variable and its name in the proof agree; `x01` is another name, as in VeriPB. The other names of
an instance are numbered after its largest standard name, in order of first appearance
(`Cslib.Logic.PL.VeriPB.Text.opbNames`), so an instance with standard names only has the variables
`N - 1`, and one without them is numbered as VeriPB numbers it. The proof and the output text
share these names: the names they add, the auxiliary variables and the keywords of the proof
included, are the next variables, in order of first appearance
(`Cslib.Logic.PL.VeriPB.Text.proofNames`). So a name the instance does not mention is always a
fresh variable, as in VeriPB, where every rule may introduce one; the checker tests freshness
where the rule requires it (witnesses, `fresh_right`, `fresh_aux_1`, `fresh_aux_2`). How the
variables are numbered does not matter for the conclusions: read through the names, they hold
for every assignment of the names (`Cslib.Logic.PL.VeriPB.Instance.valuesVia_eq`,
`Cslib.Logic.PL.VeriPB.Text.Names.name_injective`).

**Steps.** The kernel steps `pol`, `rup` with hints, `pbc` with its subproof, `red` and `dom` with a
witness and an optional subproof of `proofgoal` blocks (labelled `#k` or by constraint numbers) and
the scopes `scope leq` and `scope geq`, each closed by `end;`, `end scope;` or `end scope leq;`
(`geq`), the orders of `def_order` (a `vars` section with `left`, `right` and an `aux` line, which
the kernel format requires and is optional here, an optional `spec` section of `red` steps with
subproofs, a `def` section, a `transitivity` section with `fresh_right` variables, the `fresh_aux_1`
and `fresh_aux_2` variables if there are auxiliary variables, and a `proof`, an optional
`reflexivity` section; §5.3), `load_order` with and without literals, the order checks `eord_def`
and `eord_loaded` (§5.11.3), the solution-logging steps `sol`, `soli` and `solx` and the bound
`obji` (§5.8), the objective update `obju new` or `obju diff` with an objective in the OPB syntax,
an optional constant included, and an optional subproof of `proofgoal #1` and `#2` (§5.9), the
changes of the preserved set `preserved_add x : C` and `preserved_rm x : C` with an optional
subproof of `proofgoal #1` and `#2`, closed by `qed [preserved_add];` (`rm`) (§5.10), the checks
`epreserved` (§5.11.4) and `e C : j`, that the constraint `j` is `C` after normalization up to the
order of terms (§5.11.1; CaDiCaL writes it after each `pol` derivation, and CakePB requires `j`),
`core id` (§5.1), `strengthening_to_core on` and `off` (§5.6), and the deletions (§5.7.1):
`deld` of derived constraints, the unchecked `delc` of core constraints, and the checked
`delc id : ω` of one core constraint, with an optional subproof. Orders, `dom`, deletion,
`core`, strengthening-to-core, solution logging, `obji`, `obju`, the preserved-set rules and `e`
are accepted only at top level, as the format requires. Two steps of the augmented format are also
accepted: `del id`, read as the untyped deletion `Cslib.Logic.PL.VeriPB.Step.del` (§5.7.2; a
deletion of a core constraint counts as unchecked), and `rup` without hints, read as
`Cslib.Logic.PL.VeriPB.Step.rupSearch`. The implication `ia C : j;`, which VeriPB's elaborator
writes in kernel proofs and CakePB checks as an implication by the constraint `j`, is read as
`rup C : ~ j;`: unit propagation from the negation of `C` and then `j`. That is sound, and accepts
every `ia` whose constraint `C` is a clause (coefficients and degree `1`), for which an implication
by `j` is exactly a conflict of `j` under the negation of `C`; for other constraints it may reject
an implication that CakePB accepts. Everything else (`pol` operations `c`, `m`, `n` and `-`,
relative constraint numbers, `i`, `ia` and `e` without a constraint number, `e` in a subproof,
`del spec`, levels, and the conclusion `UNSAT` without an ID) is rejected.

**Shrunk variables.** `solx` also reads the variables it shrinks, as `*x` (`solx x1 *x2;`):
VeriPB's `shrunk_solution` at revision `f50be284`, beyond the documentation and CakePB. Only a
variable is shrunk (`*~x` is not read), and only in `solx`: `sol` and `soli` reject `*x`, as
VeriPB does.

**Constraint labels.** Constraint labels of the augmented format (§5, "Constraint Labels") are
also accepted, as VeriPB 3.0.2 reads them; CakePB rejects them in a proof. A label `@l`
(`Cslib.Logic.PL.VeriPB.Text.isLabel`) before a rule names the constraint the rule adds, or the
constraint `j` of `e C : j` (§5.11.1), and may then stand for its number wherever a constraint
number may: in `pol`, the hints of `rup`, `ia`, the closing contradiction of a subproof, a
`proofgoal`, the deletions, `core id`, `e` and the conclusion. A label before a rule that adds no
constraint, two labels before one rule, and an undefined label are rejected, as by VeriPB. The
labels of an OPB instance (`Cslib.Logic.PL.VeriPB.Text.parseOPBLabelled`) are in scope from the
start. A label given again names its new constraint from then on, and a label given in a
subproof stays in scope after it, as in VeriPB. The specification, the transitivity proof and
the reflexivity proof of `def_order` each have labels of their own, as in the augmented path
(`Cslib.Logic.PL.VeriPB.Elab.checkAugmented`). The parser numbers the constraints as
`Cslib.Logic.PL.VeriPB.checkRed` does, so a label names the constraint that VeriPB's elaboration
of the proof refers to by number. Labels are resolved by the parser alone: the
checker and the soundness theorems below are those of proofs without labels, and the labels of
an instance do not change it (`Cslib.Logic.PL.VeriPB.Text.parseOPB_eq_some_of_parseOPBLabelled`).

**Output sections.** `Cslib.Logic.PL.VeriPB.Text.checkOPBOutput` takes the output formula of
`output g FILE;` as a third text, and checks the section with
`Cslib.Logic.PL.VeriPB.checkRedOutput`; `FILE` needs that text and `IMPLICIT` takes none.
`Cslib.Logic.PL.VeriPB.Text.checkOPB` takes no output text, so it accepts `NONE` and `IMPLICIT`
sections only.

**Soundness.** The checkers return the conclusion of an accepted proof. If it is `UNSAT`, the
input parses to a formula with no 0/1 solution
(`Cslib.Logic.PL.VeriPB.Text.not_satisfiable_of_checkOPB`,
`Cslib.Logic.PL.VeriPB.Text.not_satisfiable_of_checkDIMACS`); if `SAT`, to one with a solution
(`Cslib.Logic.PL.VeriPB.Text.exists_satisfies_of_checkOPB`,
`Cslib.Logic.PL.VeriPB.Text.satisfiable_of_checkDIMACS`), the stated assignment of `SAT : ρ`
being one (`Cslib.Logic.PL.VeriPB.Text.holds_of_checkOPB_sat`); if `BOUNDS lb : q ub`, to an
instance with an objective `f` whose every solution has value at least `lb` and, for a finite
`ub`, some solution has value at most `ub` (`Cslib.Logic.PL.VeriPB.Text.bounds_of_checkOPB`);
if `ENUMERATION_PARTIAL n` or `ENUMERATION_COMPLETE n : q`, to an instance with a preserved set
whose solutions have at least, or exactly, `n` distinct projections to it
(`Cslib.Logic.PL.VeriPB.Text.le_encard_of_checkOPB_enumPartial`,
`Cslib.Logic.PL.VeriPB.Text.encard_eq_of_checkOPB_enumComplete`). An enumeration needs a
`preserved:` line, even for `n = 0`, which VeriPB 3.0.2 and CakePB accept without one. `NONE`
claims nothing. An accepted output section gives its guarantee between the instance and the
output formula (`Cslib.Logic.PL.VeriPB.Text.semOutput_of_checkOPBOutput`).
This is a guarantee about the text and the formula the parser returns: the parsers are trusted
to read the files as intended, and nothing is said about compiled code. It is smaller than the
end-to-end theorem of CakePB (§6.2 of the VeriPB/CakePB documentation, 22 June 2026 edition),
which also covers the execution of its compiled machine code and the parsing of DIMACS input.
For an instance or formula built in Lean, the parsers drop out: they read back the text that
`Cslib.Logic.PL.VeriPB.Text.printOPB` and `Cslib.Logic.PL.CNF.toDIMACS` print, and the soundness
theorems in `CslibFrontier.Logics.Propositional.PseudoBoolean.Print` conclude about the Lean
value itself (`Cslib.Logic.PL.VeriPB.Text.not_satisfiable_of_checkOPB_printOPB` and others).

## Main definitions

* `Cslib.Logic.PL.VeriPB.Text.parseOPB`, `Cslib.Logic.PL.VeriPB.Text.parseOPBWith`,
  `Cslib.Logic.PL.VeriPB.Text.parseDIMACS`: instances, with their own names or given ones, and
  formulas; `Cslib.Logic.PL.VeriPB.Text.parseOPBLabelled`: an instance and the labels of its
  constraints.
* `Cslib.Logic.PL.VeriPB.Text.parseProof`: proofs in the supported fragment.
* `Cslib.Logic.PL.VeriPB.Text.checkOPB`, `Cslib.Logic.PL.VeriPB.Text.checkOPBOutput`,
  `Cslib.Logic.PL.VeriPB.Text.checkDIMACS`: the checkers.
* `Cslib.Logic.PL.VeriPB.Text.isOPBName`, `Cslib.Logic.PL.VeriPB.Text.isName`: the variable
  names of an instance, and those of a proof, which may also name auxiliary variables `$a`.
* `Cslib.Logic.PL.VeriPB.Text.isLabel`: the constraint labels `@l` of an instance.
* `Cslib.Logic.PL.VeriPB.Text.Names`, `Cslib.Logic.PL.VeriPB.Text.opbNames`,
  `Cslib.Logic.PL.VeriPB.Text.proofNames`: variable names, those of an OPB text, and those of a
  proof and its output text.

## Main results

* `Cslib.Logic.PL.VeriPB.Text.Names.name_injective`, `Cslib.Logic.PL.VeriPB.Text.Names.var?_name`,
  `Cslib.Logic.PL.VeriPB.Text.opbNames_wf`: distinct variables have distinct names, which read
  back as the variables.
* `Cslib.Logic.PL.VeriPB.Text.not_satisfiable_of_checkOPB`,
  `Cslib.Logic.PL.VeriPB.Text.not_satisfiable_of_checkDIMACS`: soundness of `UNSAT`.
* `Cslib.Logic.PL.VeriPB.Text.exists_satisfies_of_checkOPB`,
  `Cslib.Logic.PL.VeriPB.Text.satisfiable_of_checkDIMACS`: soundness of `SAT`.
* `Cslib.Logic.PL.VeriPB.Text.bounds_of_checkOPB`: soundness of `BOUNDS`.
* `Cslib.Logic.PL.VeriPB.Text.le_encard_of_checkOPB_enumPartial`,
  `Cslib.Logic.PL.VeriPB.Text.encard_eq_of_checkOPB_enumComplete`: soundness of `ENUMERATION`.
* `Cslib.Logic.PL.VeriPB.Text.semOutput_of_checkOPBOutput`: soundness of output sections;
  `Cslib.Logic.PL.VeriPB.Text.exists_checkRed_of_checkOPBOutput`: the conclusion of a proof with
  an output section is that of an accepted proof. The soundness theorems of the conclusions take
  `checkOPBOutput` with any output text, `checkOPB` being the case of none.

## References

* [B. Bogaerts, S. Gocht, C. McCreesh, J. Nordström, *Certified Dominance and Symmetry Breaking for
  Combinatorial Optimisation*][BogaertsGochtMcCreeshNordstrom2023]
-/

public section

namespace Cslib.Logic.PL.VeriPB.Text

/-! ### The checkers -/

/-- **The names of a proof and its output text** for an OPB text: those of the OPB text
(`Cslib.Logic.PL.VeriPB.Text.opbNames`), then the names the proof and the output text add, in
order of first appearance. -/
@[expose] def proofNames (opb pbp : String) (out : Option String := none) : Names :=
  (opbNames opb).extend (tokens pbp ++ (out.map tokens).getD [])

/-- The names of a proof and its output text are well formed. -/
theorem proofNames_wf (opb pbp : String) (out : Option String) : (proofNames opb pbp out).WF :=
  (opbNames_wf opb).extend _

/-- **Check a proof with an output section for an OPB instance**, in the supported fragment,
with the output formula `out` for `output g FILE;`: the conclusion and the output, `none` for
`output NONE;`, if the proof is accepted (`Cslib.Logic.PL.VeriPB.checkRedOutput`). The output
formula is read with the names of the proof (`Cslib.Logic.PL.VeriPB.Text.proofNames`). `FILE`
needs an output formula and `IMPLICIT` none; `NONE` ignores it. The proof may refer to the
constraints of the instance by their labels (`Cslib.Logic.PL.VeriPB.Text.parseOPBLabelled`). -/
@[expose] def checkOPBOutput (opb pbp : String) (out : Option String := none) :
    Option (Conclusion × Option Output) :=
  (parseOPBLabelled (opbNames opb) opb).bind fun (I, L) =>
    let N := proofNames opb pbp out
    (ProofParser.proofIn I.constraints.length N L.reverse (tokens pbp)).bind fun (P, sec) =>
      match sec, out with
      | none, _ =>
        if checkRed I.constraints I.objective P I.preserved then some (P.conclusion, none) else none
      | some (g, true), some t =>
        (parseOPBWith N t).bind fun O =>
          (checkRedOutput I.constraints I.objective P I.preserved ⟨g, some O⟩).map
            fun o => (P.conclusion, some o)
      | some (g, false), none =>
        (checkRedOutput I.constraints I.objective P I.preserved ⟨g, none⟩).map
          fun o => (P.conclusion, some o)
      | some _, _ => none

/-- **Check a proof for an OPB instance**, in the supported fragment: the conclusion, if the
proof is accepted, with an output section `NONE` or `IMPLICIT`. -/
@[expose] def checkOPB (opb pbp : String) : Option Conclusion :=
  (checkOPBOutput opb pbp).map (·.1)

/-- **Check a proof for a DIMACS CNF formula**, in the supported fragment: the conclusion, if
the proof is accepted. -/
@[expose] def checkDIMACS (cnf pbp : String) : Option Conclusion :=
  (parseDIMACS cnf).bind fun φ =>
    let nvars := ((φ.map Clause.toPB).flatMap PBConstr.terms).foldr
      (fun t m => max (PBConstr.termVar t + 1) m) 0
    (parseProof φ.length nvars pbp).bind fun P =>
      if checkRed (φ.map Clause.toPB) none P then some P.conclusion else none

/-- What an accepted proof with an output section gives: the parsed instance, and a proof of it,
accepted by the checker with the returned conclusion and with the returned output, if any. -/
private theorem of_checkOPBOutput {opb pbp : String} {out : Option String} {c : Conclusion}
    {o : Option Output} (h : checkOPBOutput opb pbp out = some (c, o)) :
    ∃ I P, parseOPB opb = some I ∧ checkRed I.constraints I.objective P I.preserved = true ∧
      P.conclusion = c ∧ ∀ o' ∈ o, ∃ g O, checkRedOutput I.constraints I.objective P I.preserved
        ⟨g, O⟩ = some o' ∧ ∀ t ∈ out, ∃ O', O = some O' ∧
          parseOPBWith (proofNames opb pbp out) t = some O' := by
  simp only [checkOPBOutput, Option.bind_eq_some_iff] at h
  obtain ⟨⟨I, L⟩, hI, ⟨P, sec⟩, -, h⟩ := h
  replace hI := parseOPB_eq_some_of_parseOPBLabelled hI
  split at h
  · obtain ⟨hck, rfl, rfl⟩ := by simpa using h
    exact ⟨I, P, hI, hck, rfl, fun _ h => nomatch h⟩
  · obtain ⟨O, hO, o', ho', rfl, rfl⟩ := by
      simpa only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] using h
    exact ⟨I, P, hI, checkRed_of_checkRedOutput ho', rfl, fun _ h =>
      Option.some.inj h ▸ ⟨_, some O, ho', fun _ ht => Option.some.inj ht ▸ ⟨O, rfl, hO⟩⟩⟩
  · obtain ⟨o', ho', rfl, rfl⟩ := by
      simpa only [Option.map_eq_some_iff, Prod.mk.injEq] using h
    exact ⟨I, P, hI, checkRed_of_checkRedOutput ho', rfl,
      fun _ h => Option.some.inj h ▸ ⟨_, none, ho', fun _ ht => nomatch ht⟩⟩
  · cases h

/-- **The conclusion of an accepted proof, with or without an output section**: the instance
parses and a proof of it with that conclusion is accepted by
`Cslib.Logic.PL.VeriPB.checkRed`, so the soundness theorems of the conclusions apply. -/
theorem exists_checkRed_of_checkOPBOutput {opb pbp : String} {out : Option String}
    {concl : Conclusion} (h : (checkOPBOutput opb pbp out).map (·.1) = some concl) :
    ∃ I P, parseOPB opb = some I ∧ checkRed I.constraints I.objective P I.preserved = true ∧
      P.conclusion = concl :=
  let ⟨⟨_, _⟩, h', he⟩ := Option.map_eq_some_iff.1 h
  let ⟨I, P, hI, hP, hc, _⟩ := of_checkOPBOutput h'
  ⟨I, P, hI, hP, hc.trans he⟩

/-- **Soundness of the output section for OPB text**: if a proof with an output section is
accepted, the instance parses, the guarantee holds between it and the output formula for the
returned bound (`Cslib.Logic.PL.VeriPB.semOutput`), and the bound is at least the value of some
solution of the instance. For `FILE` the output formula is the output text, read with
well-formed names that extend those of the instance (`Cslib.Logic.PL.VeriPB.Text.Names.WF`,
`Cslib.Logic.PL.VeriPB.Text.Names.Extends`): a name of the instance is its variable, and every
other name a fresh variable. The conclusion is sound as for
`Cslib.Logic.PL.VeriPB.Text.checkOPB`: the soundness theorems of the conclusions take
`checkOPBOutput` with any output text. -/
theorem semOutput_of_checkOPBOutput {opb pbp : String} {out : Option String} {concl : Conclusion}
    {o : Output} (h : checkOPBOutput opb pbp out = some (concl, some o)) :
    ∃ I, parseOPB opb = some I ∧ semOutput I o.bound o.formula o.guarantee ∧
      (∀ u ∈ o.bound, ∃ σ, (∀ d ∈ I.constraints, d.Holds σ) ∧ objValue I.objective σ ≤ u) ∧
      ∀ t ∈ out, ∃ N : Names, N.WF ∧ N.Extends (opbNames opb) ∧
        parseOPBWith N t = some o.formula :=
  let ⟨I, _, hI, _, _, ho⟩ := of_checkOPBOutput h
  let ⟨_, _, ho, hO⟩ := ho o rfl
  ⟨I, hI, semOutput_of_checkRedOutput ho, exists_le_of_checkRedOutput ho, fun t ht =>
    let ⟨O', hO', hN⟩ := hO t ht
    ⟨_, (opbNames_wf opb).extend _, Names.extends_extend _ _,
      (output_of_checkRedOutput ho).2 O' hO' ▸ hN⟩⟩

/-- **Soundness of `UNSAT` for OPB text**: an accepted proof of `UNSAT` means the instance parses
and its constraints have no 0/1 solution. -/
theorem not_satisfiable_of_checkOPB {opb pbp : String} {out : Option String} {q : ℕ}
    (h : (checkOPBOutput opb pbp out).map (·.1) = some (.unsat q)) :
    ∃ I, parseOPB opb = some I ∧ ∀ σ : ℕ → Bool, ¬ ∀ c ∈ I.constraints, c.Holds σ :=
  let ⟨I, _, hI, h, hc⟩ := exists_checkRed_of_checkOPBOutput h
  ⟨I, hI, not_satisfiable_of_checkRed h hc⟩

/-- **Soundness of `SAT` for OPB text**: an accepted proof of `SAT` means the instance parses
and its constraints have a 0/1 solution. -/
theorem exists_satisfies_of_checkOPB {opb pbp : String} {out : Option String}
    {asg : Option (List (Literal ℕ))}
    (h : (checkOPBOutput opb pbp out).map (·.1) = some (.sat asg)) :
    ∃ I, parseOPB opb = some I ∧ ∃ σ : ℕ → Bool, ∀ c ∈ I.constraints, c.Holds σ :=
  let ⟨I, _, hI, h, hc⟩ := exists_checkRed_of_checkOPBOutput h
  ⟨I, hI, exists_satisfies_of_checkRed h hc⟩

/-- **Soundness of `SAT : ρ` for OPB text**: an accepted proof of `SAT` with the assignment `ρ`
means the instance parses and `ρ` solves its constraints. -/
theorem holds_of_checkOPB_sat {opb pbp : String} {out : Option String} {ρ : List (Literal ℕ)}
    (h : (checkOPBOutput opb pbp out).map (·.1) = some (.sat (some ρ))) :
    ∃ I, parseOPB opb = some I ∧ ∀ c ∈ I.constraints, c.Holds (assignOf ρ) :=
  let ⟨I, _, hI, h, hc⟩ := exists_checkRed_of_checkOPBOutput h
  ⟨I, hI, holds_of_checkRed_sat h hc⟩

/-- **Soundness of `BOUNDS` for OPB text**: an accepted proof of `BOUNDS lb : q ub` means the
instance parses with an objective `f`; every 0/1 solution `σ` of its constraints has a finite
`lb` with `lb ≤ f σ` (so for `lb = INF` there is no solution); and for a finite `ub` some
solution has objective at most `ub`. -/
theorem bounds_of_checkOPB {opb pbp : String} {out : Option String} {lb ub : Option ℤ} {q : ℕ}
    {asg : Option (List (Literal ℕ))}
    (h : (checkOPBOutput opb pbp out).map (·.1) = some (.bounds lb q ub asg)) :
    ∃ I f, parseOPB opb = some I ∧ I.objective = some f ∧
      (∀ σ : ℕ → Bool, (∀ c ∈ I.constraints, c.Holds σ) → ∃ l, lb = some l ∧ l ≤ f.eval σ) ∧
      ∀ u, ub = some u → ∃ σ : ℕ → Bool, (∀ c ∈ I.constraints, c.Holds σ) ∧ f.eval σ ≤ u := by
  obtain ⟨I, P, hI, hck, hc⟩ := exists_checkRed_of_checkOPBOutput h
  rcases hobj : I.objective with _ | f
  · rw [hobj, checkRed] at hck
    split at hck <;> simp [hc, checkConclusion] at hck
  · rw [hobj] at hck
    refine ⟨I, f, hI, hobj, fun σ hσ => ?_, fun u hu => exists_eval_le_of_checkRed hck (hu ▸ hc)⟩
    rcases lb with _ | l
    · exact absurd hσ (not_satisfiable_of_checkRed_bounds hck hc σ)
    · exact ⟨l, rfl, le_eval_of_checkRed hck hc σ hσ⟩

/-- **Soundness of a partial enumeration for OPB text**: an accepted proof of
`ENUMERATION_PARTIAL n` means the instance parses with a preserved set `P`, and its solutions have
at least `n` distinct projections to `P`. -/
theorem le_encard_of_checkOPB_enumPartial {opb pbp : String} {out : Option String} {n : ℕ}
    (h : (checkOPBOutput opb pbp out).map (·.1) = some (.enumPartial n)) :
    ∃ I P, parseOPB opb = some I ∧ I.preserved = some P ∧
      (n : ℕ∞) ≤ (projections I.constraints P).encard := by
  obtain ⟨I, _, hI, hck, hc⟩ := exists_checkRed_of_checkOPBOutput h
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 (isSome_of_checkRed_enum hck (.inl hc))
  exact ⟨I, P, hI, hP, le_encard_of_checkRed_enum (hP ▸ hck) (.inl hc)⟩

/-- **Soundness of a complete enumeration for OPB text**: an accepted proof of
`ENUMERATION_COMPLETE n : q` means the instance parses with a preserved set `P`, and its
solutions have exactly `n` distinct projections to `P`. -/
theorem encard_eq_of_checkOPB_enumComplete {opb pbp : String} {out : Option String} {n q : ℕ}
    (h : (checkOPBOutput opb pbp out).map (·.1) = some (.enumComplete n q)) :
    ∃ I P, parseOPB opb = some I ∧ I.preserved = some P ∧
      (projections I.constraints P).encard = n := by
  obtain ⟨I, _, hI, hck, hc⟩ := exists_checkRed_of_checkOPBOutput h
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 (isSome_of_checkRed_enum hck (.inr ⟨q, hc⟩))
  exact ⟨I, P, hI, hP, encard_eq_of_checkRed_enumComplete (hP ▸ hck) hc⟩

/-- **Soundness of `UNSAT` for DIMACS text**: an accepted proof of `UNSAT` means the CNF parses
and is unsatisfiable. -/
theorem not_satisfiable_of_checkDIMACS {cnf pbp : String} {q : ℕ}
    (h : checkDIMACS cnf pbp = some (.unsat q)) :
    ∃ φ, parseDIMACS cnf = some φ ∧ ¬ φ.Satisfiable := by
  obtain ⟨φ, hφ, P, -, hck, hc⟩ := by simpa [checkDIMACS, Option.bind_eq_some_iff] using h
  exact ⟨φ, hφ, not_satisfiable_cnf_of_checkRed hck hc⟩

/-- **Soundness of `SAT` for DIMACS text**: an accepted proof of `SAT` means the CNF parses and
is satisfiable. -/
theorem satisfiable_of_checkDIMACS {cnf pbp : String} {asg : Option (List (Literal ℕ))}
    (h : checkDIMACS cnf pbp = some (.sat asg)) :
    ∃ φ, parseDIMACS cnf = some φ ∧ φ.Satisfiable := by
  obtain ⟨φ, hφ, P, -, hck, hc⟩ := by simpa [checkDIMACS, Option.bind_eq_some_iff] using h
  obtain ⟨σ, hσ⟩ := exists_satisfies_of_checkRed hck hc
  exact ⟨φ, hφ, σ, (CNF.eval_eq_true_iff σ φ).2 fun cl hcl =>
    (Clause.holds_toPB_iff σ cl).1 (hσ _ (List.mem_map_of_mem hcl))⟩

end Cslib.Logic.PL.VeriPB.Text

end
