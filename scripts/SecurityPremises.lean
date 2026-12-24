/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
-- upstream: local-only (project validation tooling)
import Lean

/-!
# Security premises about constructed objects, for `scripts/check_security_premises.py`

Run as `lake env lean --run scripts/SecurityPremises.lean <lib-dir> < modules.txt`, with one module
name per line on standard input. It reads the built `.olean` files (all three parts of a split
module) without importing them, so it sees elaborated statements: notation, `do` blocks, dot
notation and coercions are already resolved.

The scanned theorems are the public theorems of the listed modules, other than instances and
those Lean generates, that lie under `CslibFrontier.Crypto` or in the namespace `Cslib.Crypto`.

**Claims.** A hypothesis's *claim atoms* are what remains after its own `∀`s and premises, split
at `∧`, `∃` and `∀ᶠ`. An atom is a *security claim* of one of these kinds:

* `negligible`: `Negligible …`;
* `advantage`: an inequality `a ≤ b`, `a < b`, `a ≥ b` or `a > b` one of whose sides mentions an
  advantage, that is a constant whose last name component is `advantage` or `succProbability` or
  ends in `Advantage`;
* `member`: a membership `x ∈ S`, the shape of an adversary class `𝒟`, unless `S` is a support,
  range, mapped list or interval (`ignoredContainers`), or a bound predicate applied to arguments,
  the shape of an abstract admissibility class `Admissible x`;
* `efficiency`: a predicate whose last name component starts with `IsPPT` or `IsOraclePPT`;
* `indistinguishable`: a predicate whose last name component contains `Indistinguishable`.

Its *subjects* are the explicit arguments of the predicate (all arguments when the predicate is not
a constant of the listed modules; for `efficiency`, excluding encoding arguments whose type is
`Function.Embedding` or an encoding structure), both sides of the inequality, the element of the
membership, or the arguments of the bound predicate.
An atom of no kind headed by a Prop-valued definition of the listed modules is unfolded, at most
three times; there, only the constructed constants of the definition's arguments count (`unfolded`
kinds). So a notion applied to a constructed object, such as `Secure (reduction A)`, is seen, while
a named assumption such as `F.DDH setup` is not flagged, nor is a notion whose own definition builds
a fixed object of the framework (the dummy adversary of UC emulation).

**Constructed constants.** A constant `c` occurring in a subject, applied to `k` arguments, is
*constructed* when it is a definition (or opaque constant) of the scope above that is not a
structure projection, an instance or generated, whose last name component does not contain `game`
or `experiment` (any case) nor name an advantage, and whose type after `k` arguments, with type
synonyms of the listed modules unfolded, is

* a value whose type is not a distribution or game (`PMF`, `Game`), a number, `Bool`, a sort, `Set`,
  an embedding or an encoding structure: so a program, a scheme or adversary structure, or a key;
* or a function whose final result is none of a number, `Bool`, `Prop`, an embedding or an encoding
  structure (a predicate, test, numeric function or family of encodings), and which is not an
  ensemble or game family, a function of security parameters `ℕ → … → PMF _` or `→ Game`;
* or a distribution, game, ensemble or game family as above, when one of its `k` arguments is
  explicit and its domain is an *object type*: a type other than a sort, a type variable, a
  function type, a number, `Bool`, `Set`, `PMF` or `Game`, such as an adversary or scheme
  structure. So `simulatorView A`, with `simulatorView : Adversary → ℕ → PMF Bool`, is
  constructed.

Reductions, distinguishers (including `PMF`-valued and `Experiment`-valued ones), simulators,
extractors, key generators, schemes and adapters are constructed; games, experiments, advantages,
ideal laws, predicates and encodings are not. Bound variables (the input adversary, generic
components supplied by the caller) are never constants, so they never count.

**Known gaps.** Review covers these; the fixture in `scripts/test_check_security_premises.py`
pins each one.

* A distribution applied only to numbers or functions counts as infrastructure: a key law at
  fixed parameters (`keyLawOf 3`), or one applied to an adversary given as a function rather than
  a structure.
* A bound that mentions no advantage-named constant, such as `forgeExperiment (reduction A) 0 ≤ ε`,
  is not a security claim.
* A premise whose own definition builds the constructed object in its body, rather than taking it
  as an argument, is not seen.
* A caller-supplied object whose existence is what the theorem should prove (the extractor of a
  proof of knowledge) is a bound variable, so it never counts.
* A realization (below) stated other than as an equation, such as an inequality, a predicate of
  the library or a bundled certified program, or whose constructed side applies the constructed
  constant to no other variable of the theorem, is not seen.

Conversely, a named assumption instantiated at an object of the library, such as `DDH G` for a
group family `G` that the library defines, is flagged through its unfolding. Such a premise is
allowed by the rule and belongs in the baseline with its justification.

A *flagged premise* is a hypothesis with a security claim whose subjects mention a constructed
constant. The conclusion is flagged (as the binder `⊢`) when, under an `∃` reached through `∀` and
`∧`, an advantage inequality applies a constructed constant to an `∃`-bound variable, as in
`∃ m₀ m₁, Adv(A) ≤ Adv(B A m₀ m₁)`: the bound holds only for parameters chosen after the
adversary, so it is not a uniform reduction.

**Realizations.** A premise is also flagged, with the kind `realization`, when the theorem takes
the reduction from the caller as a variable `x` and assumes that `x` realizes the constructed
object. Another premise *certifies* `x`: it has an efficiency or membership claim whose subject is
`x` or a function that applies it (`hD : IsOraclePPT encBool D`, `IsPPTOn … (fun p => test p.1
p.2)`, `D ∈ 𝒟`). The flagged premise is an equation, under its own `∀`s, `∧`, `∃` and `∀ᶠ`, one
side of which mentions `x`; the other side does not, and applies a constructed constant to
another variable of the theorem, such as the adversary, whether or not another premise certifies
that variable too. For example, the Carter–Wegman theorems that #5347 deleted took `hreal : eval
(prfRealGame family D n) = (prfFnDist family n).bind (nonceFnDistinguisher (seed n) (hash n)
(forger n))` beside `hD`, which is flagged with the constant `nonceFnDistinguisher`. An equation
between variables only, such as a word program computing a caller's typed simulator, is not.

It prints one JSON line per theorem with a flagged premise or conclusion,
`{"n": theorem, "m": module, "l": line, "h": [{"b": binder, "k": [kinds], "c": [constructed
constants]}]}`, and finally `{"theorems": scanned, "modules": read, "missing": [modules without
build outputs]}`.

**Reductions.** With `--reductions` (`lake env lean --run scripts/SecurityPremises.lean
<lib-dir> --reductions`), for `scripts/check_reduction_witnesses.py`, it reports the explicit
reductions and their efficiency witnesses instead. Input lines `<dir>\t<module>` are context
modules as for `--assumptions`.

An *advantage bound* is a claim atom `a ≤ b`, `a < b`, a reversal of these, or `a = b` read as
`a ≤ b`, in the conclusion of a public scanned theorem, one side of which mentions an advantage.
A *reduction* is a constructed constant (above) of a scanned module that occurs on the bounding
side `b` of an advantage bound and not on the bounded side `a`, whose type finally yields a
*program* (a `ProbComp`, `OracleComp` or other `PFunctor.FreeM` computation, a `PMF`, or a
structure with such a field, nested at most two deep), and which is there applied to an argument
that mentions a *program variable* of the theorem that `a` mentions too: a variable whose type is
a computation with coins or oracles, a function into a computation other than an ensemble
`ℕ → … → PMF _`, or a structure of programs. So `B` is a reduction in
`Adv(scheme, A) ≤ Adv(problem, B A)`; `scheme`, `problem`, a key law and an attack applied to no
adversary are not.

An *efficiency witness* of a constant is a scanned theorem, private ones included, whose
conclusion has a claim atom headed by an efficiency certificate that mentions the constant: a
predicate whose last name component starts with `IsPPT`, `IsOraclePPT`, `IsTidyOraclePPT`,
`ComputableIn`, `ComputableTidilyIn`, `IsPolyTime`, `IsEfficient` or `Efficient`. A query bound
is not a certificate. A reduction is *certified* `direct`ly by its witnesses; as an `abbrev`
when it is reducible and every reduction-shaped constant of its body (a constructed constant of
a scanned module that finally yields a program) is certified; or through a `wrapper`, a
definition with a witness whose body mentions it, such as the word-level program that runs it.

It prints `{"n": reduction, "m": module, "l": line, "t": [theorems stating a bound with it],
"tm": [their modules], "k": "direct" | "abbrev" | "wrapper" | "", "w": [the witnesses,
abbreviated constants or wrappers]}` for each reduction, certified or not, and the same summary
line.

Known gaps of this mode, which review covers: a reduction written inline in the bound rather than
as a definition; a bound that mentions no advantage-named constant; a simulator or extractor on
the bounded side (`Adv(protocol, sim) ≤ …`) or outside any advantage bound; an attack, whose
bounded side mentions no program variable; a reduction that appears only in premises or proofs
(the premise scan above covers premises); and a `PMF`-valued distinguisher applied to all its
arguments when none of them is a structure, which the constructed-constant rule reads as a law
(first gap above). A witness is recognized by the constants its conclusion mentions, so a
certificate about a larger program that merely contains the reduction counts. Conversely a
scheme or protocol built from a component on the bounding side only, such as
`Adv(A) = Adv(toScheme S, B A)`, is reported as a reduction: the baseline exempts it.

**Reductions run by a certified program.** An input line
`via\t<reduction>\t<its module>\t<program>\t<certificate>\t<equality>\t<its module>\t<headline>`
asks this mode to verify a `via_certified_program` baseline entry (`checkVia`), which records a
reduction `R` that a certified program `X` runs. The program `X`, its certificate `Y` and the
headline `H` must be public declarations, named as written. `R` and the equality `E` may also be
private: a private one is looked up, by its name without the private prefix, only in the module the
request gives for it, and it comes before a public declaration of the same name, so neither a
private nor a public declaration of the same name in another module is taken for it. The checks are:
all five declarations exist; `X` is a definition that finally yields a program; `Y` is a theorem
whose conclusion has a claim atom headed by an efficiency certificate (as for witnesses above) that
mentions `X`; `E` is a theorem whose conclusion, after its `∀`s and premises, is an equation `a = b`
between values that are not propositions, one side of which mentions `X` and the other `R` (so a
bound `≤`/`<`, an `↔` or a simulation predicate is rejected); and `H` is a theorem other than `Y`
and `E` whose conclusion has a claim atom of the kind `negligible` or `advantage` (`classify`),
directly or inside Prop-valued definitions unfolded at most five times, and whose statement mentions
`X` or `Y` or, failing that, whose proof does: the constants of its value and, at most three deep,
of the auxiliary declarations that Lean generates under its name. It prints `{"v": reduction, "p":
[problems], "at": "statement" | "proof" | "", "vm": [modules of the declarations found], "em":
module of `E` or "", "missing": [names not found]}` for each request, before the summary line.
`scripts/check_reduction_witnesses.py` compares `em` with the file the entry records for `E`.
Mentioning a constant is a syntactic test: the checks do not judge which arguments `E` equates,
under which hypotheses it holds, or what `Y` assumes. The conditions under which `E` holds are for
the reviewer to read, and the entry's `why` states them by hand.

**Entries scoped to one instance.** When `E` holds only at the instance of a generic `R` that `H`
uses, the request ends with `instance` and the entry's pinned consumers, each as `tag:name`
(`checkVia`). The pass then also computes the *referrers* of `R` (`referrersOf`): the public
declarations other than `R` whose statement or proof mentions `R` directly, through the
declarations that Lean generates under a name (a mention by `foo.proof_1` is one by `foo`, and a
mention of `R.eq_1` is one of `R`), or through private declarations, which are followed to the
declarations that mention them. A mention through another public declaration does not count, since
that declaration is a referrer itself. Only `R`'s module and the modules that import it, directly
or through other modules, can mention `R`, and only they are read. The checks are:

* the pinned consumers are exactly the referrers outside `R`'s module, so a new one fails;
* a consumer tagged `reduction` is a definition, and one tagged `headline` or `concrete` is a
  theorem;
* a `headline` consumer is on `H`'s *proof path*: `H` itself, or a constant of the scanned modules
  that `H`'s statement and proof use, directly or through other such constants (`proofPath`); `H`
  is not tagged `concrete`;
* every referring theorem other than `H`, in `R`'s module or outside it, is *concrete*
  (`notConcrete`): no premise, instance arguments included, has a claim atom headed by a named
  assumption (`assumptionHeads`, as for `--assumptions`), and neither a premise nor the conclusion
  makes a negligibility claim, directly or inside Prop-valued definitions unfolded at most five
  times (`securityConclusion`, as for `H`); an alias heading the whole statement is unfolded to
  collect its premises. Another theorem that rests on an assumption would be a second headline,
  which `E` was not checked against.

The verdict adds `"refs"`, the referrers outside `R`'s module; `"defs"`, the definitions among all
referrers that have no efficiency witness of their own, with their modules; and `"cdefs"`, the ones
that have. Unlike a reduction, such a definition is not certified by being mentioned in a certified
definition's body (`certificate?`'s `wrapper` kind): a generic wrapper of `R` run inside one
certified program at one instance would otherwise need no entry. `vm` includes the referrers'
modules. `scripts/check_reduction_witnesses.py` requires each definition in `defs` to have a
baseline entry of its own, a `gap` or `exempt` entry, which it keeps even when no theorem states a
bound with the definition; a definition with a witness of its own needs none. So the baseline
accounts for every definition that uses `R`. That does not establish that every headline downstream
of such a definition has its own certificate or via entry: a referrer is found by name, and a public
declaration stops the search, so a theorem that reaches `R` only through another public declaration
(a theorem that consumes `H`, or one about a definition that wraps `R`) is not a referrer.
Concreteness is recognized as above, so a premise that assumes a bound without `Negligible` or a
named assumption, such as `Adv ≤ ε`, or reaches one only after more than five unfoldings, is not
seen. Whether a `headline` consumer uses `R` at the instance that `E` covers is for the reviewer.

**Named assumptions.** With `--assumptions` (`lake env lean --run scripts/SecurityPremises.lean
<lib-dir> --assumptions`), for `scripts/check_hardness_assumptions.py`, it reports the named
assumptions instead. A *named assumption* is a Prop-valued definition or `structure` whose
definition mentions negligibility, an advantage or indistinguishability (a constant whose last
name component is `Negligible`, names an advantage as above, or contains `Indistinguishable`),
directly or through other Prop-valued declarations, at most five deep. No declaration is excluded
by its name: generic notions such as `Game.Indistinguishable` are reported too, and the inventory
decides which of them are vocabulary. An input line `<dir>\t<module>` reads a *context* module,
such as one of CSLib's, from another build directory: its declarations are followed and reported,
but its theorems are not scanned. It prints
`{"a": assumption, "m": module, "l": line, "doc": docstring}` for each named assumption (with
`"mdoc"` carrying the module docstring for context modules whose `.olean` provides one),
`{"t": theorem, "m": module, "l": line, "doc": docstring, "u": [assumptions]}` for each scanned
theorem whose premises' claim atoms are headed by named assumptions, and the same summary line.

**Bundled single-pass mode.** With `--bundle <premises> <assumptions> <reductions>` (`lake env lean
--run scripts/SecurityPremises.lean <lib-dir> --bundle <premises> <assumptions> <reductions>`),
every requested scan runs in one process without deserializing the library's `.olean` files more
than once. Any output path may be `"-"` to skip that scan. When `<premises>` is requested, the
scanned (`CslibFrontier`) modules are loaded first and premises are written from that exact
environment before context (`<dir>\t<module>`) modules are merged in for `--assumptions` and
`--reductions`, using the same inputs as the three standalone checks. All listed library modules
are read in full, including proof-only imports and the private parts of split modules.
-/
open Lean

namespace CslibFrontierScripts.SecurityPremises

/-- The last component of a name, or `""`. -/
def last (n : Name) : String :=
  match n with
  | .str _ s => s
  | _ => ""

/-- Whether `s` is `pre` followed by digits, such as `eq_1`. -/
def numbered (pre s : String) : Bool :=
  s.startsWith pre && s.length > pre.length && (s.drop pre.length).all Char.isDigit

/-- Whether a name, without its private prefix, is one Lean generates. -/
def isGenerated (n : Name) : Bool :=
  let n := privateToUserName n
  let s := last n
  n.isInternalDetail || n.hasMacroScopes || numbered "match_" s || numbered "proof_" s ||
    numbered "eq_" s ||
    ["eq_def", "eq_unfold", "injEq", "inj", "induct", "induct_unfolding", "mutual_induct",
      "fun_cases", "fun_cases_unfolding", "congr_simp", "sizeOf_spec"].contains s

/-- Whether `s` is a Lean matcher name component (`match_<n>` or nested `match_<n>_<k>`). -/
def isMatcherSegment (s : String) : Bool :=
  s.startsWith "match_" && s.length > "match_".length &&
    ((s.drop "match_".length).toString.splitOn "_").all fun part =>
      !part.isEmpty && part.all Char.isDigit

/-- Whether a constant of a module is in scope: under `CslibFrontier.Crypto`, or named in the
namespace `Cslib.Crypto`. -/
def inScope (module : Name) (n : Name) : Bool :=
  (`CslibFrontier.Crypto).isPrefixOf module || (`Cslib.Crypto).isPrefixOf (privateToUserName n)

/-- Whether a last name component names an efficiency predicate. -/
def efficiencyName (s : String) : Bool :=
  s.startsWith "IsPPT" || s.startsWith "IsOraclePPT"

/-- Whether a last name component names an advantage. -/
def advantageName (s : String) : Bool :=
  s == "advantage" || s == "succProbability" || s.endsWith "Advantage"

/-- Type heads of infrastructure values: distributions and games, numbers, truth values, sets,
encodings and sorts. -/
def infrastructure : NameSet :=
  [`PMF, `Cslib.Crypto.Game, `Real, `NNReal, `ENNReal, `Nat, `Int, `Rat, `Bool, `Prop, `Set,
    `Function.Embedding].foldl (·.insert ·) {}

/-- Result types of infrastructure functions: predicates, tests and numeric functions. -/
def infrastructureCodomain : NameSet :=
  [`Real, `NNReal, `ENNReal, `Nat, `Int, `Rat, `Bool, `Prop, `Function.Embedding].foldl
    (·.insert ·) {}

/-- Result types of ensembles and game families when indexed by the security parameter alone. -/
def ensembleCodomain : NameSet :=
  [`PMF, `Cslib.Crypto.Game].foldl (·.insert ·) {}

/-- Containers of a membership that are not adversary classes. -/
def ignoredContainers : NameSet :=
  [`PMF.support, `Set.range, `Finset.range, `List.range, `List.map, `Finset.univ, `Set.univ,
    `Finset.Icc, `Finset.Ico, `Set.Icc, `Set.Ico, `Set.Iio, `Set.Ioi].foldl (·.insert ·) {}

/-- A binder's name, or `#i` for the `i`-th binder when its name is inaccessible, as for a premise
written with an arrow. -/
def binderLabel (n : Name) (i : Nat) : String :=
  if n.hasMacroScopes || n.isAnonymous then s!"#{i}" else n.toString

/-- The domains of the leading `∀`s of `e`. -/
partial def forallDomains : Expr → Array Expr
  | .forallE _ t b _ => #[t] ++ forallDomains b
  | .mdata _ b => forallDomains b
  | _ => #[]

/-- The leading `∀`s of `e` stripped (with loose bound variables left in place). -/
partial def stripForall : Expr → Expr
  | .forallE _ _ b _ => stripForall b
  | .mdata _ b => stripForall b
  | e => e

/-- `e` with its first `k` leading `∀`s stripped. -/
def dropForall : Nat → Expr → Expr
  | k + 1, .forallE _ _ b _ => dropForall k b
  | k, .mdata _ b => dropForall k b
  | _, e => e

/-- One module requested on standard input, with its original input position, build directory,
module name and scan flag (`false` for `<dir>\t<module>` context modules). -/
structure ModuleSpec where
  index : Nat
  dir : System.FilePath
  mod : String
  scan : Bool

/-- Detached per-module scan payload kept after unmapping the module's `.olean` regions. -/
structure ScannedMod where
  name : Name
  imports : Array Name
  inScopeTheorems : Array TheoremVal

/-- The environment: every constant of the listed modules, with its module, and their
docstrings. All values stored in `Env` are detached onto the Lean heap so `.olean`
`CompactedRegion` mappings can be released module-by-module during loading. -/
structure Env where
  consts : Std.HashMap Name ConstantInfo := {}
  moduleOf : Std.HashMap Name Name := {}
  skip : Std.HashSet Name := {}
  docs : Std.HashMap Name String := {}
  moduleDocs : Std.HashMap Name String := {}
  lines : Std.HashMap Name Nat := {}
  reducible : Std.HashSet Name := {}
  matchers : Std.HashMap Name Nat := {}
  specsByMod : Std.HashMap Name ModuleSpec := {}

/-- Whether `c` is a compiler-generated match congruence theorem
(`Lean.Meta.Match.realizeMatchCongrEqn`, named `<matcher>.congr_eq_<idx>`). Unlike pure-name
`isGenerated`, this checks loaded `.olean` metadata so ordinary source declarations named
`congr_eq_<n>` (even under a `.match_<n>` namespace) still enter every audit:
* `c` is a theorem (`.thmInfo`) with no source declaration range in `Lean.declRangeExt`;
* its user name is `<p>.congr_eq_<idx>` (`idx ≥ 1`) with a matcher-shaped `<p>`;
* its stripped conclusion is `HEq (<p> …) _`;
* when `<p>` is loaded in `env.consts`, `<p>` is registered in `Lean.Meta.Match.Extension` with
  `idx ≤ numAlts`. -/
def isGeneratedMatchCongrEq (env : Env) (c : Name) : Bool := Id.run do
  let some (.thmInfo v) := env.consts[c]? | return false
  if env.lines.contains c then return false
  let u := privateToUserName c
  let s := last u
  unless numbered "congr_eq_" s do return false
  let some idx := (s.drop "congr_eq_".length).toString.toNat? | return false
  if idx == 0 then return false
  let p := c.getPrefix
  if p.isAnonymous then return false
  unless isMatcherSegment (last (privateToUserName p)) do return false
  match env.matchers[p]? with
  | some numAlts => if idx > numAlts then return false
  | none => if env.consts.contains p then return false
  let concl := (stripForall v.type).consumeMData
  return concl.isAppOfArity ``HEq 4 &&
    concl.appFn!.appFn!.appArg!.consumeMData.getAppFn.isConstOf p

/-- Whether `c` is compiler-generated, either by Lean's pure-name rules (`isGenerated`) or as a
materialized match congruence theorem (`isGeneratedMatchCongrEq`). -/
def isGeneratedInEnv (env : Env) (c : Name) : Bool :=
  isGenerated c || isGeneratedMatchCongrEq env c

/-- `type` with type synonyms of the environment at its head unfolded (`fuel` times at most). -/
partial def unfoldSynonyms (env : Env) (fuel : Nat) (type : Expr) : Expr :=
  match fuel, type.consumeMData.getAppFn with
  | fuel + 1, .const c _ =>
    if infrastructure.contains c then type else
    match env.consts[c]? with
    | some (.defnInfo v) =>
      match stripForall v.type with
      | .sort _ =>
        unfoldSynonyms env fuel (v.value.beta type.consumeMData.getAppArgs).headBeta
      | _ => type
    | _ => type
  | _, _ => type

/-- The final result of a type, with type synonyms of the environment unfolded at each step. -/
partial def finalResult (env : Env) (fuel : Nat) (type : Expr) : Expr :=
  match fuel, (unfoldSynonyms env 8 type).consumeMData with
  | fuel + 1, t@(.forallE ..) => finalResult env fuel (stripForall t)
  | _, t => t

/-- Whether `type` is an encoding (`Function.Embedding`) or a non-recursive single-constructor
structure whose non-parameter fields are all non-`Prop` types (`Type _`) or encodings (nested at
most `fuel` deep), with at least one encoding field (such as `PartyEncoding` and
`ProtocolFamily.Encoding`). -/
partial def isEncodingType (env : Env) (fuel : Nat) (type : Expr) : Bool :=
  match (finalResult env 8 type).consumeMData.getAppFn with
  | .const c _ =>
    if c == `Function.Embedding then true
    else if fuel == 0 then false
    else
      match env.consts[c]? with
      | some (.inductInfo v) =>
        match v.ctors, v.isRec with
        | [k], false =>
          match env.consts[k]? with
          | some info =>
            let fields := forallDomains (dropForall v.numParams info.type)
            let hasEnc := fields.any (isEncodingType env (fuel - 1))
            hasEnc && fields.all fun d =>
              match (finalResult env 8 d).consumeMData with
              | .sort (.succ _) => true
              | _ => isEncodingType env (fuel - 1) d
          | none => false
        | _, _ => false
      | _ => false
  | _ => false

/-- The head of a type after unfolding type synonyms: a constant, or `Prop` for a sort. -/
def typeHead (env : Env) (type : Expr) : Option Name :=
  match (unfoldSynonyms env 8 type).consumeMData.getAppFn with
  | .sort _ => some `Prop
  | .const c _ => some c
  | _ => none

/-- Whether a binder domain is an object type, such as an adversary or a scheme: not a sort, a
type variable, a function, a number, truth value, set, distribution or game. -/
def objectDomain (env : Env) (domain : Expr) : Bool :=
  match (unfoldSynonyms env 8 domain).consumeMData with
  | .sort _ | .forallE .. => false
  | d =>
    match typeHead env d with
    | some h => !infrastructure.contains h
    | none => false

/-- Whether one of the first `k` binders of `type` is explicit with an object domain. -/
def objectArgument (env : Env) (type : Expr) : Nat → Bool
  | k + 1 =>
    match type.consumeMData with
    | .forallE _ d b bi => bi.isExplicit && objectDomain env d || objectArgument env b k
    | _ => false
  | 0 => false

/-- Whether the constant `c`, applied to `k` arguments, is a constructed object (see the module
docstring): a value of an algorithmic type (a program, a structure such as a scheme or adversary),
a function other than a predicate, test or numeric function, or a distribution, ensemble or game
applied to an object. -/
def constructedAt (env : Env) (c : Name) (k : Nat) : Bool := Id.run do
  let some info := env.consts[c]? | return false
  let some m := env.moduleOf[c]? | return false
  unless inScope m c do return false
  if env.skip.contains c || isGeneratedInEnv env c then return false
  match info with
  | .defnInfo _ | .opaqueInfo _ => pure ()
  | _ => return false
  let s := (last c).toLower
  if s.contains "game" || s.contains "experiment" || advantageName (last c) then return false
  let rest := unfoldSynonyms env 8 (dropForall k info.type)
  if isEncodingType env 3 rest then return false
  -- A distribution, ensemble or game applied to an object, such as `simulatorView A`.
  let derived := objectArgument env info.type k
  match rest.consumeMData with
  | .forallE .. =>
    match typeHead env (stripForall rest) with
    | some h =>
      if ensembleCodomain.contains h &&
          (forallDomains rest).all (·.consumeMData.isConstOf `Nat) then derived
      else !infrastructureCodomain.contains h
    | none => true
  | .sort _ => false
  | r =>
    match typeHead env r with
    | some h => !infrastructure.contains h || ensembleCodomain.contains h && derived
    | none => true

/-- The constructed constants of `e`, each judged at the number of arguments it is applied to. -/
partial def constructedIn (env : Env) (e : Expr) : StateM NameSet Unit := do
  match e with
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    match f with
    | .const c _ => if constructedAt env c args.size then modify (·.insert c)
    | _ => constructedIn env f
    args.forM (constructedIn env)
  | .const c _ => if constructedAt env c 0 then modify (·.insert c)
  | .lam _ t b _ | .forallE _ t b _ => constructedIn env t; constructedIn env b
  | .letE _ t v b _ => constructedIn env t; constructedIn env v; constructedIn env b
  | .mdata _ b | .proj _ _ b => constructedIn env b
  | _ => pure ()

/-- The constructed constants of the expressions `es`. -/
def constructedOf (env : Env) (es : Array Expr) : NameSet :=
  ((es.forM (constructedIn env)).run {}).2

/-- Whether `e` mentions an advantage. -/
def mentionsAdvantage (e : Expr) : Bool :=
  e.getUsedConstants.any fun c => advantageName (last c)

/-- The claim atoms of a hypothesis type: through its own `∀`s and premises, `∧`, `∃`, `∀ᶠ` and
metadata. -/
partial def atoms (e : Expr) : Array Expr :=
  match e with
  | .forallE _ _ b _ => atoms b
  | .mdata _ b => atoms b
  | .lam _ _ b _ => atoms b
  | e =>
    if e.isAppOfArity ``And 2 then atoms e.appFn!.appArg! ++ atoms e.appArg!
    else if e.isAppOfArity ``Exists 2 then atoms e.appArg!
    else if e.isAppOfArity `Filter.Eventually 3 then atoms e.appFn!.appArg!
    else #[e]

/-- The explicit arguments of an application of `f`, when the environment has `f`; otherwise all
of them. -/
def explicitArgs (env : Env) (f : Name) (args : Array Expr) : Array Expr := Id.run do
  let some info := env.consts[f]? | return args
  let mut type := info.type
  let mut out := #[]
  for a in args do
    match type.consumeMData with
    | .forallE _ _ b bi =>
      if bi.isExplicit then out := out.push a
      type := b
    | _ => out := out.push a
  return out

/-- The explicit non-encoding arguments of an efficiency predicate `f`, dropping encoding
parameters (`Function.Embedding` and encoding structures such as `ProtocolFamily.Encoding`) so
that a scheme or group family appearing inside an encoding's type index does not flag a caller's
variable as constructed. -/
def efficiencySubjects (env : Env) (f : Name) (args : Array Expr) : Array Expr := Id.run do
  let some info := env.consts[f]? | return args
  let mut type := info.type
  let mut out := #[]
  for a in args do
    match type.consumeMData with
    | .forallE _ d b bi =>
      if bi.isExplicit && !isEncodingType env 3 d then out := out.push a
      type := b
    | _ => out := out.push a
  return out

/-- The kind and subjects of a security atom, or `none`. -/
def classify (env : Env) (e : Expr) : Option (String × Array Expr) :=
  match e.getAppFn with
  | .const f _ =>
    let s := last f
    let all := e.getAppArgs
    let args := explicitArgs env f all
    if s == "Negligible" then some ("negligible", args)
    else if (f == ``LE.le || f == ``LT.lt || f == ``GE.ge || f == ``GT.gt) && all.size == 4 then
      if mentionsAdvantage all[2]! || mentionsAdvantage all[3]! then
        some ("advantage", #[all[2]!, all[3]!])
      else none
    else if f == ``Membership.mem && all.size == 5 then
      match all[3]!.getAppFn with
      | .const g _ => if ignoredContainers.contains g then none else some ("member", #[all[4]!])
      | _ => some ("member", #[all[4]!])
    else if efficiencyName s then some ("efficiency", efficiencySubjects env f all)
    else if s.contains "Indistinguishable" then some ("indistinguishable", args)
    else none
  -- A bound predicate, such as an abstract admissibility class `Admissible B`.
  | .bvar _ | .fvar _ => if e.getAppNumArgs > 0 then some ("member", e.getAppArgs) else none
  | _ => none

/-- Unfold a Prop-valued definition of the environment heading `e`, once. -/
def unfoldProp? (env : Env) (e : Expr) : Option Expr := do
  let .const c _ := e.getAppFn | none
  let .defnInfo v ← env.consts[c]? | none
  let .sort .zero := stripForall v.type | none
  some (v.value.beta e.getAppArgs).headBeta

/-- The security atoms of a hypothesis type that mention a constructed object, as
`(kind, constructed constants)`. Within an unfolded definition, only the constructed constants of
its arguments (`allowed`) count: the objects that a notion's own definition builds, such as the
dummy adversary of UC emulation, are part of the notion. -/
partial def findings (env : Env) (fuel : Nat) (allowed : Option NameSet) (e : Expr) :
    Array (String × Array Name) :=
  (atoms e).foldl (init := #[]) fun acc a =>
    match classify env a with
    | some (k, subjects) =>
      let cs := (constructedOf env subjects).toArray.filter fun c =>
        allowed.all (·.contains c)
      if cs.isEmpty then acc else acc.push (k, cs)
    | none =>
      match fuel, unfoldProp? env a with
      | fuel + 1, some u =>
        let args := constructedOf env a.getAppArgs
        let allowed := some (allowed.elim args fun s => args.filter s.contains)
        if args.isEmpty then acc else
        acc ++ (findings env fuel allowed u).map fun (k, cs) => ("unfolded " ++ k, cs)
      | _, _ => acc

/-- The constructed constants of `e` applied to an argument that mentions one of `vars`. -/
partial def constructedWith (env : Env) (vars : Array FVarId) (e : Expr) :
    StateM NameSet Unit := do
  match e with
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    match f with
    | .const c _ =>
      if constructedAt env c args.size &&
          args.any (·.hasAnyFVar (vars.contains ·)) then
        modify (·.insert c)
    | _ => constructedWith env vars f
    args.forM (constructedWith env vars)
  | .lam _ t b _ | .forallE _ t b _ => constructedWith env vars t; constructedWith env vars b
  | .letE _ t v b _ =>
    constructedWith env vars t; constructedWith env vars v; constructedWith env vars b
  | .mdata _ b | .proj _ _ b => constructedWith env vars b
  | _ => pure ()

/-- Advantage bounds in a conclusion that hold only for some existentially chosen parameters of
a constructed reduction, such as `∃ m₀ m₁, … ≤ Adv(B A m₀ m₁)`: the constructed constants applied
to an `∃`-bound variable in an advantage inequality under the `∃`. The textbook reduction chooses
such parameters itself (by sampling), so the bound does not give a uniform reduction. -/
partial def existentialFindings (env : Env) (vars : Array FVarId) (fresh : Nat) (e : Expr) :
    Array Name :=
  match e with
  | .forallE _ _ b _ | .mdata _ b => existentialFindings env vars fresh b
  | e =>
    if e.isAppOfArity ``And 2 then
      existentialFindings env vars fresh e.appFn!.appArg! ++
        existentialFindings env vars fresh e.appArg!
    else if e.isAppOfArity ``Exists 2 then
      match e.appArg!.consumeMData with
      | .lam _ _ body _ =>
        let x : FVarId := ⟨.num `_exists fresh⟩
        existentialFindings env (vars.push x) (fresh + 1) (body.instantiate1 (.fvar x))
      | _ => #[]
    else if vars.isEmpty then #[]
    else
      match classify env e with
      | some ("advantage", subjects) =>
        (((subjects.forM (constructedWith env vars)).run {}).2).toArray
      | _ => #[]

/-- Whether `e`, under its `fun`s, is the variable `x` or an application of it. -/
partial def headedBy (x : FVarId) (e : Expr) : Bool :=
  match e.consumeMData with
  | .lam _ _ b _ => headedBy x b
  | e => e.getAppFn.consumeMData.isFVarOf x

/-- The variables among `vars` to which the hypothesis type `premise` gives an efficiency or
class-membership claim, whose subject is the variable or a function that applies it, as in
`hD : IsOraclePPT encBool D`, `IsPPTOn … (fun p => test p.1 p.2)` or `D ∈ 𝒟`. -/
def certifiedBy (env : Env) (vars : Array FVarId) (premise : Expr) : Array FVarId :=
  (atoms premise).foldl (init := #[]) fun acc a =>
    match classify env a with
    | some ("efficiency", subjects) | some ("member", subjects) =>
      acc ++ vars.filter fun x => subjects.any (headedBy x)
    | _ => acc

/-- Realization premises: an equation one side of which mentions a variable `x` of `certified`
and the other side does not, but applies a constructed constant to another of the theorem's
variables `vars`. With `x`'s efficiency premise, it assumes that the constructed object has an
efficient realization, as in `hreal : eval (prfRealGame family D n) = … (nonceFnDistinguisher
(seed n) (hash n) (forger n))` beside `hD : IsOraclePPT encBool D`. Only `x` is excluded on the
other side, and it does not occur there: the other variable may be certified too, as the input
adversary is in `D.run n = (reduction A).run n` beside `hA : A.IsPPT` and `hD : D.IsPPT`.
Returns the constructed constants of the other side. -/
def realizations (env : Env) (certified vars : Array FVarId) (premise : Expr) : Array Name :=
  (atoms premise).foldl (init := #[]) fun acc a =>
    if a.isAppOfArity ``Eq 3 then
      let side (s t : Expr) : Array Name :=
        if certified.any fun x => s.containsFVar x && !t.containsFVar x then
          ((constructedWith env vars t).run {}).2.toArray
        else #[]
      acc ++ side a.appFn!.appArg! a.appArg! ++ side a.appArg! a.appFn!.appArg!
    else acc

/-! ### Named assumptions, for `scripts/check_hardness_assumptions.py` -/

/-- The constants that a proposition-valued declaration's definition mentions: the body of a
definition whose type ends in `Prop`, or the fields of an inductive proposition such as a
`structure … : Prop`. `none` for any other constant. -/
def propositionConstants? (env : Env) (c : Name) : Option (Array Name) :=
  match env.consts[c]? with
  | some (.defnInfo v) =>
    match stripForall v.type with
    | .sort .zero => some v.value.getUsedConstants
    | _ => none
  | some (.inductInfo v) =>
    match stripForall v.type with
    | .sort .zero => some <| v.ctors.foldl (init := #[]) fun acc k =>
        acc ++ ((env.consts[k]?).map (·.type.getUsedConstants)).getD #[]
    | _ => none
  | _ => none

/-- Whether a last name component names a security atom: negligibility, an advantage or
indistinguishability. This decides only what a definition must reach to be security-shaped. -/
def securityAtomName (s : String) : Bool :=
  s == "Negligible" || advantageName s || s.contains "Indistinguishable"

/-- Whether `c` is a proposition-valued declaration that states a security claim: its definition
mentions a security atom, directly or through proposition-valued declarations of the environment
at most `fuel` deep. -/
partial def securityShaped (env : Env) (fuel : Nat) (c : Name) : Bool :=
  match propositionConstants? env c with
  | some cs => cs.any fun d =>
      securityAtomName (last d) || fuel > 0 && d != c && securityShaped env (fuel - 1) d
  | none => false

/-- Whether `c` is a *named assumption*: a security-shaped proposition-valued declaration that
Lean does not generate. Its name excludes nothing: a declaration named like a security atom, such
as `Game.Indistinguishable` or a library-specific `KeysIndistinguishable`, is reported when its
definition is security-shaped, and the assumptions inventory records which ones are generic
vocabulary. -/
def namedAssumption (env : Env) (c : Name) : Bool :=
  !isGeneratedInEnv env c && !env.skip.contains c && securityShaped env 5 c

/-- The named assumptions that head the claim atoms of a hypothesis type. -/
def assumptionHeads (env : Env) (ty : Expr) : Array Name :=
  (atoms ty).foldl (init := #[]) fun acc a =>
    match a.getAppFn with
    | .const c _ => if namedAssumption env c && !acc.contains c then acc.push c else acc
    | _ => acc

unsafe def docEntries (entries : Array (Name × Array EnvExtensionEntry)) :
    Array (Name × String) := Id.run do
  let mut out := #[]
  for (ext, es) in entries do
    if ext == `Lean.docStringExt then
      for e in es do
        out := out.push (unsafeCast e : Name × String)
  return out

unsafe def moduleDocEntries (entries : Array (Name × Array EnvExtensionEntry)) :
    Array String := Id.run do
  let mut out := #[]
  for (ext, es) in entries do
    if privateToUserName ext == `Lean.moduleDocExt then
      for e in es do
        out := out.push (unsafeCast e : ModuleDoc).doc
  return out

/-- The instances and structure projections of a module. -/
unsafe def skipped (entries : Array (Name × Array EnvExtensionEntry)) : NameSet := Id.run do
  let mut out : NameSet := {}
  for (ext, es) in entries do
    if ext == `Lean.projectionFnInfoExt then
      for e in es do
        out := out.insert (unsafeCast e : Name × ProjectionFunctionInfo).1
    if ext == `Lean.Meta.instanceExtension then
      for e in es do
        let entry := match (unsafeCast e : ScopedEnvExtension.Entry Meta.InstanceEntry) with
          | .global a => a
          | .scoped _ a => a
        if let some n := entry.globalName? then out := out.insert n
  return out

/-- The `@[reducible]` definitions of a module, `abbrev`s among them. -/
unsafe def reducibles (entries : Array (Name × Array EnvExtensionEntry)) : Array Name := Id.run do
  let mut out := #[]
  for (ext, es) in entries do
    if ext == `reducibilityCore then
      for e in es do
        let (n, status) := (unsafeCast e : Name × ReducibilityStatus)
        if status matches .reducible then out := out.push n
  return out

/-- The matchers registered by Lean's match compiler in a module, with their alternative count. -/
unsafe def matcherEntries (entries : Array (Name × Array EnvExtensionEntry)) :
    Array (Name × Nat) := Id.run do
  let mut out := #[]
  for (ext, es) in entries do
    if ext == `Lean.Meta.Match.Extension.extension then
      for e in es do
        let entry := (unsafeCast e : Meta.Match.Extension.Entry)
        out := out.push (entry.name, entry.info.numAlts)
  return out

/-- Parse standard input into ordered module specifications and `via\t…` requests. -/
def readInput (libDir : System.FilePath) : IO (Array ModuleSpec × Array (Array String)) := do
  let stdin ← IO.getStdin
  let mut specs : Array ModuleSpec := #[]
  let mut requests : Array (Array String) := #[]
  let mut index := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let raw := line.trimAscii.toString
    if raw.isEmpty then continue
    if let "via" :: fields := raw.splitOn "\t" then
      requests := requests.push fields.toArray
      continue
    let (dir, mod, scan) := match raw.splitOn "\t" with
      | [dir, mod] => ((dir : System.FilePath), mod, false)
      | _ => (libDir, raw, true)
    specs := specs.push { index, dir, mod, scan }
    index := index + 1
  return (specs, requests)

/-- Copy `s` into a fresh heap-allocated `String` so it never aliases a `CompactedRegion`. -/
@[noinline] private def detachString (s : String) : String :=
  if s.isEmpty then ""
  else String.fromUTF8! s.toUTF8

/-- Reallocate multi-limb `mpz` `Nat` values onto the Lean heap so they never alias a region. -/
@[noinline] private def detachBigNat (n : Nat) : Nat :=
  Nat.sub (Nat.add n 1) 1

@[inline] private def detachNat (n : Nat) : Nat :=
  if n < (1 <<< 62) then n else detachBigNat n

/-- Cross-module detached `Name` interning pool paired with per-module pointer memo tables
that preserve DAG sharing within each `.olean` part and are cleared before `CompactedRegion.free`. -/
private structure Detacher where
  namePool : Std.HashMap Name Name := {}
  nameMemo : Std.HashMap USize Name := {}
  levelMemo : Std.HashMap USize Level := {}
  exprMemo : Std.HashMap USize Expr := {}

private unsafe def internNameAux (n : Name) : StateM Detacher Name := do
  match n with
  | .anonymous => return .anonymous
  | _ =>
    let addr := ptrAddrUnsafe n
    let st ← get
    if let some d := st.nameMemo[addr]? then
      return d
    if let some d := st.namePool[n]? then
      modify fun s => { s with nameMemo := s.nameMemo.insert addr d }
      return d
    let d ← match n with
      | .anonymous => pure .anonymous
      | .str p str =>
        let dp ← internNameAux p
        pure (Name.mkStr dp (detachString str))
      | .num p k =>
        let dp ← internNameAux p
        pure (Name.mkNum dp (detachNat k))
    modify fun s =>
      { s with namePool := s.namePool.insert d d, nameMemo := s.nameMemo.insert addr d }
    return d

private unsafe def detachLevelAux (u : Level) : StateM Detacher Level := do
  match u with
  | .zero => return .zero
  | _ =>
    let addr := ptrAddrUnsafe u
    if let some d := (← get).levelMemo[addr]? then return d
    let d ← match u with
      | .zero => pure .zero
      | .succ v => Level.succ <$> detachLevelAux v
      | .max a b => Level.max <$> detachLevelAux a <*> detachLevelAux b
      | .imax a b => Level.imax <$> detachLevelAux a <*> detachLevelAux b
      | .param n => Level.param <$> internNameAux n
      | .mvar id => (fun n => Level.mvar ⟨n⟩) <$> internNameAux id.name
    modify fun s => { s with levelMemo := s.levelMemo.insert addr d }
    return d

private unsafe def detachExprAux (e : Expr) : StateM Detacher Expr := do
  let addr := ptrAddrUnsafe e
  if let some d := (← get).exprMemo[addr]? then return d
  let d ← match e with
    | .bvar idx => pure (.bvar (detachNat idx))
    | .fvar id => (fun n => .fvar ⟨n⟩) <$> internNameAux id.name
    | .mvar id => (fun n => .mvar ⟨n⟩) <$> internNameAux id.name
    | .sort u => .sort <$> detachLevelAux u
    | .const c us => .const <$> internNameAux c <*> us.mapM detachLevelAux
    | .app f a => .app <$> detachExprAux f <*> detachExprAux a
    | .lam n t b bi => .lam <$> internNameAux n <*> detachExprAux t <*> detachExprAux b <*> pure bi
    | .forallE n t b bi =>
      .forallE <$> internNameAux n <*> detachExprAux t <*> detachExprAux b <*> pure bi
    | .letE n t v b nd =>
      .letE <$> internNameAux n <*> detachExprAux t <*> detachExprAux v <*> detachExprAux b <*>
        pure nd
    | .lit (.natVal v) => pure (.lit (.natVal (detachNat v)))
    | .lit (.strVal s) => pure (.lit (.strVal (detachString s)))
    | .lit (.byteArrayVal ba) =>
      let dba := if ba.isEmpty then ByteArray.empty else ba.copySlice 0 ByteArray.empty 0 ba.size
      pure (.lit (.byteArrayVal dba))
    | .mdata _ b => .mdata {} <$> detachExprAux b
    | .proj tn idx s => .proj <$> internNameAux tn <*> pure (detachNat idx) <*> detachExprAux s
  modify fun s => { s with exprMemo := s.exprMemo.insert addr d }
  return d

/-- Collect declaration names explicitly mentioned in `via` requests so their theorem statements
are detached during initial module loading even when declared outside `inScope`. -/
private def collectRequestNames (requests : Array (Array String)) : Std.HashSet Name := Id.run do
  let mut out : Std.HashSet Name := {}
  for fields in requests do
    for idx in [0, 2, 3, 4, 6] do
      if let some s := fields[idx]? then
        if !s.isEmpty then
          out := out.insert s.toName
    if fields.size ≥ 8 && fields[7]? == some "instance" then
      for raw in fields.extract 8 do
        match raw.splitOn ":" with
        | _ :: rest =>
          let cname := ":".intercalate rest
          if !cname.isEmpty then out := out.insert cname.toName
        | [] => pure ()
  return out

/-- Open and validate the `.olean` (and split `.server`/`.private`) parts for `spec`. -/
private unsafe def readModulePartsFor (spec : ModuleSpec) :
    IO (Option (Array (ModuleData × CompactedRegion))) := do
  let base := (spec.dir / System.FilePath.mk (spec.mod.replace "." "/")).addExtension "olean"
  unless ← base.pathExists do
    return none
  let split ← (base.addExtension "private").pathExists
  let server ← (base.addExtension "server").pathExists
  unless split == server do
    throw <| IO.userError s!"incomplete split module outputs for {base}"
  let paths := if split then #[base, base.addExtension "server", base.addExtension "private"]
    else #[base]
  let parts ← readModuleDataParts paths
  let some (exportedData, _) := parts[0]? |
    throw <| IO.userError s!"cannot read {base}"
  unless exportedData.isModule == split do
    throw <| IO.userError s!"incomplete split module outputs for {base}"
  unless (parts[if split then 2 else 0]?).isSome do
    throw <| IO.userError s!"cannot read {base}"
  return some parts

private def isSortValuedDecl (env : Env) (n : Name) : Bool :=
  match env.consts[n]? with
  | some (.defnInfo v) => (stripForall v.type).isSort
  | some (.inductInfo v) => (stripForall v.type).isSort
  | _ => false

private unsafe def detachConstAux (m dn : Name) (scan : Bool)
    (requestNames : @& Std.HashSet Name) (c : ConstantInfo) :
    StateM Detacher (ConstantInfo × Option TheoremVal) := do
  match c with
  | .defnInfo v =>
    let dtype ← detachExprAux v.type
    let keepVal := inScope m dn || (stripForall dtype).isSort
    let dval ← if keepVal then detachExprAux v.value else pure (.bvar 0)
    return (.defnInfo {
      name := dn, levelParams := [], type := dtype, value := dval,
      hints := .opaque, safety := v.safety, all := []
    }, none)
  | .thmInfo v =>
    let scope := inScope m dn
    let u := privateToUserName dn
    let keepType := scope || numbered "congr_eq_" (last u) ||
      requestNames.contains dn || requestNames.contains u
    let dtype ← if keepType then detachExprAux v.type else pure (.bvar 0)
    let tv : TheoremVal := {
      name := dn, levelParams := [], type := dtype, value := .bvar 0, all := []
    }
    return (.thmInfo tv, if scan && scope then some tv else none)
  | .opaqueInfo v =>
    let dtype ← detachExprAux v.type
    return (.opaqueInfo {
      name := dn, levelParams := [], type := dtype, value := .bvar 0,
      isUnsafe := v.isUnsafe, all := []
    }, none)
  | .axiomInfo v =>
    let dtype ← detachExprAux v.type
    return (.axiomInfo {
      name := dn, levelParams := [], type := dtype, isUnsafe := v.isUnsafe
    }, none)
  | .inductInfo v =>
    let dtype ← detachExprAux v.type
    let dctors ← v.ctors.mapM internNameAux
    return (.inductInfo {
      name := dn, levelParams := [], type := dtype,
      numParams := detachNat v.numParams, numIndices := 0, all := [], ctors := dctors,
      numNested := 0, isRec := v.isRec, isUnsafe := v.isUnsafe,
      isImpredicative := v.isImpredicative, isK := v.isK,
      hasProjections := v.hasProjections, hasEta := v.hasEta, hasLargeElim := v.hasLargeElim
    }, none)
  | .ctorInfo v =>
    let dtype ← detachExprAux v.type
    return (.ctorInfo {
      name := dn, levelParams := [], type := dtype, induct := .anonymous,
      cidx := 0, numParams := 0, numFields := 0, isUnsafe := v.isUnsafe
    }, none)
  | .recInfo v =>
    return (.recInfo {
      name := dn, levelParams := [], type := .bvar 0, all := [],
      numParams := 0, numIndices := 0, numMotives := 0, numMinors := 0,
      rules := [], k := v.k, isUnsafe := v.isUnsafe
    }, none)
  | .quotInfo v =>
    return (.quotInfo {
      name := dn, levelParams := [], type := .bvar 0, kind := v.kind
    }, none)

/-- Extract all needed detached metadata from `parts`, consuming `parts` by value so every
`ModuleData` reference into the mapped buffers is dropped before the caller frees the regions. -/
@[noinline] private unsafe def ingestModuleParts (spec : ModuleSpec) (env : Env) (det : Detacher)
    (requestNames : @& Std.HashSet Name) (needDocs : Bool)
    (parts : Array (ModuleData × CompactedRegion)) :
    Env × Option ScannedMod × Detacher × Array CompactedRegion := Id.run do
  let mut det : Detacher := { namePool := det.namePool }
  let mut env := env
  let regs := parts.map (·.2)
  let some (exportedData, _) := parts[0]? | return (env, none, det, regs)
  let some (data, _) := parts[if parts.size == 3 then 2 else 0]? | return (env, none, det, regs)
  let (m, det0) := (internNameAux spec.mod.toName).run det
  det := det0
  env := { env with specsByMod := env.specsByMod.insert m spec }
  let mut imports : Array Name := #[]
  if spec.scan then
    imports := Array.mkEmpty exportedData.imports.size
    for imp in exportedData.imports do
      let (im, det') := (internNameAux imp.module).run det
      det := det'
      imports := imports.push im
  let mut inScopeTheorems : Array TheoremVal := #[]
  for c in data.constants do
    let (dn, det1) := (internNameAux c.name).run det
    let ((dc, thm?), det2) := (detachConstAux m dn spec.scan requestNames c).run det1
    det := det2
    if let some tv := thm? then
      inScopeTheorems := inScopeTheorems.push tv
    env := { env with consts := env.consts.insert dn dc,
                      moduleOf := env.moduleOf.insert dn m }
  for n in skipped data.entries do
    let (dn, det') := (internNameAux n).run det
    det := det'
    env := { env with skip := env.skip.insert dn }
  for (part, _) in parts do
    for n in reducibles part.entries do
      let (dn, det') := (internNameAux n).run det
      det := det'
      env := { env with reducible := env.reducible.insert dn }
  for (part, _) in parts do
    for (n, numAlts) in matcherEntries part.entries do
      let (dn, det') := (internNameAux n).run det
      det := det'
      env := { env with matchers := env.matchers.insert dn (detachNat numAlts) }
  if needDocs then
    for (part, _) in parts do
      for (n, doc) in docEntries part.entries do
        if (spec.scan && inScope m n) || isSortValuedDecl env n then
          let (dn, det') := (internNameAux n).run det
          det := det'
          env := { env with docs := env.docs.insert dn (detachString doc) }
    if !spec.scan then
      let mut mdocs : Array String := #[]
      for (part, _) in parts do
        for mdoc in moduleDocEntries part.entries do
          mdocs := mdocs.push (detachString mdoc)
      unless mdocs.isEmpty do
        env := { env with moduleDocs :=
          env.moduleDocs.insert m (detachString ("\n\n".intercalate mdocs.toList)) }
  for (part, _) in parts do
    for (ext, es) in part.entries do
      if ext == `Lean.declRangeExt then
        for e in es do
          let (n, r) := (unsafeCast e : Name × DeclarationRanges)
          if inScope m n || numbered "congr_eq_" (last (privateToUserName n)) ||
              isSortValuedDecl env n then
            let (dn, det') := (internNameAux n).run det
            det := det'
            env := { env with lines := env.lines.insert dn (detachNat r.selectionRange.pos.line) }
  let scannedMod := if spec.scan then
    some { name := m, imports, inScopeTheorems }
  else
    none
  return (env, scannedMod, { namePool := det.namePool }, regs)

/-- Read the `.olean` parts for every module in `specs`, detaching needed metadata onto the heap
and immediately releasing each module's `CompactedRegion` mappings so RSS does not accumulate
across thousands of `.olean.private` files. -/
unsafe def loadSpecs (specs : Array ModuleSpec)
    (requestNames : Std.HashSet Name := {}) (needDocs : Bool := true)
    (detInit : Detacher := {}) :
    IO (Env × Array ScannedMod × Detacher × Array (Nat × String)) := do
  let mut missing : Array (Nat × String) := #[]
  let mut env : Env := {}
  let mut mods : Array ScannedMod := #[]
  let mut det : Detacher := detInit
  for spec in specs do
    let some parts ← readModulePartsFor spec | do
      missing := missing.push (spec.index, spec.mod)
      continue
    let (env', mod?, det', regs) := ingestModuleParts spec env det requestNames needDocs parts
    for reg in regs.reverse do
      reg.free
    env := env'
    det := det'
    if let some sm := mod? then
      mods := mods.push sm
  return (env, mods, det, missing)

/-- Merge `back` (context modules) into `front` (scanned library modules) without overwriting any
key already present in `front`. Assumes context (`<dir>\t<module>`) lines precede scanned library
modules on standard input (as passed by `check_hardness_assumptions.py`,
`check_reduction_witnesses.py`, and `run_post_build.py`), so scanned modules take precedence. -/
def mergeEnvBehind (front back : Env) : Env := Id.run do
  let { consts, moduleOf, skip, docs, moduleDocs, lines, reducible, matchers, specsByMod } := front
  let mut consts := consts
  let mut moduleOf := moduleOf
  let mut skip := skip
  let mut docs := docs
  let mut moduleDocs := moduleDocs
  let mut lines := lines
  let mut reducible := reducible
  let mut matchers := matchers
  let mut specsByMod := specsByMod
  for (k, v) in back.consts do
    unless consts.contains k do
      consts := consts.insert k v
  for (k, v) in back.moduleOf do
    unless moduleOf.contains k do
      moduleOf := moduleOf.insert k v
  for k in back.skip do
    skip := skip.insert k
  for (k, v) in back.docs do
    unless docs.contains k do
      docs := docs.insert k v
  for (k, v) in back.moduleDocs do
    unless moduleDocs.contains k do
      moduleDocs := moduleDocs.insert k v
  for (k, v) in back.lines do
    unless lines.contains k do
      lines := lines.insert k v
  for k in back.reducible do
    reducible := reducible.insert k
  for (k, v) in back.matchers do
    unless matchers.contains k do
      matchers := matchers.insert k v
  for (k, v) in back.specsByMod do
    unless specsByMod.contains k do
      specsByMod := specsByMod.insert k v
  return { consts, moduleOf, skip, docs, moduleDocs, lines, reducible, matchers, specsByMod }

/-- Read the modules listed on standard input, one per line. A line `<dir>\t<module>` reads a
*context* module from another build directory, such as CSLib's: its constants are in the
environment, so definitions can be followed into it, but its theorems are not scanned. A line
that starts with `via\t` is a request of the `--reductions` mode (`checkVia`), not a module.
Returns the environment, the scanned modules, the detacher name pool, the modules without build
outputs and the requests. -/
unsafe def load (libDir : System.FilePath) (needDocs : Bool := true) :
    IO (Env × Array ScannedMod × Detacher × Array String × Array (Array String)) := do
  let (specs, requests) ← readInput libDir
  let reqNames := collectRequestNames requests
  let (env, mods, det, missingIndexed) ← loadSpecs specs reqNames needDocs
  return (env, mods, det, missingIndexed.map (·.2), requests)

/-- Write the default security-premises scan rows and summary line to `out`. -/
unsafe def writePremises (out : IO.FS.Stream) (env : Env) (mods : Array ScannedMod)
    (missing : Array String) : IO Unit := do
  let mut scanned := 0
  for mod in mods do
    let m := mod.name
    for v in mod.inScopeTheorems do
      if isPrivateName v.name || isGeneratedInEnv env v.name || env.skip.contains v.name then
        continue
      scanned := scanned + 1
      let mut hyps : Array Json := #[]
      let mut t := v.type
      let mut index := 0
      -- The theorem's variables, and its premises as `(binder label, type)`.
      let mut vars : Array FVarId := #[]
      let mut premises : Array (String × Expr) := #[]
      repeat
        match t with
        | .mdata _ b => t := b
        | .forallE n ty b bi =>
          index := index + 1
          unless bi.isInstImplicit do
            premises := premises.push (binderLabel n index, ty)
            let fs := findings env 3 none ty
            unless fs.isEmpty do
              let kinds := (fs.map (·.1)).toList.eraseDups
              let cs := (fs.foldl (fun acc (_, cs) => acc ++ cs) #[]).toList.eraseDups
              hyps := hyps.push <| Json.mkObj [("b", toJson (binderLabel n index)),
                ("k", toJson kinds), ("c", toJson (cs.map (privateToUserName · |>.toString)))]
          let x : FVarId := ⟨.num `_binder index⟩
          vars := vars.push x
          t := b.instantiate1 (.fvar x)
        | _ => break
      let certified := premises.foldl (fun acc (_, ty) => acc ++ certifiedBy env vars ty) #[]
      unless certified.isEmpty do
        for (label, ty) in premises do
          let cs := (realizations env certified vars ty).toList.eraseDups
          unless cs.isEmpty do
            hyps := hyps.push <| Json.mkObj [("b", toJson label), ("k", toJson ["realization"]),
              ("c", toJson (cs.map (privateToUserName · |>.toString)))]
      let cs := (existentialFindings env #[] 0 t).toList.eraseDups
      unless cs.isEmpty do
        hyps := hyps.push <| Json.mkObj [("b", toJson "⊢"),
          ("k", toJson ["exists advantage"]),
          ("c", toJson (cs.map (privateToUserName · |>.toString)))]
      unless hyps.isEmpty do
        let line := (env.lines.get? v.name).getD 0
        out.putStrLn <| Json.compress <| Json.mkObj [("n", toJson v.name.toString),
          ("m", toJson m.toString), ("l", toJson line), ("h", Json.arr hyps)]
  out.putStrLn <| Json.compress <| Json.mkObj [("theorems", toJson scanned),
    ("modules", toJson mods.size), ("missing", toJson missing)]

unsafe def run (libDir : System.FilePath) : IO Unit := do
  let stdout ← IO.getStdout
  let (env, mods, _, missing, _) ← load libDir (needDocs := false)
  writePremises stdout env mods missing
  stdout.flush

/-- Write the `--assumptions` scan rows and summary line to `out`. -/
unsafe def writeAssumptions (out : IO.FS.Stream) (env : Env) (mods : Array ScannedMod)
    (missing : Array String) : IO Unit := do
  let record (key : String) (c : Name) (extra : List (String × Json)) : String :=
    Json.compress <| Json.mkObj <| [(key, toJson c.toString),
      ("m", toJson ((env.moduleOf.get? c).getD .anonymous).toString),
      ("l", toJson ((env.lines.get? c).getD 0)), ("doc", toJson ((env.docs.get? c).getD ""))] ++
      extra
  -- Named assumptions of context modules too: a theorem may assume a notion that CSLib defines.
  -- Filter before sorting (hundreds of assumptions rather than hundreds of thousands of constants)
  -- and reuse the resulting set for O(1) premise lookups across all scanned theorems.
  let mut assumptionSet : Std.HashSet Name := {}
  let mut assumptions : Array Name := #[]
  for (c, _) in env.consts do
    if namedAssumption env c then
      assumptionSet := assumptionSet.insert c
      assumptions := assumptions.push c
  for c in assumptions.qsort Name.lt do
    let extra := match (env.moduleOf.get? c).bind (env.moduleDocs.get? ·) with
      | some mdoc => [("mdoc", toJson mdoc)]
      | none => []
    out.putStrLn (record "a" c extra)
  let mut scanned := 0
  for mod in mods do
    for v in mod.inScopeTheorems do
      if isPrivateName v.name || isGeneratedInEnv env v.name || env.skip.contains v.name then
        continue
      scanned := scanned + 1
      let mut heads : Array Name := #[]
      let mut t := v.type
      repeat
        match t with
        | .mdata _ b => t := b
        | .forallE _ ty b bi =>
          unless bi.isInstImplicit do
            for a in atoms ty do
              if let .const h _ := a.getAppFn then
                if assumptionSet.contains h && !heads.contains h then
                  heads := heads.push h
          t := b
        | _ => break
      unless heads.isEmpty do
        out.putStrLn (record "t" v.name [("u", toJson (heads.map (·.toString)))])
  out.putStrLn <| Json.compress <| Json.mkObj [("theorems", toJson scanned),
    ("modules", toJson mods.size), ("missing", toJson missing)]

/-- The `--assumptions` mode (see the module docstring): every named assumption of the
environment with its module, line and docstring, and every scanned theorem whose premises it
heads, with the theorem's docstring. -/
unsafe def runAssumptions (libDir : System.FilePath) : IO Unit := do
  let stdout ← IO.getStdout
  let (env, mods, _, missing, _) ← load libDir (needDocs := true)
  writeAssumptions stdout env mods missing
  stdout.flush

/-! ### Reductions and efficiency witnesses, for `scripts/check_reduction_witnesses.py` -/

/-- Whether a last name component names an efficiency certificate: strict polynomial time for a
probabilistic or oracle program, or a machine-level time bound. A query or call bound
(`IsQueryBounded`) is not one. -/
def witnessName (s : String) : Bool :=
  efficiencyName s || s.startsWith "IsTidyOraclePPT" || s.startsWith "ComputableIn" ||
    s.startsWith "ComputableTidilyIn" || s.startsWith "IsPolyTime" || s.startsWith "IsEfficient" ||
    s.startsWith "Efficient"

/-- Type heads of computations: distributions, and programs with coins or oracles. -/
def computation : NameSet :=
  [`PMF, `PFunctor.FreeM].foldl (·.insert ·) {}

/-- Whether `type` is a program type: a computation with coins or oracles, or a function into a
computation other than an ensemble `ℕ → … → PMF _`. -/
def programType (env : Env) (type : Expr) : Bool :=
  match (unfoldSynonyms env 8 type).consumeMData with
  | u@(.forallE ..) =>
    match (finalResult env 8 u).getAppFn with
    | .const h _ =>
      h == `PFunctor.FreeM ||
        h == `PMF && !(forallDomains u).all (·.consumeMData.isConstOf `Nat)
    | _ => false
  | u => u.getAppFn.isConstOf `PFunctor.FreeM

/-- Whether `type` is a structure with a field of a program type, or (at most `fuel` deep) of
such a structure: an adversary, a simulator, a scheme. -/
partial def programStructure (env : Env) (fuel : Nat) (type : Expr) : Bool :=
  match (unfoldSynonyms env 8 type).consumeMData.getAppFn with
  | .const c _ =>
    match env.consts[c]? with
    | some (.inductInfo v) =>
      match v.ctors, v.isRec with
      | [k], false =>
        match env.consts[k]? with
        | some info =>
          (forallDomains (dropForall v.numParams info.type)).any fun d =>
            programType env d || fuel > 0 && programStructure env (fuel - 1) d
        | none => false
      | _, _ => false
    | _ => false
  | _ => false

/-- Whether a variable of this type is a program: the input adversary, or a component that runs. -/
def programVariable (env : Env) (type : Expr) : Bool :=
  programType env type || programStructure env 2 type

/-- Whether a constant of this type finally yields a program: a computation, a distribution (a
`PMF`-valued distinguisher or reduction) or a structure of programs. -/
def programResult (env : Env) (type : Expr) : Bool :=
  let result := finalResult env 8 type
  (match result.getAppFn with
    | .const h _ => computation.contains h
    | _ => false) || programStructure env 2 result

/-- The constructed constants of `e`, each with the positions in `vars` of the theorem's variables
that its arguments mention. -/
partial def constructedArgs (env : Env) (vars : Array FVarId) (e : Expr) :
    StateM (Std.HashMap Name (Array Nat)) Unit := do
  let note (c : Name) (args : Array Expr) : StateM (Std.HashMap Name (Array Nat)) Unit :=
    modify fun found =>
      let old := found.getD c #[]
      found.insert c <| old ++ (Array.range vars.size).filter fun i =>
        !old.contains i && args.any (·.containsFVar vars[i]!)
  match e with
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    match f with
    | .const c _ => if constructedAt env c args.size then note c args
    | _ => constructedArgs env vars f
    args.forM (constructedArgs env vars)
  | .const c _ => if constructedAt env c 0 then note c #[]
  | .lam _ t b _ | .forallE _ t b _ => constructedArgs env vars t; constructedArgs env vars b
  | .letE _ t v b _ =>
    constructedArgs env vars t; constructedArgs env vars v; constructedArgs env vars b
  | .mdata _ b | .proj _ _ b => constructedArgs env vars b
  | _ => pure ()

/-- The bounded and the bounding side of an advantage bound: `a ≤ b`, `a < b`, their reversals,
or `a = b` read as `a ≤ b`, one side of which mentions an advantage. -/
def boundSides? (e : Expr) : Option (Expr × Expr) :=
  match e.getAppFn with
  | .const f _ =>
    let args := e.getAppArgs
    let sides : Option (Expr × Expr) :=
      if (f == ``LE.le || f == ``LT.lt) && args.size == 4 then some (args[2]!, args[3]!)
      else if (f == ``GE.ge || f == ``GT.gt) && args.size == 4 then some (args[3]!, args[2]!)
      else if f == ``Eq && args.size == 3 then some (args[1]!, args[2]!)
      else none
    sides.filter fun (a, b) => mentionsAdvantage a || mentionsAdvantage b
  | _ => none

/-- Push `x` onto the array at `key`, once. -/
def pushOnce (m : Std.HashMap Name (Array Name)) (key x : Name) : Std.HashMap Name (Array Name) :=
  let old := m.getD key #[]
  if old.contains x then m else m.insert key (old.push x)

/-- How the reduction `c` is certified, with the certifying declarations, or `none`: `direct` by
theorems that conclude an efficiency certificate mentioning it, `abbrev` when it is reducible and
the programs of the scanned modules in its body (`parts`) are all certified, or `wrapper` by
certified definitions whose bodies mention it. -/
partial def certificate? (env : Env) (witnesses wrappers : Std.HashMap Name (Array Name))
    (parts : Name → Array Name) (fuel : Nat) (c : Name) : Option (String × Array Name) :=
  match witnesses[c]? with
  | some ws => some ("direct", ws)
  | none =>
    let ps := parts c
    if fuel > 0 && env.reducible.contains c && !ps.isEmpty &&
        ps.all (certificate? env witnesses wrappers parts (fuel - 1) · |>.isSome) then
      some ("abbrev", ps)
    else (wrappers[c]?).map (("wrapper", ·))

/-- On-demand detached used-constants record for one constant, loaded only for the small subset
of modules visited by `via` verification (`proofConstants`, `buildRefIndex`, `proofPath`). -/
private structure ConstUsed where
  name : Name
  typeUsed : Array Name
  valUsed? : Option (Array Name)
  publicThmType? : Option Expr := none

/-- Bounded on-demand cache of used-constant lists for `via` requests, freeing each `.olean`
`CompactedRegion` immediately after extracting its `Name` lists. -/
private structure UsedCache where
  det : Detacher := {}
  byMod : Std.HashMap Name (Array ConstUsed) := {}
  byConst : Std.HashMap Name (Array Name × Option (Array Name)) := {}

private unsafe def detachConstUsedAux (needThmTypes : Bool) (c : ConstantInfo) :
    StateM Detacher ConstUsed := do
  let dn ← internNameAux c.name
  let tu ← c.type.getUsedConstants.mapM internNameAux
  let vu? ← match c.value? (allowOpaque := true) with
    | some v => some <$> v.getUsedConstants.mapM internNameAux
    | none => pure none
  let pubThmType? ← match needThmTypes, c with
    | true, .thmInfo v =>
      if isPrivateName dn then pure none else some <$> detachExprAux v.type
    | _, _ => pure none
  return { name := dn, typeUsed := tu, valUsed? := vu?, publicThmType? := pubThmType? }

@[noinline] private unsafe def extractModUsed (needThmTypes : Bool) (det : Detacher)
    (parts : Array (ModuleData × CompactedRegion)) :
    Array ConstUsed × Detacher × Array CompactedRegion := Id.run do
  let mut det : Detacher := { namePool := det.namePool }
  let regs := parts.map (·.2)
  let some (data, _) := parts[if parts.size == 3 then 2 else 0]? |
    return (#[], det, regs)
  let mut out : Array ConstUsed := Array.mkEmpty data.constants.size
  for c in data.constants do
    let (cu, det') := (detachConstUsedAux needThmTypes c).run det
    det := det'
    out := out.push cu
  return (out, { namePool := det.namePool }, regs)

private unsafe def ensureModUsedLoaded (env : Env) (cache : UsedCache) (m : Name)
    (needThmTypes : Bool := false) : IO (Env × UsedCache) := do
  if cache.byMod.contains m && !needThmTypes then
    return (env, cache)
  let some spec := env.specsByMod[m]? | return (env, cache)
  let some parts ← readModulePartsFor spec | return (env, cache)
  let (arr, det', regs) := extractModUsed needThmTypes cache.det parts
  for reg in regs.reverse do
    reg.free
  let mut env := env
  let mut byConst := cache.byConst
  for cu in arr do
    byConst := byConst.insert cu.name (cu.typeUsed, cu.valUsed?)
    if let some dt := cu.publicThmType? then
      if let some (.thmInfo v) := env.consts[cu.name]? then
        if v.type == .bvar 0 then
          env := { env with consts := env.consts.insert cu.name (.thmInfo {
            name := v.name, levelParams := [], type := dt, value := .bvar 0, all := []
          }) }
  return (env, { det := det', byMod := cache.byMod.insert m arr, byConst })

/-- The constants of a theorem's proof, with those of the auxiliary declarations that Lean
generates under its name (`h.proof_1`, `h.match_1`, …), followed at most `fuel` deep. -/
private unsafe def proofConstants (env : Env) (cache : UsedCache) (fuel : Nat) (h : Name) :
    IO (Array Name × UsedCache) := do
  let mut cache := cache
  if !cache.byConst.contains h then
    if let some hm := env.moduleOf[h]? then
      let (_, cache') ← ensureModUsedLoaded env cache hm
      cache := cache'
  match (cache.byConst[h]?).bind (·.2) with
  | none => return (#[], cache)
  | some cs =>
    let mut acc := cs
    for c in cs do
      if fuel > 0 && c != h && h.isPrefixOf c && isGeneratedInEnv env c then
        let (sub, cache') ← proofConstants env cache (fuel - 1) c
        acc := acc ++ sub
        cache := cache'
    return (acc, cache)

/-- Whether a proposition has a claim atom of one of the `kinds` of `classify`, directly or inside
Prop-valued definitions of the environment unfolded at most `fuel` times, as `INDCPAOf …` unfolds
through `Game.Indistinguishable` to a negligibility claim for every admitted adversary. -/
partial def securityConclusion (env : Env) (kinds : List String) (fuel : Nat) (e : Expr) : Bool :=
  (atoms e).any fun a =>
    (classify env a).any (kinds.contains ·.1) ||
      match fuel, unfoldProp? env a with
      | fuel + 1, some u => securityConclusion env kinds fuel u
      | _, _ => false

/-- The declaration that owns `c`: `c` itself, or, for a declaration that Lean generates under
another's name (`foo.proof_1`, `foo.eq_1`, `foo.match_1`, `foo.match_1.congr_eq_1`), the nearest
prefix of its name that Lean does not generate. -/
partial def ownerOf (env : Env) (c : Name) : Name :=
  if isGeneratedInEnv env c && !c.getPrefix.isAnonymous then ownerOf env c.getPrefix else c

/-- Precomputed reverse-import and reverse-use indices for `importersOf` and `referrersOf`, built
once across the modules reachable from the requested reductions so each constant's
`getUsedConstants` is computed at most once instead of on every fixpoint pass. -/
structure RefIndex where
  directImporters : Std.HashMap Name (Array Name) := {}
  ownedInMod : Std.HashMap Name (Array (Name × Name)) := {}
  usedBy : Std.HashMap Name (Array (Name × Name)) := {}

/-- Append `v` to `m[k]` in place, preserving linear ownership of the bucket array. -/
private def pushBucket {α : Type} (m : Std.HashMap Name (Array α)) (k : Name) (v : α) :
    Std.HashMap Name (Array α) :=
  m.alter k fun
    | some arr => some (arr.push v)
    | none => some #[v]

/-- Append `v` to `m[k]` unless it matches the last element already stored in that bucket. -/
private def pushPairDedup (m : Std.HashMap Name (Array (Name × Name))) (k : Name)
    (v : Name × Name) : Std.HashMap Name (Array (Name × Name)) :=
  m.alter k fun
    | some arr => some (if arr.back? == some v then arr else arr.push v)
    | none => some #[v]

/-- Direct reverse-import map: each module mapped to the scanned modules that directly import it. -/
def directImportersOf (mods : Array ScannedMod) : Std.HashMap Name (Array Name) := Id.run do
  let mut rev : Std.HashMap Name (Array Name) := {}
  for mod in mods do
    for imp in mod.imports do
      rev := pushBucket rev imp mod.name
  return rev

/-- The scanned modules that import `m`, directly or through other modules, and `m` itself: the
only modules whose declarations can mention a declaration of `m`. -/
def importersOf (directImporters : Std.HashMap Name (Array Name)) (m : Name) :
    Std.HashSet Name := Id.run do
  let mut found : Std.HashSet Name := ({} : Std.HashSet Name).insert m
  let mut stack := #[m]
  while let some cur := stack.back? do
    stack := stack.pop
    for n in directImporters.getD cur #[] do
      unless found.contains n do
        found := found.insert n
        stack := stack.push n
  return found

/-- Build reverse-use and generated-owner indices once across `relevantModules`. Only uses of
constants in `roots`, generated constants owned by a root, or private declarations of
`relevantModules` are indexed, because `referrersOf` never follows any other constant. -/
private def buildRefIndex (env : Env) (mods : Array ScannedMod) (cache : UsedCache)
    (directImporters : Std.HashMap Name (Array Name))
    (relevantModules roots : Std.HashSet Name) : RefIndex := Id.run do
  let mut tracked : Std.HashSet Name := roots
  let mut ownedInMod : Std.HashMap Name (Array (Name × Name)) := {}
  for mod in mods do
    let m := mod.name
    unless relevantModules.contains m do continue
    for cu in cache.byMod.getD m #[] do
      let o := ownerOf env cu.name
      if o != cu.name && roots.contains o then
        ownedInMod := pushBucket ownedInMod o (m, cu.name)
        tracked := tracked.insert cu.name
      else if isPrivateName o then
        tracked := tracked.insert cu.name
  let mut usedBy : Std.HashMap Name (Array (Name × Name)) := {}
  for mod in mods do
    let m := mod.name
    unless relevantModules.contains m do continue
    for cu in cache.byMod.getD m #[] do
      let entry := (cu.name, m)
      for u in cu.typeUsed do
        if tracked.contains u then
          usedBy := pushPairDedup usedBy u entry
      if let some vu := cu.valUsed? then
        for u in vu do
          if tracked.contains u then
            usedBy := pushPairDedup usedBy u entry
  return { directImporters, ownedInMod, usedBy }

/-- The *referrers* of `r`, a declaration of the module `rm`: the public declarations other than
`r` whose statement or proof mentions `r`, directly, through the declarations that Lean generates
(`ownerOf`: a mention by `foo.proof_1` is one by `foo`, and a mention of `r.eq_1` or `r.match_1`
is one of `r`), or through private declarations, which are followed to the declarations that
mention them. A mention through another public declaration does not count: that declaration is a
referrer itself. Only `rm` and the modules that import it, directly or through other modules, are
read. -/
def referrersOf (env : Env) (idx : RefIndex) (r : Name) (rm : Name) : NameSet := Id.run do
  let scope := importersOf idx.directImporters rm
  -- The declarations a mention of which is a mention of `r`: `r`, the declarations it owns, and
  -- private declarations that mention one of these.
  let mut stack : Array Name := #[r]
  let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert r
  for (m, cName) in idx.ownedInMod.getD r #[] do
    if m == rm && !seen.contains cName then
      seen := seen.insert cName
      stack := stack.push cName
  let mut found : NameSet := {}
  while let some target := stack.back? do
    stack := stack.pop
    for (cName, m) in idx.usedBy.getD target #[] do
      unless scope.contains m do continue
      if seen.contains cName then continue
      seen := seen.insert cName
      let owner := ownerOf env cName
      if owner == r || isPrivateName owner then
        stack := stack.push cName
      else
        found := found.insert owner
  return found

/-- The constants of the scanned modules that the statement and proof of `h` use, directly or
through other such constants, with `h` itself: `h`'s proof path. -/
private unsafe def proofPath (env : Env) (cache : UsedCache) (scanned : NameSet) (h : Name) :
    IO (NameSet × UsedCache) := do
  let mut cache := cache
  let mut seen : NameSet := ({} : NameSet).insert h
  let mut stack := #[h]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    unless env.consts.contains c do continue
    if !cache.byConst.contains c then
      if let some cm := env.moduleOf[c]? then
        let (_, cache') ← ensureModUsedLoaded env cache cm
        cache := cache'
    let some (tu, vu?) := cache.byConst[c]? | continue
    let used := tu ++ vu?.getD #[]
    for u in used do
      if seen.contains u then continue
      unless (env.moduleOf[u]?).any scanned.contains do continue
      seen := seen.insert u
      stack := stack.push u
  return (seen, cache)

/-- Why a theorem type is not *concrete*, or nothing when it is: a premise whose claim atoms are
headed by a named assumption (`assumptionHeads`, which sees through the Prop-valued definitions of
`securityShaped`), or a premise or conclusion that makes a negligibility claim, directly or inside
Prop-valued definitions unfolded at most five times (`securityConclusion`), as a conclusion
`IsEUFCMA …` does. Every premise counts, instance arguments included, so a class that packages an
assumption is seen. A Prop-valued definition heading the type after its leading premises, such as an
alias `P → Q` for the whole statement, is unfolded (at most five times, and never a claim atom
that `classify` recognizes) and its own premises are collected too. -/
def notConcrete (env : Env) (type : Expr) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut t := type
  let mut fuel := 5
  repeat
    match t with
    | .mdata _ b => t := b
    | .forallE _ ty b _ =>
      for a in assumptionHeads env ty do
        let s := s!"a premise rests on the named assumption `{a}`"
        unless out.contains s do out := out.push s
      if securityConclusion env ["negligible"] 5 ty then
        let s := "a premise makes a negligibility claim"
        unless out.contains s do out := out.push s
      t := b
    | _ =>
      -- A claim atom the checker recognizes, such as `Negligible …`, is not an alias.
      if (classify env t).isSome then break
      match fuel, unfoldProp? env t with
      | k + 1, some u => fuel := k; t := u
      | _, _ => break
  if securityConclusion env ["negligible"] 5 t then
    out := out.push "its conclusion makes a negligibility claim"
  return out

/-- The tags of a pinned consumer of an instance-scoped `via_certified_program` entry. -/
def consumerTags : List String := ["headline", "concrete", "reduction"]

/-- Resolve a declaration name that may be private in `mod`, or else public anywhere in `env`. -/
def resolveInModule (env : Env) (s mod : String) : Option Name :=
  let priv := mkPrivateNameCore mod.toName s.toName
  if env.consts.contains priv then some priv
  else
    let pub := s.toName
    if env.consts.contains pub then some pub else none

/-- Verify a request `#[reduction, its module, program, certificate, equality, the equality's
module, headline]` for a `via_certified_program` baseline entry (see the module docstring),
followed, for an entry scoped to one instance, by `instance` and its pinned consumers as
`tag:name`. `privateNames` holds the names of the private declarations without their prefix, used
only to explain a failure; `scanned` are the scanned modules; `refIndex` holds the precomputed
reverse-import and reverse-use indices; `witnessed` says whether a definition
has an efficiency witness of its own. Being mentioned in a certified definition's body, which
certifies a reduction as a `wrapper` (`certificate?`), does not count here: a generic wrapper of `R`
run inside one certified program at one instance would otherwise need no entry, and a headline
through it at another instance would go unseen. Returns `{"v": reduction, "p":
[problems], "at": "statement" | "proof" | "", "vm": [modules of the declarations found], "em":
module of the equality or "", "missing": [names not found], "refs": [referrers of the reduction
outside its module], "defs": [{"n": definition among the referrers without a witness of its own,
"m": its module}], "cdefs": [definitions among the referrers with one]}`, the last three for an
instance-scoped request, where `at` says whether the headline's statement or only its proof mentions
the program or the certificate. -/
private unsafe def checkVia (env : Env) (cache : UsedCache) (privateNames : Std.HashSet Name)
    (scanned : NameSet) (refIndex : RefIndex) (witnessed : Name → Bool) (fields : Array String) :
    IO (Json × UsedCache) := do
  let mut cache := cache
  let result (problems : Array String) (at_ em : String) (modules absent : Array String)
      (refs : Array String := #[]) (defs : Array Json := #[]) (cdefs : Array String := #[]) :
      Json :=
    Json.mkObj [("v", toJson (fields[0]?.getD "")), ("p", toJson problems), ("at", toJson at_),
      ("vm", toJson modules), ("em", toJson em), ("missing", toJson absent),
      ("refs", toJson refs), ("defs", Json.arr defs), ("cdefs", toJson cdefs)]
  let malformed := result #[s!"malformed request with {fields.size} fields"] "" "" #[] #[]
  let #[sr, rmod, sx, sy, se, emod, sh] := fields.extract 0 7 | return (malformed, cache)
  -- The pinned consumers of an entry scoped to one instance, as `(tag, name)`.
  let extra := (fields.extract 7).toList
  unless extra.isEmpty || extra.head? == some "instance" do return (malformed, cache)
  let pinned? : Option (Array (String × String)) := match extra with
    | "instance" :: cs => some <| cs.toArray.map fun c =>
        match c.splitOn ":" with
        | tag :: rest => (tag, ":".intercalate rest)
        | [] => ("", c)
    | _ => none
  -- A public declaration by its name. The reduction and the equality may also be private
  -- declarations of their recorded modules: a private declaration of that module comes first,
  -- so a public declaration of the same name in another module is not taken for it.
  let public? (s : String) : Option Name :=
    let n := s.toName
    if env.consts.contains n then some n else none
  let inModule? (s m : String) : Option Name := resolveInModule env s m
  let requests : Array (String × String × Option Name) := #[
    ("reduction", sr, inModule? sr rmod), ("program", sx, public? sx),
    ("certificate", sy, public? sy), ("equality", se, inModule? se emod),
    ("headline", sh, public? sh)]
  let mut problems : Array String := #[]
  let mut absent : Array String := #[]
  let mut modules : Array String := #[]
  let mut found : Array Name := #[]
  for (role, s, resolved) in requests do
    match resolved with
    | some n =>
      found := found.push n
      if let some m := env.moduleOf[n]? then
        unless modules.contains m.toString do modules := modules.push m.toString
    | none =>
      absent := absent.push s
      problems := problems.push <|
        if role == "equality" || role == "reduction" then
          s!"{role} `{s}` does not exist, publicly or as a private declaration of \
            {if role == "equality" then emod else rmod}"
        else if privateNames.contains s.toName then
          s!"{role} `{s}` is private; the program, its certificate and the headline must be \
            public"
        else s!"{role} `{s}` does not exist"
  let #[r, x, y, e, h] := found | return (result problems "" "" modules absent, cache)
  let some xi := env.consts[x]? | return (result problems "" "" modules absent, cache)
  let some yi := env.consts[y]? | return (result problems "" "" modules absent, cache)
  let some ei := env.consts[e]? | return (result problems "" "" modules absent, cache)
  let some hi := env.consts[h]? | return (result problems "" "" modules absent, cache)
  let em := ((env.moduleOf[e]?).map (·.toString)).getD ""
  -- The program: a definition that yields a program.
  match xi with
  | .defnInfo _ | .opaqueInfo _ =>
    unless programResult env xi.type do
      problems := problems.push s!"program `{sx}` does not yield a program"
  | _ => problems := problems.push s!"program `{sx}` is not a definition"
  -- The certificate: a theorem concluding an efficiency certificate that mentions the program.
  match yi with
  | .thmInfo _ =>
    let certifies := (atoms yi.type).any fun a =>
      match a.getAppFn with
      | .const f _ => witnessName (last f) && a.getUsedConstants.contains x
      | _ => false
    unless certifies do
      problems := problems.push s!"certificate `{sy}` does not conclude an efficiency \
        certificate (`IsPPT…`, `IsOraclePPT…`, `ComputableIn…`, …) that mentions `{sx}`"
  | _ => problems := problems.push s!"certificate `{sy}` is not a theorem"
  -- The equality: a theorem concluding an equation between a term that mentions the program
  -- and one that mentions the reduction.
  match ei with
  | .thmInfo _ =>
    let concl := (stripForall ei.type).consumeMData
    if concl.isAppOfArity ``Eq 3 then
      let has (side : Expr) (c : Name) : Bool := side.getUsedConstants.contains c
      let (lhs, rhs) := (concl.appFn!.appArg!, concl.appArg!)
      if concl.appFn!.appFn!.appArg!.consumeMData.isSort then
        problems := problems.push s!"equality `{se}` equates propositions"
      else unless has lhs x && has rhs r || has lhs r && has rhs x do
        problems := problems.push s!"equality `{se}` does not equate a term that mentions \
          `{sx}` with one that mentions `{sr}`"
    else
      let head := match concl.getAppFn with
        | .const f _ => s!"`{f}`"
        | _ => "no constant"
      problems := problems.push s!"equality `{se}` is not an equation (its conclusion is headed \
        by {head}); a step linked by a bound or a simulation stays a `gap`"
  | _ => problems := problems.push s!"equality `{se}` is not a theorem"
  -- The headline: a theorem other than the certificate and the equality, whose conclusion makes
  -- a negligibility or advantage claim, and whose statement, or else whose proof, mentions the
  -- program or the certificate.
  let mentions (cs : Array Name) : Bool := cs.any fun c => c == x || c == y
  let at_ ← if mentions hi.type.getUsedConstants then
      pure "statement"
    else do
      let (pcs, cache') ← proofConstants env cache 3 h
      cache := cache'
      pure (if mentions pcs then "proof" else "")
  if h == y || h == e then
    problems := problems.push s!"headline `{sh}` is the {if h == y then "certificate" else
      "equality"}; name the theorem that applies the hardness assumption to `{sx}`"
  else
    match hi with
    | .thmInfo _ =>
      unless securityConclusion env ["negligible", "advantage"] 5 hi.type do
        problems := problems.push s!"headline `{sh}` does not conclude a negligibility or \
          advantage claim, directly or through the notions it states"
      if at_.isEmpty then
        problems := problems.push s!"headline `{sh}` mentions neither `{sx}` nor `{sy}` in its \
          statement or proof"
    | _ => problems := problems.push s!"headline `{sh}` is not a theorem"
  let some pinned := pinned? | return (result problems at_ em modules absent, cache)
  -- An entry scoped to one instance (see the module docstring): the pinned consumers must be
  -- exactly the referrers of the reduction outside its module, each with a tag that holds; every
  -- referring theorem other than the headline must be concrete; and the Python checker requires
  -- every uncertified referring definition to have a baseline entry.
  let rm := (env.moduleOf[r]?).getD rmod.toName
  let refs := (referrersOf env refIndex r rm).toArray.qsort Name.lt
  let outside := refs.filter fun c => (env.moduleOf[c]?).all (· != rm)
  let (path, cache') ← proofPath env cache scanned h
  cache := cache'
  let addModule (modules : Array String) (n : Name) : Array String :=
    match env.moduleOf[n]? with
    | some m => if modules.contains m.toString then modules else modules.push m.toString
    | none => modules
  let pinnedNames := pinned.map (·.2.toName)
  let mut defs : Array Json := #[]
  let mut cdefs : Array String := #[]
  for c in refs do
    modules := addModule modules c
    let isOutside := outside.contains c
    if isOutside && !pinnedNames.contains c then
      problems := problems.push s!"`{c}` refers to `{sr}` outside its module but is not a pinned \
        consumer; pin it with its tag (`headline`, `concrete` or `reduction`), or make the \
        entry a `gap`"
    match env.consts[c]? with
    | some (.thmInfo v) =>
      let reasons := if c == h then #[] else notConcrete env v.type
      unless reasons.isEmpty do
        problems := problems.push s!"`{c}` refers to `{sr}`{if isOutside then "" else
          " in its module"} and is not concrete ({"; ".intercalate reasons.toList}): a second \
          headline, which the equality was not checked against; make the entry a `gap`"
    | some (.defnInfo _) | some (.opaqueInfo _) =>
      if witnessed c then cdefs := cdefs.push c.toString
      else defs := defs.push <| Json.mkObj [("n", toJson c.toString),
        ("m", toJson ((env.moduleOf[c]?).getD .anonymous).toString)]
    | _ =>
      problems := problems.push s!"`{c}` refers to `{sr}` and is neither a theorem nor a \
        definition"
  for (tag, s) in pinned do
    let n := s.toName
    let some info := env.consts[n]? |
      absent := absent.push s
      problems := problems.push s!"consumer `{s}` does not exist"
      continue
    modules := addModule modules n
    if !consumerTags.contains tag then
      problems := problems.push s!"consumer `{s}` has the tag `{tag}`, not one of `headline`, \
        `concrete` or `reduction`"
    else if !outside.contains n then
      problems := problems.push s!"consumer `{s}` does not refer to `{sr}` outside `{sr}`'s \
        module; unpin it"
    else if tag == "reduction" then
      unless info matches .defnInfo _ | .opaqueInfo _ do
        problems := problems.push s!"consumer `{s}` is tagged `reduction` but is not a definition"
    else if !(info matches .thmInfo _) then
      problems := problems.push s!"consumer `{s}` is tagged `{tag}` but is not a theorem; a \
        definition that uses `{sr}` is tagged `reduction`"
    else if tag == "headline" && !path.contains n then
      problems := problems.push s!"consumer `{s}` is tagged `headline` but is not on the proof \
        path of `{sh}`"
    else if tag == "concrete" && n == h then
      problems := problems.push s!"consumer `{s}` is the headline but is tagged `concrete`; tag \
        it `headline`"
  return (result problems at_ em modules absent (outside.map (·.toString)) defs cdefs, cache)

/-- Write the `--reductions` scan rows, `via` verdicts, and summary line to `out`. -/
unsafe def writeReductions (out : IO.FS.Stream) (env : Env) (mods : Array ScannedMod)
    (missing : Array String) (requests : Array (Array String)) (detInit : Detacher := {}) :
    IO Unit := do
  let mut env := env
  let scannedModules : NameSet := mods.foldl (fun s mod => s.insert mod.name) {}
  let mut scanned := 0
  -- A reduction's stating theorems, and a constant's efficiency theorems.
  let mut stated : Std.HashMap Name (Array Name) := {}
  let mut witnesses : Std.HashMap Name (Array Name) := {}
  for mod in mods do
    for v in mod.inScopeTheorems do
      if isGeneratedInEnv env v.name || env.skip.contains v.name then continue
      scanned := scanned + 1
      let mut t := v.type
      let mut index := 0
      let mut vars : Array FVarId := #[]
      let mut programs : Array Bool := #[]
      repeat
        match t with
        | .mdata _ b => t := b
        | .forallE _ ty b _ =>
          index := index + 1
          programs := programs.push (programVariable env ty)
          let x : FVarId := ⟨.num `_binder index⟩
          vars := vars.push x
          t := b.instantiate1 (.fvar x)
        | _ => break
      for a in atoms t do
        if let .const f _ := a.getAppFn then
          if witnessName (last f) then
            for u in a.getUsedConstants do
              witnesses := pushOnce witnesses u v.name
        if isPrivateName v.name then continue
        let some (lower, upper) := boundSides? a | continue
        let below := constructedOf env #[lower]
        for (r, positions) in ((constructedArgs env vars upper).run {}).2.toArray do
          if below.contains r then continue
          unless (env.moduleOf[r]?).any scannedModules.contains do continue
          unless (env.consts[r]?).any (programResult env ·.type) do continue
          if positions.any fun i => programs[i]! && lower.containsFVar vars[i]! then
            stated := pushOnce stated r v.name
  -- Certified definitions, by the reductions that their bodies mention.
  let mut wrappers : Std.HashMap Name (Array Name) := {}
  for (u, _) in witnesses.toArray do
    let some (.defnInfo v) := env.consts[u]? | continue
    unless (env.moduleOf[u]?).any (inScope · u) do continue
    for b in v.value.getUsedConstants do
      if b != u && stated.contains b then wrappers := pushOnce wrappers b u
  let parts (c : Name) : Array Name :=
    match env.consts[c]? with
    | some (.defnInfo v) => (constructedOf env #[v.value]).toArray.filter fun p =>
        p != c && (env.moduleOf[p]?).any scannedModules.contains &&
          (env.consts[p]?).any (programResult env ·.type)
    | _ => #[]
  let names (ns : Array Name) : Json :=
    toJson ((ns.map (privateToUserName · |>.toString)).qsort (· < ·))
  for (r, theorems) in stated.toArray.qsort (fun a b => a.1.lt b.1) do
    let (kind, by_) := (certificate? env witnesses wrappers parts 4 r).getD ("", #[])
    let modules := theorems.filterMap fun t => (env.moduleOf.get? t).map (·.toString)
    out.putStrLn <| Json.compress <| Json.mkObj [
      ("n", toJson (privateToUserName r).toString),
      ("m", toJson ((env.moduleOf.get? r).getD .anonymous).toString),
      ("l", toJson ((env.lines.get? r).getD 0)), ("t", names theorems),
      ("tm", toJson (modules.toList.eraseDups.toArray.qsort (· < ·))),
      ("k", toJson kind), ("w", names by_)]
  -- A definition among the referrers of an instance-scoped request counts as certified only by a
  -- witness of its own (see `checkVia`).
  let witnessed (c : Name) : Bool := witnesses.contains c
  -- The names of private declarations without their prefix, to explain a failure.
  let mut privateNames : Std.HashSet Name := {}
  unless requests.isEmpty do
    for (c, _) in env.consts do
      if isPrivateName c then privateNames := privateNames.insert (privateToUserName c)
  let mut cache : UsedCache := { det := detInit }
  -- Build reverse-import and reverse-use indices once across modules reachable from any
  -- instance-scoped request.
  let mut refIndex : RefIndex := {}
  unless requests.isEmpty do
    let mut instTargets : Array (Name × Name) := #[]
    for fields in requests do
      if fields.size ≥ 8 && fields[7]? == some "instance" then
        if let some r := resolveInModule env fields[0]! fields[1]! then
          let rm := (env.moduleOf[r]?).getD fields[1]!.toName
          instTargets := instTargets.push (r, rm)
    unless instTargets.isEmpty do
      let directImporters := directImportersOf mods
      let mut relevantModules : Std.HashSet Name := {}
      let mut roots : Std.HashSet Name := {}
      for (r, rm) in instTargets do
        roots := roots.insert r
        for m in importersOf directImporters rm do
          relevantModules := relevantModules.insert m
      for mod in mods do
        if relevantModules.contains mod.name then
          let (env', cache') ← ensureModUsedLoaded env cache mod.name (needThmTypes := true)
          env := env'
          cache := cache'
      refIndex := buildRefIndex env mods cache directImporters relevantModules roots
  for fields in requests do
    let (verdict, cache') ← checkVia env cache privateNames scannedModules refIndex witnessed fields
    cache := cache'
    out.putStrLn (Json.compress verdict)
  out.putStrLn <| Json.compress <| Json.mkObj [("theorems", toJson scanned),
    ("modules", toJson mods.size), ("missing", toJson missing)]

/-- The `--reductions` mode (see the module docstring): every reduction that a public theorem
states an advantage bound with, and how it is certified. -/
unsafe def runReductions (libDir : System.FilePath) : IO Unit := do
  let stdout ← IO.getStdout
  let (env, mods, det, missing, requests) ← load libDir (needDocs := false)
  writeReductions stdout env mods missing requests det
  stdout.flush

/-- Open `path` for writing, pass its stream to `action`, and flush before closing. -/
private def writeToPath (path : String) (action : IO.FS.Stream → IO Unit) : IO Unit := do
  IO.FS.withFile path .write fun handle => do
    let stream := IO.FS.Stream.ofHandle handle
    action stream
    stream.flush

/-- Single-pass `--bundle` mode: load the `.olean`s once and write whichever of premises,
assumptions, and reductions have non-`"-"` output paths. Scanned library modules are loaded before
context modules when premises are requested so `writePremises` sees the exact same environment as
standalone `run`. -/
unsafe def runBundle (libDir : System.FilePath)
    (premisesPath assumptionsPath reductionsPath : String) : IO Unit := do
  let wantPremises := premisesPath != "-"
  let wantAssumptions := assumptionsPath != "-"
  let wantReductions := reductionsPath != "-"
  unless wantPremises || wantAssumptions || wantReductions do return
  let (specs, requests) ← readInput libDir
  let reqNames := if wantReductions then collectRequestNames requests else {}
  if !wantPremises then
    let (env, mods, det, missingIndexed) ← loadSpecs specs reqNames (needDocs := wantAssumptions)
    let missing := missingIndexed.map (·.2)
    if wantAssumptions then
      writeToPath assumptionsPath (writeAssumptions · env mods missing)
    if wantReductions then
      writeToPath reductionsPath (writeReductions · env mods missing requests det)
  else
    let scanSpecs := specs.filter (·.scan)
    let ctxSpecs := specs.filter (!·.scan)
    let (envScan, mods, detScan, missingScanIndexed) ←
      loadSpecs scanSpecs reqNames (needDocs := wantAssumptions)
    writeToPath premisesPath (writePremises · envScan mods (missingScanIndexed.map (·.2)))
    if wantAssumptions || wantReductions then
      let (envCtx, _, detAll, missingCtxIndexed) ←
        loadSpecs ctxSpecs reqNames (needDocs := wantAssumptions) (detInit := detScan)
      let env := mergeEnvBehind envScan envCtx
      let missing := (missingScanIndexed ++ missingCtxIndexed).qsort (fun a b => a.1 < b.1)
        |>.map (·.2)
      if wantAssumptions then
        writeToPath assumptionsPath (writeAssumptions · env mods missing)
      if wantReductions then
        writeToPath reductionsPath (writeReductions · env mods missing requests detAll)

end CslibFrontierScripts.SecurityPremises

unsafe def main (args : List String) : IO Unit :=
  match args with
  | [] => CslibFrontierScripts.SecurityPremises.run ".lake/build/lib/lean"
  | [libDir] => CslibFrontierScripts.SecurityPremises.run libDir
  | [libDir, "--assumptions"] => CslibFrontierScripts.SecurityPremises.runAssumptions libDir
  | [libDir, "--reductions"] => CslibFrontierScripts.SecurityPremises.runReductions libDir
  | [libDir, "--bundle", premisesPath, assumptionsPath, reductionsPath] =>
      CslibFrontierScripts.SecurityPremises.runBundle libDir premisesPath assumptionsPath
        reductionsPath
  | _ => throw <| IO.userError <|
      "usage: SecurityPremises [<lib-dir> [--assumptions | --reductions | " ++
        "--bundle <premises> <assumptions> <reductions>]] < modules.txt"
