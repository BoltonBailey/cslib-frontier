/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
import CslibFrontier.Languages.SQL.JoinSize
import CslibFrontier.Languages.SQL.Simplify
import Lean.Data.Json.Basic
import Lean.Data.Json.Parser
import Lean.Data.Json.Printer

/-!
# The verified SQL evaluator and simplifier on JSON specifications

`lake exe sql_eval [options] [INPUT.json | -]` reads a JSON specification of a typed SQL database
schema, bag table instances and a resolved query (or scalar expression), type-checks and evaluates
it directly through the formalized `Cslib.SQL` definitions (`Query.typeOf`, `Query.eval`,
`Expr.typeOf`, `Expr.eval`, `resolveColumn`), and prints deterministic JSON on standard output.

With `--simplify`, it also runs the proof-producing simplifier (`Cslib.SQL.Query.simplify` or
`Cslib.SQL.Expr.simplify`, certified by `Query.equiv_simplify` and `Expr.equiv_simplify`) and
includes the simplified AST, node count, whether simplification changed the term, its evaluation
result and whether the raw and simplified evaluations agree identically. With `--join-size`, it
computes `Cslib.Streaming.joinSize` on the non-null key streams of every equijoin
`q₁ JOIN q₂ ON q₁.i = q₂.j` (`Query.eval_join_eqCols_length_eq_joinSize_filterMap`).

Options:
* `--simplify`: evaluate both the input and its `Cslib.SQL` simplification.
* `--join-size`: report `Cslib.Streaming.joinSize` for every equijoin node in a query.
* `--allow-ill-typed`: evaluate queries or expressions even when `typeOf` returns `none`.
* `--batch`: evaluate newline-delimited JSON specifications, printing one JSON line per input.
* `--pretty`: pretty-print JSON output instead of single-line compact JSON.
* `--help`: print usage and schema summary.

Exit codes: `0` on successful evaluation, `1` on a reported SQL schema, typing or evaluation error,
and `2` on bad command-line arguments, I/O errors or malformed JSON specifications. The JSON parser,
serializer, I/O and exit-code wrapper are not verified; evaluation, typing, simplification and
join-size computation are those of `Cslib.SQL` and `Cslib.Streaming`.
-/

open Cslib.SQL Cslib.Streaming Lean

namespace SqlEval

/-! ### Command-line flags -/

/-- Options parsed from the command line. -/
structure Flags where
  simplify : Bool := false
  joinSize : Bool := false
  allowIllTyped : Bool := false
  batch : Bool := false
  pretty : Bool := false
  help : Bool := false
  input : Option String := none

def usageText : String :=
  "usage: sql_eval [--simplify] [--join-size] [--allow-ill-typed] [--batch] [--pretty]\n" ++
  "                [INPUT.json | -]\n" ++
  "       sql_eval --help\n\n" ++
  "Evaluate a JSON-encoded Cslib.SQL query or expression against typed bag tables.\n\n" ++
  "Query JSON:\n" ++
  "  {\"tables\": [{\"name\": \"t\", \"columns\": [{\"name\": \"c\"," ++
  " \"type\": \"int|text|bool\",\n              \"qualifier\"?: \"t\"}]," ++
  " \"rows\": [[1, \"a\", true, null], ...]}],\n" ++
  "   \"query\": <query>}\n\n" ++
  "Query nodes (`op`):\n" ++
  "  table (name) | select (from, where) | project (from, exprs) |\n" ++
  "  join (left, right, on? | eq_cols?: [i, j]) | union_all (left, right) | distinct (from)\n" ++
  "  Project items are <expr> or {\"expr\": <expr>, \"alias\": \"c\", \"qualifier\"?: \"q\"}.\n" ++
  "\nExpr nodes (`op`):\n" ++
  "  lit (value) | null (type) | col (index) | col_name (name, qualifier?) |\n" ++
  "  unary (unop: not|neg|is_null|is_not_null, arg) |\n" ++
  "  binary (binop: add|sub|mul|div|mod|eq|ne|lt|le|gt|ge|and|or|concat, left, right) |\n" ++
  "  in (arg, list) | case (when, then, else)\n" ++
  "  Large integers may also be written {\"int\": \"<decimal>\"}.\n\n" ++
  "Standalone expression JSON:\n" ++
  "  {\"context\": [\"int\", \"bool\"], \"row\": [7, null], \"expr\": <expr>}"

def parseArgs : List String → Flags → Except String Flags
  | [], fl => .ok fl
  | arg :: rest, fl =>
    match arg with
    | "--simplify" => parseArgs rest { fl with simplify := true }
    | "--join-size" => parseArgs rest { fl with joinSize := true }
    | "--allow-ill-typed" => parseArgs rest { fl with allowIllTyped := true }
    | "--batch" => parseArgs rest { fl with batch := true }
    | "--pretty" => parseArgs rest { fl with pretty := true }
    | "--help" | "-h" => parseArgs rest { fl with help := true }
    | "-" =>
      if fl.input.isSome then .error "at most one input file may be specified"
      else parseArgs rest { fl with input := some "-" }
    | s =>
      if s.startsWith "--" then .error s!"unknown flag '{s}'"
      else if fl.input.isSome then .error s!"unexpected extra argument '{s}'"
      else parseArgs rest { fl with input := some s }

/-! ### Deterministic JSON encoding -/

def encodeSqlType : SqlType → String
  | .int => "int"
  | .text => "text"
  | .bool => "bool"

def encodeValue : Value → Json
  | .int z => .num ⟨z, 0⟩
  | .text s => .str s
  | .bool b => .bool b

def encodeDatum : Datum → Json
  | none => .null
  | some v => encodeValue v

def encodeEvalError : EvalError → String
  | .typeMismatch => "typeMismatch"
  | .divisionByZero => "divisionByZero"

def encodeResolveError : ResolveError → String
  | .unknownColumn => "unknownColumn"
  | .ambiguousColumn => "ambiguousColumn"

def encodeRow {n : ℕ} (r : Row n) : Json :=
  .arr <| Array.ofFn fun i : Fin n => encodeDatum (r i)

/-- Total order on `Datum` for canonical, deterministic bag output (`NULL < bool < int < text`). -/
def compareDatum : Datum → Datum → Ordering
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some (.bool a), some (.bool b) => compare a b
  | some (.bool _), some _ => .lt
  | some _, some (.bool _) => .gt
  | some (.int a), some (.int b) => compare a b
  | some (.int _), some (.text _) => .lt
  | some (.text _), some (.int _) => .gt
  | some (.text a), some (.text b) => compare a b

def rowLe {n : ℕ} (r s : Row n) : Bool :=
  let rec go (k : ℕ) : Bool :=
    if h : k < n then
      match compareDatum (r ⟨k, h⟩) (s ⟨k, h⟩) with
      | .lt => true
      | .gt => false
      | .eq => go (k + 1)
    else true
  go 0

/-- Canonical bag representation: distinct rows sorted deterministically with exact multiplicity. -/
def encodeBag {n : ℕ} (rows : List (Row n)) : Json :=
  let distinctSorted := rows.dedup.mergeSort rowLe
  .arr <| distinctSorted.toArray.map fun r =>
    Json.mkObj [("count", .num ⟨rows.count r, 0⟩), ("row", encodeRow r)]

def encodeColumn (c : Column) : Json :=
  let base := [("name", Json.str c.name), ("type", Json.str (encodeSqlType c.type))]
  Json.mkObj <| match c.qualifier with
    | some q => ("qualifier", .str q) :: base
    | none => base

def encodeSchema {n : ℕ} (cols : Fin n → Column) (Γ : Fin n → SqlType) : Json :=
  .arr <| Array.ofFn fun i : Fin n =>
    encodeColumn { (cols i) with type := Γ i }

/-! ### AST serialization and size metrics -/

def encodeUnOp : UnOp → String
  | .not => "not"
  | .neg => "neg"
  | .isNull => "is_null"
  | .isNotNull => "is_not_null"

def encodeArithOp : ArithOp → String
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .div => "div"
  | .mod => "mod"

def encodeCmpOp : CmpOp → String
  | .eq => "eq"
  | .ne => "ne"
  | .lt => "lt"
  | .le => "le"
  | .gt => "gt"
  | .ge => "ge"

def encodeBinOp : BinOp → String
  | .arith op => encodeArithOp op
  | .cmp op => encodeCmpOp op
  | .and => "and"
  | .or => "or"
  | .concat => "concat"

def exprNodeCount {n : ℕ} : Expr n → ℕ
  | .lit _ | .null _ | .col _ => 1
  | .unary _ e => 1 + exprNodeCount e
  | .binary _ e₁ e₂ => 1 + exprNodeCount e₁ + exprNodeCount e₂
  | .inList e _ => 1 + exprNodeCount e
  | .caseWhen c a b => 1 + exprNodeCount c + exprNodeCount a + exprNodeCount b

def encodeExpr {n : ℕ} : Expr n → Json
  | .lit v => Json.mkObj [("op", .str "lit"), ("value", encodeValue v)]
  | .null τ => Json.mkObj [("op", .str "null"), ("type", .str (encodeSqlType τ))]
  | .col i => Json.mkObj [("index", .num ⟨i.val, 0⟩), ("op", .str "col")]
  | .unary op e =>
    Json.mkObj [("arg", encodeExpr e), ("op", .str "unary"), ("unop", .str (encodeUnOp op))]
  | .binary op e₁ e₂ =>
    Json.mkObj [("binop", .str (encodeBinOp op)), ("left", encodeExpr e₁), ("op", .str "binary"),
      ("right", encodeExpr e₂)]
  | .inList e vs =>
    Json.mkObj [("arg", encodeExpr e), ("list", .arr (vs.toArray.map encodeDatum)),
      ("op", .str "in")]
  | .caseWhen c a b =>
    Json.mkObj [("else", encodeExpr b), ("op", .str "case"), ("then", encodeExpr a),
      ("when", encodeExpr c)]

def queryNodeCount {S : DbSchema} : {n : ℕ} → Query S n → ℕ
  | _, .table _ => 1
  | _, .select p q => 1 + exprNodeCount p + queryNodeCount q
  | _, .project (k := k) es q =>
    1 + ((List.finRange k).map fun i => exprNodeCount (es i)).sum + queryNodeCount q
  | _, .join θ q₁ q₂ => 1 + exprNodeCount θ + queryNodeCount q₁ + queryNodeCount q₂
  | _, .unionAll q₁ q₂ => 1 + queryNodeCount q₁ + queryNodeCount q₂
  | _, .distinct q => 1 + queryNodeCount q

def encodeQuery {S : DbSchema} (tableName : S.Table → String) : {n : ℕ} → Query S n → Json
  | _, .table t => Json.mkObj [("name", .str (tableName t)), ("op", .str "table")]
  | _, .select p q =>
    Json.mkObj [("from", encodeQuery tableName q), ("op", .str "select"), ("where", encodeExpr p)]
  | _, .project es q =>
    Json.mkObj [("exprs", .arr (Array.ofFn fun i => encodeExpr (es i))),
      ("from", encodeQuery tableName q), ("op", .str "project")]
  | _, .join θ q₁ q₂ =>
    Json.mkObj [("left", encodeQuery tableName q₁), ("on", encodeExpr θ), ("op", .str "join"),
      ("right", encodeQuery tableName q₂)]
  | _, .unionAll q₁ q₂ =>
    Json.mkObj [("left", encodeQuery tableName q₁), ("op", .str "union_all"),
      ("right", encodeQuery tableName q₂)]
  | _, .distinct q =>
    Json.mkObj [("from", encodeQuery tableName q), ("op", .str "distinct")]

/-! ### Equijoin size inspection via `Cslib.Streaming.joinSize` -/

/-- Detect whether a join predicate `θ : Expr (n + m)` is an equijoin `q₁.i = q₂.j` (or swapped). -/
def asEquijoinCols {n m : ℕ} : Expr (n + m) → Option (Fin n × Fin m)
  | .binary (.cmp .eq) (.col a) (.col b) =>
    if ha : a.val < n then
      if hb : n ≤ b.val then some (⟨a.val, ha⟩, ⟨b.val - n, by omega⟩) else none
    else if hb : b.val < n then
      if ha' : n ≤ a.val then some (⟨b.val, hb⟩, ⟨a.val - n, by omega⟩) else none
    else none
  | _ => none

/-- Compute `Cslib.Streaming.joinSize` on the non-null keys of every equijoin in `q` whose inputs
succeed, alongside the actual row count returned by `Query.eval`. -/
def collectEquijoinSizes {S : DbSchema} (D : Database S) : {n : ℕ} → Query S n → List Json
  | _, .table _ => []
  | _, .select _ q => collectEquijoinSizes D q
  | _, .project _ q => collectEquijoinSizes D q
  | _, .unionAll q₁ q₂ => collectEquijoinSizes D q₁ ++ collectEquijoinSizes D q₂
  | _, .distinct q => collectEquijoinSizes D q
  | _, .join θ q₁ q₂ =>
    let sub := collectEquijoinSizes D q₁ ++ collectEquijoinSizes D q₂
    match asEquijoinCols θ, q₁.eval D, q₂.eval D, (Query.join θ q₁ q₂).eval D with
    | some (i, j), .ok rs, .ok ss, .ok ts =>
      let js := joinSize (rs.filterMap (· i)) (ss.filterMap (· j))
      let entry := Json.mkObj [
        ("joinRows", .num ⟨ts.length, 0⟩),
        ("joinSize", .num ⟨js, 0⟩),
        ("leftCol", .num ⟨i.val, 0⟩),
        ("leftRows", .num ⟨rs.length, 0⟩),
        ("matchesJoinRows", .bool (ts.length == js)),
        ("rightCol", .num ⟨j.val, 0⟩),
        ("rightRows", .num ⟨ss.length, 0⟩)
      ]
      sub ++ [entry]
    | _, _, _, _ => sub

/-! ### JSON parsing into `Cslib.SQL` types -/

def getOptField (j : Json) (k : String) : Option Json :=
  (j.getObjVal? k).toOption

def parseExactNat : Json → Except String ℕ
  | .num n =>
    if n.exponent == 0 && n.mantissa ≥ 0 then .ok n.mantissa.toNat
    else .error s!"expected non-negative integer, got {Json.num n}"
  | j => .error s!"expected non-negative integer, got {j.compress}"

def parseSqlType : Json → Except String SqlType
  | .str "int" => .ok .int
  | .str "text" => .ok .text
  | .str "bool" => .ok .bool
  | .str s => .error s!"unknown SQL type '{s}' (expected int, text, or bool)"
  | j => .error s!"expected SQL type string, got {j.compress}"

/-- Parse a decimal integer string (optional leading `-` followed by ASCII digits) for
`{"int": "<decimal>"}` big-integer values. -/
def parseDecimalInt (s : String) : Except String ℤ :=
  match s.toList with
  | '-' :: d :: ds =>
    if (d :: ds).all Char.isDigit then
      match s.toInt? with
      | some z => .ok z
      | none => .error s!"invalid integer string '{s}'"
    else .error s!"expected decimal integer string, got '{s}'"
  | d :: ds =>
    if (d :: ds).all Char.isDigit then
      match s.toInt? with
      | some z => .ok z
      | none => .error s!"invalid integer string '{s}'"
    else .error s!"expected decimal integer string, got '{s}'"
  | [] => .error "expected non-empty decimal integer string"

/-- Parse a non-null `Value` from canonical JSON (`42`, `"hi"`, `true`, or
`{"int": "<decimal>"}` for arbitrary-precision integers). -/
def parseValue : Json → Except String Value
  | .bool b => .ok (.bool b)
  | .num n =>
    if n.exponent == 0 then .ok (.int n.mantissa)
    else .error s!"decimal/floating numbers are not in Cslib.SQL: {Json.num n}"
  | .str s => .ok (.text s)
  | .null => .error "expected non-null SQL value, got null (use `null` expr node for NULL literal)"
  | j@(.obj kvs) =>
    if kvs.size == 1 then
      match getOptField j "int" with
      | some (.str s) => .int <$> parseDecimalInt s
      | _ => .error s!"expected tagged integer object, got {j.compress}"
    else .error s!"unrecognized value object {j.compress}"
  | j => .error s!"expected SQL scalar value, got {j.compress}"

/-- Parse a `Datum` (`Option Value`): JSON `null` yields `none`. -/
def parseDatum : Json → Except String Datum
  | .null => .ok none
  | j => some <$> parseValue j

def parseUnOp : String → Except String UnOp
  | "not" => .ok .not
  | "neg" => .ok .neg
  | "is_null" => .ok .isNull
  | "is_not_null" => .ok .isNotNull
  | s => .error s!"unknown unary operator '{s}'"

def parseBinOp : String → Except String BinOp
  | "add" => .ok (.arith .add)
  | "sub" => .ok (.arith .sub)
  | "mul" => .ok (.arith .mul)
  | "div" => .ok (.arith .div)
  | "mod" => .ok (.arith .mod)
  | "eq" => .ok (.cmp .eq)
  | "ne" => .ok (.cmp .ne)
  | "lt" => .ok (.cmp .lt)
  | "le" => .ok (.cmp .le)
  | "gt" => .ok (.cmp .gt)
  | "ge" => .ok (.cmp .ge)
  | "and" => .ok .and
  | "or" => .ok .or
  | "concat" => .ok .concat
  | s => .error s!"unknown binary operator '{s}'"

def parseOptQualifier (j : Json) : Except String (Option String) :=
  match getOptField j "qualifier" with
  | none | some .null => .ok none
  | some q => some <$> q.getStr?

/-- Parse an expression over `n` columns, resolving `col_name` references through
`Cslib.SQL.resolveColumn`. -/
partial def parseExpr {n : ℕ} (cols : Fin n → Column) (j : Json) : Except String (Expr n) := do
  let op ← (← j.getObjVal? "op").getStr?
  match op with
  | "lit" => .lit <$> parseValue (← j.getObjVal? "value")
  | "null" => .null <$> parseSqlType (← j.getObjVal? "type")
  | "col" =>
    let idx ← parseExactNat (← j.getObjVal? "index")
    if h : idx < n then .ok (.col ⟨idx, h⟩)
    else .error s!"column index {idx} out of bounds for arity {n}"
  | "col_name" =>
    let name ← (← j.getObjVal? "name").getStr?
    let qual ← parseOptQualifier j
    match resolveColumn cols qual name with
    | .ok i => .ok (.col i)
    | .error err =>
      let ref := match qual with | some q => s!"{q}.{name}" | none => name
      .error s!"column resolution failed for '{ref}': {encodeResolveError err}"
  | "unary" =>
    let uop ← parseUnOp (← (← j.getObjVal? "unop").getStr?)
    let arg ← parseExpr cols (← j.getObjVal? "arg")
    .ok (.unary uop arg)
  | "binary" =>
    let bop ← parseBinOp (← (← j.getObjVal? "binop").getStr?)
    let lhs ← parseExpr cols (← j.getObjVal? "left")
    let rhs ← parseExpr cols (← j.getObjVal? "right")
    .ok (.binary bop lhs rhs)
  | "in" =>
    let arg ← parseExpr cols (← j.getObjVal? "arg")
    let rawList ← (← j.getObjVal? "list").getArr?
    let vs ← rawList.toList.mapM parseDatum
    .ok (.inList arg vs)
  | "case" =>
    let c ← parseExpr cols (← j.getObjVal? "when")
    let a ← parseExpr cols (← j.getObjVal? "then")
    let b ← parseExpr cols (← j.getObjVal? "else")
    .ok (.caseWhen c a b)
  | other => .error s!"unknown expression operator '{other}'"

def parseColumn (j : Json) : Except String Column := do
  let name ← (← j.getObjVal? "name").getStr?
  let τ ← parseSqlType (← j.getObjVal? "type")
  let qual ← parseOptQualifier j
  return { qualifier := qual, name := name, type := τ }

def parseRow (n : ℕ) (j : Json) : Except String (Row n) := do
  let cells ← j.getArr?
  if h : cells.size = n then
    let ds ← cells.mapM parseDatum
    if hd : ds.size = n then
      return fun i : Fin n => ds[i.val]'(by omega)
    else
      throw "internal row size mismatch"
  else
    throw s!"expected row of {n} columns, got {cells.size}"

/-- A parsed table definition with its typed rows. -/
structure ParsedTable where
  name : String
  cols : Array Column
  rows : List (Row cols.size)

def parseTable (j : Json) : Except String ParsedTable := do
  let name ← (← j.getObjVal? "name").getStr?
  let colArr ← (← j.getObjVal? "columns").getArr?
  let cols ← colArr.mapM parseColumn
  let rowArr ← match getOptField j "rows" with
    | none => pure #[]
    | some r => r.getArr?
  let rows ← rowArr.toList.mapM (parseRow cols.size)
  return { name, cols, rows }

/-- Build a `Cslib.SQL.DbSchema` and `Database` from an array of parsed tables. -/
abbrev buildSchema (tables : Array ParsedTable) : DbSchema where
  Table := Fin tables.size
  arity t := tables[t].cols.size
  columns t i := tables[t].cols[i]

def buildDatabase (tables : Array ParsedTable) : Database (buildSchema tables) :=
  fun t : Fin tables.size => tables[t].rows

def findTable (tables : Array ParsedTable) (name : String) : Except String (Fin tables.size) :=
  match (List.finRange tables.size).find? fun i => tables[i].name == name with
  | some i => .ok i
  | none => .error s!"unknown table '{name}'"

/-- A parsed query bundled with its output arity and column metadata. -/
structure SomeQuery (S : DbSchema) where
  arity : ℕ
  query : Query S arity
  cols : Fin arity → Column

def parseProjectItem {n : ℕ} (inCols : Fin n → Column) (idx : ℕ) (j : Json) :
    Except String (Expr n × Column) := do
  let (e, aliasName, qual) ←
    match getOptField j "expr" with
    | some ej =>
      let e ← parseExpr inCols ej
      let a ← (← j.getObjVal? "alias").getStr?
      let q ← parseOptQualifier j
      pure (e, some a, q)
    | none =>
      let e ← parseExpr inCols j
      pure (e, none, none)
  let baseCol : Column := match e with
    | .col i => inCols i
    | _ => { qualifier := none, name := s!"col_{idx}", type := .bool }
  let inferredType := (e.typeOf fun i => (inCols i).type).getD baseCol.type
  let outCol : Column := {
    qualifier := match aliasName with | some _ => qual | none => baseCol.qualifier
    name := aliasName.getD baseCol.name
    type := inferredType
  }
  return (e, outCol)

/-- Parse a `Query` over `buildSchema tables` covering all six `Cslib.SQL.Query` constructors. -/
partial def parseQuery (tables : Array ParsedTable) (j : Json) :
    Except String (SomeQuery (buildSchema tables)) := do
  let S := buildSchema tables
  let op ← (← j.getObjVal? "op").getStr?
  match op with
  | "table" =>
    let name ← (← j.getObjVal? "name").getStr?
    let t : (buildSchema tables).Table ← findTable tables name
    return ⟨S.arity t, .table t, S.columns t⟩
  | "select" =>
    let sub ← parseQuery tables (← j.getObjVal? "from")
    let p ← parseExpr sub.cols (← j.getObjVal? "where")
    return ⟨sub.arity, .select p sub.query, sub.cols⟩
  | "project" =>
    let sub ← parseQuery tables (← j.getObjVal? "from")
    let rawExprs ← (← j.getObjVal? "exprs").getArr?
    let items ← (List.range rawExprs.size).toArray.mapM fun idx => do
      if h : idx < rawExprs.size then parseProjectItem sub.cols idx rawExprs[idx]
      else throw "internal index error"
    let k := items.size
    let es : Fin k → Expr sub.arity := fun i => (items[i]).1
    let outCols : Fin k → Column := fun i => (items[i]).2
    return ⟨k, .project es sub.query, outCols⟩
  | "join" =>
    let lhs ← parseQuery tables (← j.getObjVal? "left")
    let rhs ← parseQuery tables (← j.getObjVal? "right")
    let joinedCols : Fin (lhs.arity + rhs.arity) → Column := Fin.append lhs.cols rhs.cols
    let θ : Expr (lhs.arity + rhs.arity) ←
      match getOptField j "eq_cols", getOptField j "on" with
      | some _, some _ => throw "join node cannot specify both `eq_cols` and `on`"
      | some eqJ, none =>
        let pair ← eqJ.getArr?
        if hp : pair.size = 2 then
          let li ← parseExactNat pair[0]
          let rj ← parseExactNat pair[1]
          if hli : li < lhs.arity then
            if hrj : rj < rhs.arity then
              pure (Expr.eqCols ⟨li, hli⟩ ⟨rj, hrj⟩)
            else throw s!"right equijoin column {rj} out of bounds for arity {rhs.arity}"
          else throw s!"left equijoin column {li} out of bounds for arity {lhs.arity}"
        else throw "`eq_cols` must be a two-element array [leftCol, rightCol]"
      | none, some onJ => parseExpr joinedCols onJ
      | none, none => pure (.lit (.bool true))
    return ⟨lhs.arity + rhs.arity, .join θ lhs.query rhs.query, joinedCols⟩
  | "union_all" =>
    let lhs ← parseQuery tables (← j.getObjVal? "left")
    let rhs ← parseQuery tables (← j.getObjVal? "right")
    if h : rhs.arity = lhs.arity then
      return ⟨lhs.arity, .unionAll lhs.query (h ▸ rhs.query), lhs.cols⟩
    else
      throw s!"union_all arity mismatch: left has {lhs.arity} columns, right has {rhs.arity}"
  | "distinct" =>
    let sub ← parseQuery tables (← j.getObjVal? "from")
    return ⟨sub.arity, .distinct sub.query, sub.cols⟩
  | other => .error s!"unknown query operator '{other}'"

/-! ### Evaluation drivers -/

/-- Run a query `q` on `D`, returning `(exitCode, cachedEval?, fields)` so `--simplify` never
re-evaluates an already-evaluated query. -/
def evalQuerySummary {S : DbSchema} {n : ℕ} (D : Database S) (cols : Fin n → Column)
    (q : Query S n) (allowIllTyped : Bool) :
    UInt32 × Option (Except EvalError (List (Row n))) × List (String × Json) :=
  let ds := q.divSafe
  let safe := decide q.IsSafe
  match q.typeOf with
  | none =>
    if !allowIllTyped then
      (1, none, [
        ("arity", .num ⟨n, 0⟩),
        ("divSafe", .bool ds),
        ("error", .str "illTypedQuery"),
        ("safe", .bool false),
        ("status", .str "type_error"),
        ("wellTyped", .bool false)
      ])
    else
      let res := q.eval D
      match res with
      | .ok rows =>
        (0, some res, [
          ("arity", .num ⟨n, 0⟩),
          ("bag", encodeBag rows),
          ("divSafe", .bool ds),
          ("rowCount", .num ⟨rows.length, 0⟩),
          ("rows", .arr (rows.toArray.map encodeRow)),
          ("safe", .bool false),
          ("status", .str "ok"),
          ("wellTyped", .bool false)
        ])
      | .error err =>
        (1, some res, [
          ("arity", .num ⟨n, 0⟩),
          ("divSafe", .bool ds),
          ("error", .str (encodeEvalError err)),
          ("safe", .bool false),
          ("status", .str "eval_error"),
          ("wellTyped", .bool false)
        ])
  | some Γ =>
    let schemaJson := encodeSchema cols Γ
    let res := q.eval D
    match res with
    | .ok rows =>
      (0, some res, [
        ("arity", .num ⟨n, 0⟩),
        ("bag", encodeBag rows),
        ("divSafe", .bool ds),
        ("rowCount", .num ⟨rows.length, 0⟩),
        ("rows", .arr (rows.toArray.map encodeRow)),
        ("safe", .bool safe),
        ("schema", schemaJson),
        ("status", .str "ok"),
        ("wellTyped", .bool true)
      ])
    | .error err =>
      (1, some res, [
        ("arity", .num ⟨n, 0⟩),
        ("divSafe", .bool ds),
        ("error", .str (encodeEvalError err)),
        ("safe", .bool safe),
        ("schema", schemaJson),
        ("status", .str "eval_error"),
        ("wellTyped", .bool true)
      ])

/-- Execute a JSON query specification. -/
def runQuerySpec (fl : Flags) (doc : Json) : Except String (UInt32 × Json) := do
  let rawTables ← (← doc.getObjVal? "tables").getArr?
  let tables ← rawTables.mapM parseTable
  let names := tables.toList.map (·.name)
  unless names.Nodup do
    throw "duplicate table name in `tables`"
  let D := buildDatabase tables
  if !decide D.Conforms then
    return (1, Json.mkObj [
      ("conforms", .bool false),
      ("error", .str "databaseDoesNotConform"),
      ("status", .str "schema_error")
    ])
  let sq ← parseQuery tables (← doc.getObjVal? "query")
  let tableName : Fin tables.size → String := fun t => tables[t].name
  let (code, rawEval?, baseFields) := evalQuerySummary D sq.cols sq.query fl.allowIllTyped
  let mut fields := ("conforms", Json.bool true) :: baseFields
  if fl.simplify then
    let qSimp := sq.query.simplify
    let rawAst := encodeQuery tableName sq.query
    let simpAst := encodeQuery tableName qSimp
    let allowSimp := fl.allowIllTyped || sq.query.typeOf.isNone
    let (_, simpEval?, simpBase) := evalQuerySummary D sq.cols qSimp allowSimp
    let rawEval := rawEval?.getD (sq.query.eval D)
    let simpEval := simpEval?.getD (qSimp.eval D)
    let simpObj := Json.mkObj <| [
      ("ast", simpAst),
      ("astNodes", .num ⟨queryNodeCount qSimp, 0⟩),
      ("changed", .bool (simpAst != rawAst)),
      ("matchesRaw", .bool (decide (rawEval = simpEval))),
      ("rawAstNodes", .num ⟨queryNodeCount sq.query, 0⟩)
    ] ++ simpBase
    fields := ("simplified", simpObj) :: fields
  if fl.joinSize then
    fields := ("equijoinSizes", .arr (collectEquijoinSizes D sq.query).toArray) :: fields
  return (code, Json.mkObj fields)

/-- Run an expression `x` on `r`, returning `(exitCode, cachedEval?, fields)`. -/
def evalExprSummary {n : ℕ} (Γ : Fin n → SqlType) (r : Row n) (x : Expr n)
    (allowIllTyped : Bool) : UInt32 × Option (Except EvalError Datum) × List (String × Json) :=
  let ds := x.divSafe
  let safe := decide (x.IsSafe Γ)
  match x.typeOf Γ with
  | none =>
    if !allowIllTyped then
      (1, none, [
        ("divSafe", .bool ds),
        ("error", .str "illTypedExpr"),
        ("safe", .bool false),
        ("status", .str "type_error"),
        ("wellTyped", .bool false)
      ])
    else
      let res := x.eval r
      match res with
      | .ok d =>
        (0, some res, [("divSafe", .bool ds), ("safe", .bool false), ("status", .str "ok"),
          ("value", encodeDatum d), ("wellTyped", .bool false)])
      | .error err =>
        (1, some res, [("divSafe", .bool ds), ("error", .str (encodeEvalError err)),
          ("safe", .bool false), ("status", .str "eval_error"), ("wellTyped", .bool false)])
  | some τ =>
    let res := x.eval r
    match res with
    | .ok d =>
      (0, some res, [("divSafe", .bool ds), ("safe", .bool safe), ("status", .str "ok"),
        ("type", .str (encodeSqlType τ)), ("value", encodeDatum d), ("wellTyped", .bool true)])
    | .error err =>
      (1, some res, [("divSafe", .bool ds), ("error", .str (encodeEvalError err)),
        ("safe", .bool safe), ("status", .str "eval_error"),
        ("type", .str (encodeSqlType τ)), ("wellTyped", .bool true)])

/-- Execute a standalone scalar expression specification (`context`, `row`, `expr`). -/
def runExprSpec (fl : Flags) (doc : Json) : Except String (UInt32 × Json) := do
  let ctxArr ← (← doc.getObjVal? "context").getArr?
  let types ← ctxArr.mapM parseSqlType
  let n := types.size
  let Γ : Fin n → SqlType := fun i => types[i]
  let cols : Fin n → Column := fun i =>
    { qualifier := none, name := s!"c{i.val}", type := Γ i }
  let r ← parseRow n (← doc.getObjVal? "row")
  if !decide (r.Conforms Γ) then
    return (1, Json.mkObj [
      ("conforms", .bool false),
      ("error", .str "rowDoesNotConform"),
      ("status", .str "schema_error")
    ])
  let e ← parseExpr cols (← doc.getObjVal? "expr")
  let (code, rawEval?, base) := evalExprSummary Γ r e fl.allowIllTyped
  let mut fields := ("conforms", Json.bool true) :: base
  if fl.simplify then
    let eSimp := e.simplify Γ
    let allowSimp := fl.allowIllTyped || (e.typeOf Γ).isNone
    let (_, simpEval?, sBase) := evalExprSummary Γ r eSimp allowSimp
    let rawEval := rawEval?.getD (e.eval r)
    let simpEval := simpEval?.getD (eSimp.eval r)
    let simpObj := Json.mkObj <| [
      ("ast", encodeExpr eSimp),
      ("astNodes", .num ⟨exprNodeCount eSimp, 0⟩),
      ("changed", .bool (decide (eSimp ≠ e))),
      ("matchesRaw", .bool (decide (rawEval = simpEval))),
      ("rawAstNodes", .num ⟨exprNodeCount e, 0⟩)
    ] ++ sBase
    fields := ("simplified", simpObj) :: fields
  return (code, Json.mkObj fields)

def runSpec (fl : Flags) (text : String) : Except String (UInt32 × Json) := do
  let doc ← Json.parse text
  match (getOptField doc "query").isSome, (getOptField doc "expr").isSome with
  | true, true => .error "JSON input cannot contain both `query` and `expr`"
  | true, false => runQuerySpec fl doc
  | false, true => runExprSpec fl doc
  | false, false => .error "JSON input must contain either a `query` field or an `expr` field"

def renderJson (pretty : Bool) (j : Json) : String :=
  if pretty then j.pretty else j.compress

end SqlEval

open SqlEval in
def main (args : List String) : IO UInt32 := do
  let fl ← match parseArgs args {} with
    | .ok fl => pure fl
    | .error e => IO.eprintln s!"sql_eval: {e}"; return 2
  if fl.help then
    IO.println usageText
    return 0
  let text ←
    try
      match fl.input with
      | none | some "-" => (← IO.getStdin).readToEnd
      | some path => IO.FS.readFile path
    catch e =>
      IO.eprintln s!"sql_eval: {e}"
      return 2
  if fl.batch then
    for rawLine in text.splitOn "\n" do
      let line := rawLine.trimAscii.toString
      if line.isEmpty then continue
      match runSpec fl line with
      | .ok (code, out) =>
        let tagged : Json := match out with
          | .obj kvs => .obj (kvs.insert "exitCode" (.num ⟨code.toNat, 0⟩))
          | other => other
        IO.println tagged.compress
      | .error e =>
        let errObj := Json.mkObj [
          ("error", .str e),
          ("exitCode", .num ⟨2, 0⟩),
          ("status", .str "parse_error")
        ]
        IO.println errObj.compress
    return 0
  match runSpec fl text with
  | .ok (code, out) =>
    IO.println (renderJson fl.pretty out)
    return code
  | .error e =>
    IO.eprintln s!"sql_eval: {e}"
    return 2
