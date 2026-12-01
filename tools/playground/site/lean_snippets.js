// Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Samuel Schlesinger
//
// Self-contained Lean 4 Core excerpts mirrored from CslibFrontier modules. Every snippet uses
// only standard Lean 4 (no external imports), so clicking "Open excerpt in Lean 4 Web" sends it
// straight to live.lean-lang.org for live kernel elaboration of `rfl`, `decide`, and proofs.
"use strict";

(function (root) {
  function leanWebUrl(code) {
    return "https://live.lean-lang.org/#code=" + encodeURIComponent(String(code));
  }

  const SNIPPETS = {
    sql: `-- Self-contained excerpt of CslibFrontier/Languages/SQL/{Truth,Value,Scalar,Query,JoinSize}.lean
-- Full library proofs: https://www.cslib.io/cslib-frontier/guide/SQL-Query-Semantics/

inductive Truth where | false | unknown | true deriving DecidableEq, Repr

def Truth.and : Truth → Truth → Truth
  | .false, _ | _, .false => .false
  | .unknown, _ | _, .unknown => .unknown
  | .true, .true => .true

def Truth.or : Truth → Truth → Truth
  | .true, _ | _, .true => .true
  | .unknown, _ | _, .unknown => .unknown
  | .false, .false => .false

def Truth.not : Truth → Truth
  | .false => .true | .unknown => .unknown | .true => .false

def Truth.isTrue : Truth → Bool | .true => .true | _ => .false

/-- Excluded middle fails on unknown, whereas De Morgan holds on all 3 values! -/
theorem unknown_or_not_unknown : Truth.or .unknown (.not .unknown) = .unknown := rfl
theorem Truth.not_or (a b : Truth) : Truth.not (.or a b) = .and (.not a) (.not b) := by
  cases a <;> cases b <;> rfl

inductive Value where | int (z : Int) | text (s : String) | bool (b : Bool)
  deriving DecidableEq, BEq, Repr
abbrev Datum := Option Value

def eqDatum : Datum → Datum → Truth
  | some a, some b => if a == b then .true else .false
  | _, _ => .unknown

/-- The exact README & guide database: 4 employees (with duplicate & NULL) ⋈ 3 departments. -/
def emp : List (Datum × Datum) :=
  [(some (.text "ann"), some (.int 1)),
   (some (.text "bob"), some (.int 1)),
   (some (.text "cy"),  none),
   (some (.text "ann"), some (.int 1))]

def dept : List (Datum × Datum) :=
  [(some (.int 1), some (.text "eng")),
   (some (.int 1), some (.text "ops")),
   (none,          some (.text "tmp"))]

def equiJoin (rs ss : List (Datum × Datum)) :=
  rs.flatMap fun r => (ss.filter fun s => (eqDatum r.2 s.1).isTrue).map fun s => (r, s)

def joinSize (ks ls : List Value) : Nat :=
  ks.foldl (fun acc k => acc + ls.count k) 0

-- 3 employees with dept=1 × 2 departments with id=1 = 6 rows; NULL = NULL is unknown!
#eval (equiJoin emp dept).length
theorem emp_dept_count : (equiJoin emp dept).length = 6 := by decide
theorem emp_dept_eq_joinSize :
    (equiJoin emp dept).length = joinSize (emp.filterMap (·.2)) (dept.filterMap (·.1)) := by
  decide

-- Kleene NULL trap: WHERE dept <> 1 drops 'cy' (dept = NULL)!
theorem ne_one_drops_null :
    (emp.filter fun r => (Truth.not (eqDatum r.2 (some (.int 1)))).isTrue) = [] := by decide
`,

    reductions: `-- Self-contained excerpt of Karp's SAT → IndependentSet → Clique → VertexCover chain
-- and Turing.MultiTapeTM framed binary encodings (CslibFrontier/Computability/Complexity/).

/-- LSB-first binary digits (encNat 0 = [], encNat 5 = [true, false, true]). -/
def encNatAux : Nat → Nat → List Bool
  | 0, _ | _, 0 => []
  | fuel + 1, n => (n % 2 == 1) :: encNatAux fuel (n / 2)
def encNat (n : Nat) : List Bool := encNatAux n n

/-- Frame a bit word by prefixing each bit with true and terminating with false (2|w| + 1 bits). -/
def frame : List Bool → List Bool
  | [] => [false]
  | b :: w => true :: b :: frame w

def encPair (e₁ : α → List Bool) (e₂ : β → List Bool) (p : α × β) : List Bool :=
  frame (e₁ p.1) ++ e₂ p.2

-- Matches guide/CslibFrontierGuide/NPCompleteness.lean!
#eval encNat 5
#eval encPair encNat (fun b => [b]) (5, true)
theorem encPair_five_true :
    encPair encNat (fun b => [b]) (5, true) =
      [true, true, true, false, true, true, false, true] := by decide

/-- Occurrence of a literal (var, polarity) in clause i at position j. -/
structure Occ where
  clause : Nat
  pos : Nat
  var : Nat
  pol : Bool
  deriving DecidableEq, Repr

def Occ.conflict (a b : Occ) : Bool :=
  (a.clause == b.clause && a.pos != b.pos) || (a.var == b.var && a.pol != b.pol)

def Occ.cliqueAdj (a b : Occ) : Bool := a != b && !a.conflict b

def occurrences (φ : List (List (Nat × Bool))) : List Occ :=
  (List.range φ.length).flatMap fun i =>
    let c := φ.getD i []
    (List.range c.length).map fun j =>
      let l := c.getD j (0, false)
      ⟨i, j, l.1, l.2⟩

def isKClique (k : Nat) (s : List Occ) : Bool :=
  s.length == k && decide (s.Pairwise (fun a b => a.cliqueAdj b = true))

def extractAssign (s : List Occ) (x : Nat) : Bool :=
  s.any fun o => o.var == x && o.pol

def evalCNF (σ : Nat → Bool) (φ : List (List (Nat × Bool))) : Bool :=
  φ.all fun c => c.any fun l => σ l.1 == l.2

-- (x0 ∨ ¬x1 ∨ x2) ∧ (¬x0 ∨ x1 ∨ x2) ∧ (¬x0 ∨ ¬x1 ∨ ¬x2)
def phi : List (List (Nat × Bool)) :=
  [[(0, true), (1, false), (2, true)],
   [(0, false), (1, true), (2, true)],
   [(0, false), (1, false), (2, false)]]

-- Chosen 3-clique: x0 in C0, x1 in C1, ¬x2 in C2
def witness : List Occ := [⟨0, 0, 0, true⟩, ⟨1, 1, 1, true⟩, ⟨2, 2, 2, false⟩]

theorem witness_is_3clique : isKClique phi.length witness = true := by decide
theorem extracted_satisfies_phi : evalCNF (extractAssign witness) phi = true := by decide
`,

    sat: `-- Self-contained excerpt of CslibFrontier/Logics/Propositional/CNF/LRAT.lean (CNF.checkLRUP)
-- Kernel-checked LRUP/LRAT refutation of Pigeonhole Principle PHP(3, 2)!

abbrev Literal := Nat × Bool
abbrev Clause := List Literal
abbrev CNF := List Clause

def Literal.neg : Literal → Literal | (v, b) => (v, !b)

def ofDIMACS (c : List Int) : Clause :=
  c.filterMap fun i =>
    if 0 < i then some (i.natAbs - 1, true)
    else if i < 0 then some (i.natAbs - 1, false)
    else none

inductive Residual where | empty | unit (l : Literal) | other

def residual (c : Clause) (trail : List Literal) : Residual :=
  match c.filter (fun l => !trail.contains l.neg) with
  | [] => .empty
  | l :: ls => if ls.all (· == l) then .unit l else .other

def propagateHints (db : List (Nat × Clause)) : List Literal → List Nat → Bool
  | _, [] => false
  | trail, h :: hs =>
    match db.find? (·.1 == h) with
    | none => false
    | some (_, c) =>
      match residual c trail with
      | .empty => true
      | .unit l => propagateHints db (l :: trail) hs
      | .other => false

inductive Step where
  | addRup (id : Nat) (lits : List Int) (hints : List Nat)
  | addEmpty (id : Nat) (hints : List Nat)
  | del (ids : List Nat)

def checkAux : List (Nat × Clause) → List Step → Bool
  | _, [] => false
  | db, .addEmpty _ hints :: _ => propagateHints db [] hints
  | db, .addRup id c hints :: rest =>
    let cl := ofDIMACS c
    propagateHints db (cl.map Literal.neg) hints && checkAux ((id, cl) :: db) rest
  | db, .del ids :: rest => checkAux (db.filter fun e => !ids.contains e.1) rest

def checkLRUP (φ : CNF) (cert : List Step) : Bool :=
  let db := (List.range φ.length).map fun i => (i + 1, φ.getD i [])
  checkAux db cert

-- PHP(3, 2): 3 pigeons into 2 holes (vars 1..6, 9 clauses)
def php32 : CNF := [
  [1, 2], [3, 4], [5, 6],                 -- clauses 1..3: each pigeon in hole 0 or 1
  [-1, -3], [-1, -5], [-3, -5],           -- clauses 4..6: at most one pigeon in hole 0
  [-2, -4], [-2, -6], [-4, -6]            -- clauses 7..9: at most one pigeon in hole 1
].map ofDIMACS

def php32Proof : List Step := [
  .addRup 10 [-2] [7, 2, 6, 3, 8],
  .addEmpty 11 [10, 1, 4, 2, 5, 3, 9]
]

-- Lean's kernel verifies every unit-propagation hint! Try deleting a hint to see it fail.
#eval checkLRUP php32 php32Proof
theorem php32_refuted : checkLRUP php32 php32Proof = true := by decide
`,

    streaming: `-- Self-contained excerpt of CslibFrontier/DataStructure/CountMin/Basic.lean
-- and guide/CslibFrontierGuide/Streaming.lean: no underestimation & merge homomorphism!

def frequency [BEq X] (s : List (X × Nat)) (x : X) : Nat :=
  s.foldl (fun acc u => acc + if u.1 == x then u.2 else 0) 0

def mass (s : List (X × Nat)) : Nat :=
  s.foldl (fun acc u => acc + u.2) 0

abbrev Table := List (List Nat)

def zeroTable (d w : Nat) : Table := List.replicate d (List.replicate w 0)

def update (h : Nat → X → Nat) (t : Table) (u : X × Nat) : Table :=
  (List.range t.length).map fun r =>
    let row := t.getD r []
    let b := h r u.1
    row.set b (row.getD b 0 + u.2)

def run (d w : Nat) (h : Nat → X → Nat) (s : List (X × Nat)) : Table :=
  s.foldl (update h) (zeroTable d w)

def merge (a b : Table) : Table :=
  List.zipWith (List.zipWith (· + ·)) a b

def estimate (h : Nat → X → Nat) (t : Table) (x : X) : Nat :=
  let vals := (List.range t.length).map fun r => (t.getD r []).getD (h r x) 0
  vals.foldl Nat.min (vals.headD 0)

-- Exact example from guide/CslibFrontierGuide/Streaming.lean:
def exampleHash (r : Nat) (x : Fin 4) : Nat :=
  if r == 0 then x.val % 2 else x.val / 2

def exampleStream : List (Fin 4 × Nat) := [(0, 2), (1, 3), (2, 5)]

#eval run 2 2 exampleHash exampleStream
theorem guide_table : run 2 2 exampleHash exampleStream = [[7, 3], [5, 5]] := by decide

-- True frequencies are [2, 3, 5, 0]; estimates are [5, 3, 5, 3] (never below frequency!)
theorem guide_estimates :
    ([0, 1, 2, 3] : List (Fin 4)).map (estimate exampleHash (run 2 2 exampleHash exampleStream)) =
      [5, 3, 5, 3] := by decide

theorem guide_no_underestimate :
    ∀ x : Fin 4, frequency exampleStream x ≤
      estimate exampleHash (run 2 2 exampleHash exampleStream) x := by decide

-- Merge homomorphism (CountMin.run_append):
theorem guide_merge :
    merge (run 2 2 exampleHash [(0, 2)]) (run 2 2 exampleHash [(1, 3), (2, 5)]) =
      run 2 2 exampleHash exampleStream := by decide
`,

    matching: `-- Self-contained excerpt of CslibFrontier/Algorithms/Lean/StableMatching/{Basic,DeferredAcceptance}.lean
-- Gale–Shapley iterative deferred acceptance, zero-blocking-pairs check, and tight n²-n+1 = 13 bound!

structure Market (n : Nat) where
  propPref : Fin n → List (Fin n)
  recvPref : Fin n → List (Fin n)

def rankOf (lst : List (Fin n)) (x : Fin n) : Nat := lst.idxOf x

def target (I : Market n) (s : List Nat) (p : Fin n) : Fin n :=
  (I.propPref p).getD (s.getD p.val 0) p

def outranked (I : Market n) (s : List Nat) (p : Fin n) : Bool :=
  let r := target I s p
  (List.finRange n).any fun q =>
    target I s q == r && rankOf (I.recvPref r) q < rankOf (I.recvPref r) p

/-- One rejection step: first outranked proposer advances to its next choice. -/
def step (I : Market n) (s : List Nat) : List Nat :=
  match (List.finRange n).find? (outranked I s) with
  | some p => s.set p.val (s.getD p.val 0 + 1)
  | none => s

def runSteps (I : Market n) : Nat → List Nat → List Nat
  | 0, s => s
  | k + 1, s => runSteps I k (step I s)

def deferredAcceptance (I : Market n) : Fin n → Fin n :=
  let sf := runSteps I ((n - 1) * (n - 1)) (List.replicate n 0)
  target I sf

def isBlockingPair (I : Market n) (μ : Fin n → Fin n) (p r : Fin n) : Bool :=
  rankOf (I.propPref p) r < rankOf (I.propPref p) (μ p) &&
  (List.finRange n).all fun q =>
    μ q != r || rankOf (I.recvPref r) p < rankOf (I.recvPref r) q

def isStable (I : Market n) (μ : Fin n → Fin n) : Bool :=
  (List.finRange n).all fun p => (List.finRange n).all fun r => !isBlockingPair I μ p r

-- Extremal 4×4 Gusfield–Irving instance making ALL n² - n + 1 = 13 proposals!
def extremal4 : Market 4 where
  propPref | 0 => [0,1,2,3] | 1 => [1,2,0,3] | 2 => [2,0,1,3] | 3 => [0,1,2,3]
  recvPref | 0 => [1,2,3,0] | 1 => [2,3,0,1] | 2 => [0,3,1,2] | 3 => [0,1,2,3]

def finalRejections := runSteps extremal4 9 (List.replicate 4 0)
#eval finalRejections  -- [2, 2, 2, 3] = 9 rejections => 13 = 4² - 4 + 1 proposals!

theorem extremal4_stable : isStable extremal4 (deferredAcceptance extremal4) = true := by decide
theorem extremal4_tight_bound : finalRejections.foldl (fun a r => a + r + 1) 0 = 13 := by decide
`,
  };

  const exported = { leanWebUrl, SNIPPETS };
  if (typeof module !== "undefined" && module.exports) module.exports = exported;
  root.PlaygroundSnippets = exported;
})(typeof globalThis !== "undefined" ? globalThis : this);
