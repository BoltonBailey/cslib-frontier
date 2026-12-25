/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Algorithms.Lean.CYK.Basic
public import CslibFrontier.Algorithms.Lean.Parsing.Earley
public import CslibFrontier.Algorithms.WordRAM.CYK

import CslibFrontier.Computability.Complexity.Classes.P.ContextFree
import CslibFrontier.Computability.Languages.ContextFreeLanguage
import CslibFrontier.Computability.Languages.ContextFreePumping
import CslibFrontier.Computability.Languages.Dyck
import CslibFrontier.Tactic.PolyTime
meta import CslibFrontier.Algorithms.Lean.CYK.Basic
meta import CslibFrontier.Computability.Languages.ChomskyNormalForm.Size

/-!
# The Cocke–Younger–Kasami algorithm: worked examples

Kernel-checked examples (no `native_decide`) for two grammars in Chomsky normal form: `{aⁿbⁿ}`
without `ε`, whose start symbol occurs on a right-hand side, and the balanced-parenthesis
language with the rule `S → ε`. Each grammar gets accepted and rejected words, including the
empty word, through `cyk`, through the `Decidable` instance on language membership, and through
the Word-RAM program `cykProgram` and its running-time certificates. The file also checks that the
bundled `nilRule` invariant is not vacuous. Two grammars outside Chomsky normal form, one with an
`ε`-rule and a unit cycle and one without `ε`, are recognized through `cykRecognize`, checked by
`#guard`: the conversion to Chomsky normal form keeps its fixed-point computations unexposed, so
the kernel does not unfold it. For the same reason `#guard` checks the size of the converted
grammars. The last examples place a context-free language of bit strings in `P` and show that
`P` contains languages that are not context-free.
-/

set_option linter.hashCommand false

public section

namespace CslibFrontierTests.CYK

open Cslib Cslib.Algorithms.Lean.CYK Cslib.Algorithms.WordRAM.CYK Cslib.WordRAM
open ChomskyNormalFormRule

/-! ### `{aⁿbⁿ | n ≥ 1}` -/

/-- Nonterminals for `{aⁿbⁿ}`. -/
inductive N
  | S | X | A | B
  deriving DecidableEq, Repr

/-- `{aⁿbⁿ | n ≥ 1}`: `S → AB | AX`, `X → SB`, `A → a`, `B → b`. The start symbol `S` occurs on
the right-hand side of `X → SB`, which is allowed since there is no rule `S → ε`. -/
@[expose] def anbn : ChomskyNormalFormGrammar Char where
  NT := N
  initial := .S
  rules := [node .S .A .B, node .S .A .X, node .X .S .B, leaf .A 'a', leaf .B 'b']
  nilRule := false
  initial_notMem_output := by simp

instance : DecidableEq anbn.NT := inferInstanceAs (DecidableEq N)

example : cyk anbn ['a', 'b'] = true := by decide
example : cyk anbn ['a', 'a', 'b', 'b'] = true := by decide
example : cyk anbn ['a', 'a', 'a', 'b', 'b', 'b'] = true := by decide
example : cyk anbn ['a', 'b', 'a', 'b'] = false := by decide
example : cyk anbn ['a', 'a', 'b'] = false := by decide
example : cyk anbn ['b', 'a'] = false := by decide
example : cyk anbn ['a'] = false := by decide
example : cyk anbn [] = false := by decide

example : ['a', 'a', 'b', 'b'] ∈ anbn.toCFG.language := by decide
example : ['a', 'b', 'b'] ∉ anbn.toCFG.language := by decide
example : [] ∉ anbn.toCFG.language := by decide

/-- Reading derivations off the table: `X` derives `abb` (the cell of length `3` at position `1`
of `aabb`), and `S` does not derive `abab`. The nonterminals are given type `anbn.NT`, so that
`decide` finds the `DecidableEq anbn.NT` instance. -/
example : anbn.toCFG.Derives [.nonterminal N.X] ((['a', 'b', 'b'] : List Char).map .terminal) :=
  (mem_table_iff (G := anbn) (w := ['a', 'a', 'b', 'b']) (L := 3) (i := 1) (l := 3) (by decide)
    (by decide) (by decide) (show anbn.NT from N.X)).mp (by decide)

example : ¬ anbn.toCFG.Derives [.nonterminal anbn.initial]
    ((['a', 'b', 'a', 'b'] : List Char).map .terminal) :=
  fun h => absurd ((mem_table_iff (G := anbn) (w := ['a', 'b', 'a', 'b']) (L := 4) (i := 0)
    (l := 4) (by decide) (by decide) (by decide) anbn.initial).mpr h) (by decide)

/-! ### Balanced parentheses, with `ε` -/

/-- Nonterminals for the balanced-parenthesis language. -/
inductive D
  | Z | S | Y | L | R
  deriving DecidableEq, Repr

/-- Balanced parentheses, including `ε`: `Z → ε | LR | LY | SS`, `S → LR | LY | SS`, `Y → SR`,
`L → (`, `R → )`. The start symbol `Z` occurs on no right-hand side, as the rule `Z → ε`
requires. -/
@[expose] def dyck : ChomskyNormalFormGrammar Char where
  NT := D
  initial := .Z
  rules := [node .Z .L .R, node .Z .L .Y, node .Z .S .S,
    node .S .L .R, node .S .L .Y, node .S .S .S, node .Y .S .R, leaf .L '(', leaf .R ')']
  nilRule := true
  initial_notMem_output := by simp [output]

instance : DecidableEq dyck.NT := inferInstanceAs (DecidableEq D)

example : [] ∈ dyck.toCFG.language := by decide
example : ['(', ')'] ∈ dyck.toCFG.language := by decide
example : ['(', '(', ')', ')'] ∈ dyck.toCFG.language := by decide
example : ['(', '(', ')', ')', '(', ')'] ∈ dyck.toCFG.language := by decide
example : ['(', ')', ')', '('] ∉ dyck.toCFG.language := by decide
example : ['('] ∉ dyck.toCFG.language := by decide
example : [')', '('] ∉ dyck.toCFG.language := by decide

/-- Insertion skips repeats: the cell of `()()` holds `S` and `Z` once each, although each is
found at two split points. (`S` is given type `dyck.NT` so that `decide` finds the
`DecidableEq dyck.NT` instance.) -/
example : table dyck ['(', ')', '(', ')'] 4 0 4 = [show dyck.NT from D.S, dyck.initial] := by
  decide

/-! ### Word-RAM execution and running-time certificates -/

/-- Encoded `{aⁿbⁿ | n ≥ 1}` instance on word `w` (`0 = 'a'`, `1 = 'b'`). -/
@[expose] def anbnInst (w : List ℕ) : CYKInstance where
  numNTs := 4
  initial := 0
  rules := [node 0 2 3, node 0 2 1, node 1 0 3, leaf 2 0, leaf 3 1]
  nilRule := false
  initial_notMem_output := by simp
  word := w

/-- Encoded balanced-parenthesis instance with `Z → ε` (`0 = '('`, `1 = ')'`). -/
@[expose] def dyckInst (w : List ℕ) : CYKInstance where
  numNTs := 5
  initial := 0
  rules := [node 0 3 4, node 0 3 2, node 0 1 1,
    node 1 3 4, node 1 3 2, node 1 1 1, node 2 1 4, leaf 3 0, leaf 4 1]
  nilRule := true
  initial_notMem_output := by simp [ChomskyNormalFormRule.output]
  word := w

-- Accepted `aabb` (`[0, 0, 1, 1]`) on `{aⁿbⁿ}`: `timeBound = 42 * 6 * 64 = 16128`
example : ∃ n ≤ 42 * 6 * 64,
    Executes 8 cykProgram (.init (anbnInst [0, 0, 1, 1]).encode) 1 n ∧
      Cslib.WordRAM.run 8 cykProgram (42 * 6 * 64) (.init (anbnInst [0, 0, 1, 1]).encode) =
        some (1, n) := by
  obtain ⟨n, hexec, hle⟩ :=
    computesInTime_cyk (anbnInst [0, 0, 1, 1]) 8 (by decide) (by decide)
  dsimp only at hexec hle
  have hval : (cyk (anbnInst [0, 0, 1, 1]).grammar (anbnInst [0, 0, 1, 1]).word).toNat = 1 := by
    decide
  rw [hval] at hexec
  exact ⟨n, hle, hexec, run_mono hexec.run_eq hle⟩

-- Rejected `abab` (`[0, 1, 0, 1]`) on `{aⁿbⁿ}`
example : ∃ n ≤ 42 * 6 * 64,
    Executes 8 cykProgram (.init (anbnInst [0, 1, 0, 1]).encode) 0 n ∧
      Cslib.WordRAM.run 8 cykProgram (42 * 6 * 64) (.init (anbnInst [0, 1, 0, 1]).encode) =
        some (0, n) := by
  obtain ⟨n, hexec, hle⟩ :=
    computesInTime_cyk (anbnInst [0, 1, 0, 1]) 8 (by decide) (by decide)
  dsimp only at hexec hle
  have hval : (cyk (anbnInst [0, 1, 0, 1]).grammar (anbnInst [0, 1, 0, 1]).word).toNat = 0 := by
    decide
  rw [hval] at hexec
  exact ⟨n, hle, hexec, run_mono hexec.run_eq hle⟩

-- Asymmetric left/right rejection `bbaa` (`[1, 1, 0, 0]`) on `{aⁿbⁿ}` (`B`/`C` order witness)
example : ∃ n ≤ 42 * 6 * 64,
    Executes 8 cykProgram (.init (anbnInst [1, 1, 0, 0]).encode) 0 n ∧
      Cslib.WordRAM.run 8 cykProgram (42 * 6 * 64) (.init (anbnInst [1, 1, 0, 0]).encode) =
        some (0, n) := by
  obtain ⟨n, hexec, hle⟩ :=
    computesInTime_cyk (anbnInst [1, 1, 0, 0]) 8 (by decide) (by decide)
  dsimp only at hexec hle
  have hval : (cyk (anbnInst [1, 1, 0, 0]).grammar (anbnInst [1, 1, 0, 0]).word).toNat = 0 := by
    decide
  rw [hval] at hexec
  exact ⟨n, hle, hexec, run_mono hexec.run_eq hle⟩

-- Single-letter `[0]` (`|w| = 1`, leaf level with zero node-level iterations)
example : ∃ n ≤ 42 * 6 * 1,
    Executes 6 cykProgram (.init (anbnInst [0]).encode) 0 n ∧
      Cslib.WordRAM.run 6 cykProgram (42 * 6 * 1) (.init (anbnInst [0]).encode) = some (0, n) := by
  obtain ⟨n, hexec, hle⟩ := computesInTime_cyk (anbnInst [0]) 6 (by decide) (by decide)
  dsimp only at hexec hle
  have hval : (cyk (anbnInst [0]).grammar (anbnInst [0]).word).toNat = 0 := by decide
  rw [hval] at hexec
  exact ⟨n, hle, hexec, run_mono hexec.run_eq hle⟩

-- Empty-word rejection on `{aⁿbⁿ}` (`nilRule = false`) in `≤ 21` instructions
example : ∃ n ≤ 21,
    Executes 6 cykProgram (.init (anbnInst []).encode) 0 n ∧
      Cslib.WordRAM.run 6 cykProgram 21 (.init (anbnInst []).encode) = some (0, n) := by
  obtain ⟨n, hexec, hle⟩ := computesInTime_cyk (anbnInst []) 6 (by decide) (by decide)
  dsimp only at hexec hle
  exact ⟨n, hle, hexec, run_mono hexec.run_eq hle⟩

-- Empty-word and nonempty `dyck` (`nilRule = true`) through `DecidesInTime` and `ComputesInTime`
example : cykProgram.Answers 6 (dyckInst []).encode
    ([] ∈ (dyckInst []).grammar.toCFG.language) 21 :=
  decidesInTime_cyk (dyckInst []) 6 (by decide) (by decide)

example : ∃ n ≤ 42 * 10 * 64,
    Executes 8 cykProgram (.init (dyckInst [0, 1, 0, 1]).encode) 1 n ∧
      Cslib.WordRAM.run 8 cykProgram (42 * 10 * 64) (.init (dyckInst [0, 1, 0, 1]).encode) =
        some (1, n) := by
  obtain ⟨n, hexec, hle⟩ :=
    computesInTime_cyk (dyckInst [0, 1, 0, 1]) 8 (by decide) (by decide)
  dsimp only at hexec hle
  have hval : (cyk (dyckInst [0, 1, 0, 1]).grammar (dyckInst [0, 1, 0, 1]).word).toNat = 1 := by
    decide
  rw [hval] at hexec
  exact ⟨n, hle, hexec, run_mono hexec.run_eq hle⟩

example : ∃ n ≤ 42 * 10 * 8,
    Executes 7 cykProgram (.init (dyckInst [1, 0]).encode) 0 n ∧
      Cslib.WordRAM.run 7 cykProgram (42 * 10 * 8) (.init (dyckInst [1, 0]).encode) =
        some (0, n) := by
  obtain ⟨n, hexec, hle⟩ := computesInTime_cyk (dyckInst [1, 0]) 7 (by decide) (by decide)
  dsimp only at hexec hle
  have hval : (cyk (dyckInst [1, 0]).grammar (dyckInst [1, 0]).word).toNat = 0 := by decide
  rw [hval] at hexec
  exact ⟨n, hle, hexec, run_mono hexec.run_eq hle⟩

/-- Single-letter accepted witness: `S → 0` on `[0]`, exercising `|w| = 1` with
`cykFinalRead = 1`. -/
def singleLetterInst : CYKInstance where
  numNTs := 1
  initial := 0
  rules := [leaf 0 0]
  nilRule := false
  initial_notMem_output := by intro h; cases h
  word := [0]

example : ∃ n ≤ 42 * 2 * 1,
    Executes 5 cykProgram (.init singleLetterInst.encode) 1 n ∧
      Cslib.WordRAM.run 5 cykProgram (42 * 2 * 1) (.init singleLetterInst.encode) =
        some (1, n) := by
  obtain ⟨n, hexec, hle⟩ := computesInTime_cyk singleLetterInst 5 (by decide) (by decide)
  dsimp only at hexec hle
  have hval : (cyk singleLetterInst.grammar singleLetterInst.word).toNat = 1 := by decide
  rw [hval] at hexec
  exact ⟨n, hle, hexec, run_mono hexec.run_eq hle⟩

/-! ### The invariant is not vacuous -/

/-- With the rule `S → ε`, no rule may use the start symbol on its right-hand side; `dyck` shows
that such grammars exist. -/
example (G : ChomskyNormalFormGrammar Char) (h : G.nilRule = true) :
    node G.initial G.initial G.initial ∉ G.rules :=
  fun hr => G.initial_notMem_output h _ hr (by simp [output])

example : dyck.nilRule = true := rfl

/-! ### Parsing-schema, parse-tree, and Earley compatibility -/

open Cslib.Algorithms.Lean.Parsing in
example : (cykSchema anbn).Recognizes ['a', 'a', 'b', 'b'] :=
  (recognizes_cykSchema_iff_cyk anbn ['a', 'a', 'b', 'b']).mpr (by decide)

open Cslib.Algorithms.Lean.Parsing in
example : (earleySchema dyck.toCFG).Recognizes [] :=
  (recognizes_earleySchema_iff_cyk dyck []).mpr (by decide)

open Cslib.Algorithms.Lean.Parsing in
example : ¬ (earleySchema dyck.toCFG).Recognizes ['(', ')', ')', '('] :=
  fun h => absurd ((recognizes_earleySchema_iff_cyk dyck ['(', ')', ')', '(']).mp h) (by decide)

open Cslib.Algorithms.Lean.Parsing in
example : Nonempty (ContextFreeGrammar.ParseTree anbn.toCFG (.nonterminal N.X)
    (['a', 'a', 'b', 'b'].extract 1 4)) :=
  (derivable_cyk_nonterminal_iff_nonempty_parseTree (G := anbn) (w := ['a', 'a', 'b', 'b'])
    (i := 1) (j := 4) (by decide) (by decide) (show anbn.NT from N.X)).mp
    ((derivable_cyk_nonterminal_iff_mem_table (G := anbn) (w := ['a', 'a', 'b', 'b'])
      (L := 4) (i := 1) (j := 4) (by decide) (by decide) (by decide) (show anbn.NT from N.X)).mpr
      (by decide))

/-! ### Arbitrary context-free grammars, through conversion to Chomsky normal form -/

/-- Balanced parentheses with an `ε`-rule, a right-hand side of length three containing terminals,
and the unit cycle `S → U → S`, writing `S = false` and `U = true`:
`S → ε | ( S ) | S S | U`, `U → S`. -/
meta abbrev parens : ContextFreeGrammar Char where
  NT := Bool
  initial := false
  rules := {⟨false, []⟩, ⟨false, [.terminal '(', .nonterminal false, .terminal ')']⟩,
    ⟨false, [.nonterminal false, .nonterminal false]⟩, ⟨false, [.nonterminal true]⟩,
    ⟨true, [.nonterminal false]⟩}

#guard cykRecognize parens []
#guard cykRecognize parens ['(', ')']
#guard cykRecognize parens ['(', '(', ')', ')']
#guard cykRecognize parens ['(', ')', '(', ')']
#guard !cykRecognize parens ['(', ')', ')']
#guard !cykRecognize parens [')', '(']

/-- `{aⁿbⁿ | n ≥ 1}` as `S → a S b | a b`, with no `ε`-rule: the converted grammar gets no rule
`S → ε`. -/
private meta abbrev anbnCFG : ContextFreeGrammar Char where
  NT := Unit
  initial := ()
  rules := {⟨(), [.terminal 'a', .nonterminal (), .terminal 'b']⟩,
    ⟨(), [.terminal 'a', .terminal 'b']⟩}

#guard !cykRecognize anbnCFG []
#guard cykRecognize anbnCFG ['a', 'b']
#guard cykRecognize anbnCFG ['a', 'a', 'b', 'b']
#guard !cykRecognize anbnCFG ['a', 'b', 'a', 'b']

-- the same tests through the `Decidable` instance for membership in the language
#guard decide (['a', 'a', 'b', 'b'] ∈ anbnCFG.language)
#guard decide (['a', 'b', 'b'] ∉ anbnCFG.language)

/-- The grammar without rules generates the empty language. -/
private meta abbrev noRules : ContextFreeGrammar Char := ⟨Unit, (), ∅⟩

#guard decide ([] ∉ noRules.language)
#guard decide (['a'] ∉ noRules.language)

/-! ### Size of the Chomsky normal form -/

open Cslib.ForMathlib.ContextFreeGrammar

/-- The rules of `toProper parens`: `S` and `U` both get `( S )`, `( )` and `S S`. -/
meta abbrev parensProper : List (ContextFreeRule Char Bool) :=
  [false, true].flatMap fun A => [⟨A, [.terminal '(', .nonterminal false, .terminal ')']⟩,
    ⟨A, [.terminal '(', .terminal ')']⟩, ⟨A, [.nonterminal false, .nonterminal false]⟩]

#guard (toProper parens).rules = parensProper.toFinset
-- `2 * (n * (p * 2 ^ m) * (2 * m - 1)) = 800` bounds the number of rules, for `p = 5` rules with
-- `n = 2` left-hand sides and right-hand sides of length at most `m = 3`
#guard (parens.toChomskyNormalForm parensProper).rules.length = 19
#guard (parens.toChomskyNormalForm parensProper).nilRule
#guard (parens.toChomskyNormalForm parensProper).nonterminals.card = 13

/-- `S → A₁ A₂ A₃ A₄` and `Aᵢ → aᵢ | ε`, writing `S = 0`, `Aᵢ = i` and `aᵢ = i`. -/
meta abbrev optionalLetters : ContextFreeGrammar ℕ where
  NT := ℕ
  initial := 0
  rules := {⟨0, [1, 2, 3, 4].map .nonterminal⟩} ∪
    ({1, 2, 3, 4} : Finset ℕ).image (fun i => ⟨i, [.terminal i]⟩) ∪
    ({1, 2, 3, 4} : Finset ℕ).image fun i => ⟨i, []⟩

-- removing `ε`-rules turns the rule of length `4` into `2 ^ 4 - 1` rules
#guard (elimNilRules optionalLetters).card = (2 ^ 4 - 1) + 4
#guard decide ([1, 3, 4] ∈ optionalLetters.language)
#guard decide ([3, 1] ∉ optionalLetters.language)

/-! ### Context-free languages in `P` -/

open Cslib.Complexity Turing.MultiTapeTM

/-- Balanced brackets as bit strings, with `true` for the opening bracket. -/
example : (Language.map (fun s : Cslib.Language.DyckSymbol Unit => s matches .opening _)
    (Cslib.Language.dyckLanguage Unit) : Set (List Bool)) ∈ P encBits :=
  mem_P_encBits_of_isContextFree
    (Cslib.Language.IsContextFree.map _ (Cslib.Language.isContextFree_dyckLanguage Unit))

/-- The inclusion of the context-free languages in `P` is strict: `{0ⁿ1ⁿ0ⁿ | n ≥ 1}` is in `P`. -/
example : ∃ L : Language Bool, (L : Set (List Bool)) ∈ P encBits ∧ ¬ L.IsContextFree := by
  refine ⟨Cslib.Language.aba false true, ⟨fun w => decide (1 ≤ w.length / 3) &&
    decide (w = List.replicate (w.length / 3) false ++ List.replicate (w.length / 3) true ++
      List.replicate (w.length / 3) false), by polytime, fun w => ?_⟩,
    Cslib.Language.not_isContextFree_aba (by decide)⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨n, hn, hw⟩ => ?_, fun h => ⟨_, h⟩⟩
  have hlen : w.length / 3 = n := by
    rw [hw]
    simp only [List.length_append, List.length_replicate]
    omega
  exact hlen ▸ ⟨hn, hw⟩

/-! ### Executable cubic-time regression checks (`len = 7`, `len = 25`) -/

/-- The ambiguous grammar `S → 0 | S S`. -/
@[expose] meta def ambigBinary : ChomskyNormalFormGrammar ℕ where
  NT := ℕ
  initial := 0
  rules := [leaf 0 0, node 0 0 0]
  nilRule := false
  initial_notMem_output := by intro h; cases h

meta instance : DecidableEq ambigBinary.NT := inferInstanceAs (DecidableEq ℕ)

#guard cyk ambigBinary (List.replicate 7 0)
#guard cyk ambigBinary (List.replicate 25 0)
#guard !cyk ambigBinary (List.replicate 24 0 ++ [1])
#guard decide (List.replicate 25 0 ∈ ambigBinary.toCFG.language)
#guard !decide ((List.replicate 24 0 ++ [1]) ∈ ambigBinary.toCFG.language)

end CslibFrontierTests.CYK
