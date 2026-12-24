/-
Copyright (c) 2026 Evelyn Mitchell. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evelyn Mitchell
-/
import VersoManual
import CslibFrontier.Computability.Complexity.ProofSystem
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Basic
import CslibFrontier.Logics.Propositional.CuttingPlanes.Resolution
import CslibFrontier.Logics.Propositional.CuttingPlanes.Separation
import CslibFrontier.Logics.Propositional.Frege.Pigeonhole
import CslibFrontier.Logics.Propositional.Resolution.CDCLSimulation
import CslibFrontier.Logics.Propositional.Resolution.ExactWidth
import CslibFrontier.Logics.Propositional.Resolution.SizeWidth
import CslibFrontier.Logics.Propositional.Resolution.Space
import CslibFrontier.Logics.Propositional.Resolution.TseitinExpander

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Proof Complexity" =>
%%%
tag := "proof-complexity"
%%%

If `n + 1` pigeons sit in `n` holes, some hole holds two pigeons. This is easy to see, but how long
is a proof of it? The answer depends on the rules of the proof system. Proof complexity studies how
long the shortest proof of a statement must be when the rules are fixed.

This chapter follows the pigeonhole principle through three proof systems. In resolution, which
underlies many SAT solvers, its proofs are exponentially long. In cutting planes, which can count,
and in Frege systems, which reason with arbitrary formulas, they have polynomial size.

```
import CslibFrontier.Logics.Propositional.CuttingPlanes.Separation
import CslibFrontier.Logics.Propositional.Frege.Pigeonhole
import CslibFrontier.Logics.Propositional.Resolution.ExactWidth
import CslibFrontier.Logics.Propositional.Resolution.SizeWidth

open Cslib Cslib.Logic.PL
```

```lean -show
open Cslib Cslib.Logic.PL
```

# Formulas and Refutations
%%%
tag := "pc-formulas"
%%%

A {name}`Cslib.Logic.PL.CNF` formula is a list of clauses, all of which must hold. A clause is a list
of literals, at least one of which must hold. The literal `(v, true)` says that the variable `v` is
true, and `(v, false)` says that it is false.

The formula {name}`Cslib.Logic.PL.CNF.pigeonhole` `m n` claims that `m` pigeons fit into `n` holes.
Its variable `(i, j)` means "pigeon `i` sits in hole `j`". There is a clause for every pigeon, saying
that it sits in some hole, and a clause for every hole and pair of pigeons, saying that they do not
both sit there. With two pigeons and one hole there are three clauses:

```lean
example : CNF.pigeonhole 2 1 =
    [[((0, 0), true)],
     [((1, 0), true)],
     [((0, 0), false), ((1, 0), false)]] := by
  decide
```

The formula can be satisfied exactly when there are enough holes:

```lean
example (m n : ℕ) : (CNF.pigeonhole m n).Satisfiable ↔ m ≤ n :=
  CNF.satisfiable_pigeonhole_iff
```

So for `m > n` the formula is false under every assignment. A proof of this fact is called a
_refutation_: it starts from the clauses and derives a contradiction. The pigeonhole principle for
`n + 1` pigeons and `n` holes becomes the statement that `CNF.pigeonhole (n + 1) n` has a refutation.

# Resolution
%%%
tag := "pc-resolution"
%%%

Resolution has one rule. If one clause contains `v` and another contains `¬v`, then at least one of
the _other_ literals of the two clauses must hold, whatever the value of `v`. The new clause, made of
those other literals, is the {name}`Cslib.Logic.PL.Clause.resolvent`:

```lean
example : Clause.resolvent
    [("rain", true), ("sun", true)]
    [("rain", false), ("clouds", true)] "rain" =
    [("sun", true), ("clouds", true)] := by
  decide
```

{name}`Cslib.Logic.PL.CNF.IsProof` says that a list of clauses is a resolution proof: each line is a
clause of the formula or the resolvent of two earlier lines. The list is written with the last line
first, so a proof grows at the front. A refutation is a proof that contains the empty clause `[]`,
which no assignment satisfies. {name}`Cslib.Logic.PL.CNF.RefutableInSize` `φ s` says that `φ` has a
refutation with at most `s` lines.

Here is a complete refutation for two pigeons and one hole. The three clauses are followed by two
resolution steps, one for each pigeon:

```lean
def pigeon (i : Fin 2) : Fin 2 × Fin 1 := (i, 0)

example : (CNF.pigeonhole 2 1).RefutableInSize 5 := by
  -- The three clauses, with the last one first.
  have h₀ : (CNF.pigeonhole 2 1).IsProof
      [[(pigeon 0, false), (pigeon 1, false)],
       [(pigeon 1, true)],
       [(pigeon 0, true)]] :=
    .mem (.mem (.mem .nil (by decide)) (by decide)) (by decide)
  -- Pigeon 0 is in the hole, so pigeon 1 is not.
  have h₁ := h₀.resolvent (pigeon 0)
    (c₁ := [(pigeon 0, true)])
    (c₂ := [(pigeon 0, false), (pigeon 1, false)])
    (by decide) (by decide) (by decide) (by decide)
  -- But pigeon 1 is in the hole: contradiction.
  have h₂ := h₁.resolvent (pigeon 1)
    (c₁ := [(pigeon 1, true)]) (c₂ := [(pigeon 1, false)])
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨_, h₂, by decide, by decide⟩
```

Resolution is _sound_, meaning that it refutes only unsatisfiable formulas, and _complete_, meaning
that it refutes all of them:

```lean
example {V : Type} [DecidableEq V] (φ : CNF V) :
    (∃ s, φ.RefutableInSize s) ↔ ¬ φ.Satisfiable :=
  CNF.exists_refutableInSize_iff_not_satisfiable
```

Completeness says that some refutation exists, but not that a short one does.

# Pigeonhole Is Hard for Resolution
%%%
tag := "pc-haken"
%%%

Haken proved that resolution needs exponentially many lines for the pigeonhole principle. In the
library's version, every refutation for `n + 1` pigeons and `n` holes has at least `2 ^ (n / 24)`
lines, where `n / 24` is rounded down:

```lean
example {n s : ℕ} (h : (CNF.pigeonhole (n + 1) n).RefutableInSize s) :
    2 ^ (n / 24) ≤ s :=
  CNF.two_pow_le_of_refutableInSize_pigeonhole h
```

This is a statement about every possible refutation, not about one method for finding them. The
constant `24` keeps the proof simple and is not meant to be the best possible, so the bound says
little about small `n`. For `720` holes, it already gives more than a billion lines:

```lean
example {s : ℕ} (h : (CNF.pigeonhole 721 720).RefutableInSize s) :
    1000000000 < s :=
  lt_of_lt_of_le (by norm_num)
    (CNF.two_pow_le_of_refutableInSize_pigeonhole h)
```

The proof follows Beame and Pitassi's simplification of Haken's argument. For each
pigeon and hole, consider the partial assignment that puts that pigeon in that hole, and so keeps the
pigeon out of the other holes and the other pigeons out of that hole. Call a clause _large_ if many of
these assignments satisfy it; this is not the same as containing many literals. Every refutation
contains a large clause. By averaging, some pair satisfies at least a fixed fraction of the large
clauses. Making that assignment removes them, and leaves a refutation of a smaller pigeonhole formula.
If there were few large clauses, repeating this would remove them all, although the smaller
refutation still needs one.

# Counting Makes It Easy
%%%
tag := "pc-cutting-planes"
%%%

People prove the pigeonhole principle by counting, which clauses do badly. The _cutting planes_
system replaces clauses by linear inequalities with integer coefficients, over variables that are `0`
or `1`. {name}`Cslib.Logic.PL.CNF.toIneqs` translates a formula. The pigeonhole clauses become:

* `x i 0 + x i 1 + ... ≥ 1` for each pigeon `i`, which sits in at least one hole;
* `-x i j - x i' j ≥ -1` for each hole `j` and pair of pigeons, which are not both in that hole.

New lines come from the axioms `x ≥ 0` and `-x ≥ -1`, from adding two lines, from multiplying a line
by a positive integer, and from dividing a line by a positive integer that divides all its
coefficients. After such a division the left side is still an integer, so the bound on the right can
be rounded _up_.
The goal is the contradiction `0 ≥ 1`, called {name}`Cslib.Logic.PL.Ineq.contra`.

For two pigeons and one hole, adding the three inequalities already gives `0 ≥ 1`:

```lean
example :
    CuttingPlanes.RefutableInSize (CNF.pigeonhole 2 1).toIneqs 5 := by
  have line (c) (hc : c ∈ CNF.pigeonhole 2 1) :=
    CuttingPlanes.DerivableInSize.hyp (CNF.toIneq_mem_toIneqs hc)
  have h := ((line [(pigeon 0, true)] (by decide)).add
    (line [(pigeon 1, true)] (by decide))).add
    (line [(pigeon 0, false), (pigeon 1, false)] (by decide))
  have hsum :
      Clause.toIneq [(pigeon 0, true)] +
        Clause.toIneq [(pigeon 1, true)] +
        Clause.toIneq [(pigeon 0, false), (pigeon 1, false)] =
      Ineq.contra := by
    ext v
    · simp [Clause.toIneq, pigeon]
      ring
    · simp [Clause.toIneq, pigeon]
  rwa [hsum] at h
```

Rounding matters from three pigeons on. Adding the inequalities for the three pairs of pigeons in
one hole gives `-2a - 2b - 2c ≥ -3`. Dividing by two gives `-a - b - c ≥ -3/2`, which rounds up to
`-1`. This says that at most one of the three pigeons is in the hole. In Lean, `a`, `b` and `c` are
the coefficient vectors of the three variables:

```lean
example (a b c : ℕ →₀ ℤ) :
    (⟨-2 • (a + b + c), -3⟩ : Ineq ℕ).div 2 =
      ⟨-(a + b + c), -1⟩ := by
  ext v
  · simp
    omega
  · rfl
```

The same idea works for any number of pigeons, one at a time. That gives one inequality for each
hole, saying that it holds at most one pigeon. Adding them to the inequalities for the pigeons
compares `n + 1` pigeons with `n` holes, and gives `0 ≥ 1`. The number of lines is polynomial in `n`:

```lean
example (n : ℕ) :
    CuttingPlanes.RefutableInSize
      (CNF.pigeonhole (n + 1) n).toIneqs ((n + 1) * (n + 2) ^ 2) :=
  CuttingPlanes.refutableInSize_pigeonhole_succ n
```

For `720` holes this is fewer than `400` million lines, while resolution needs more than a billion,
and the gap grows quickly from there. No polynomial bound can turn cutting planes refutations into
resolution refutations:

```lean
example : ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ n s,
    CuttingPlanes.RefutableInSize (CNF.pigeonhole (n + 1) n).toIneqs s →
      (CNF.pigeonhole (n + 1) n).RefutableInSize (f s) :=
  CuttingPlanes.not_exists_polynomiallyBounded_refutableInSize_pigeonhole
```

In the other direction, cutting planes can follow any resolution refutation. For a formula with `N`
variables, the number of lines grows by a factor of at most `8 * N + 1`
({name}`Cslib.Logic.PL.CNF.RefutableInSize.cuttingPlanes`).

Both sizes here count lines, not symbols. A cutting planes line can contain large numbers, so in
general the number of lines may hide how long a proof is to write down.

# Reasoning With Arbitrary Formulas
%%%
tag := "pc-frege"
%%%

_Frege systems_ are the usual textbook systems. Their lines are arbitrary propositional formulas
rather than clauses or inequalities. The library fixes one of them. It has axiom schemes for `→`,
`∧` and `∨`, listed in {name}`Cslib.Logic.PL.Frege.IsAxiom`, and one rule, _modus ponens_: from `φ`
and `φ → ψ`, derive `ψ`.

{name}`Cslib.Logic.PL.Frege.IsProof` `Γ L` says that the list `L` is a proof from the hypotheses
`Γ`. As before, the last line comes first. Even `p → p` takes five lines here, two of them obtained by
modus ponens. Read the proof below from the bottom up:

```lean
open Frege Frege.Formula in
example (p : Formula ℕ) : IsProof []
    [imp p p,
     imp p (imp p p),
     imp (imp p (imp p p)) (imp p p),
     imp p (imp (imp p p) p),
     imp (imp p (imp (imp p p) p))
       (imp (imp p (imp p p)) (imp p p))] := by
  have h₁ := IsProof.nil (Γ := []).ax (.s p (imp p p) p)
  have h₂ := h₁.ax (.k p (imp p p))
  have h₃ := h₂.mp (φ := imp p (imp (imp p p) p))
    (ψ := imp (imp p (imp p p)) (imp p p)) (by simp) (by simp)
  have h₄ := h₃.ax (.k p p)
  exact h₄.mp (φ := imp p (imp p p)) (by simp) (by simp)
```

To refute a CNF formula, {name}`Cslib.Logic.PL.Clause.toFormula` turns each clause into a
hypothesis, and the goal is a proof that contains `⊥`.

There are no numbers here, so it is not obvious that a Frege system can count. Buss showed that it
can: formulas can describe the binary digits of a sum, and short proofs can establish the facts
about addition that the counting argument needs. So the pigeonhole principle has refutations of
polynomial size:

```lean
example (n : ℕ) :
    ∃ L, Frege.IsProof
        ((CNF.pigeonhole (n + 1) n).map Clause.toFormula) L ∧
      (⊥ : Frege.Formula (Fin (n + 1) × Fin n)) ∈ L ∧
      Frege.proofSize L ≤ 2 ^ 92 * (n + 2) ^ 20 :=
  CNF.exists_frege_refutation_pigeonhole_poly n
```

This time the size counts symbols: {name}`Cslib.Logic.PL.Frege.proofSize` adds up the sizes of all
the formulas in the proof, counting each variable as one symbol. Every line has at least one
symbol, so this also bounds the number of lines. The constants are enormous, and what matters is
that the bound is a polynomial. Resolution therefore cannot keep up with Frege systems either
({name}`Cslib.Logic.PL.CNF.not_exists_polynomiallyBounded_frege_to_resolution_pigeonhole`).

For Frege systems in general, nobody knows a family of formulas that needs refutations of more than
polynomial size.

# Short Proofs Are Narrow
%%%
tag := "pc-width"
%%%

Haken's argument is tailored to the pigeonhole formulas. A more general way to prove that
resolution refutations are long is to prove that they are _wide_. The width of a clause is its
number of distinct literals, and {name}`Cslib.Logic.PL.CNF.RefutableInWidth` `φ w` says that `φ`
has a refutation in which every line has width at most `w`. The length of that refutation does not
matter.

For the pigeonhole formulas with at least two holes, the smallest possible width is the number of
holes:

```lean
example {n w : ℕ} (hn : 2 ≤ n) :
    (CNF.pigeonhole (n + 1) n).RefutableInWidth w ↔ n ≤ w := by
  rw [CNF.refutableInWidth_pigeonhole_iff (Nat.lt_succ_self n),
    ite_eq_right (by omega), max_eq_right hn]
```

Ben-Sasson and Wigderson showed that a short refutation can be turned into a narrow one. Suppose
that the clauses of `φ` have width at most `k` and that `φ` has at most `N` variables. If `φ` has a
refutation with `s` lines, it also has one of width at most `k + 2 * √(2 * N * log s) + 2`, where
`log` is the natural logarithm:

```lean
example {V : Type} [DecidableEq V] {φ : CNF V} {k s N : ℕ}
    (hk : ∀ c ∈ φ, c.width ≤ k) (hN : φ.vars.toFinset.card ≤ N)
    (hs : φ.RefutableInSize s) :
    ∃ w : ℕ, φ.RefutableInWidth w ∧
      (w : ℝ) ≤ k + 2 * √(2 * N * Real.log s) + 2 :=
  CNF.exists_refutableInWidth_le_of_refutableInSize hk hN hs
```

The narrow refutation may be much longer than the short one. Read backwards, the theorem turns
lower bounds on width into lower bounds on size. If every refutation of `φ` has width at least `W`,
and `W ≥ k + 2`, then every refutation has at least `exp ((W - k - 2) ^ 2 / (8 * N))` lines
({name}`Cslib.Logic.PL.CNF.exp_le_of_refutableInSize`).

This says nothing about the pigeonhole formulas themselves. A pigeon's clause already has one
literal for each hole, so `k` is as large as the width of the best refutation. The method works
when the clauses are narrow but every refutation is wide. The library applies it to _Tseitin
formulas_, which state an impossible parity condition on the edges of a graph. On well-chosen
graphs these give formulas with clauses of bounded width whose resolution refutations are
exponentially long in the number of vertices, once the graphs are large enough
({name}`Cslib.Logic.PL.CNF.exists_forall_refutableInSize_exp_le`).

# Why It Matters and Where to Go Next
%%%
tag := "pc-next"
%%%

Is there a proof system in which every unsatisfiable formula has a short refutation? Cook and
Reckhow showed that this is a question about complexity classes. A
{name}`Cslib.Complexity.ProofSystem` is any polynomial-time function that maps strings to the
statements they prove and reaches exactly the true ones. It is polynomially bounded if every true
statement has a proof of polynomial length. For unsatisfiable CNF formulas, such a system exists
exactly when `NP = coNP`
({name}`Cslib.Complexity.ProofSystem.NP_eq_coNP_iff_exists_polynomiallyBounded`). Lower bounds like
Haken's rule out one proof system at a time.

From here, the library continues in several directions:

* *Space.* {name}`Cslib.Logic.PL.CNF.RefutableInSpace` bounds how many clauses must be remembered at
  once, rather than how many are written.
* *SAT solvers.* Conflict-driven clause learning can match resolution with polynomially many steps, if
  it makes the right decisions and restarts
  ({name}`Cslib.Algorithms.Lean.CDCL.relatesWithinSteps_fail_firstUIP`).
* *Algebraic systems.* {name}`Cslib.Logic.PL.PC.IsProof` defines polynomial calculus, which reasons
  about polynomial equations, and {name}`Cslib.Logic.PL.SOS.Refutation` defines sum-of-squares
  refutations.

The [area guide][logics-guide] lists the main modules, and the [test clients][pc-tests] contain more
small refutations. The lower bound is due to Haken, _The intractability of resolution_; the short
cutting planes refutations to Cook, Coullard and Turán, _On the complexity of cutting-plane proofs_;
the Frege refutations to Buss, _Polynomial size proofs of the propositional pigeonhole principle_;
and the width bound to Ben-Sasson and Wigderson, _Short proofs are narrow—resolution made simple_.
The library's docstrings give exact references, including where its statements differ from
the originals.

[logics-guide]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontier/Logics/AGENTS.md
[pc-tests]: https://github.com/cslib-community/cslib-frontier/tree/main/CslibFrontierTests/ProofComplexity
