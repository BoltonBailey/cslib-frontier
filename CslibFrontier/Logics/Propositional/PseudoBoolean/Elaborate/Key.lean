/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.NormalForm

/-!
# Canonical forms of pseudo-Boolean constraints for the VeriPB elaborator

The elaborator (`Cslib.Logic.PL.VeriPB.Elab`) represents normalized pseudo-Boolean constraints in
a canonical form, `Cslib.Logic.PL.VeriPB.Elab.Key`: the normalized terms sorted strictly by
variable, together with the degree. Operations on canonical forms (`fadd`, `fmul`, `fdiv`, `fsat`,
`fweaken`) mirror the kernel's cutting-planes rules in linear time, and `keyOfParsed`,
`normalizeParsed`, and `negateParsed` provide linear-time fast paths on parser output.

The agreement of these operations with the kernel rules is proved in
`CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Canonical`.

## Main definitions

* `Cslib.Logic.PL.VeriPB.Elab.KTerm`, `Cslib.Logic.PL.VeriPB.Elab.Key`: terms and canonical forms.
* `Cslib.Logic.PL.VeriPB.Elab.keyOf`, `Cslib.Logic.PL.VeriPB.Elab.keyOfParsed`,
  `Cslib.Logic.PL.VeriPB.Elab.ofKey`: conversion between `PBConstr` and `Key`.
* `Cslib.Logic.PL.VeriPB.Elab.normalizeParsed`, `Cslib.Logic.PL.VeriPB.Elab.negateParsed`:
  linear-time normalization and negation for parser-produced constraints.
* `Cslib.Logic.PL.VeriPB.Elab.litKey`, `Cslib.Logic.PL.VeriPB.Elab.mergeTerms`,
  `Cslib.Logic.PL.VeriPB.Elab.fadd`, `Cslib.Logic.PL.VeriPB.Elab.fmul`,
  `Cslib.Logic.PL.VeriPB.Elab.fdiv`, `Cslib.Logic.PL.VeriPB.Elab.fsat`,
  `Cslib.Logic.PL.VeriPB.Elab.fweaken`, `Cslib.Logic.PL.VeriPB.Elab.Key.isContradiction`:
  cutting-planes operations on canonical forms.
-/

public section

namespace Cslib.Logic.PL.VeriPB.Elab

open PBConstr

/-- A term of a canonical form: a variable, the sign of its literal, and a coefficient. -/
structure KTerm where
  /-- The variable. -/
  var : ℕ
  /-- The literal is positive. -/
  pos : Bool
  /-- The coefficient. -/
  coeff : ℕ
  deriving @[expose] DecidableEq, Hashable, Repr

/-- A canonical form of a constraint, for comparison up to the order of terms: its normalized
terms, sorted by variable, and its degree. -/
structure Key where
  /-- Normalized terms sorted by variable. -/
  terms : Array KTerm
  /-- Degree of the canonical constraint. -/
  degree : ℕ
  deriving @[expose] DecidableEq, Hashable, Repr

/-- The canonical form of a constraint: the normal form of `Cslib.Logic.PL.PBConstr.normalize`,
computed with a hash map, its terms sorted by variable. -/
@[expose] def keyOf (c : PBConstr) : Key := Id.run do
  let mut acc : PBConstr.LinAcc := ⟨{}, #[]⟩
  let mut d : ℤ := c.degree
  for t in c.terms do
    if !termPos t then d := d - t.1
    acc := PBConstr.linStep t acc
  let mut ts : Array KTerm := #[]
  for e in acc.entries do
    if e.2 > 0 then ts := ts.push ⟨e.1, true, e.2.toNat⟩
    else if e.2 < 0 then
      ts := ts.push ⟨e.1, false, (-e.2).toNat⟩
      d := d - e.2
  return ⟨ts.qsort fun a b => a.var < b.var, d.toNat⟩

/-- `Cslib.Logic.PL.VeriPB.Elab.keyOf` of a constraint of the parser (`Parse.constr`), whose terms
have positive coefficients on distinct variables: its terms sorted by variable. -/
@[expose] def keyOfParsed (c : PBConstr) : Key :=
  ⟨(c.terms.toArray.map fun t => (⟨termVar t, termPos t, t.1⟩ : KTerm)).qsort
    fun a b => a.var < b.var, c.degree⟩

/-- The constraint of a canonical form. -/
@[expose] def ofKey (k : Key) : PBConstr :=
  ⟨k.terms.toList.map fun t => (t.coeff, t.var, t.pos), k.degree⟩

/-- `Cslib.Logic.PL.PBConstr.normalize` of a constraint of the parser (`Parse.constr`), in linear
time: its terms have positive coefficients on distinct variables, and then the normal form is the
terms reversed, with the same degree. -/
@[expose] def normalizeParsed (c : PBConstr) : PBConstr := ⟨c.terms.reverse, c.degree⟩

/-- `Cslib.Logic.PL.PBConstr.negate` of a constraint of the parser, in linear time
(`Cslib.Logic.PL.VeriPB.Elab.normalizeParsed`). -/
@[expose] def negateParsed (c : PBConstr) : PBConstr :=
  ⟨c.terms.reverse.map fun t => (t.1, Std.Internal.Sat.Literal.negate t.2),
    coeffSum c.terms + 1 - c.degree⟩

/-- The literal axiom `ℓ ≥ 0` (`Cslib.Logic.PL.PBConstr.litAxiom`), in canonical form. -/
@[expose] def litKey (l : Literal ℕ) : Key := ⟨#[⟨l.1, l.2, 1⟩], 0⟩

/-- Merge the sorted terms of `x` from `i` and `y` from `j` into `out`, adding to `dec` what the
degree loses where opposite literals cancel: `a x + b ¬x = (a - b) x + b` for `a ≥ b`. -/
@[expose] def mergeTerms (x y : Array KTerm) (i j : ℕ) (out : Array KTerm) (dec : ℕ) :
    Array KTerm × ℕ :=
  if h : i < x.size then
    if h' : j < y.size then
      let p := x[i]
      let q := y[j]
      if p.var < q.var then mergeTerms x y (i + 1) j (out.push p) dec
      else if q.var < p.var then mergeTerms x y i (j + 1) (out.push q) dec
      else if p.pos == q.pos then
        mergeTerms x y (i + 1) (j + 1) (out.push ⟨p.var, p.pos, p.coeff + q.coeff⟩) dec
      else if q.coeff < p.coeff then
        mergeTerms x y (i + 1) (j + 1) (out.push ⟨p.var, p.pos, p.coeff - q.coeff⟩) (dec + q.coeff)
      else if p.coeff < q.coeff then
        mergeTerms x y (i + 1) (j + 1) (out.push ⟨q.var, q.pos, q.coeff - p.coeff⟩) (dec + p.coeff)
      else mergeTerms x y (i + 1) (j + 1) out (dec + p.coeff)
    else mergeTerms x y (i + 1) j (out.push x[i]) dec
  else if h' : j < y.size then mergeTerms x y i (j + 1) (out.push y[j]) dec
  else (out, dec)
termination_by x.size - i + (y.size - j)

/-- Addition, as `Cslib.Logic.PL.PBConstr.add`. -/
@[expose] def fadd (c d : Key) : Key :=
  let (ts, dec) := mergeTerms c.terms d.terms 0 0 (.mkEmpty (c.terms.size + d.terms.size)) 0
  ⟨ts, c.degree + d.degree - dec⟩

/-- Multiplication, as `Cslib.Logic.PL.PBConstr.mul`. -/
@[expose] def fmul (c : Key) (k : ℕ) : Key :=
  if k = 0 then ⟨#[], 0⟩ else ⟨c.terms.map fun t => { t with coeff := k * t.coeff }, k * c.degree⟩

/-- Division by `k > 0`, as `Cslib.Logic.PL.PBConstr.div`. -/
@[expose] def fdiv (c : Key) (k : ℕ) : Key :=
  ⟨c.terms.map fun t => { t with coeff := ceilDiv t.coeff k }, ceilDiv c.degree k⟩

/-- Saturation, as `Cslib.Logic.PL.PBConstr.saturate`. -/
@[expose] def fsat (c : Key) : Key :=
  if c.degree = 0 then ⟨#[], 0⟩
  else if c.terms.all (·.coeff ≤ c.degree) then c
  else ⟨c.terms.map fun t => if t.coeff ≤ c.degree then t else { t with coeff := c.degree },
    c.degree⟩

/-- Weakening, as `Cslib.Logic.PL.PBConstr.weaken`. -/
@[expose] def fweaken (c : Key) (v : ℕ) : Key :=
  ⟨c.terms.filter (·.var != v), c.degree - (c.terms.filter (·.var == v)).foldl (· + ·.coeff) 0⟩

/-- The constraint is a contradiction: its coefficients sum to less than its degree. -/
@[expose] def Key.isContradiction (c : Key) : Bool := c.terms.foldl (· + ·.coeff) 0 < c.degree

end Cslib.Logic.PL.VeriPB.Elab

end
