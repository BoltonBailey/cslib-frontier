/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.BoolExpr

/-!
# Polynomials over `GF(2)` in algebraic normal form, and Boolean expressions

A Boolean function in **algebraic normal form** (ANF) is a sum over `GF(2)` of monomials, each
monomial a product of variables. Here the variables are numbers, a monomial
(`Cslib.Digital.Anf.Mono`) is a list of variables and a polynomial (`Cslib.Digital.Anf.Poly`) a
list of monomials; the value of a polynomial under an assignment `ρ : ℕ → Bool` is
`Cslib.Digital.Anf.Poly.eval`. The operations `Cslib.Digital.Anf.pxor`, `Cslib.Digital.Anf.pmul`
and `Cslib.Digital.Anf.pnot` keep a polynomial whose monomials are strictly increasing lists, in
strictly increasing lexicographic order, in that normal form, so that two such polynomials of the
same function are equal lists and a kernel reduction can compare them; the soundness lemmas
(`Cslib.Digital.Anf.eval_pxor`, `Cslib.Digital.Anf.eval_pmul`) do not depend on the normal form.
`Cslib.Digital.Anf.subst` substitutes polynomials for variables (`Cslib.Digital.Anf.eval_subst`).

`Cslib.Digital.Netlist.passA` (`CslibFrontier.Languages.Digital.Anf`) computes the cones of a
netlist in this form.

**Boolean expressions** (`Cslib.Digital.BoolExpr`) have an ANF (`Cslib.Digital.BoolExpr.toAnf`,
`Cslib.Digital.BoolExpr.eval_toAnf`).
-/

@[expose] public section

namespace Cslib.Digital.Anf

/-- A monomial: the product of its variables. -/
abbrev Mono := List ℕ

/-- A polynomial over `GF(2)`: the sum of its monomials. -/
abbrev Poly := List Mono

/-- The value of a monomial. -/
def Mono.eval (ρ : ℕ → Bool) (m : Mono) : Bool := m.all ρ

/-- The value of a polynomial. -/
def Poly.eval (ρ : ℕ → Bool) (p : Poly) : Bool := p.foldr (fun m b => Mono.eval ρ m ^^ b) false

@[simp] theorem Poly.eval_nil (ρ : ℕ → Bool) : Poly.eval ρ [] = false := rfl

@[simp] theorem Poly.eval_cons (ρ : ℕ → Bool) (m : Mono) (p : Poly) :
    Poly.eval ρ (m :: p) = (Mono.eval ρ m ^^ Poly.eval ρ p) := rfl

@[simp] theorem Mono.eval_nil (ρ : ℕ → Bool) : Mono.eval ρ [] = true := rfl

@[simp] theorem Mono.eval_cons (ρ : ℕ → Bool) (v : ℕ) (m : Mono) :
    Mono.eval ρ (v :: m) = (ρ v && Mono.eval ρ m) := rfl

/-- The constant `1`. -/
def one : Poly := [[]]

/-- The constant `0`. -/
def zero : Poly := []

/-- The variable `v`. -/
def var (v : ℕ) : Poly := [[v]]

@[simp] theorem eval_one (ρ : ℕ → Bool) : Poly.eval ρ one = true := by simp [one]

@[simp] theorem eval_zero (ρ : ℕ → Bool) : Poly.eval ρ zero = false := rfl

@[simp] theorem eval_var (ρ : ℕ → Bool) (v : ℕ) : Poly.eval ρ (var v) = ρ v := by simp [var]

/-! ### Products of monomials -/

/-- Merging `x :: xs` (through `r`, the merge of `xs`) into an increasing list. -/
def mmulAux (x : ℕ) (r : Mono → Mono) : Mono → Mono
  | [] => x :: r []
  | y :: ys =>
    bif Nat.blt x y then x :: r (y :: ys)
    else bif Nat.beq x y then x :: r ys
    else y :: mmulAux x r ys

/-- **The product of two monomials**: for increasing lists, their increasing union. -/
def mmul : Mono → Mono → Mono
  | [], b => b
  | x :: xs, b => mmulAux x (mmul xs) b

/-- Three-way comparison on natural numbers via `Nat.blt` and `Nat.beq`. -/
private def natCmp (x y : ℕ) : Ordering :=
  bif Nat.blt x y then .lt else bif Nat.beq x y then .eq else .gt

/-- Tail-recursive accumulator loop merging two sorted lists under `cmp`, keeping one copy of
equal heads when `keepEq = true` and cancelling equal heads when `keepEq = false`. -/
@[no_expose, specialize] def mergeLoop {α : Type*} (cmp : α → α → Ordering) (keepEq : Bool) :
    List α → List α → List α → List α
  | [], b, acc => acc.reverseAux b
  | x :: xs, [], acc => acc.reverseAux (x :: xs)
  | x :: xs, y :: ys, acc =>
    match cmp x y with
    | .lt => mergeLoop cmp keepEq xs (y :: ys) (x :: acc)
    | .eq => mergeLoop cmp keepEq xs ys (bif keepEq then x :: acc else acc)
    | .gt => mergeLoop cmp keepEq (x :: xs) ys (y :: acc)
termination_by a b _ => a.length + b.length

/-- Any two-list merge `f` satisfying the empty-list and head-comparison recursion equations
agrees on all inputs with `mergeLoop cmp keepEq`. -/
theorem eq_mergeLoop {α : Type*} (cmp : α → α → Ordering) (keepEq : Bool)
    (f : List α → List α → List α)
    (hnil_left : ∀ b, f [] b = b)
    (hnil_right : ∀ x xs, f (x :: xs) [] = x :: f xs [])
    (hcons : ∀ x xs y ys, f (x :: xs) (y :: ys) =
      match cmp x y with
      | .lt => x :: f xs (y :: ys)
      | .eq => bif keepEq then x :: f xs ys else f xs ys
      | .gt => y :: f (x :: xs) ys) :
    f = fun a b => mergeLoop cmp keepEq a b [] := by
  have hnil : ∀ a, f a [] = a := by
    intro a
    induction a with
    | nil => exact hnil_left []
    | cons x xs ih => rw [hnil_right, ih]
  suffices hloop : ∀ a b acc, mergeLoop cmp keepEq a b acc = acc.reverseAux (f a b) by
    funext a b
    exact (hloop a b []).symm
  intro a
  induction a with
  | nil =>
    intro b acc
    rw [mergeLoop, hnil_left]
  | cons x xs iha =>
    intro b
    induction b with
    | nil =>
      intro acc
      rw [mergeLoop, hnil]
    | cons y ys ihb =>
      intro acc
      rw [mergeLoop, hcons]
      cases cmp x y
      · exact iha (y :: ys) (x :: acc)
      · cases keepEq
        · exact iha ys acc
        · exact iha ys (x :: acc)
      · exact ihb (y :: acc)

/-- Tail-recursive sorted union implementation backing `mmul` at runtime. -/
@[no_expose] def mmulImpl (a b : Mono) : Mono :=
  mergeLoop natCmp true a b []

/-- `mmul` and `mmulImpl` compute the exact same monomial product on all inputs. -/
@[csimp] theorem mmul_eq_mmulImpl : @mmul = @mmulImpl :=
  eq_mergeLoop natCmp true mmul (fun _ => rfl) (fun _ _ => rfl) fun x xs y ys => by
    simp only [mmul, mmulAux, natCmp]
    cases Nat.blt x y <;> cases Nat.beq x y <;> rfl

private theorem eval_mmulAux (ρ : ℕ → Bool) (x : ℕ) (r : Mono → Mono) (a : Mono)
    (hr : ∀ b, Mono.eval ρ (r b) = (Mono.eval ρ a && Mono.eval ρ b)) :
    ∀ b, Mono.eval ρ (mmulAux x r b) = (ρ x && Mono.eval ρ a && Mono.eval ρ b) := by
  intro b
  induction b with
  | nil => simp [mmulAux, hr]
  | cons y ys ih =>
    simp only [mmulAux]
    cases h1 : Nat.blt x y
    · cases h2 : Nat.beq x y
      · simp only [Bool.cond_false, Mono.eval_cons]
        rw [ih]; cases ρ x <;> cases ρ y <;> simp
      · have : x = y := Nat.eq_of_beq_eq_true h2
        subst this
        simp only [Bool.cond_false, Bool.cond_true, Mono.eval_cons, hr]
        cases ρ x <;> simp
    · simp only [Bool.cond_true, Mono.eval_cons, hr]
      cases ρ x <;> simp

@[simp] theorem eval_mmul (ρ : ℕ → Bool) (a b : Mono) :
    Mono.eval ρ (mmul a b) = (Mono.eval ρ a && Mono.eval ρ b) := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [mmul, eval_mmulAux ρ x _ xs ih, Mono.eval_cons, Bool.and_assoc]

/-! ### Sums of polynomials -/

/-- Lexicographic comparison of monomials. -/
def mcmp : Mono → Mono → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    bif Nat.blt x y then Ordering.lt else bif Nat.beq x y then mcmp xs ys else Ordering.gt

private theorem eq_of_mcmp : ∀ (a b : Mono), mcmp a b = .eq → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [mcmp] at h
  | _ :: _, [], h => by simp [mcmp] at h
  | x :: xs, y :: ys, h => by
    simp only [mcmp] at h
    cases h1 : Nat.blt x y <;> cases h2 : Nat.beq x y <;>
      simp only [h1, h2, Bool.cond_true, Bool.cond_false, reduceCtorEq] at h
    rw [Nat.eq_of_beq_eq_true h2, eq_of_mcmp xs ys h]

/-- Adding the monomial `m` (and, through `r`, the rest `p` of its polynomial) to a polynomial. -/
def pxorAux (m : Mono) (r : Poly → Poly) : Poly → Poly
  | [] => m :: r []
  | n :: q =>
    match mcmp m n with
    | .eq => r q
    | .lt => m :: r (n :: q)
    | .gt => n :: pxorAux m r q

/-- **The sum of two polynomials**: for polynomials in normal form, the merge of their monomial
lists in which equal monomials cancel. -/
def pxor : Poly → Poly → Poly
  | [], q => q
  | m :: p, q => pxorAux m (pxor p) q

/-- Tail-recursive sorted symmetric-difference merge backing `pxor` at runtime. -/
@[no_expose] def pxorImpl (p q : Poly) : Poly :=
  mergeLoop mcmp false p q []

/-- `pxor` and `pxorImpl` compute the exact same polynomial sum on all inputs. -/
@[csimp] theorem pxor_eq_pxorImpl : @pxor = @pxorImpl :=
  eq_mergeLoop mcmp false pxor (fun _ => rfl) (fun _ _ => rfl) fun m p n q => by
    simp only [pxor, pxorAux]
    cases mcmp m n <;> rfl

private theorem eval_pxorAux (ρ : ℕ → Bool) (m : Mono) (r : Poly → Poly) (p : Poly)
    (hr : ∀ q, Poly.eval ρ (r q) = (Poly.eval ρ p ^^ Poly.eval ρ q)) :
    ∀ q, Poly.eval ρ (pxorAux m r q) = (Mono.eval ρ m ^^ Poly.eval ρ p ^^ Poly.eval ρ q) := by
  intro q
  induction q with
  | nil => simp [pxorAux, hr]
  | cons n q ih =>
    simp only [pxorAux]
    rcases h : mcmp m n
    · simp only [Poly.eval_cons, hr]
      cases Mono.eval ρ m <;> cases Poly.eval ρ p <;> simp
    · rw [eq_of_mcmp m n h]
      simp only [hr, Poly.eval_cons]
      cases Mono.eval ρ n <;> cases Poly.eval ρ p <;> simp
    · simp only [Poly.eval_cons, ih]
      cases Mono.eval ρ m <;> cases Mono.eval ρ n <;> cases Poly.eval ρ p <;> simp

@[simp] theorem eval_pxor (ρ : ℕ → Bool) (p q : Poly) :
    Poly.eval ρ (pxor p q) = (Poly.eval ρ p ^^ Poly.eval ρ q) := by
  induction p generalizing q with
  | nil => simp [pxor]
  | cons m p ih =>
    rw [pxor, eval_pxorAux ρ m _ p ih, Poly.eval_cons, Bool.xor_assoc]

/-! ### Balanced sums -/

/-- Combining adjacent pairs of a list with `f`. -/
def pairUp {β : Type*} (f : β → β → β) : List β → List β
  | p :: q :: rest => f p q :: pairUp f rest
  | l => l

/-- **A balanced sum**: the sum of a list under `f` with zero `z`, as a balanced tree (`n` rounds
of pairs, then from the right), so that a kernel reduction adds terms of similar sizes. -/
def treeSum {β : Type*} (f : β → β → β) (z : β) : ℕ → List β → β
  | 0, ps => ps.foldr f z
  | n + 1, ps => match ps with
    | [] => z
    | [p] => p
    | ps => treeSum f z n (pairUp f ps)

private theorem foldr_pairUp {β : Type*} (f : β → β → β) (ev : β → Bool)
    (hf : ∀ a b, ev (f a b) = (ev a ^^ ev b)) :
    ∀ ps, (pairUp f ps).foldr (fun p b => ev p ^^ b) false =
      ps.foldr (fun p b => ev p ^^ b) false
  | [] => rfl
  | [_] => rfl
  | p :: q :: rest => by
    simp only [pairUp, List.foldr_cons, hf]
    rw [foldr_pairUp f ev hf rest, Bool.xor_assoc]

/-- **A balanced sum has the value of the sum**, for a valuation `ev` turning `f` into `xor` and
`z` into `false`. -/
theorem eval_treeSum {β : Type*} (f : β → β → β) (z : β) (ev : β → Bool)
    (hf : ∀ a b, ev (f a b) = (ev a ^^ ev b)) (hz : ev z = false) :
    ∀ n ps, ev (treeSum f z n ps) = ps.foldr (fun p b => ev p ^^ b) false
  | 0, ps => by
    induction ps with
    | nil => exact hz
    | cons p ps ih =>
      simp only [treeSum, List.foldr_cons, hf] at ih ⊢
      rw [ih]
  | n + 1, [] => hz
  | n + 1, [p] => by simp [treeSum]
  | n + 1, p :: q :: rest => by
    simp only [treeSum]
    rw [eval_treeSum f z ev hf hz n, foldr_pairUp f ev hf]

/-- The value of the sum of a list of polynomials. -/
private def sumEval (ρ : ℕ → Bool) (ps : List Poly) : Bool :=
  ps.foldr (fun p b => Poly.eval ρ p ^^ b) false

private theorem eval_treeSum_pxor (ρ : ℕ → Bool) (n : ℕ) (ps : List Poly) :
    Poly.eval ρ (treeSum pxor zero n ps) = sumEval ρ ps :=
  eval_treeSum pxor zero (Poly.eval ρ) (eval_pxor ρ) (eval_zero ρ) n ps

/-- **The product of two polynomials**: the sum of the products of their monomials. -/
def pmul (p q : Poly) : Poly :=
  treeSum pxor zero 24 (p.flatMap fun m => q.map fun n => [mmul m n])

private theorem sumEval_map_append (ρ : ℕ → Bool) (m : Mono) (q : Poly) (l : List Poly) :
    sumEval ρ (q.map (fun n => [mmul m n]) ++ l) =
      ((Mono.eval ρ m && Poly.eval ρ q) ^^ sumEval ρ l) := by
  induction q with
  | nil => simp [sumEval]
  | cons n q ihq =>
    simp only [List.map_cons, List.cons_append, sumEval, List.foldr_cons, Poly.eval_cons,
      Poly.eval_nil, eval_mmul, Bool.xor_false] at ihq ⊢
    rw [ihq]
    cases Mono.eval ρ m <;> cases Mono.eval ρ n <;> simp

@[simp] theorem eval_pmul (ρ : ℕ → Bool) (p q : Poly) :
    Poly.eval ρ (pmul p q) = (Poly.eval ρ p && Poly.eval ρ q) := by
  unfold pmul
  rw [eval_treeSum_pxor]
  induction p with
  | nil => rfl
  | cons m p ih =>
    rw [List.flatMap_cons, sumEval_map_append, ih, Poly.eval_cons]
    cases Mono.eval ρ m <;> cases Poly.eval ρ p <;> cases Poly.eval ρ q <;> simp

/-- The complement. -/
def pnot (p : Poly) : Poly := pxor one p

/-- The disjunction: `p + q + p q`. -/
def por (p q : Poly) : Poly := pxor (pxor p q) (pmul p q)

@[simp] theorem eval_pnot (ρ : ℕ → Bool) (p : Poly) : Poly.eval ρ (pnot p) = !Poly.eval ρ p := by
  simp [pnot]

@[simp] theorem eval_por (ρ : ℕ → Bool) (p q : Poly) :
    Poly.eval ρ (por p q) = (Poly.eval ρ p || Poly.eval ρ q) := by
  simp only [por, eval_pxor, eval_pmul]
  cases Poly.eval ρ p <;> cases Poly.eval ρ q <;> rfl

/-! ### Substitution -/

/-- The monomial `m` with the polynomial `σ v` for each variable `v`. -/
def substM (σ : ℕ → Poly) (m : Mono) : Poly := m.foldr (fun v acc => pmul (σ v) acc) one

/-- **Substitution**: the polynomial `p` with the polynomial `σ v` for each variable `v`. -/
def subst (σ : ℕ → Poly) (p : Poly) : Poly := treeSum pxor zero 24 (p.map (substM σ))

private theorem eval_substM (ρ : ℕ → Bool) (σ : ℕ → Poly) (m : Mono) :
    Poly.eval ρ (substM σ m) = Mono.eval (fun v => Poly.eval ρ (σ v)) m := by
  induction m with
  | nil => simp [substM]
  | cons v m ih =>
    simp only [substM, List.foldr_cons, eval_pmul, Mono.eval_cons] at *
    rw [ih]

@[simp] theorem eval_subst (ρ : ℕ → Bool) (σ : ℕ → Poly) (p : Poly) :
    Poly.eval ρ (subst σ p) = Poly.eval (fun v => Poly.eval ρ (σ v)) p := by
  unfold subst
  rw [eval_treeSum_pxor]
  induction p with
  | nil => rfl
  | cons m p ih =>
    simp only [List.map_cons, sumEval, List.foldr_cons, Poly.eval_cons] at *
    rw [ih, eval_substM]

end Cslib.Digital.Anf

namespace Cslib.Digital.BoolExpr

open Cslib.Digital.Anf

/-- **The algebraic normal form of an expression.** -/
def toAnf : BoolExpr → Poly
  | var k => Anf.var k
  | const b => if b then one else zero
  | xor a b => pxor a.toAnf b.toAnf
  | and a b => pmul a.toAnf b.toAnf
  | not a => pnot a.toAnf

@[simp] theorem eval_toAnf (ρ : ℕ → Bool) (e : BoolExpr) : Poly.eval ρ e.toAnf = e.eval ρ := by
  induction e with
  | var k => simp [toAnf, eval]
  | const b => cases b <;> simp [toAnf, eval]
  | xor a b iha ihb => simp [toAnf, eval, iha, ihb]
  | and a b iha ihb => simp [toAnf, eval, iha, ihb]
  | not a iha => simp [toAnf, eval, iha]

/-- Products of equal sums cancel to the sum: the normal form of `(a + b)(a + b)` is `a + b`. -/
private example :
    (and (xor (var 0) (var 1)) (xor (var 0) (var 1))).toAnf = [[0], [1]] := by
  decide +kernel

/-- Two expressions with the same normal form have the same value: `∧` distributes over `⊕`. -/
private example (ρ : ℕ → Bool) :
    (and (xor (var 0) (var 1)) (var 2)).eval ρ =
      (xor (and (var 0) (var 2)) (and (var 1) (var 2))).eval ρ := by
  rw [← eval_toAnf, ← eval_toAnf,
    show (and (xor (var 0) (var 1)) (var 2)).toAnf =
      (xor (and (var 0) (var 2)) (and (var 1) (var 2))).toAnf by decide +kernel]

end Cslib.Digital.BoolExpr
