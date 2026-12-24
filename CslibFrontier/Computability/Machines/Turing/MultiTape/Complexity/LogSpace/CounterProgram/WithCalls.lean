/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram

/-!
# Counter programs with calls

Counter programs (`Turing.CounterProgram`) keep a constant number of counters. Here procedures over
the same registers and expressions (`Turing.CounterProgram.Expr`) also call each other, recursively,
so the number of stored registers grows with the depth of the calls. One machine runs every such
program (`Turing.CounterProgram.WithCalls.computableInSpace`). Composing procedures is a call
inside one program, so there is a single encoding of the call stack. A proof about a program does
not see that encoding: it bounds the encoded registers of each procedure, and a call charges those
of the caller.

Each procedure has its own local registers. A procedure starts with its arguments in its first
local registers and all other local registers zero. Its value is the content of local register `0`
when its body ends. As for counter programs, a register outside the list reads `0`. Global
registers are shared by all procedures: they are charged once, and calls do not save them.
Primitives (`Turing.CounterProgram.WithCalls.Prim`) are fixed functions of arguments and the input
word, computed without frames. Their space is stated for the words of an encoding of the inputs of
the program (`Turing.CounterProgram.WithCalls.Prim.InSpace`), so that a primitive may read a
structured input, such as a pair, without decoding arbitrary words.

The semantics is total. A call of a procedure that the program does not have runs the body
`skip`, so its value is its first argument, or `0` without arguments; a primitive that the program
does not have has value `0`.

## Main definitions

* `Turing.CounterProgram.WithCalls.Stmt`: statements: assignment, input read, access to the global
  registers, primitive, sequence, branch, loop and call.
* `Turing.CounterProgram.WithCalls.Prim`: primitives, and `Prim.InSpace`, their space on the words
  of an encoding.
* `Turing.CounterProgram.WithCalls`: a list of procedure bodies and a list of primitives.
* `Turing.CounterProgram.WithCalls.Runs`: the runs of a statement within widths and a budget.
* `Turing.CounterProgram.WithCalls.Returns`: the value of a procedure on arguments.

## Main results

* `Turing.CounterProgram.getD_write`, `Turing.CounterProgram.length_write`,
  `Turing.CounterProgram.write_write`: reading, the length of, and overwriting a written register.
* `Turing.CounterProgram.WithCalls.width_cons`: the width of registers, with the `simp` lemmas
  `width_nil` and `width_replicate_zero`.
* `Turing.CounterProgram.WithCalls.Runs.fits_start`,
  `Turing.CounterProgram.WithCalls.Runs.fits_end`: the width of the registers.
-/

public section

namespace Turing

namespace CounterProgram

/-- The registers `r` with `v` in register `i`, extended by zeros as needed. -/
@[expose] def write (r : List ℕ) : ℕ → ℕ → List ℕ
  | 0, v => v :: r.tail
  | i + 1, v => r.headD 0 :: write r.tail i v

theorem getD_write (r : List ℕ) (i v j : ℕ) :
    (write r i v).getD j 0 = if j = i then v else r.getD j 0 := by
  induction i generalizing r j with
  | zero => cases r <;> cases j <;> simp [write]
  | succ i ih =>
    cases r <;> cases j <;>
      simp only [write, List.headD, List.tail, List.getD_cons_zero, List.getD_cons_succ, ih,
        List.getD_nil] <;> simp

theorem getD_write_self (r : List ℕ) (i v : ℕ) : (write r i v).getD i 0 = v := by
  rw [getD_write]; simp

theorem length_write (r : List ℕ) (i v : ℕ) :
    (write r i v).length = max r.length (i + 1) := by
  induction i generalizing r with
  | zero => cases r <;> simp [write]
  | succ i ih => cases r <;> simp [write, ih]

/-- A write below the length keeps the length. -/
theorem length_write_of_lt {r : List ℕ} {i : ℕ} (h : i < r.length) (v : ℕ) :
    (write r i v).length = r.length := by
  rw [length_write]
  omega

/-- A write leaves the other registers unchanged. -/
theorem getD_write_ne {r : List ℕ} {i j v : ℕ} (h : j ≠ i) :
    (write r i v).getD j 0 = r.getD j 0 := by
  rw [getD_write, ite_eq_right_iff.mpr fun e => absurd e h]

/-- A property of all registers survives a write of a value with the property, if `0` has it. -/
theorem forall_mem_write {p : ℕ → Prop} {r : List ℕ} {i v : ℕ} (hr : ∀ u ∈ r, p u)
    (h0 : p 0) (hv : p v) : ∀ u ∈ write r i v, p u := by
  induction i generalizing r with
  | zero => cases r <;> simp_all [write]
  | succ i ih =>
    cases r with
    | nil => simpa [write] using ⟨h0, ih (r := []) (by simp)⟩
    | cons a r => simpa [write] using ⟨hr a List.mem_cons_self, ih fun u hu => hr u (by simp [hu])⟩

theorem write_write (r : List ℕ) (i a b : ℕ) : write (write r i a) i b = write r i b := by
  induction i generalizing r with
  | zero => cases r <;> rfl
  | succ i ih => cases r <;> simp [write, ih]

theorem write_comm (r : List ℕ) {i j : ℕ} (h : i ≠ j) (a b : ℕ) :
    write (write r i a) j b = write (write r j b) i a := by
  induction i generalizing r j with
  | zero =>
    cases j with
    | zero => exact absurd rfl h
    | succ j => cases r <;> simp [write]
  | succ i ih =>
    cases j with
    | zero => cases r <;> simp [write]
    | succ j => cases r <;> simp [write, ih (r := _) (fun e => h (by rw [e]))]

theorem write_getD_self {r : List ℕ} {i : ℕ} (h : i < r.length) : write r i (r.getD i 0) = r := by
  induction i generalizing r with
  | zero => cases r <;> simp_all [write]
  | succ i ih => cases r <;> simp_all [write]

/-- The value that a read stores for an input bit: `1` for `true`, `0` for `false` and `2` past
the end of the input. -/
@[expose] def readCode : Option Bool → ℕ
  | some true => 1
  | some false => 0
  | none => 2

namespace WithCalls

/-- Statements of counter programs with calls. Tests compare two expressions, which read the
local registers. -/
inductive Stmt where
  | skip
  /-- Store the value of an expression in a local register. -/
  | assign (i : ℕ) (e : Expr)
  /-- Store in local register `i` the code of the input bit at the position given by `e`
  (`Turing.CounterProgram.readCode`). -/
  | read (i : ℕ) (e : Expr)
  /-- Copy global register `j` to local register `i`. -/
  | load (i j : ℕ)
  /-- Store the value of an expression in global register `j`. -/
  | store (j : ℕ) (e : Expr)
  /-- Store in local register `i` the value of primitive `k` on the values of the arguments and
  the input word. -/
  | prim (i k : ℕ) (args : List Expr)
  | seq (s t : Stmt)
  /-- Run `s` if the value of `a` is less than that of `b`, and `t` otherwise. -/
  | ite (a b : Expr) (s t : Stmt)
  /-- Repeat the body while the value of `a` is less than that of `b`. -/
  | loop (a b : Expr) (s : Stmt)
  /-- Store in local register `i` the value of procedure `p` on the values of the arguments. If
  the program has no procedure `p`, its body is `skip` (`Turing.CounterProgram.WithCalls.body`),
  and the value is the first argument, or `0` without arguments. -/
  | call (i p : ℕ) (args : List Expr)
  deriving Inhabited, DecidableEq

/-- A primitive: a function of arguments and the input word. It pushes no frames. Its space is a
property relative to the encoding of the inputs of a program
(`Turing.CounterProgram.WithCalls.Prim.InSpace`). -/
structure Prim where
  /-- The function. -/
  f : List ℕ × List Bool → ℕ

/-- The primitive with value `0`. -/
@[expose] def Prim.zero : Prim := ⟨fun _ => 0⟩

open MultiTapeTM in
/-- The primitive `q` is computed on the words of the encoding `encA`, in space linear in the
arguments and logarithmic in the length of the word. -/
@[expose] def Prim.InSpace {α : Type} (q : Prim) (encA : α ↪ List Bool) : Prop :=
  ComputableInSpaceWithOutput (fun z : List ℕ × α => q.f (z.1, encA z.2))
      (encProd (encList encNat) encA)
    encNat fun z => (encList encNat z.1).length + Nat.log2 (encA z.2).length

/-- The primitive with the value `g (args, a)` on the arguments `args` and the word of `a` under
`encA`, and `0` on words outside the encoding. -/
@[expose] noncomputable def Prim.ofEnc {α : Type} (encA : α ↪ List Bool) (g : List ℕ × α → ℕ) :
    Prim :=
  ⟨fun z => Function.extend encA (fun a => g (z.1, a)) 0 z.2⟩

@[simp] theorem Prim.ofEnc_f {α : Type} (encA : α ↪ List Bool) (g : List ℕ × α → ℕ)
    (args : List ℕ) (a : α) : (Prim.ofEnc encA g).f (args, encA a) = g (args, a) :=
  encA.injective.extend_apply (fun a => g (args, a)) 0 a

open MultiTapeTM in
/-- A function of the arguments and the input, computed in space linear in the arguments and
logarithmic in the length of the input, is a primitive for its encoding. -/
theorem Prim.inSpace_ofEnc {α : Type} {encA : α ↪ List Bool} {g : List ℕ × α → ℕ}
    (hg : ComputableInSpaceWithOutput g (encProd (encList encNat) encA) encNat
      fun z => (encList encNat z.1).length + Nat.log2 (encA z.2).length) :
    (Prim.ofEnc encA g).InSpace encA := by
  unfold Prim.InSpace
  simpa only [Prim.ofEnc_f] using hg

end WithCalls

end CounterProgram

/-- A counter program with calls: the bodies of its procedures, by number, and its primitives. -/
structure CounterProgram.WithCalls where
  /-- The bodies of the procedures. -/
  procs : List CounterProgram.WithCalls.Stmt
  /-- The primitives. -/
  prims : List CounterProgram.WithCalls.Prim := []

namespace CounterProgram.WithCalls

open MultiTapeTM

/-- The body of procedure `p`; it is `skip` if there is no such procedure, so that a call of it
returns its first argument. -/
@[expose] def body (P : WithCalls) (p : ℕ) : Stmt := P.procs.getD p .skip

/-- Primitive `k`; it has value `0` if there is no such primitive. -/
@[expose] def prim (P : WithCalls) (k : ℕ) : Prim := P.prims.getD k .zero

/-- The encoded length of registers. -/
@[expose] def width (r : List ℕ) : ℕ := (encList encNat r).length

/-! ### The width of registers -/

@[simp] theorem width_nil : width [] = 0 := rfl

@[simp] theorem width_cons (a : ℕ) (r : List ℕ) :
    width (a :: r) = 2 * (encNat a).length + 1 + width r := by
  simp only [width, Cslib.Encoding.length_encList, List.map_cons, List.sum_cons,
    List.length_cons]
  ring

@[simp] theorem width_replicate_zero (k : ℕ) : width (List.replicate k 0) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, width_cons, ih]; simp; omega

/-- The global registers `x.1` have width at most `G` and the local registers `x.2` width at
most `W`. -/
abbrev Fits (W G : ℕ) (x : List ℕ × List ℕ) : Prop := width x.1 ≤ G ∧ width x.2 ≤ W

/-- `P.Runs w W G s (g, r) n (g', r')`: on the input word `w`, the statement `s` takes the global
registers `g` and the local registers `r` to `g'` and `r'`. Whenever a statement starts or ends,
the global registers have width at most `G` and the local ones width at most `W`
(`Turing.CounterProgram.WithCalls.Fits`). The local registers that wait at calls nested in `s`
cost at most `n`: a call charges the width of the caller's local registers plus one to the budget
of the callee. Calls share the global registers and do not save them. -/
inductive Runs (P : WithCalls) (w : List Bool) (W G : ℕ) :
    Stmt → List ℕ × List ℕ → ℕ → List ℕ × List ℕ → Prop
  | skip {x : List ℕ × List ℕ} {n : ℕ} : Fits W G x → Runs P w W G .skip x n x
  | assign {i : ℕ} {e : Expr} {g r : List ℕ} {n : ℕ} :
    Fits W G (g, r) → Fits W G (g, write r i (e.eval r)) →
    Runs P w W G (.assign i e) (g, r) n (g, write r i (e.eval r))
  | read {i : ℕ} {e : Expr} {g r : List ℕ} {n : ℕ} :
    Fits W G (g, r) → Fits W G (g, write r i (readCode w[e.eval r]?)) →
    Runs P w W G (.read i e) (g, r) n (g, write r i (readCode w[e.eval r]?))
  | load {i j : ℕ} {g r : List ℕ} {n : ℕ} :
    Fits W G (g, r) → Fits W G (g, write r i (g.getD j 0)) →
    Runs P w W G (.load i j) (g, r) n (g, write r i (g.getD j 0))
  | store {j : ℕ} {e : Expr} {g r : List ℕ} {n : ℕ} :
    Fits W G (g, r) → Fits W G (write g j (e.eval r), r) →
    Runs P w W G (.store j e) (g, r) n (write g j (e.eval r), r)
  | prim {i k : ℕ} {args : List Expr} {g r : List ℕ} {n : ℕ} :
    Fits W G (g, r) → Fits W G (g, write r i ((P.prim k).f (args.map (·.eval r), w))) →
    Runs P w W G (.prim i k args) (g, r) n (g, write r i ((P.prim k).f (args.map (·.eval r), w)))
  | seq {s t : Stmt} {x x₁ x₂ : List ℕ × List ℕ} {n : ℕ} :
    Runs P w W G s x n x₁ → Runs P w W G t x₁ n x₂ → Runs P w W G (.seq s t) x n x₂
  | ite_lt {a b : Expr} {s t : Stmt} {x x' : List ℕ × List ℕ} {n : ℕ} :
    a.eval x.2 < b.eval x.2 → Runs P w W G s x n x' → Runs P w W G (.ite a b s t) x n x'
  | ite_ge {a b : Expr} {s t : Stmt} {x x' : List ℕ × List ℕ} {n : ℕ} :
    b.eval x.2 ≤ a.eval x.2 → Runs P w W G t x n x' → Runs P w W G (.ite a b s t) x n x'
  | loop_ge {a b : Expr} {s : Stmt} {x : List ℕ × List ℕ} {n : ℕ} :
    Fits W G x → b.eval x.2 ≤ a.eval x.2 → Runs P w W G (.loop a b s) x n x
  | loop_lt {a b : Expr} {s : Stmt} {x x₁ x₂ : List ℕ × List ℕ} {n : ℕ} :
    a.eval x.2 < b.eval x.2 → Runs P w W G s x n x₁ → Runs P w W G (.loop a b s) x₁ n x₂ →
    Runs P w W G (.loop a b s) x n x₂
  | call {i p : ℕ} {args : List Expr} {g r g' r' : List ℕ} {n n₁ : ℕ} :
    Fits W G (g, r) → Runs P w W G (P.body p) (g, args.map (·.eval r)) n₁ (g', r') →
    Fits W G (g', write r i (r'.getD 0 0)) → width r + 1 + n₁ ≤ n →
    Runs P w W G (.call i p args) (g, r) n (g', write r i (r'.getD 0 0))

namespace Runs

variable {P : WithCalls} {w : List Bool} {W G : ℕ} {s : Stmt} {x x' : List ℕ × List ℕ} {n : ℕ}

/-- The registers fit when a statement starts. -/
theorem fits_start (h : P.Runs w W G s x n x') : Fits W G x := by
  induction h <;> assumption

/-- The registers fit when a statement ends. -/
theorem fits_end (h : P.Runs w W G s x n x') : Fits W G x' := by
  induction h <;> assumption

/-- A larger budget. -/
theorem mono {n' : ℕ} (h : P.Runs w W G s x n x') (hn : n ≤ n') : P.Runs w W G s x n' x' := by
  induction h generalizing n' with
  | skip hx => exact .skip hx
  | assign hx hx' => exact .assign hx hx'
  | read hx hx' => exact .read hx hx'
  | load hx hx' => exact .load hx hx'
  | store hx hx' => exact .store hx hx'
  | prim hx hx' => exact .prim hx hx'
  | seq _ _ ih₁ ih₂ => exact .seq (ih₁ hn) (ih₂ hn)
  | ite_lt hc _ ih => exact .ite_lt hc (ih hn)
  | ite_ge hc _ ih => exact .ite_ge hc (ih hn)
  | loop_ge hx hc => exact .loop_ge hx hc
  | loop_lt hc _ _ ih₁ ih₂ => exact .loop_lt hc (ih₁ hn) (ih₂ hn)
  | call hx hbody hx' hc _ => exact .call hx hbody hx' (hc.trans hn)

/-- **Runs are deterministic**: two runs of a statement from the same registers end with the same
registers, whatever their budgets. -/
theorem det {n' : ℕ} {x'' : List ℕ × List ℕ} (h : P.Runs w W G s x n x')
    (h' : P.Runs w W G s x n' x'') : x' = x'' := by
  induction h generalizing n' x'' with
  | skip => cases h'; rfl
  | assign => cases h'; rfl
  | read => cases h'; rfl
  | load => cases h'; rfl
  | store => cases h'; rfl
  | prim => cases h'; rfl
  | seq _ _ ih₁ ih₂ =>
    cases h' with
    | seq h₁ h₂ => exact ih₂ ((ih₁ h₁) ▸ h₂)
  | ite_lt hc _ ih =>
    cases h' with
    | ite_lt _ h => exact ih h
    | ite_ge hc' => omega
  | ite_ge hc _ ih =>
    cases h' with
    | ite_lt hc' => omega
    | ite_ge _ h => exact ih h
  | loop_ge _ hc =>
    cases h' with
    | loop_ge => rfl
    | loop_lt hc' => omega
  | loop_lt hc _ _ ih₁ ih₂ =>
    cases h' with
    | loop_ge _ hc' => omega
    | loop_lt _ h₁ h₂ => exact ih₂ ((ih₁ h₁) ▸ h₂)
  | call _ _ _ _ ih =>
    cases h' with
    | call _ h _ _ => cases ih h; rfl

end Runs

/-- `P.Returns w W G p g args n v`: on the input word `w`, procedure `p` returns `v`, in its local
register `0`, from the global registers `g` and the arguments `args`, within widths `W` and `G`
and budget `n`. -/
@[expose] def Returns (P : WithCalls) (w : List Bool) (W G p : ℕ) (g args : List ℕ) (n v : ℕ) :
    Prop :=
  ∃ x, P.Runs w W G (P.body p) (g, args) n x ∧ x.2.getD 0 0 = v

end CounterProgram.WithCalls

end Turing
