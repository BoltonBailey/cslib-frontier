/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorDigits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Globals
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Decoding a descriptor into global registers

The leaf of the increment sum of a group asks the contribution of the descriptor whose number is
in a global register (`Desc.ofNat`). The procedures that answer it read the fields of the
descriptor and the coefficient of its term from global registers. `decodeBody` computes them from
the number of the descriptor and the parameters of the row, and `clearBody` sets them back to
zero; together with `Turing.CounterProgram.WithCalls.Digits.setBody` they set the fields around
the procedures of the contribution.

Besides the fields of the descriptor, the decoding writes its exponent, the steps of its word,
the numerator and the denominator of its coefficient (`Desc.scaleNum`, `Desc.scaleDen`), the flag
of a negative term (`Desc.negativeTerm`), the flags of the exact, the product and the copy kinds,
the symbols of a copy kind with the flag of a copy other than the primary one, and the place of
the digit of an exact line. The sides `sideData` and the powers of two in the coefficient are
computed by iterations, whose lengths are the exponents.

## Main definitions

* `DecodeIdx`: the global registers of the inputs and of the fields.
* `DecodeIdx.fields`: the fields of a descriptor, and `DecodeIdx.decoded`: the global registers
  with them written.
* `decodeBody`, `clearBody`: the bodies. Both load global registers, run a statement and store
  fields; the decoding computes the fields in local registers with straight-line assignments and
  five counted iterations.

## Main results

* `decodeBody_setGlobals`, `clearBody_setGlobals`: the decoding writes the fields and the clearing
  restores the global registers.
* `getD_decoded`: the fields in the decoded global registers.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Digits
open Turing.MultiTapeTM

attribute [-simp] List.getD_eq_getElem?_getD
attribute [local simp] List.getD_cons_zero List.getD_cons_succ

/-- Whether a kind is a copy. -/
@[expose] def DescKind.isCopy {S : Type} : DescKind S → Bool
  | .copy _ _ => true
  | _ => false

/-- The symbols of a copy kind, and zeros for the other kinds. -/
@[expose] def DescKind.copySymbols {m : ℕ} : DescKind (Fin (m + 1)) → ℕ × ℕ
  | .copy i j => (i, j)
  | _ => (0, 0)

/-- The number of a kind. -/
theorem kindEquiv_val {m : ℕ} (κ : DescKind (Fin (m + 1))) :
    (kindEquiv m κ).val = match κ with
      | .prep => 0
      | .direct => 1
      | .product => 2
      | .neg => 3
      | .exact => 4
      | .copy i j => 5 + (j.val + (m + 1) * i.val) := by
  cases κ <;> rfl

/-- The global registers of the decoding of a descriptor: those of the inputs, which are the
number of the descriptor and the parameters of the row, and those of the fields that the
decoding writes. -/
structure DecodeIdx where
  /-- The number of the descriptor. -/
  idx : ℕ
  /-- The number `N` of ports. -/
  ports : ℕ
  /-- The slack `d` of the group. -/
  slack : ℕ
  /-- The exponent `a` of the task. -/
  task : ℕ
  /-- The prime `P`. -/
  prime : ℕ
  /-- The budget `M`. -/
  budget : ℕ
  /-- The steps of the walks per unit of slack. -/
  walk : ℕ
  /-- The bits `ζBits` of the walk parameter. -/
  zeta : ℕ
  /-- The margin of the clamp exponent. -/
  margin : ℕ
  /-- The exponent `c` of the port unit. -/
  unit : ℕ
  /-- The sign bit. -/
  sign : ℕ
  /-- The number of the kind (`kindEquiv`). -/
  kind : ℕ
  /-- The offset. -/
  offset : ℕ
  /-- The number of the difference. -/
  diff : ℕ
  /-- The first port. -/
  left : ℕ
  /-- The second port. -/
  right : ℕ
  /-- The number of the word. -/
  word : ℕ
  /-- The exponent of the line (`Desc.exponent`). -/
  exponent : ℕ
  /-- The steps of the word (`Desc.steps`). -/
  steps : ℕ
  /-- The numerator of the coefficient (`Desc.scaleNum`). -/
  num : ℕ
  /-- The denominator of the coefficient (`Desc.scaleDen`). -/
  den : ℕ
  /-- The flag of a negative term (`Desc.negativeTerm`). -/
  neg : ℕ
  /-- The flag of the exact kind. -/
  exact : ℕ
  /-- The flag of the product kind. -/
  product : ℕ
  /-- The flag of the copy kinds. -/
  copy : ℕ
  /-- The first symbol of a copy kind. -/
  first : ℕ
  /-- The second symbol of a copy kind. -/
  second : ℕ
  /-- The flag of a copy other than the primary one. -/
  rest : ℕ
  /-- The place of the digit of an exact line. -/
  place : ℕ

namespace DecodeIdx

variable (R : DecodeIdx)

/-- The global registers of the inputs, in the order of the local registers of `decodeBody`. -/
@[expose] def inputs : List ℕ :=
  [R.idx, R.ports, R.slack, R.task, R.prime, R.budget, R.walk, R.zeta, R.margin, R.unit]

/-- The global registers of the fields. -/
@[expose] def outputs : List ℕ :=
  [R.sign, R.kind, R.offset, R.diff, R.left, R.right, R.word, R.exponent, R.steps, R.num, R.den,
    R.neg, R.exact, R.product, R.copy, R.first, R.second, R.rest, R.place]

/-- The fields of a descriptor of a group of slack `d` of a task of exponent `a`, with their
global registers. -/
@[expose] def fields {m : ℕ} (D : Desc m) (P a M walk ζBits margin c d : ℕ) : List (ℕ × ℕ) :=
  [(R.sign, if D.sign then 1 else 0), (R.kind, (kindEquiv m D.kind).val), (R.offset, D.offset),
    (R.diff, D.diff), (R.left, D.left), (R.right, D.right), (R.word, D.word),
    (R.exponent, D.exponent a d), (R.steps, D.steps walk a M d), (R.num, D.scaleNum P a d),
    (R.den, D.scaleDen ζBits margin P a walk M d),
    (R.neg, if D.negativeTerm a d then 1 else 0), (R.exact, if D.kind = .exact then 1 else 0),
    (R.product, if D.kind = .product then 1 else 0), (R.copy, if D.kind.isCopy then 1 else 0),
    (R.first, D.kind.copySymbols.1), (R.second, D.kind.copySymbols.2),
    (R.rest, if D.kind.copySymbols.1 = 0 then 0 else 1),
    (R.place, if D.exponent a d = 0 then c else c - 3)]

/-- The descriptor whose number is in the global registers. -/
@[expose] def desc (m : ℕ) (g : List ℕ) : Desc m :=
  Desc.ofNat m (g.getD R.ports 0) (g.getD R.slack 0) (g.getD R.idx 0)

/-- The fields of the descriptor of the global registers. -/
@[expose] def fieldsAt (m : ℕ) (g : List ℕ) : List (ℕ × ℕ) :=
  R.fields (R.desc m g) (g.getD R.prime 0) (g.getD R.task 0) (g.getD R.budget 0)
    (g.getD R.walk 0) (g.getD R.zeta 0) (g.getD R.margin 0) (g.getD R.unit 0) (g.getD R.slack 0)

/-- The global registers with the fields of their descriptor written. -/
@[expose] def decoded (m : ℕ) (g : List ℕ) : List ℕ := writes g (R.fieldsAt m g)

private theorem map_fst_fields {m : ℕ} (D : Desc m) (P a M walk ζBits margin c d : ℕ) :
    (R.fields D P a M walk ζBits margin c d).map Prod.fst = R.outputs := rfl

/-- **The fields in the decoded global registers**, if the registers of the fields are
distinct. -/
theorem getD_decoded {m : ℕ} {g : List ℕ} {o v : ℕ} (hnd : R.outputs.Nodup)
    (h : (o, v) ∈ R.fieldsAt m g) : (R.decoded m g).getD o 0 = v :=
  getD_writes_of_mem (by rwa [fieldsAt, map_fst_fields]) h

end DecodeIdx

/-! ### The bodies -/

/-- The fields as expressions of the local registers of `decodeBody`: `0`–`9` hold the inputs,
`10` the number of the kind, `11` the number of the descriptor without the sign and the kind,
`12` the exponent, `13` the steps, `14` the exponent of the clamp unit of the walk, `15` and `16`
the sides at the exponents `a` and `max a k`, and `17`–`19` the powers of two of the
coefficient. -/
private def decodeStores (m : ℕ) (R : DecodeIdx) : List (ℕ × Expr) :=
  let d2 : Expr := .mul (.const 2) (.reg 2)
  let c₃ : Expr := .div (.reg 11) d2
  let c₄ : Expr := .div c₃ (.reg 2)
  let c₅ : Expr := .div c₄ (.reg 1)
  let prep : Expr := .sub (.const 1) (.reg 10)
  let eqK (q : ℕ) : Expr :=
    .sub (.const 1) (.add (.sub (.reg 10) (.const q)) (.sub (.const q) (.reg 10)))
  let cpy : Expr := .sub (.const 1) (.sub (.const 5) (.reg 10))
  let sgn : Expr := .mod (.reg 0) (.const 2)
  [(R.sign, sgn), (R.kind, .reg 10), (R.offset, .mod (.reg 11) d2), (R.diff, .mod c₃ (.reg 2)),
    (R.left, .mod c₄ (.reg 1)), (R.right, .mod c₅ (.reg 1)), (R.word, .div c₅ (.reg 1)),
    (R.exponent, .reg 12), (R.steps, .reg 13),
    (R.num, .add prep (.mul (.sub (.const 1) prep) (.mul (.pow (.reg 15) 4) (.reg 17)))),
    (R.den, .add (.mul prep (.reg 19))
      (.mul (.sub (.const 1) prep) (.mul (.pow (.reg 16) 4) (.reg 18)))),
    (R.neg, .sub (.const 1) (.add (.sub sgn (eqK 3)) (.sub (eqK 3) sgn))),
    (R.exact, eqK 4), (R.product, eqK 2), (R.copy, cpy),
    (R.first, .mul cpy (.div (.sub (.reg 10) (.const 5)) (.const (m + 1)))),
    (R.second, .mul cpy (.mod (.sub (.reg 10) (.const 5)) (.const (m + 1)))),
    (R.rest, .sub (.const 1) (.sub (.const 1)
      (.mul cpy (.div (.sub (.reg 10) (.const 5)) (.const (m + 1)))))),
    (R.place, .add (.mul (.sub (.const 1) (.reg 12)) (.reg 9))
      (.mul (.sub (.const 1) (.sub (.const 1) (.reg 12))) (.sub (.reg 9) (.const 3))))]

/-- **The head of the decoding** with the symbols `0, …, m`, after the inputs are loaded: compute
the number of the kind, the number of the descriptor without the sign and the kind, the exponent,
the steps and the exponent of the clamp unit into local registers `10`–`14`. Local register `20`
is created for the counter of the iterations. -/
private def decodeHead (m : ℕ) : Stmt :=
  let K : Expr := .const (kindCount m)
  let c₁ : Expr := .div (.reg 0) (.const 2)
  let k : Expr := .reg 12
  .seq (.assign 20 (.const 0)) <|
  .seq (.assign 10 (.mod c₁ K)) <| .seq (.assign 11 (.div c₁ K)) <|
  .seq (.assign 12 (.sub (.add (.reg 3) (.mod (.reg 11) (.mul (.const 2) (.reg 2)))) (.reg 2))) <|
  .seq (.assign 13 (
    let h : Expr := .mul (.const 4) (.add (.sub (.reg 3) k) (.sub k (.reg 3)))
    let cut : Expr := .mul (.const 2) (.add (.const 1) h)
    let last : Expr := .sub (.reg 5) (.add (.reg 2) (.sub cut (.reg 2)))
    let dif : Expr := .mod (.div (.reg 11) (.mul (.const 2) (.reg 2))) (.reg 2)
    .mul (.const 2) (.mul (.reg 6) (.sub (.reg 5) (.add (.sub (.sub last (.const 1)) dif)
      (.const 1)))))) <|
  .assign 14 (.add (.add (.add (.const 4) (.reg 8)) (.mul (.const 3) (.reg 2)))
    (.mul (.const 8) (.reg 13)))

/-- Start local register `i` at the value of `e` and update it by `f` as many times as the value
of `b`, counting in local register `20`. -/
private def initIter (i : ℕ) (e b f : Expr) : Stmt :=
  .seq (.assign i e) (iterStmt i 20 b f)

/-- **The iterations of the decoding**: the sides at the exponents `a` and `max a k` into local
registers `15` and `16`, and the powers of two of the coefficient into `17`–`19`, counted by
register `20`. -/
private def decodeIters : Stmt :=
  let k : Expr := .reg 12
  let half (i : ℕ) : Expr := .div (.add (.reg i) (.const 1)) (.const 2)
  let dbl (i : ℕ) : Expr := .mul (.reg i) (.const 2)
  .seq (initIter 15 (.reg 4) (.reg 3) (half 15)) <|
  .seq (initIter 16 (.reg 4) (.add (.reg 3) (.sub k (.reg 3))) (half 16)) <|
  .seq (initIter 17 (.const 1) (.mul (.const 4) (.sub (.reg 3) k)) (dbl 17)) <|
  .seq (initIter 18 (.const 1) (.add (.reg 14) (.mul (.const 4) (.sub k (.reg 3)))) (dbl 18)) <|
  initIter 19 (.const 1) (.add (.reg 14) (.reg 7)) (dbl 19)

/-- Load the global registers `ins` into the local registers, run `mid`, store the expressions of
`l` over the local registers into global registers, and answer `0`. -/
private def loadRunStore (ins : List ℕ) (mid : Stmt) (l : List (ℕ × Expr)) : Stmt :=
  .seq (loadsStmt 0 ins) <| .seq mid <| .seq (storesStmt l) (.assign 0 (.const 0))

/-- **The decoding of a descriptor** with the symbols `0, …, m`: load the inputs, run the head and
the iterations, and store the fields. -/
def decodeBody (m : ℕ) (R : DecodeIdx) : Stmt :=
  loadRunStore R.inputs (.seq (decodeHead m) decodeIters) (decodeStores m R)

/-- Set the fields back to zero. -/
def clearBody (R : DecodeIdx) : Stmt :=
  loadRunStore [] .skip (R.outputs.map fun o => (o, .const 0))

/-! ### The values of the expressions -/

/-- The kind flags and symbols, from the number `kn` of the kind of a descriptor. -/
private theorem kind_values {m : ℕ} (D : Desc m) (a d S p X Y kn s : ℕ)
    (hkn : (kindEquiv m D.kind).val = kn) (hs : (if D.sign then 1 else 0) = s) :
    let e₃ := 1 - ((kn - 3) + (3 - kn))
    let cpy := 1 - (5 - kn)
    (1 - kn) + (1 - (1 - kn)) * (S ^ 4 * p) = (if (D.line a d).isNone then 1 else S ^ 4 * p) ∧
    (1 - kn) * X + (1 - (1 - kn)) * Y = (if (D.line a d).isNone then X else Y) ∧
    1 - ((s - e₃) + (e₃ - s)) = (if D.negativeTerm a d then 1 else 0) ∧
    1 - ((kn - 4) + (4 - kn)) = (if D.kind = .exact then 1 else 0) ∧
    1 - ((kn - 2) + (2 - kn)) = (if D.kind = .product then 1 else 0) ∧
    cpy = (if D.kind.isCopy then 1 else 0) ∧
    cpy * ((kn - 5) / (m + 1)) = D.kind.copySymbols.1 ∧
    cpy * ((kn - 5) % (m + 1)) = D.kind.copySymbols.2 := by
  intro e₃ cpy
  subst hkn hs
  obtain ⟨sign, κ, offset, diff, left, right, word⟩ := D
  simp only [e₃, cpy, kindEquiv_val, Desc.negativeTerm, Desc.line]
  cases κ with
  | copy i j =>
    have hj := j.isLt
    have hK : 5 ≤ 5 + (j.val + (m + 1) * i.val) := by omega
    generalize hK' : 5 + (j.val + (m + 1) * i.val) = K at hK
    simp only [DescKind.line, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      DescKind.isCopy, DescKind.copySymbols, reduceCtorEq]
    simp (disch := omega) only [Nat.sub_eq_zero_of_le, Nat.sub_zero, zero_mul, zero_add,
      one_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try first | trivial | (cases sign <;> simp; done)
    · rw [show 5 + (j.val + (m + 1) * i.val) - 5 = j.val + (m + 1) * i.val by omega,
        Nat.add_mul_div_left _ _ (Nat.succ_pos m), Nat.div_eq_of_lt hj, zero_add]
    · rw [show 5 + (j.val + (m + 1) * i.val) - 5 = j.val + (m + 1) * i.val by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  | _ => cases sign <;> simp [DescKind.line, DescKind.isCopy, DescKind.copySymbols]

/-- The local registers at the end of `decodeBody`: the inputs, the number of the kind and the
offset, the exponent and the steps of the descriptor, and the derived values that the stores
read. -/
private def decodeLocals (m : ℕ) (i N d a P M l ζ mg c : ℕ) : List ℕ :=
  let D := Desc.ofNat m N d i
  let k := D.exponent a d
  let u := 4 + mg + 3 * d + 8 * D.steps l a M d
  [i, N, d, a, P, M, l, ζ, mg, c, (i / 2) % kindCount m, (i / 2) / kindCount m, k,
    D.steps l a M d, u, sideData P a, sideData P (max a k), 2 ^ (4 * (a - k)),
    2 ^ (u + 4 * (k - a)), 2 ^ (u + ζ), u + ζ]

/-- The local registers at the end of `decodeBody`, from the global registers `g`. -/
private def decodeLocalsAt (m : ℕ) (R : DecodeIdx) (g : List ℕ) : List ℕ :=
  decodeLocals m (g.getD R.idx 0) (g.getD R.ports 0) (g.getD R.slack 0) (g.getD R.task 0)
    (g.getD R.prime 0) (g.getD R.budget 0) (g.getD R.walk 0) (g.getD R.zeta 0)
    (g.getD R.margin 0) (g.getD R.unit 0)

/-- **The stores of `decodeBody` write the fields** of the descriptor of the number `i`, when
they are evaluated at the local registers that the head and the iterations of `decodeBody`
leave. -/
private theorem decodeStores_eval (m : ℕ) (R : DecodeIdx) (i N d a P M l ζ mg c : ℕ) :
    (decodeStores m R).map (fun q => (q.1, q.2.eval (decodeLocals m i N d a P M l ζ mg c))) =
      R.fields (Desc.ofNat m N d i) P a M l ζ mg c d := by
  have hkn : (kindEquiv m (Desc.ofNat m N d i).kind).val = (i / 2) % kindCount m := by
    simp [Desc.ofNat]
  have hs : (if (Desc.ofNat m N d i).sign then 1 else 0) = i % 2 := by
    simp only [Desc.ofNat, decide_eq_true_eq]
    split <;> omega
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := kind_values (Desc.ofNat m N d i) a d
    (sideData P a) (2 ^ (4 * (a - (Desc.ofNat m N d i).exponent a d)))
    (2 ^ (4 + mg + 3 * d + 8 * (Desc.ofNat m N d i).steps l a M d + ζ))
    (sideData P (max a ((Desc.ofNat m N d i).exponent a d)) ^ 4 *
      2 ^ (4 + mg + 3 * d + 8 * (Desc.ofNat m N d i).steps l a M d +
        4 * ((Desc.ofNat m N d i).exponent a d - a))) _ _ hkn hs
  simp only [decodeStores, decodeLocals, List.map_cons, List.map_nil, DecodeIdx.fields,
    Expr.eval_add, Expr.eval_sub, Expr.eval_mul, Expr.eval_div, Expr.eval_mod, Expr.eval_const,
    Expr.eval_reg, Expr.eval_pow, List.getD_cons_zero, List.getD_cons_succ, hs, hkn,
    List.cons.injEq, Prod.mk.injEq, true_and, and_true]
  and_intros
  all_goals first | rfl | assumption |
    (rw [h₇]; split <;> omega) | (split <;> omega) |
    (split <;> [simp_all; simp (disch := omega) only [Nat.sub_eq_zero_of_le, Nat.sub_zero,
      zero_mul, one_mul, zero_add]])

/-- The expression of the steps in `decodeBody` computes `Desc.steps`. -/
private theorem steps_eval {m : ℕ} (D : Desc m) (d a M l c₂ : ℕ) (hd : D.diff = c₂ / (2 * d) % d) :
    2 * (l * (M - ((M - (d + (2 * (1 + 4 * ((a - D.exponent a d) + (D.exponent a d - a))) - d))
      - 1 - c₂ / (2 * d) % d) + 1))) = D.steps l a M d := by
  simp only [Desc.steps, Cslib.LogSpaceEstimation.slackSteps, Cslib.LogSpaceEstimation.slackBudget,
    Cslib.LogSpaceEstimation.lastBudget, Cslib.LogSpaceEstimation.scaleCutoff, lineOffset, hd]
  congr 2
  omega


/-- Doubling iterated from `1`. -/
private theorem iterate_double (n : ℕ) : (fun x => x * 2)^[n] 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ]

namespace DecodeIdx

variable (R : DecodeIdx)

/-- The values that the decoding computes from the global registers `g` are at most `V`: the
powers of two of the coefficient and the fields, among them the exponent of the line. -/
@[expose] def Bounded (m V : ℕ) (g : List ℕ) : Prop :=
  let D := R.desc m g
  let a := g.getD R.task 0
  let d := g.getD R.slack 0
  let k := D.exponent a d
  let u := 4 + g.getD R.margin 0 + 3 * d + 8 * D.steps (g.getD R.walk 0) a (g.getD R.budget 0) d
  2 ^ (4 * (a - k)) ≤ V ∧ 2 ^ (u + 4 * (k - a)) ≤ V ∧ 2 ^ (u + g.getD R.zeta 0) ≤ V ∧
    ∀ q ∈ R.fieldsAt m g, q.2 ≤ V

end DecodeIdx

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-- An assignment of a value at most `V` to one of the first `21` local registers, at global
registers `g` at which local registers of length at most `21` and values at most `V` fit. -/
private theorem runs_assignV {V n s x : ℕ} {e : Expr} {g r : List ℕ}
    (hF : ∀ r : List ℕ, r.length ≤ 21 → (∀ v ∈ r, v ≤ V) → Fits W G (g, r))
    (hr : r.length ≤ 21) (hrV : ∀ v ∈ r, v ≤ V) (hs : s < 21) (he : e.eval r = x) (hx : x ≤ V) :
    P.Runs w W G (.assign s e) (g, r) n (g, write r s x) :=
  runs_assign_eq (hF r hr hrV) (hF _ (by rw [length_write]; omega)
    (forall_mem_write hrV (Nat.zero_le _) hx)) (by rw [he])

/-- **An initialized iteration** (`initIter`) of the update `φ` of local register `i < 20`, from
the value `x₀` of `e`, as many times as the value `m` of `b`, if the counter and the iterates stay
at most `V`. -/
private theorem runs_initIter {V n i x₀ m : ℕ} {e b f : Expr} {φ : ℕ → ℕ} {g r : List ℕ}
    (hF : ∀ r : List ℕ, r.length ≤ 21 → (∀ v ∈ r, v ≤ V) → Fits W G (g, r))
    (hr : r.length ≤ 21) (hrV : ∀ v ∈ r, v ≤ V) (hi : i < 20) (he : e.eval r = x₀)
    (hb : ∀ k x, b.eval (write (write (write r i x₀) 20 k) i x) = m)
    (hf : ∀ k x, f.eval (write (write (write r i x₀) 20 k) i x) = φ x) (hm : m ≤ V)
    (hφ : ∀ k ≤ m, φ^[k] x₀ ≤ V) :
    P.Runs w W G (initIter i e b f) (g, r) n (g, write (write r 20 m) i (φ^[m] x₀)) := by
  have hV := forall_mem_write (i := i) hrV (Nat.zero_le _) (hφ 0 (Nat.zero_le _))
  refine .seq (runs_assignV hF hr hrV (by omega) he (hφ 0 (Nat.zero_le _)))
    (runs_of_end_eq (runs_iterStmt (by omega) (by rw [length_write]; omega) hb hf
      (hF _ (by rw [length_write]; omega) hV) fun k hk k' hk' => hF _ ?_ ?_) ?_)
  · simp only [length_write]
    omega
  · rw [getD_write_self]
    exact forall_mem_write (forall_mem_write hV (Nat.zero_le _) (hk.trans hm)) (Nat.zero_le _)
      (hφ k' hk')
  · rw [getD_write_self, write_comm _ (show i ≠ 20 by omega), write_write]

/-- **Stores, then clearing local register `0`**: the stores `l` write the fields `f` that they
compute from the local registers `r`, at global registers of length `L` with values at most `V`.
It serves both `decodeBody` and `clearBody`. -/
private theorem runs_storesClear {V L n : ℕ} {l : List (ℕ × Expr)} {g r : List ℕ}
    {f : List (ℕ × ℕ)} (hG : ∀ g' : List ℕ, g'.length = L → (∀ v ∈ g', v ≤ V) → width g' ≤ G)
    (hr : width r ≤ W) (hr₀ : width (write r 0 0) ≤ W) (hgl : g.length = L)
    (hgV : ∀ v ∈ g, v ≤ V) (hf : l.map (fun q => (q.1, q.2.eval r)) = f)
    (hfL : ∀ q ∈ f, q.1 < L) (hfV : ∀ q ∈ f, q.2 ≤ V) :
    P.Runs w W G (.seq (storesStmt l) (.assign 0 (.const 0))) (g, r) n
      (writes g f, write r 0 0) := by
  have hmem : ∀ q ∈ l, (q.1, q.2.eval r) ∈ f := fun q hq =>
    hf ▸ List.mem_map_of_mem (f := fun q : ℕ × Expr => (q.1, q.2.eval r)) hq
  have r₁ := runs_storesStmt (P := P) (w := w) (n := n)
    (Base := fun g' => g'.length = L ∧ ∀ v ∈ g', v ≤ V) hr (fun g' hg' => hG g' hg'.1 hg'.2) l g
    ⟨hgl, hgV⟩ fun g' hg' q hq => ⟨by
      rw [length_write, hg'.1]
      have := hfL _ (hmem q hq)
      omega, forall_mem_write hg'.2 (Nat.zero_le _) (hfV _ (hmem q hq))⟩
  rw [hf] at r₁
  have hg := hG _ (by rw [length_writes fun q hq => hgl ▸ hfL q hq, hgl])
    (forall_mem_writes (p := (· ≤ V)) (Nat.zero_le _) hgV hfV)
  exact .seq r₁ (runs_assign_eq ⟨hg, hr⟩ ⟨hg, hr₀⟩ rfl)

/-- **Loads, a run and stores** (`loadRunStore`) take the global registers `A g` to `B g`, the
writes of the fields `f g` that the stores compute from the local registers `loc g` that `mid`
leaves. The global registers have the length `L` and values at most `V`, before and after. It
serves both `decodeBody` and `clearBody`. -/
private theorem loadRunStore_setGlobals {st pl J n V L : ℕ} {ins : List ℕ} {mid : Stmt}
    {l : List (ℕ × Expr)} {Ok : List ℕ → Prop} {A B loc : List ℕ → List ℕ}
    {f : List ℕ → List (ℕ × ℕ)} (hb : P.body st = loadRunStore ins mid l)
    (hOk : ∀ g, Ok g → (A g).length = L ∧ (∀ v ∈ A g, v ≤ V) ∧ (∀ q ∈ f g, q.1 < L ∧ q.2 ≤ V) ∧
      pl ∉ (f g).map Prod.fst ∧ writes (A g) (f g) = B g)
    (hpl : pl < L) (hplI : pl ∉ ins) (hJ : J ≤ V) (hG : L * (2 * (encNat V).length + 1) ≤ G)
    (hW : ins.length * (2 * (encNat V).length + 1) ≤ W) (hW₁ : 1 ≤ W)
    (hmid : ∀ g, Ok g → ∀ j ≤ J, width (write (A g) pl j) ≤ G →
      P.Runs w W G mid (write (A g) pl j, ins.map ((A g).getD · 0)) n (write (A g) pl j, loc g))
    (hf : ∀ g, Ok g → l.map (fun q => (q.1, q.2.eval (loc g))) = f g) :
    SetGlobals P w W G pl st Ok A B J n := by
  intro g hg j hj _ rfl
  rw [hb]
  obtain ⟨hL, hgV, hfLV, hplO, hB⟩ := hOk g hg
  have hlen : (write (A g) pl j).length = L := by rw [length_write, hL]; omega
  have hB₀ : ∀ v ∈ write (A g) pl j, v ≤ V := forall_mem_write hgV (Nat.zero_le _) (hj.trans hJ)
  have hG' : ∀ g' : List ℕ, g'.length = L → (∀ v ∈ g', v ≤ V) → width g' ≤ G :=
    fun g' hl hv => width_le_of_le hv (hl ▸ hG)
  have r₀ := runs_loadsStmt (P := P) (w := w) (W := W) (V := V) (n := n) (hG' _ hlen hB₀) ins []
    (by simp) (fun x _ => List.getD_le_of_forall_le hB₀ x) (by simpa using hW)
  rw [List.nil_append, List.map_congr_left fun x hx =>
    getD_write_ne fun e : x = pl => hplI (e ▸ hx)] at r₀
  have hm := hmid g hg j hj (hG' _ hlen hB₀)
  have hW₀ : width (write (loc g) 0 0) ≤ W := by
    have := hm.fits_end.2
    generalize loc g = r at this ⊢
    cases r <;> simp [write] at this ⊢ <;> omega
  refine ⟨_, .seq r₀ (.seq hm (runs_storesClear hG' hm.fits_end.2 hW₀ hlen hB₀ (hf g hg)
    (fun q hq => (hfLV q hq).1) fun q hq => (hfLV q hq).2)), ?_, getD_write_self _ _ _⟩
  rw [← hB, writes_write_comm hplO]

/-- **The decoding writes the fields.** From global registers of length `L` with values at most
`V`, for which the decoded values are at most `V`, `decodeBody` writes the fields of the
descriptor (`DecodeIdx.decoded`). It makes no calls, so it needs no budget. -/
theorem decodeBody_setGlobals {m st pl J n V L : ℕ} {R : DecodeIdx} {Ok : List ℕ → Prop}
    (hb : P.body st = decodeBody m R)
    (hOk : ∀ g, Ok g → g.length = L ∧ (∀ v ∈ g, v ≤ V) ∧ R.Bounded m V g)
    (hout : ∀ o ∈ R.outputs, o < L) (hpl : pl < L) (hplI : pl ∉ R.inputs)
    (hplO : pl ∉ R.outputs) (hJ : J ≤ V) (hG : L * (2 * (encNat V).length + 1) ≤ G)
    (hW : 21 * (2 * (encNat V).length + 1) ≤ W) :
    SetGlobals P w W G pl st Ok (fun g => g) (R.decoded m) J n := by
  have hkey (g : List ℕ) : (R.fieldsAt m g).map Prod.fst = R.outputs := R.map_fst_fields ..
  refine loadRunStore_setGlobals (loc := decodeLocalsAt m R) hb (fun g hg => ⟨(hOk g hg).1,
    (hOk g hg).2.1, fun q hq => ⟨hout _ (hkey g ▸ List.mem_map_of_mem hq),
      (hOk g hg).2.2.2.2.2 q hq⟩, hkey g ▸ hplO, rfl⟩) hpl hplI hJ hG
    ((Nat.mul_le_mul_right _ (by simp [DecodeIdx.inputs])).trans hW) (by omega)
    (fun g hg j hj hw => ?_) fun g _ => decodeStores_eval m R ..
  obtain ⟨-, hgV, hp₁, hp₂, hp₃, hfV⟩ := hOk g hg
  have hget := List.getD_le_of_forall_le hgV
  have hF : ∀ r : List ℕ, r.length ≤ 21 → (∀ v ∈ r, v ≤ V) → Fits W G (write g pl j, r) :=
    fun r hr hrv => ⟨hw, width_le_of_le hrv ((Nat.mul_le_mul_right _ hr).trans hW)⟩
  set i := g.getD R.idx 0
  set a := g.getD R.task 0
  set pr := g.getD R.prime 0
  set D := R.desc m g
  set k := D.exponent a (g.getD R.slack 0)
  set u := 4 + g.getD R.margin 0 + 3 * g.getD R.slack 0 +
    8 * D.steps (g.getD R.walk 0) a (g.getD R.budget 0) (g.getD R.slack 0)
  have hkV : k ≤ V :=
    hfV _ (List.getElem_mem (n := 7) (by simp [DecodeIdx.fieldsAt, DecodeIdx.fields]))
  have hkn := ((Nat.mod_le (i / 2) (kindCount m)).trans (Nat.div_le_self i 2)).trans (hget _)
  have hc₂ := ((Nat.div_le_self (i / 2) (kindCount m)).trans (Nat.div_le_self i 2)).trans (hget _)
  have := hget R.task
  have := Nat.lt_two_pow_self (n := 4 * (a - k))
  have := Nat.lt_two_pow_self (n := u + 4 * (k - a))
  have := Nat.lt_two_pow_self (n := u + g.getD R.zeta 0)
  have hside (x : ℕ) : sideData pr x ≤ V :=
    (sideData_eq_side _ _).trans_le ((side_le _ _).trans (hget _))
  have hdbl {e : ℕ} (h : 2 ^ e ≤ V) : ∀ k ≤ e, (fun x => x * 2)^[k] 1 ≤ V := fun k hk =>
    (iterate_double k).trans_le ((Nat.pow_le_pow_right (by norm_num) hk).trans h)
  refine .seq (.seq (runs_assignV hF ?_ ?_ ?_ (x := 0) rfl ?_) <|
    .seq (runs_assignV hF ?_ ?_ ?_ (x := (i / 2) % kindCount m) rfl ?_) <|
    .seq (runs_assignV hF ?_ ?_ ?_ (x := (i / 2) / kindCount m) rfl ?_) <|
    .seq (runs_assignV hF ?_ ?_ ?_ (x := k) rfl ?_) <|
    .seq (runs_assignV hF ?_ ?_ ?_ (steps_eval D (g.getD R.slack 0) a (g.getD R.budget 0)
      (g.getD R.walk 0) ((i / 2) / kindCount m) rfl) ?_) <|
    runs_assignV hF ?_ ?_ ?_ (x := u) rfl ?_) (runs_of_end_eq
    (.seq (runs_initIter hF ?_ ?_ (by decide) (x₀ := pr) (m := a) rfl (fun _ _ => rfl)
      (fun _ _ => rfl) ?_ fun k _ => hside k) <|
    .seq (runs_initIter hF ?_ ?_ (by decide) (x₀ := pr) (m := max a k) rfl
      (fun _ _ => add_tsub_eq_max) (fun _ _ => rfl) ?_ fun k _ => hside k) <|
    .seq (runs_initIter hF ?_ ?_ (by decide) (x₀ := 1) (m := 4 * (a - k)) rfl (fun _ _ => rfl)
      (fun _ _ => rfl) ?_ (hdbl hp₁)) <|
    .seq (runs_initIter hF ?_ ?_ (by decide) (x₀ := 1) (m := u + 4 * (k - a)) rfl
      (fun _ _ => rfl) (fun _ _ => rfl) ?_ (hdbl hp₂)) <|
    runs_initIter hF ?_ ?_ (by decide) (x₀ := 1) (m := u + g.getD R.zeta 0) rfl (fun _ _ => rfl)
      (fun _ _ => rfl) ?_ (hdbl hp₃)) ?_)
  all_goals try (repeat' refine forall_mem_write ?_ (Nat.zero_le _) ?_)
  all_goals first
    | decide
    | (simp only [length_write, List.length_map, DecodeIdx.inputs, List.length_cons,
        List.length_nil]; omega)
    | omega
    | exact hside _
    | exact hdbl hp₁ _ le_rfl
    | exact hdbl hp₂ _ le_rfl
    | (simp only [List.forall_mem_map]; exact fun x _ => hget x)
    | (simp only [iterate_double]; rfl)

/-- **The clearing restores the global registers**, if the fields held zeros. -/
theorem clearBody_setGlobals {m cl pl J n V L : ℕ} {R : DecodeIdx} {Ok : List ℕ → Prop}
    (hb : P.body cl = clearBody R)
    (hOk : ∀ g, Ok g → g.length = L ∧ (∀ v ∈ g, v ≤ V) ∧ (∀ o ∈ R.outputs, g.getD o 0 = 0) ∧
      ∀ q ∈ R.fieldsAt m g, q.2 ≤ V)
    (hout : ∀ o ∈ R.outputs, o < L) (hpl : pl < L) (hplO : pl ∉ R.outputs) (hJ : J ≤ V)
    (hG : L * (2 * (encNat V).length + 1) ≤ G) (hW : 1 ≤ W) :
    SetGlobals P w W G pl cl Ok (R.decoded m) (fun g => g) J n := by
  have hkey {g : List ℕ} : ∀ q ∈ R.fieldsAt m g, q.1 ∈ R.outputs := fun q hq => by
    rw [← R.map_fst_fields]
    exact List.mem_map_of_mem hq
  have hdl {g : List ℕ} (hg : Ok g) : (R.decoded m g).length = L := by
    rw [DecodeIdx.decoded, length_writes fun q hq => (hOk g hg).1 ▸ hout _ (hkey q hq),
      (hOk g hg).1]
  refine loadRunStore_setGlobals (loc := fun _ => []) (f := fun g => (R.fieldsAt m g).map
    fun q => (q.1, 0)) hb (fun g hg => ?_) hpl (List.not_mem_nil) hJ hG (by simp) hW
    (fun g hg j hj hw => .skip ⟨hw, by simp⟩) fun g _ => rfl
  · obtain ⟨hL, hgV, hz, hfV⟩ := hOk g hg
    refine ⟨hdl hg, forall_mem_writes (p := (· ≤ V)) (Nat.zero_le _) hgV hfV, ?_, ?_, ?_⟩
    · simp only [List.mem_map]
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨hout _ (hkey q hq), Nat.zero_le _⟩
    · simpa [List.map_map, Function.comp_def, DecodeIdx.fieldsAt, DecodeIdx.map_fst_fields]
        using hplO
    · exact writes_zeros fun q hq => ⟨by have := hout _ (hkey q hq); omega, hz _ (hkey q hq)⟩

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
