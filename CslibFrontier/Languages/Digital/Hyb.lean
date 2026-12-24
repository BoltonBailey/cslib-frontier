/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Anf
public import CslibFrontier.Languages.Digital.TruthTable

/-!
# Hybrid symbolic evaluation of netlist cones: affine forms and truth tables

`Cslib.Digital.Netlist.passA` computes every gate's algebraic normal form as a list of monomials.
The kernel pays for every monomial of every intermediate polynomial, and in a datapath most gates
are `xor`s of long affine forms, whose lists the kernel merges monomial by monomial. Here a gate's
value (`Cslib.Digital.Hyb.HV`) is one of

* an **affine form** `lin c m`: the constant `c` plus the sum over `GF(2)` of the variables whose
  bits are set in the number `m` (`Cslib.Digital.Hyb.par`); `xor` of two affine forms is one
  `Nat.xor`, which the kernel computes with GMP;
* **truth tables** `tts l`: for each region `r` of a list, the truth table of the gate over the
  variables of the region, a number with one bit per assignment (`Cslib.Digital.Hyb.tval`). Regions
  are short lists of variables (a few to a few dozen); `and`, `or` and `xor` of tables are single
  GMP operations. A gate is kept in every region it is needed in.

A nonlinear gate (`and`, `or` of two non-constant affine forms) is evaluated in the regions the
action gives, its affine operands turned into tables (`Cslib.Digital.Hyb.linTT`); gates reading
tables inherit their regions. A value given by tables whose function is affine can be **collapsed**
back to an affine form claimed by the action, after the kernel compares the tables. Control signals
of known value are constant affine forms (`lin c 0`), so a multiplexer with a constant select is
a wire.

**Soundness.** The variables are numbered apart from the signals: `ρ` gives their values, and the
starting tree says which signal is which variable or constant. If the starting values denote the
signals of one cycle, possibly faulty, so does every stored value, when no fault touches the gates
passed (`Cslib.Digital.Netlist.passH_sound`). `Cslib.Digital.Hyb.cmpH` compares a value with
a polynomial of `Cslib.Digital.Anf` (`Cslib.Digital.Hyb.cmpH_sound`): an affine form with the
polynomial's linear form, a table with the polynomial's table in the same region. The table of a
variable is `Cslib.Digital.Netlist.varWord`.

## Main definitions

* `Cslib.Digital.Hyb.HV`, `Cslib.Digital.Hyb.HV.Den`: values and what they denote.
* `Cslib.Digital.Hyb.gateH`, `Cslib.Digital.Hyb.collapse`, `Cslib.Digital.Hyb.cmpH`.
* `Cslib.Digital.Netlist.passH`: the pass, with the actions `Cslib.Digital.Hyb.Act`.

## Main results

* `Cslib.Digital.Hyb.gateH_sound`, `Cslib.Digital.Hyb.collapse_sound`,
  `Cslib.Digital.Hyb.cmpH_sound`, `Cslib.Digital.Hyb.checkH_sound`.
* `Cslib.Digital.Netlist.passH_sound`: the values of a pass denote the signals.
-/

@[expose] public section

namespace Cslib.Digital.Hyb

open Cslib.Digital.Anf

/-! ### Affine forms -/

/-- The sum over `GF(2)` of `ρ i` over the bits `i` set in `m`. -/
def par (ρ : ℕ → Bool) (m : ℕ) : Bool :=
  if m = 0 then false else (m.testBit 0 && ρ 0) ^^ par (fun i => ρ (i + 1)) (m / 2)
termination_by m
decreasing_by omega

private theorem par_eq (ρ : ℕ → Bool) (m : ℕ) :
    par ρ m = ((m.testBit 0 && ρ 0) ^^ par (fun i => ρ (i + 1)) (m / 2)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [par]
    simp [par]
  · rw [par]
    simp [show m ≠ 0 by omega]

@[simp] theorem par_zero (ρ : ℕ → Bool) : par ρ 0 = false := by
  rw [par]
  simp

private theorem par_xor_lt : ∀ (n : ℕ) (ρ : ℕ → Bool) (a b : ℕ), a < 2 ^ n → b < 2 ^ n →
    par ρ (a ^^^ b) = (par ρ a ^^ par ρ b)
  | 0, ρ, a, b, ha, hb => by
    obtain rfl := Nat.lt_one_iff.1 ha
    obtain rfl := Nat.lt_one_iff.1 hb
    simp
  | n + 1, ρ, a, b, ha, hb => by
    rw [pow_succ] at ha hb
    rw [par_eq, par_eq ρ a, par_eq ρ b, Nat.xor_div_two,
      par_xor_lt n _ (a / 2) (b / 2) (by omega) (by omega), Nat.testBit_xor]
    cases a.testBit 0 <;> cases b.testBit 0 <;> cases ρ 0 <;> simp

theorem par_xor (ρ : ℕ → Bool) (a b : ℕ) : par ρ (a ^^^ b) = (par ρ a ^^ par ρ b) :=
  have h := Nat.lt_two_pow_self (n := a + b)
  par_xor_lt (a + b) ρ a b (by omega) (by omega)

theorem par_two_pow : ∀ (ρ : ℕ → Bool) (v : ℕ), par ρ (2 ^ v) = ρ v
  | ρ, 0 => by
    rw [par_eq]
    simp
  | ρ, v + 1 => by
    rw [par_eq, pow_succ, Nat.mul_div_cancel _ (by norm_num), par_two_pow _ v]
    simp [Nat.testBit_zero, Nat.mul_mod_left]

/-! ### Truth tables -/

/-- The table with every row set, over `n` variables. -/
def ones (n : ℕ) : ℕ := 2 ^ 2 ^ n - 1

private theorem testBit_ones {n x : ℕ} (hx : x < 2 ^ n) : (ones n).testBit x = true := by
  simp [ones, Nat.testBit_two_pow_sub_one, hx]

/-- The value a table gives under `ρ`, over the variables `S`: its bit at the assignment
`Cslib.Digital.Netlist.encodeBits ρ S`, in which variable `S[k]` is bit `k`. -/
def tval (ρ : ℕ → Bool) (S : List ℕ) (T : ℕ) : Bool := T.testBit (Netlist.encodeBits ρ S)

private theorem tval_xor (ρ : ℕ → Bool) (S : List ℕ) (a b : ℕ) :
    tval ρ S (a ^^^ b) = (tval ρ S a ^^ tval ρ S b) := Nat.testBit_xor _ _ _

private theorem tval_and (ρ : ℕ → Bool) (S : List ℕ) (a b : ℕ) :
    tval ρ S (a &&& b) = (tval ρ S a && tval ρ S b) := Nat.testBit_and _ _ _

private theorem tval_or (ρ : ℕ → Bool) (S : List ℕ) (a b : ℕ) :
    tval ρ S (a ||| b) = (tval ρ S a || tval ρ S b) := Nat.testBit_or _ _ _

private theorem tval_ones (ρ : ℕ → Bool) (S : List ℕ) : tval ρ S (ones S.length) = true :=
  testBit_ones (Netlist.encodeBits_lt ρ S)

/-- The value of the table of variable `k` (`Cslib.Digital.Netlist.varWord`) is the value of
`S[k]`. -/
private theorem tval_varWord (ρ : ℕ → Bool) (S : List ℕ) {k : ℕ} (hk : k < S.length) :
    tval ρ S (Netlist.varWord S.length k) = ρ S[k] := by
  rw [tval, Netlist.testBit_varWord, Netlist.testBit_encodeBits ρ S k hk]
  simp [Netlist.encodeBits_lt ρ S]

/-! ### Affine forms as tables -/

/-- The variables of `S` as a bit mask. -/
def maskOf : List ℕ → ℕ
  | [] => 0
  | v :: vs => 2 ^ v ||| maskOf vs

private theorem testBit_maskOf : ∀ (S : List ℕ) (i : ℕ), (maskOf S).testBit i = true → i ∈ S
  | [], i, h => by simp [maskOf] at h
  | v :: vs, i, h => by
    rw [maskOf, Nat.testBit_or, Nat.testBit_two_pow] at h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · rw [decide_eq_true_eq] at h
      subst h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (testBit_maskOf vs i h)

/-- Strictly increasing (so without repetitions). -/
def incr : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => Nat.blt a b && incr (b :: l)

private theorem isChain_of_incr : ∀ S : List ℕ, incr S = true → S.IsChain (· < ·)
  | [], _ => .nil
  | [_], _ => .singleton _
  | _ :: b :: l, h => by
    simp only [incr, Bool.and_eq_true, Nat.blt_eq] at h
    exact .cons_cons h.1 (isChain_of_incr (b :: l) h.2)

/-- The table of the affine part `m` over the variables `S` (`n` of them), variable `S[0]` being
table variable `k`. -/
def linTT (n m : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | v :: vs, k => cond (m.testBit v) (Netlist.varWord n k) 0 ^^^ linTT n m vs (k + 1)

/-- The bits of `m` at the variables of `S`. -/
private def bitsIn (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: vs => cond (m.testBit v) (2 ^ v) 0 ^^^ bitsIn m vs

private theorem testBit_bitsIn (m i : ℕ) : ∀ S : List ℕ, S.Nodup →
    (bitsIn m S).testBit i = (m.testBit i && decide (i ∈ S))
  | [], _ => by simp [bitsIn]
  | v :: vs, h => by
    obtain ⟨hv, h⟩ := List.nodup_cons.1 h
    rw [bitsIn, Nat.testBit_xor, testBit_bitsIn m i vs h]
    by_cases hi : i = v
    · subst hi
      cases m.testBit i <;> simp [hv]
    · cases m.testBit v <;> simp [hi, Ne.symm hi]

private theorem tval_linTT (ρ : ℕ → Bool) (S : List ℕ) (m : ℕ) :
    ∀ (pre : List ℕ) (S' : List ℕ), S = pre ++ S' →
      tval ρ S (linTT S.length m S' pre.length) = par ρ (bitsIn m S')
  | pre, [], _ => by simp [linTT, bitsIn, tval]
  | pre, v :: vs, h => by
    have ih := tval_linTT ρ S m (pre ++ [v]) vs (by simp [h])
    rw [List.length_append, List.length_singleton] at ih
    rw [linTT, tval_xor, bitsIn, par_xor, ih]
    congr 1
    cases m.testBit v
    · simp [tval]
    · rw [Bool.cond_true, Bool.cond_true, tval_varWord ρ S (by simp [h]), par_two_pow]
      simp [h]

/-- **An affine form as a table over `S`**, if its variables are in `S` (strictly increasing). -/
def linTab (S : List ℕ) (c : Bool) (m : ℕ) : Option ℕ :=
  cond (incr S && Nat.beq (m &&& maskOf S) m)
    (some (cond c (ones S.length) 0 ^^^ linTT S.length m S 0)) none

private theorem tval_linTab {ρ : ℕ → Bool} {S : List ℕ} {c : Bool} {m T : ℕ}
    (h : linTab S c m = some T) : tval ρ S T = (c ^^ par ρ m) := by
  unfold linTab at h
  cases hc : (incr S && Nat.beq (m &&& maskOf S) m)
  · rw [hc] at h
    cases h
  rw [hc] at h
  cases h
  simp only [Bool.and_eq_true, Nat.beq_eq] at hc
  have hm : bitsIn m S = m := Nat.eq_of_testBit_eq fun i => by
    rw [testBit_bitsIn m i S (isChain_of_incr S hc.1).pairwise.nodup]
    cases hi : m.testBit i
    · rfl
    · have := congrArg (Nat.testBit · i) hc.2
      simp only [Nat.testBit_and, hi, Bool.true_and] at this
      simp [testBit_maskOf S i this]
  have hl := tval_linTT ρ S m [] S rfl
  rw [hm, List.length_nil] at hl
  rw [tval_xor, hl]
  cases c
  · simp [tval]
  · rw [Bool.cond_true, tval_ones]

/-! ### Polynomials as tables -/

/-- The table of a monomial over `S`. -/
def monoTab (S : List ℕ) : Mono → Option ℕ
  | [] => some (ones S.length)
  | v :: vs => match S.idxOf? v, monoTab S vs with
    | some k, some T => some (Netlist.varWord S.length k &&& T)
    | _, _ => none

private theorem tval_monoTab {ρ : ℕ → Bool} {S : List ℕ} :
    ∀ (mo : Mono) (T : ℕ), monoTab S mo = some T → tval ρ S T = Mono.eval ρ mo
  | [], T, h => by
    simp only [monoTab, Option.some.injEq] at h
    subst h
    rw [tval_ones]
    rfl
  | v :: vs, T, h => by
    simp only [monoTab] at h
    rcases hp : S.idxOf? v with _ | k <;> rcases ht : monoTab S vs with _ | T' <;>
      simp only [hp, ht, reduceCtorEq, Option.some.injEq] at h
    subst h
    obtain ⟨hk, hv, -⟩ := List.idxOf?_eq_some_iff.1 hp
    rw [tval_and, tval_varWord ρ S hk, hv, tval_monoTab vs T' ht]
    simp [Mono.eval]

/-- **The table of a polynomial** over `S`, if its variables are in `S`. -/
def polyTab (S : List ℕ) : Poly → Option ℕ
  | [] => some 0
  | mo :: p => match monoTab S mo, polyTab S p with
    | some a, some b => some (a ^^^ b)
    | _, _ => none

private theorem tval_polyTab {ρ : ℕ → Bool} {S : List ℕ} :
    ∀ (p : Poly) (T : ℕ), polyTab S p = some T → tval ρ S T = Poly.eval ρ p
  | [], T, h => by
    simp only [polyTab, Option.some.injEq] at h
    subst h
    simp [tval, Poly.eval]
  | mo :: p, T, h => by
    simp only [polyTab] at h
    rcases hm : monoTab S mo with _ | a <;> rcases hq : polyTab S p with _ | b <;>
      simp only [hm, hq, reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [tval_xor, tval_monoTab mo a hm, tval_polyTab p b hq]
    simp [Poly.eval]

/-- **The affine form of a polynomial** of degree at most one. -/
def linOf : Poly → Option (Bool × ℕ)
  | [] => some (false, 0)
  | [] :: p => (linOf p).map fun e => (!e.1, e.2)
  | [v] :: p => (linOf p).map fun e => (e.1, 2 ^ v ^^^ e.2)
  | _ :: _ => none

private theorem linOf_sound (ρ : ℕ → Bool) : ∀ (p : Poly) (c : Bool) (m : ℕ),
    linOf p = some (c, m) → Poly.eval ρ p = (c ^^ par ρ m)
  | [], c, m, h => by
    simp only [linOf, Option.some.injEq, Prod.mk.injEq] at h
    simp [h.1.symm, h.2.symm, Poly.eval]
  | [] :: p, c, m, h => by
    simp only [linOf, Option.map_eq_some_iff] at h
    obtain ⟨⟨c', m'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have := linOf_sound ρ p c' m' h1
    simp only [Poly.eval, List.foldr_cons, Mono.eval, List.all_nil] at this ⊢
    rw [this]
    cases c' <;> simp
  | [v] :: p, c, m, h => by
    simp only [linOf, Option.map_eq_some_iff] at h
    obtain ⟨⟨c', m'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have := linOf_sound ρ p c' m' h1
    simp only [Poly.eval, List.foldr_cons, Mono.eval, List.all_cons, List.all_nil,
      Bool.and_true] at this ⊢
    rw [this, par_xor, par_two_pow]
    cases c' <;> cases ρ v <;> simp
  | (_ :: _ :: _) :: p, c, m, h => by simp [linOf] at h

/-! ### Values -/

/-- **A gate's value**: an affine form, or tables in some regions. -/
inductive HV where
  /-- `c` plus the variables of the bits of `m`. -/
  | lin (c : Bool) (m : ℕ)
  /-- Tables, each with its region. -/
  | tts (l : List (ℕ × ℕ))

/-- The variable `v`. -/
def HV.var (v : ℕ) : HV := .lin false (2 ^ v)

/-- `h` **denotes** `b` under `ρ`, with the regions `R`. -/
def HV.Den (R : ℕ → List ℕ) (ρ : ℕ → Bool) (b : Bool) : HV → Prop
  | .lin c m => (c ^^ par ρ m) = b
  | .tts l => ∀ e ∈ l, tval ρ (R e.1) e.2 = b

theorem HV.den_var (R : ℕ → List ℕ) (ρ : ℕ → Bool) (v : ℕ) : (HV.var v).Den R ρ (ρ v) := by
  simp [HV.var, HV.Den, par_two_pow]

/-- The table of a value in region `r` (support `S`). -/
def ttIn (S : List ℕ) (r : ℕ) : HV → Option ℕ
  | .lin c m => linTab S c m
  | .tts l => (l.find? fun e => Nat.beq e.1 r).map Prod.snd

private theorem ttIn_sound {R : ℕ → List ℕ} {ρ : ℕ → Bool} {b : Bool} {h : HV} (hd : h.Den R ρ b)
    {r T : ℕ} (ht : ttIn (R r) r h = some T) : tval ρ (R r) T = b := by
  cases h with
  | lin c m =>
    rw [tval_linTab ht]
    exact hd
  | tts l =>
    simp only [ttIn, Option.map_eq_some_iff] at ht
    obtain ⟨e, he, rfl⟩ := ht
    have hm := List.mem_of_find?_eq_some he
    have hr := List.find?_some he
    simp only [Nat.beq_eq] at hr
    have := hd e hm
    rw [hr] at this
    exact this

/-- A constant affine form. -/
def HV.cst? : HV → Option Bool
  | .lin c m => cond (Nat.beq m 0) (some c) none
  | .tts _ => none

private theorem HV.cst?_sound {R : ℕ → List ℕ} {ρ : ℕ → Bool} {b : Bool} {h : HV} (hd : h.Den R ρ b)
    {c : Bool} (hc : h.cst? = some c) : c = b := by
  cases h with
  | lin c' m =>
    simp only [HV.cst?] at hc
    cases hm : Nat.beq m 0 <;> rw [hm] at hc
    · cases hc
    · cases hc
      simp only [Nat.beq_eq] at hm
      subst hm
      simpa [HV.Den] using hd
  | tts l => cases hc

/-- The tables of a binary operation `f` in the regions `rs`: the regions where both operands
have a table. -/
def tabs2 (R : ℕ → List ℕ) (f : ℕ → ℕ → ℕ → ℕ) (a b : HV) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | r :: rs => match ttIn (R r) r a, ttIn (R r) r b with
    | some x, some y => (r, f (R r).length x y) :: tabs2 R f a b rs
    | _, _ => tabs2 R f a b rs

private theorem tabs2_sound {R : ℕ → List ℕ} {ρ : ℕ → Bool} {f : ℕ → ℕ → ℕ → ℕ}
    {g : Bool → Bool → Bool}
    (hf : ∀ S x y, tval ρ S (f S.length x y) = g (tval ρ S x) (tval ρ S y))
    {a b : HV} {x y : Bool} (ha : a.Den R ρ x) (hb : b.Den R ρ y) :
    ∀ rs : List ℕ, (HV.tts (tabs2 R f a b rs)).Den R ρ (g x y)
  | [] => by simp [tabs2, HV.Den]
  | r :: rs => by
    simp only [tabs2]
    rcases hx : ttIn (R r) r a with _ | u <;> rcases hy : ttIn (R r) r b with _ | w <;>
      simp only
    · exact tabs2_sound hf ha hb rs
    · exact tabs2_sound hf ha hb rs
    · exact tabs2_sound hf ha hb rs
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · simp only
        rw [hf, ttIn_sound ha hx, ttIn_sound hb hy]
      · exact tabs2_sound hf ha hb rs e he

/-- The regions to evaluate a binary gate in: those given, or else those of the operands given
by tables (both, if both are). -/
def regsFor (rs : List ℕ) (a b : HV) : List ℕ :=
  match rs, a, b with
  | [], .tts l, .lin _ _ => l.map Prod.fst
  | [], .lin _ _, .tts l => l.map Prod.fst
  | [], .tts l, .tts l' => (l.map Prod.fst).filter fun r => l'.any fun e => Nat.beq e.1 r
  | rs, _, _ => rs

/-- **A two-input gate on values**, in the regions `rs` (or inherited). -/
def gate2 (R : ℕ → List ℕ) (op : Op) (rs : List ℕ) (a b : HV) : Option HV :=
  match op with
  | .xor => match a, b with
    | .lin c m, .lin c' m' => some (.lin (c ^^ c') (m ^^^ m'))
    | _, _ => some (.tts (tabs2 R (fun _ x y => x ^^^ y) a b (regsFor rs a b)))
  | .xnor => match a, b with
    | .lin c m, .lin c' m' => some (.lin (!(c ^^ c')) (m ^^^ m'))
    | _, _ => some (.tts (tabs2 R (fun n x y => x ^^^ y ^^^ ones n) a b (regsFor rs a b)))
  | .and => match a.cst?, b.cst? with
    | some c, _ => some (cond c b (.lin false 0))
    | _, some c => some (cond c a (.lin false 0))
    | none, none => some (.tts (tabs2 R (fun _ x y => x &&& y) a b (regsFor rs a b)))
  | .or => match a.cst?, b.cst? with
    | some c, _ => some (cond c (.lin true 0) b)
    | _, some c => some (cond c (.lin true 0) a)
    | none, none => some (.tts (tabs2 R (fun _ x y => x ||| y) a b (regsFor rs a b)))
  | _ => none

/-- `not` of a value. -/
def gnot (R : ℕ → List ℕ) : HV → HV
  | .lin c m => .lin (!c) m
  | .tts l => .tts (l.map fun e => (e.1, e.2 ^^^ ones (R e.1).length))

private theorem gnot_sound {R : ℕ → List ℕ} {ρ : ℕ → Bool} {b : Bool} {h : HV} (hd : h.Den R ρ b) :
    (gnot R h).Den R ρ (!b) := by
  cases h with
  | lin c m =>
    simp only [gnot, HV.Den] at hd ⊢
    rw [← hd]
    cases c <;> simp
  | tts l =>
    intro e he
    simp only [List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    simp only [tval_xor, tval_ones, hd e' he', Bool.xor_true]

/-- The `xor` of two affine forms. -/
private theorem lin_xor_sound {R : ℕ → List ℕ} {ρ : ℕ → Bool} {c c' : Bool} {m m' : ℕ} {x y : Bool}
    (ha : (HV.lin c m).Den R ρ x) (hb : (HV.lin c' m').Den R ρ y) :
    (HV.lin (c ^^ c') (m ^^^ m')).Den R ρ (x ^^ y) := by
  simp only [HV.Den] at ha hb ⊢
  rw [← ha, ← hb, par_xor]
  cases c <;> cases c' <;> cases par ρ m <;> cases par ρ m' <;> rfl

private theorem gate2_sound {R : ℕ → List ℕ} {ρ σ : ℕ → Bool} {op : Op} {rs : List ℕ} {a b : HV}
    {w w' : ℕ} (ha : a.Den R ρ (σ w)) (hb : b.Den R ρ (σ w')) {h : HV}
    (hg : gate2 R op rs a b = some h) :
    h.Den R ρ (interpretation op (fun i => [w, w'][i.val]?.elim false σ)) := by
  cases op with
  | not | lut4 _ => simp [gate2] at hg
  | xor =>
    cases a <;> cases b <;> simp only [gate2, Option.some.injEq] at hg <;> subst hg
    case lin.lin => exact lin_xor_sound ha hb
    all_goals exact tabs2_sound (f := fun _ x y => x ^^^ y) (tval_xor ρ) ha hb _
  | xnor =>
    cases a <;> cases b <;> simp only [gate2, Option.some.injEq] at hg <;> subst hg
    case lin.lin => exact gnot_sound (lin_xor_sound ha hb)
    all_goals
      exact tabs2_sound (f := fun n x y => x ^^^ y ^^^ ones n) (g := fun u v => !(u ^^ v))
        (fun S u v => by rw [tval_xor, tval_xor, tval_ones, Bool.xor_true]) ha hb _
  | and =>
    change h.Den R ρ (σ w && σ w')
    simp only [gate2] at hg
    split at hg <;> cases hg
    · rename_i c hc
      rw [← HV.cst?_sound ha hc]
      cases c
      · simp [HV.Den]
      · simpa using hb
    · rename_i c hc _
      rw [← HV.cst?_sound hb hc]
      cases c
      · simp [HV.Den]
      · simpa using ha
    · exact tabs2_sound (f := fun _ x y => x &&& y) (tval_and ρ) ha hb _
  | or =>
    change h.Den R ρ (σ w || σ w')
    simp only [gate2] at hg
    split at hg <;> cases hg
    · rename_i c hc
      rw [← HV.cst?_sound ha hc]
      cases c
      · simpa using hb
      · simp [HV.Den]
    · rename_i c hc _
      rw [← HV.cst?_sound hb hc]
      cases c
      · simpa using ha
      · simp [HV.Den]
    · exact tabs2_sound (f := fun _ x y => x ||| y) (tval_or ρ) ha hb _

/-- **A gate on values**: `not`, or a two-input gate in the regions `rs`. -/
def gateH (R : ℕ → List ℕ) (op : Op) (rs : List ℕ) : List HV → Option HV
  | [a] => match op with
    | .not => some (gnot R a)
    | _ => none
  | [a, b] => gate2 R op rs a b
  | _ => none

theorem gateH_sound {R : ℕ → List ℕ} {ρ σ : ℕ → Bool} (f : ℕ → HV) {args : List ℕ}
    (hf : ∀ w ∈ args, (f w).Den R ρ (σ w)) {op : Op} {rs : List ℕ} {h : HV}
    (hg : gateH R op rs (args.map f) = some h) :
    h.Den R ρ (interpretation op (fun a => args[a.val]?.elim false σ)) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp [gateH] at hg
  · simp only [List.map_cons, List.map_nil, gateH] at hg
    cases op <;> simp only [Option.some.injEq, reduceCtorEq] at hg
    subst hg
    simpa [interpretation] using gnot_sound (hf a (by simp))
  · simp only [List.map_cons, List.map_nil, gateH] at hg
    exact gate2_sound (hf a (by simp)) (hf b (by simp)) hg
  · simp [gateH] at hg

/-- **Collapse** tables to the claimed affine form `c + m`, if the first table equals the
form's table in its region. -/
def collapse (R : ℕ → List ℕ) (c : Bool) (m : ℕ) : HV → Option HV
  | .tts ((r, T) :: _) => match linTab (R r) c m with
    | some T' => cond (Nat.beq T T') (some (.lin c m)) none
    | none => none
  | _ => none

theorem collapse_sound {R : ℕ → List ℕ} {ρ : ℕ → Bool} {b : Bool} {h : HV} (hd : h.Den R ρ b)
    {c : Bool} {m : ℕ} {h' : HV} (hc : collapse R c m h = some h') : h'.Den R ρ b := by
  cases h with
  | lin c₀ m₀ => simp [collapse] at hc
  | tts l =>
    rcases l with _ | ⟨⟨r, T⟩, l⟩
    · simp [collapse] at hc
    simp only [collapse] at hc
    rcases ht : linTab (R r) c m with _ | T'
    · simp [ht] at hc
    simp only [ht] at hc
    cases hb : Nat.beq T T'
    · simp [hb] at hc
    simp only [hb, Bool.cond_true, Option.some.injEq] at hc
    subst hc
    simp only [Nat.beq_eq] at hb
    subst hb
    have := hd (r, T) (by simp)
    simp only [HV.Den]
    rw [← tval_linTab (ρ := ρ) ht]
    exact this

/-! ### Comparison with a polynomial -/

/-- **A value equals a polynomial**: an affine form, the polynomial's linear form; tables, the
polynomial's table in the first region. -/
def cmpH (R : ℕ → List ℕ) (h : HV) (p : Poly) : Bool :=
  match h with
  | .lin c m => match linOf p with
    | some (c', m') => (c == c') && Nat.beq m m'
    | none => false
  | .tts ((r, T) :: _) => match polyTab (R r) p with
    | some T' => Nat.beq T T'
    | none => false
  | .tts [] => false

theorem cmpH_sound {R : ℕ → List ℕ} {ρ : ℕ → Bool} {b : Bool} {h : HV} (hd : h.Den R ρ b)
    {p : Poly} (hc : cmpH R h p = true) : Poly.eval ρ p = b := by
  cases h with
  | lin c m =>
    simp only [cmpH] at hc
    rcases hl : linOf p with _ | ⟨c', m'⟩ <;> simp only [hl, reduceCtorEq] at hc
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.beq_eq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rw [linOf_sound ρ p c m hl]
    exact hd
  | tts l =>
    rcases l with _ | ⟨⟨r, T⟩, l⟩
    · simp [cmpH] at hc
    simp only [cmpH] at hc
    rcases hl : polyTab (R r) p with _ | T' <;> simp only [hl, reduceCtorEq] at hc
    simp only [Nat.beq_eq] at hc
    subst hc
    rw [← tval_polyTab (ρ := ρ) p T hl]
    exact hd (r, T) (by simp)

/-! ### Stores of values

The variables of the values are numbered apart from the signals: `ρ` gives the variables' values
and `σ` the signals'. A tree holds, for some signals, a value denoting the signal. -/

/-- The value stored at `w` in a tree of depth `d`; nothing (no table) if none is. -/
noncomputable def look (d : ℕ) (T : VTree (Option HV)) (w : ℕ) : HV :=
  cond (Nat.blt w (2 ^ d)) ((T.get w).getD (.tts [])) (.tts [])

/-- A tree of depth `d` **holds sound values**: each denotes its signal's value under `σ`, with
the variables `ρ` and the regions `R`. -/
def SoundH (d : ℕ) (R : ℕ → List ℕ) (ρ σ : ℕ → Bool) (T : VTree (Option HV)) : Prop :=
  VTree.Complete d T ∧ ∀ w < 2 ^ d, ∀ h, T.get w = some h → h.Den R ρ (σ w)

theorem soundH_full (d : ℕ) (R : ℕ → List ℕ) (ρ σ : ℕ → Bool) :
    SoundH d R ρ σ (VTree.full none d) :=
  ⟨VTree.complete_full _ d, fun w _ h hh => by simp [VTree.get_full] at hh⟩

theorem SoundH.set {d : ℕ} {R : ℕ → List ℕ} {ρ σ : ℕ → Bool} {T : VTree (Option HV)}
    (hT : SoundH d R ρ σ T) {w : ℕ} (hw : w < 2 ^ d) {h : HV} (hh : h.Den R ρ (σ w)) :
    SoundH d R ρ σ (T.set w (some h)) := by
  refine ⟨VTree.complete_set d T w _ hT.1, fun v hv h' hh' => ?_⟩
  rw [VTree.get_set d T w v _ hT.1 hw hv] at hh'
  split_ifs at hh' with hwv
  · cases hh'
    rw [← hwv]
    exact hh
  · exact hT.2 v hv h' hh'

private theorem look_sound {d : ℕ} {R : ℕ → List ℕ} {ρ σ : ℕ → Bool} {T : VTree (Option HV)}
    (hT : SoundH d R ρ σ T) (w : ℕ) : (look d T w).Den R ρ (σ w) := by
  unfold look
  cases hb : Nat.blt w (2 ^ d)
  · simp [HV.Den]
  · have hw : w < 2 ^ d := by simpa [Nat.blt_eq] using hb
    simp only [Bool.cond_true]
    rcases hg : T.get w with _ | h
    · simp [HV.Den]
    · exact hT.2 w hw h hg

/-- The entries of `l` at even (`b = 0`) or odd (`b = 1`) addresses, halved. -/
def halfL {α : Type*} (b : ℕ) (l : List (ℕ × α)) : List (ℕ × α) :=
  l.filterMap fun e => cond (Nat.beq (e.1 % 2) b) (some (e.1 / 2, e.2)) none

/-- **The tree of depth `d` holding the entries of `l`** (the first at each address), built level
by level so that the kernel's recursion stays `d` deep. -/
def treeOfList {α : Type*} : ℕ → List (ℕ × α) → VTree (Option α)
  | 0, l => .leaf ((l.find? fun e => Nat.beq e.1 0).map Prod.snd)
  | d + 1, l => .node (treeOfList d (halfL 0 l)) (treeOfList d (halfL 1 l))

private theorem complete_treeOfList {α : Type*} : ∀ (d : ℕ) (l : List (ℕ × α)),
    VTree.Complete d (treeOfList d l)
  | 0, _ => trivial
  | d + 1, _ => ⟨complete_treeOfList d _, complete_treeOfList d _⟩

private theorem mem_of_get_treeOfList {α : Type*} : ∀ (d : ℕ) (l : List (ℕ × α)) (a : ℕ) (h : α),
    a < 2 ^ d → (treeOfList d l).get a = some h → (a, h) ∈ l
  | 0, l, a, h, ha, hg => by
    obtain rfl := Nat.lt_one_iff.1 ha
    simp only [treeOfList, VTree.get_leaf, Option.map_eq_some_iff] at hg
    obtain ⟨e, he, rfl⟩ := hg
    have h1 := List.find?_some he
    simp only [Nat.beq_eq] at h1
    rw [← h1]
    exact List.mem_of_find?_eq_some he
  | d + 1, l, a, h, ha, hg => by
    rw [treeOfList, VTree.get_node] at hg
    have ha' : a / 2 < 2 ^ d := by
      rw [pow_succ] at ha
      omega
    have key : ∀ b, a % 2 = b → (a / 2, h) ∈ halfL b l → (a, h) ∈ l := by
      intro b hb hm
      simp only [halfL, List.mem_filterMap] at hm
      obtain ⟨e, he, hx⟩ := hm
      cases hc : Nat.beq (e.1 % 2) b <;> rw [hc] at hx
      · cases hx
      simp only [Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at hx
      have hc' := Nat.eq_of_beq_eq_true hc
      have : e.1 = a := by omega
      rw [← this, ← hx.2]
      exact he
    split_ifs at hg with h0
    · exact key 0 h0 (mem_of_get_treeOfList d _ _ h ha' hg)
    · exact key 1 (by omega) (mem_of_get_treeOfList d _ _ h ha' hg)

theorem soundH_treeOfList {d : ℕ} {R : ℕ → List ℕ} {ρ σ : ℕ → Bool} (l : List (ℕ × HV))
    (h : ∀ e ∈ l, e.2.Den R ρ (σ e.1)) : SoundH d R ρ σ (treeOfList d l) :=
  ⟨complete_treeOfList d l, fun w hw v hv => h (w, v) (mem_of_get_treeOfList d l w v hw hv)⟩

/-- **Every stored value equals its polynomial**: the signals `l.1` against the polynomials
`l.2`. -/
noncomputable def checkH (d : ℕ) (R : ℕ → List ℕ) (T : VTree (Option HV)) (l : List (ℕ × Poly)) :
    Bool :=
  l.all fun e => cmpH R (look d T e.1) e.2

theorem checkH_sound {d : ℕ} {R : ℕ → List ℕ} {ρ σ : ℕ → Bool} {T : VTree (Option HV)}
    (hT : SoundH d R ρ σ T) {l : List (ℕ × Poly)} (hc : checkH d R T l = true) :
    ∀ e ∈ l, Poly.eval ρ e.2 = σ e.1 := fun e he =>
  cmpH_sound (look_sound hT e.1) (List.all_eq_true.1 hc e he)

/-! ### The pass -/

/-- **The action on a gate** (or a run of gates) of the pass. -/
inductive Act where
  /-- Pass the next `n + 1` gates without evaluating them. -/
  | skip (n : ℕ)
  /-- Evaluate the gate (a nonlinear gate in the regions `rs`, or else in its operands'); `keep`:
  store it. A gate not stored is read by the next gate only. -/
  | ev (keep : Bool) (rs : List ℕ)
  /-- A cut: evaluate the gate and store it in the tree of cuts; later gates read what the tree of
  values holds for it (its variable). -/
  | cut (rs : List ℕ)
  /-- Evaluate the gate and collapse its tables to the affine form `c` plus the variables `vs`. -/
  | coll (keep : Bool) (rs : List ℕ) (c : Bool) (vs : List ℕ)

end Cslib.Digital.Hyb

namespace Cslib.Digital.Netlist

open Cslib.Digital.Anf Cslib.Digital.Hyb

/-- An operand of the gate numbered `n`: the previous gate's value if it was evaluated, otherwise
the stored value, or else unknown (the empty list of tables). -/
noncomputable def opndH (d n : ℕ) (prev : Option HV) (T : VTree (Option HV)) (w : ℕ) : HV :=
  cond (Nat.beq (w + 1) n) (prev.getD (look d T w)) (look d T w)

/-- A gate's value. -/
noncomputable def gateV (d : ℕ) (R : ℕ → List ℕ) (n : ℕ) (prev : Option HV)
    (T : VTree (Option HV)) (rs : List ℕ) (g : Op × List ℕ) : Option HV :=
  gateH R g.1 rs (g.2.map (opndH d n prev T))

/-- In a well-formed netlist, a gate reads earlier signals only. -/
private theorem lt_of_wellFormed {N : Netlist} (h : N.WellFormed = true) {j : ℕ} {g : Op × List ℕ}
    (hg : N.gates[j]? = some g) : ∀ a ∈ g.2, a < N.inputs + N.regs + j := by
  have hc : Cslib.Circuits.Program.IsCodeFrom signature (N.inputs + N.regs) 0 N.gates := by
    simp only [WellFormed, Bool.and_eq_true] at h
    exact (Cslib.Circuits.codeCheck_eq_true_iff).1 h.1
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hg
  simpa using (hc.getElem j hj).2

/-- The state of the pass after one gate with the action list `acts`: the remaining actions, the
previous gate's value, the tree of values, the tree of cuts. -/
noncomputable def stepH (d : ℕ) (R : ℕ → List ℕ) (n : ℕ) (g : Op × List ℕ) (acts : List Act)
    (prev : Option HV) (T D : VTree (Option HV)) :
    List Act × Option HV × VTree (Option HV) × VTree (Option HV) :=
  match acts with
  | [] => ([], none, T, D)
  | .skip k :: as => (cond (Nat.beq k 0) as (.skip (k - 1) :: as), none, T, D)
  | .ev keep rs :: as =>
    -- matching on the value forces it, so that the kernel evaluates the pass as it goes
    match gateV d R n prev T rs g with
    | some h => (as, some h, cond keep (T.set n (some h)) T, D)
    | none => (as, none, T, D)
  | .cut rs :: as =>
    match gateV d R n prev T rs g with
    | some h => (as, none, T, D.set n (some h))
    | none => (as, none, T, D)
  | .coll keep rs c vs :: as =>
    match (gateV d R n prev T rs g).bind (collapse R c (maskOf vs)) with
    | some h => (as, some h, cond keep (T.set n (some h)) T, D)
    | none => (as, none, T, D)

/-- **The pass** over the gates `gs`, the first being signal `n`, with the actions `acts`, from
the trees `T` (values) and `D` (cuts). Defined with the recursor of lists, for kernel
reduction. -/
noncomputable def passH (d : ℕ) (R : ℕ → List ℕ) (gs : List (Op × List ℕ)) :
    List Act → ℕ → Option HV → VTree (Option HV) → VTree (Option HV) →
      VTree (Option HV) × VTree (Option HV) :=
  List.rec (motive := fun _ => List Act → ℕ → Option HV → VTree (Option HV) →
      VTree (Option HV) → VTree (Option HV) × VTree (Option HV))
    (fun _ _ _ T D => (T, D))
    (fun g _ ih acts n prev T D =>
      -- the test forces `n`, so that the kernel does not build a long sum in runs of skips
      cond (Nat.blt n 0) (T, D)
        (match stepH d R n g acts prev T D with
        | (as, p, T', D') => ih as (n + 1) p T' D')) gs

private theorem gateV_sound (N : Netlist) {d : ℕ} {R : ℕ → List ℕ} (m : ℕ → Bool → Bool)
    (u : BitString N.inputs) (x : BitString N.regs) {j : ℕ} {g : Op × List ℕ}
    (hg : N.gates[j]? = some g) (hargs : ∀ a ∈ g.2, a < N.inputs + N.regs + j)
    (hm : m (N.inputs + N.regs + j) = id) {prev : Option HV} {T : VTree (Option HV)}
    {ρ : ℕ → Bool} (hT : SoundH d R ρ (fun w => (N.faultySignals m u x).getD w false) T)
    (hprev : ∀ h, prev = some h → ∀ w, w + 1 = N.inputs + N.regs + j →
      h.Den R ρ ((N.faultySignals m u x).getD w false))
    {rs : List ℕ} {h : HV} (hv : gateV d R (N.inputs + N.regs + j) prev T rs g = some h) :
    h.Den R ρ ((N.faultySignals m u x).getD (N.inputs + N.regs + j) false) := by
  unfold gateV at hv
  have hop : ∀ w ∈ g.2, (opndH d (N.inputs + N.regs + j) prev T w).Den R ρ
      ((N.faultySignals m u x).getD w false) := by
    intro w _
    unfold opndH
    cases hb : Nat.beq (w + 1) (N.inputs + N.regs + j) <;> cases hp : prev
    case true.some p => exact hprev p hp w (Nat.eq_of_beq_eq_true hb)
    all_goals exact look_sound hT w
  have := gateH_sound (σ := fun w => (N.faultySignals m u x).getD w false) _ hop hv
  rw [getD_faultySignals_gate N m u x hg hargs, hm, id]
  exact this

/-- Storing a sound value, or not (`keep`), keeps a tree sound. -/
private theorem SoundH.keep {d : ℕ} {R : ℕ → List ℕ} {ρ σ : ℕ → Bool} {T : VTree (Option HV)}
    (hT : SoundH d R ρ σ T) {w : ℕ} (hw : w < 2 ^ d) {h : HV} (hh : h.Den R ρ (σ w))
    (keep : Bool) : SoundH d R ρ σ (cond keep (T.set w (some h)) T) := by
  cases keep
  · exact hT
  · exact hT.set hw hh

/-- **The pass is sound**: with the values of the signals of one cycle under the fault map `m`,
every stored value (of a gate evaluated, and of a cut) denotes its signal, under the values `ρ`
of the variables, if `m` leaves the gates passed unchanged, the trees start sound and `prev`,
if any, denotes the signal before the first gate. -/
theorem passH_sound (N : Netlist) (hN : N.WellFormed = true) {d : ℕ}
    (hd : N.signalCount ≤ 2 ^ d) (R : ℕ → List ℕ)
    (ρ : ℕ → Bool) (m : ℕ → Bool → Bool) (u : BitString N.inputs) (x : BitString N.regs) :
    ∀ (gs : List (Op × List ℕ)) (j : ℕ) (acts : List Act) (prev : Option HV)
      (T D : VTree (Option HV)), N.gates.drop j = gs →
      (∀ i < gs.length, m (N.inputs + N.regs + j + i) = id) →
      SoundH d R ρ (fun w => (N.faultySignals m u x).getD w false) T →
      SoundH d R ρ (fun w => (N.faultySignals m u x).getD w false) D →
      (∀ h, prev = some h → ∀ w, w + 1 = N.inputs + N.regs + j →
        h.Den R ρ ((N.faultySignals m u x).getD w false)) →
      SoundH d R ρ (fun w => (N.faultySignals m u x).getD w false)
          (passH d R gs acts (N.inputs + N.regs + j) prev T D).1 ∧
        SoundH d R ρ (fun w => (N.faultySignals m u x).getD w false)
          (passH d R gs acts (N.inputs + N.regs + j) prev T D).2 := by
  set σ := fun w => (N.faultySignals m u x).getD w false
  intro gs
  induction gs with
  | nil =>
    intro j acts prev T D _ _ hT hD _
    exact ⟨hT, hD⟩
  | cons g gs ih =>
    intro j acts prev T D hdrop hF hT hD hprev
    have hg : N.gates[j]? = some g := by rw [← List.head?_drop, hdrop, List.head?_cons]
    have hn : N.inputs + N.regs + j < 2 ^ d :=
      (Nat.add_lt_add_left (List.getElem?_eq_some_iff.1 hg).1 _).trans_le hd
    have hF' : ∀ i < gs.length, m (N.inputs + N.regs + (j + 1) + i) = id := fun i hi => by
      rw [show N.inputs + N.regs + (j + 1) + i = N.inputs + N.regs + j + (i + 1) by omega]
      exact hF (i + 1) (Nat.succ_lt_succ hi)
    -- the rest of the pass; the value of this gate, if any, is its `prev`
    have rest := fun acts prev T D hT hD
        (hp : ∀ h, prev = some h → HV.Den R ρ (σ (N.inputs + N.regs + j)) h) =>
      ih (j + 1) acts prev T D (by rw [← List.drop_drop, hdrop, List.drop_one, List.tail_cons]) hF'
        hT hD fun h e w hw => by
          obtain rfl : w = N.inputs + N.regs + j := by omega
          exact hp h e
    have hgv := fun rs h => gateV_sound N (d := d) (R := R) m u x hg (lt_of_wellFormed hN hg)
      (hF 0 (by simp)) (ρ := ρ) hT hprev (rs := rs) (h := h)
    rcases acts with _ | ⟨_ | ⟨keep, rs⟩ | rs | ⟨keep, rs, c, vs⟩, as⟩
    · exact rest _ none T D hT hD nofun
    · exact rest _ none T D hT hD nofun
    all_goals
      simp only [passH, stepH, show Nat.blt (N.inputs + N.regs + j) 0 = false from rfl,
        Bool.cond_false]
      -- a gate without a value leaves the trees as they are
      split <;> [skip; exact rest _ none T D hT hD nofun]
    · rename_i h hv
      have hh := hgv rs h hv
      exact rest _ _ _ D (SoundH.keep hT hn hh keep) hD fun _ e => Option.some.inj e ▸ hh
    · rename_i h hv
      exact rest _ none T _ hT (hD.set hn (hgv rs h hv)) nofun
    · rename_i h hv
      obtain ⟨h₀, hv, hc⟩ := Option.bind_eq_some_iff.1 hv
      have hh := collapse_sound (hgv rs h₀ hv) hc
      exact rest _ _ _ D (SoundH.keep hT hn hh keep) hD fun _ e => Option.some.inj e ▸ hh

/-! ### Example -/

/-- The netlist of the example of `Cslib.Digital.Netlist.passA`, with inputs `a, b, c` and the
gates `a ⊕ b`, `(a ⊕ b) c` and `(a ⊕ b) c ⊕ a`, evaluated with the inputs as variables and the
nonlinear gate in the region `[a, b, c]`: the value of signal `5` is a table equal to the
table of `a + a c + b c`. -/
private example :
    checkH 3 (fun _ => [0, 1, 2])
      (passH 3 (fun _ => [0, 1, 2]) [(.xor, [0, 1]), (.and, [3, 2]), (.xor, [4, 0])]
        [.ev true [], .ev true [0], .ev true []] 3 none
        (treeOfList 3 [(0, HV.var 0), (1, HV.var 1), (2, HV.var 2)]) (VTree.full none 3)).1
      [(5, [[0], [0, 2], [1, 2]])] = true := by
  decide +kernel

/-- **A client of the pass**: in every cycle in which no fault touches the gates, signal `5` of
the netlist above is `a + a c + b c` of its (possibly faulty) inputs. -/
private example (m : ℕ → Bool → Bool) (hm : ∀ i, 3 ≤ i → m i = id)
    (u : BitString 3) (x : BitString 0) :
    Poly.eval (fun w =>
      ((Netlist.mk 3 [] [(.xor, [0, 1]), (.and, [3, 2]), (.xor, [4, 0])]).faultySignals
        m u x).getD w false) [[0], [0, 2], [1, 2]] =
      ((Netlist.mk 3 [] [(.xor, [0, 1]), (.and, [3, 2]), (.xor, [4, 0])]).faultySignals
        m u x).getD 5 false := by
  set σ := fun w =>
    ((Netlist.mk 3 [] [(.xor, [0, 1]), (.and, [3, 2]), (.xor, [4, 0])]).faultySignals
      m u x).getD w false
  have hT : SoundH 3 (fun _ => [0, 1, 2]) σ σ
      (treeOfList 3 [(0, HV.var 0), (1, HV.var 1), (2, HV.var 2)]) :=
    soundH_treeOfList _ fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> exact HV.den_var _ _ _
  have h := (passH_sound (Netlist.mk 3 [] [(.xor, [0, 1]), (.and, [3, 2]), (.xor, [4, 0])])
    (by decide) (d := 3) (by decide) (fun _ => [0, 1, 2]) σ m u x _ 0
    [.ev true [], .ev true [0], .ev true []] none _ (VTree.full none 3) rfl
    (fun i _ => hm _ (by simp [Netlist.regs])) hT (soundH_full _ _ _ _)
    (fun _ e => by cases e)).1
  exact checkH_sound (l := [(5, [[0], [0, 2], [1, 2]])]) h (by decide +kernel) _
    (List.mem_singleton_self _)

end Cslib.Digital.Netlist
