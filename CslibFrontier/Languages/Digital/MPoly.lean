/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.AnfPoly

/-!
# Polynomials over `GF(2)` with monomials as bit masks

A Boolean function in algebraic normal form is a sum over `GF(2)` of monomials. Here a monomial is
a natural number, the **bit mask** of its variables (`0` is the constant monomial `1`), and a
polynomial (`Cslib.Digital.MPoly`) a list of monomials; its value under an assignment
`ρ : ℕ → Bool` is `Cslib.Digital.MPoly.eval`. The product of two monomials is the bitwise `or` of
their masks, and monomials are compared as numbers, so that the kernel computes with these
polynomials through its arithmetic on numerals. `Cslib.Digital.MPoly.add` and
`Cslib.Digital.MPoly.mul` keep a polynomial whose monomials are strictly increasing in that normal
form, so two such polynomials of the same function are equal lists; the soundness lemmas
(`Cslib.Digital.MPoly.eval_add`, `Cslib.Digital.MPoly.eval_mul`) do not depend on the normal form.

This is the representation of `Cslib.Digital.Anf.Poly` (monomials as lists of variables) made
cheaper for kernel computation, for polynomials over a few hundred variables whose monomials are
compared and merged many times, as in the certificates of `CslibFrontier.Languages.Digital.LawCert`
about the law of a masked signal. Products are summed as balanced trees
(`Cslib.Digital.Anf.treeSum`), as for `Cslib.Digital.Anf.Poly`.

* `Cslib.Digital.MPoly.substVar`: the substitution `v ↦ v + g` of one variable
  (`Cslib.Digital.MPoly.eval_substVar`).
-/

@[expose] public section

namespace Cslib.Digital

/-- A polynomial over `GF(2)`: the sum of its monomials, each the bit mask of its variables. -/
abbrev MPoly := List ℕ

namespace MPoly

/-- The value of the monomial with bits `m`, from variable `i` on, with `f` steps of fuel; it stops
when no bit is left, so the monomial `m` takes `log₂ m + 1` steps. -/
def mEvalAux (ρ : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, i, m =>
    bif m == 0 then true else (m % 2 == 0 || ρ i) && mEvalAux ρ f (i + 1) (m / 2)

/-- **The value of a monomial**: the conjunction of its variables. -/
def mEval (ρ : ℕ → Bool) (m : ℕ) : Bool := mEvalAux ρ m 0 m

/-- **The value of a polynomial**: the sum of the values of its monomials. -/
def eval (ρ : ℕ → Bool) (p : MPoly) : Bool := p.foldr (fun m b => mEval ρ m ^^ b) false

/-! ### Sums -/

/-- Adding the monomial `m` (and, through `r`, the rest of its polynomial) to a polynomial. -/
def addAux (m : ℕ) (r : MPoly → MPoly) : MPoly → MPoly
  | [] => m :: r []
  | n :: q =>
    bif Nat.blt m n then m :: r (n :: q)
    else bif Nat.beq m n then r q
    else n :: addAux m r q

/-- **The sum of two polynomials**: for polynomials in normal form, the merge of their monomial
lists in which equal monomials cancel. -/
def add : MPoly → MPoly → MPoly
  | [], q => q
  | m :: p, q => addAux m (add p) q

/-- Tail-recursive sorted symmetric-difference merge backing `add` at runtime. -/
@[no_expose] def addImpl (p q : MPoly) : MPoly :=
  Anf.mergeLoop (fun m n => bif Nat.blt m n then .lt else bif Nat.beq m n then .eq else .gt)
    false p q []

/-- `add` and `addImpl` compute the exact same bitmask polynomial sum on all inputs. -/
@[csimp] theorem add_eq_addImpl : @add = @addImpl :=
  Anf.eq_mergeLoop (fun m n => bif Nat.blt m n then .lt else bif Nat.beq m n then .eq else .gt)
    false add (fun _ => rfl) (fun _ _ => rfl) fun m p n q => by
    simp only [add, addAux]
    cases Nat.blt m n <;> cases Nat.beq m n <;> rfl

/-- **The product of two polynomials**: the sum of the products (`|||`) of their monomials. -/
def mul (p q : MPoly) : MPoly :=
  Anf.treeSum add [] 32 (p.flatMap fun a => q.map fun b => [a ||| b])

/-! ### Substitutions -/

/-- Whether variable `v` occurs in `p`. -/
def hasVar (v : ℕ) (p : MPoly) : Bool := p.any (·.testBit v)

/-- The coefficient of variable `v` in `p`: the monomials containing `v`, without it. -/
def coeff (v : ℕ) (p : MPoly) : MPoly := (p.filter (·.testBit v)).map (· ^^^ 2 ^ v)

/-- **The substitution `v ↦ v + g`** in `p`: `p + g · coeff v p`. -/
def substVar (v : ℕ) (g p : MPoly) : MPoly := add p (mul (coeff v p) g)

/-- The variable `v`. -/
def var (v : ℕ) : MPoly := [2 ^ v]

/-! ### Values -/

@[simp] theorem eval_nil (ρ : ℕ → Bool) : eval ρ [] = false := rfl

@[simp] theorem eval_cons (ρ : ℕ → Bool) (m : ℕ) (p : MPoly) :
    eval ρ (m :: p) = (mEval ρ m ^^ eval ρ p) := rfl

private theorem mEvalAux_iff (ρ : ℕ → Bool) : ∀ f i m, m < 2 ^ f →
    (mEvalAux ρ f i m = true ↔ ∀ v, m.testBit v = true → ρ (i + v) = true)
  | 0, i, m, hm => by
    have : m = 0 := by simpa using hm
    subst this
    simp [mEvalAux]
  | f + 1, i, m, hm => by
    by_cases h0 : m = 0
    · subst h0
      simp [mEvalAux]
    have hm2 : m / 2 < 2 ^ f := by
      rw [Nat.pow_succ] at hm
      omega
    have h0' : (m == 0) = false := by simpa using h0
    simp only [mEvalAux, h0', Bool.cond_false, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      mEvalAux_iff ρ f (i + 1) (m / 2) hm2]
    constructor
    · rintro ⟨h0, h⟩ v hv
      rcases v with _ | v
      · rw [Nat.testBit_zero] at hv
        have : m % 2 = 1 := by simpa using hv
        simpa [this] using h0
      · rw [Nat.testBit_add_one] at hv
        simpa [Nat.add_assoc, Nat.add_comm 1 v] using h v hv
    · intro h
      refine ⟨?_, fun v hv => ?_⟩
      · rcases Nat.mod_two_eq_zero_or_one m with h2 | h2
        · exact .inl h2
        · exact .inr (by simpa using h 0 (by simp [Nat.testBit_zero, h2]))
      · have := h (v + 1) (by rwa [Nat.testBit_add_one])
        simpa [Nat.add_assoc, Nat.add_comm 1 v] using this

/-- **A monomial is true** exactly when all its variables are. -/
theorem mEval_eq_true (ρ : ℕ → Bool) (m : ℕ) :
    mEval ρ m = true ↔ ∀ v, m.testBit v = true → ρ v = true := by
  rw [mEval, mEvalAux_iff ρ m 0 m Nat.lt_two_pow_self]
  simp

theorem mEval_congr {ρ ρ' : ℕ → Bool} {m : ℕ} (h : ∀ v, m.testBit v = true → ρ v = ρ' v) :
    mEval ρ m = mEval ρ' m := by
  rw [Bool.eq_iff_iff, mEval_eq_true, mEval_eq_true]
  exact ⟨fun h' v hv => h v hv ▸ h' v hv, fun h' v hv => (h v hv).symm ▸ h' v hv⟩

@[simp] theorem mEval_or (ρ : ℕ → Bool) (a b : ℕ) :
    mEval ρ (a ||| b) = (mEval ρ a && mEval ρ b) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, mEval_eq_true, mEval_eq_true, mEval_eq_true]
  simp only [Nat.testBit_or, Bool.or_eq_true]
  exact ⟨fun h => ⟨fun v hv => h v (.inl hv), fun v hv => h v (.inr hv)⟩,
    fun h v hv => hv.elim (h.1 v) (h.2 v)⟩

@[simp] theorem mEval_zero (ρ : ℕ → Bool) : mEval ρ 0 = true := by
  rw [mEval_eq_true]
  simp

@[simp] theorem mEval_two_pow (ρ : ℕ → Bool) (v : ℕ) : mEval ρ (2 ^ v) = ρ v := by
  rw [Bool.eq_iff_iff, mEval_eq_true]
  simp only [Nat.testBit_two_pow, decide_eq_true_eq]
  exact ⟨fun h => h v rfl, fun h w hw => hw ▸ h⟩

@[simp] theorem eval_var (ρ : ℕ → Bool) (v : ℕ) : eval ρ (var v) = ρ v := by simp [var]

/-- A polynomial's value depends only on the variables of its monomials. -/
theorem eval_congr {ρ ρ' : ℕ → Bool} {p : MPoly}
    (h : ∀ m ∈ p, ∀ v, m.testBit v = true → ρ v = ρ' v) : eval ρ p = eval ρ' p := by
  induction p with
  | nil => rfl
  | cons m p ih =>
    simp only [eval_cons]
    rw [mEval_congr (h m List.mem_cons_self), ih fun m' hm' => h m' (List.mem_cons_of_mem _ hm')]

theorem eval_update_of_hasVar {ρ : ℕ → Bool} {v : ℕ} {p : MPoly} (hp : hasVar v p = false)
    (b : Bool) : eval (Function.update ρ v b) p = eval ρ p := by
  refine eval_congr fun m hm w hw => ?_
  have : m.testBit v = false := by
    simp only [hasVar, List.any_eq_false] at hp
    simpa using hp m hm
  rw [Function.update_of_ne]
  rintro rfl
  rw [hw] at this
  exact absurd this (by simp)

/-! ### Sums and products -/

private theorem eval_addAux (ρ : ℕ → Bool) (m : ℕ) (r : MPoly → MPoly) (p : MPoly)
    (hr : ∀ q, eval ρ (r q) = (eval ρ p ^^ eval ρ q)) :
    ∀ q, eval ρ (addAux m r q) = (mEval ρ m ^^ eval ρ p ^^ eval ρ q) := by
  intro q
  induction q with
  | nil => simp [addAux, hr]
  | cons n q ih =>
    simp only [addAux]
    cases h1 : Nat.blt m n
    · cases h2 : Nat.beq m n
      · simp only [Bool.cond_false, eval_cons]
        rw [ih]
        cases mEval ρ m <;> cases mEval ρ n <;> cases eval ρ p <;> simp
      · have : m = n := Nat.eq_of_beq_eq_true h2
        subst this
        simp only [Bool.cond_false, Bool.cond_true, eval_cons, hr]
        cases mEval ρ m <;> cases eval ρ p <;> simp
    · simp only [Bool.cond_true, eval_cons, hr]
      cases mEval ρ m <;> cases eval ρ p <;> simp

@[simp] theorem eval_add (ρ : ℕ → Bool) (p q : MPoly) :
    eval ρ (add p q) = (eval ρ p ^^ eval ρ q) := by
  induction p generalizing q with
  | nil => simp [add]
  | cons m p ih =>
    rw [add, eval_addAux ρ m _ p ih, eval_cons, Bool.xor_assoc]

/-- The value of the sum of a list of polynomials. -/
private def sumEval (ρ : ℕ → Bool) (ps : List MPoly) : Bool :=
  ps.foldr (fun p b => eval ρ p ^^ b) false

private theorem sumEval_map_append (ρ : ℕ → Bool) (a : ℕ) (q : MPoly) (l : List MPoly) :
    sumEval ρ (q.map (fun b => [a ||| b]) ++ l) = ((mEval ρ a && eval ρ q) ^^ sumEval ρ l) := by
  induction q with
  | nil => simp [sumEval]
  | cons n q ihq =>
    simp only [List.map_cons, List.cons_append, sumEval, List.foldr_cons, eval_cons,
      eval_nil, mEval_or, Bool.xor_false] at ihq ⊢
    rw [ihq]
    cases mEval ρ a <;> cases mEval ρ n <;> simp

@[simp] theorem eval_mul (ρ : ℕ → Bool) (p q : MPoly) :
    eval ρ (mul p q) = (eval ρ p && eval ρ q) := by
  unfold mul
  rw [Anf.eval_treeSum add [] (eval ρ) (eval_add ρ) (eval_nil ρ)]
  change sumEval ρ _ = _
  induction p with
  | nil => rfl
  | cons m p ih =>
    rw [List.flatMap_cons, sumEval_map_append, ih, eval_cons]
    cases mEval ρ m <;> cases eval ρ p <;> cases eval ρ q <;> simp

/-! ### Substitutions -/

/-- The value at `ρ` updated at `v` by `b`: the value at `ρ` plus `b` times the coefficient. -/
private theorem eval_update_xor (ρ : ℕ → Bool) (v : ℕ) (b : Bool) (p : MPoly) :
    eval (Function.update ρ v (ρ v ^^ b)) p = (eval ρ p ^^ (eval ρ (coeff v p) && b)) := by
  induction p with
  | nil => simp [coeff]
  | cons m p ih =>
    by_cases hv : m.testBit v = true
    · have hm : ∀ w, (m ^^^ 2 ^ v).testBit w = true →
          Function.update ρ v (ρ v ^^ b) w = ρ w := by
        intro w hw
        rw [Function.update_of_ne]
        rintro rfl
        simp [Nat.testBit_xor, hv] at hw
      have hsplit : ∀ ρ' : ℕ → Bool, mEval ρ' m = (ρ' v && mEval ρ' (m ^^^ 2 ^ v)) := by
        intro ρ'
        rw [Bool.eq_iff_iff, Bool.and_eq_true, mEval_eq_true, mEval_eq_true]
        simp only [Nat.testBit_xor, Nat.testBit_two_pow]
        constructor
        · intro h
          refine ⟨h v hv, fun w hw => h w ?_⟩
          by_cases hwv : v = w
          · subst hwv
            exact hv
          · simpa [hwv] using hw
        · rintro ⟨h1, h2⟩ w hw
          by_cases hwv : v = w
          · subst hwv
            exact h1
          · exact h2 w (by simpa [hwv] using hw)
      have hc : coeff v (m :: p) = (m ^^^ 2 ^ v) :: coeff v p := by
        simp [coeff, hv]
      rw [hc, eval_cons, eval_cons, eval_cons, ih, hsplit, hsplit ρ, mEval_congr hm]
      simp only [Function.update_self]
      cases ρ v <;> cases b <;> cases mEval ρ (m ^^^ 2 ^ v) <;> cases eval ρ p <;>
        cases eval ρ (coeff v p) <;> rfl
    · have hc : coeff v (m :: p) = coeff v p := by
        simp [coeff, hv]
      have hm' : mEval (Function.update ρ v (ρ v ^^ b)) m = mEval ρ m := by
        refine mEval_congr fun w hw => ?_
        rw [Function.update_of_ne]
        rintro rfl
        exact hv hw
      rw [hc, eval_cons, eval_cons, ih, hm', Bool.xor_assoc]

/-- **The substitution `v ↦ v + g`**: the value of `substVar v g p` at `ρ` is the value of `p` at
`ρ` with `v` replaced by `ρ v + g`. -/
theorem eval_substVar (ρ : ℕ → Bool) (v : ℕ) (g p : MPoly) :
    eval ρ (substVar v g p) = eval (Function.update ρ v (ρ v ^^ eval ρ g)) p := by
  rw [eval_update_xor, substVar, eval_add, eval_mul]

end MPoly

/-- The substitution `x₀ ↦ x₀ + x₁` in `x₀x₂` (the mask `5`) gives `x₀x₂ + x₁x₂`. -/
private example : MPoly.substVar 0 (MPoly.var 1) [5] = [5, 6] := by decide +kernel

end Cslib.Digital
