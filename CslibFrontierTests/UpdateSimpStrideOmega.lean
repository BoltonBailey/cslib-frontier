/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of update_simp, stride_omega, and PackedSlice)

public import CslibFrontier.Tactic.UpdateSimp
public import CslibFrontier.DataStructure.Dictionary.WordRAM.PackedSlice
public import CslibFrontier.Computability.WordRAM.Allocation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Tests for `update_simp`, `stride_omega`, and `PackedSlice`

Exercises ordinary `module` client access (without `import all`) across:
* `update_simp` and `reduceUpdate`: chained `Function.update`, conditional `ite` peeling without
  `split_ifs`, `let`-binding preservation on deep conditional chains, `Data.write`/`Data.set`
  projections, hypothesis rewriting (`at h ⊢`), and head definition unfolding;
* `stride_omega`: 2D strided bounds across all product orientations, strided injectivity and
  distinctness via trichotomy, monotone `2 ^ k` and same-exponent bounds, variable-divisor
  `div`/`mod` identities and comparison bridges, and `@[wram_arith]` unfolding;
* `PackedSlice`: concrete nonvacuous `WriteOutside` and `DisjointIntervals` witnesses, plus
  `packedView_congr` and `packedView_writePacked_disjoint`;
* `#guard_msgs` failure diagnostics and state-restoration checks.
-/

public section

namespace UpdateSimpStrideOmegaTest

open Cslib.WordRAM
open Cslib.Tactic.UpdateSimp (reduceUpdate)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## 1. `stride_omega`: 2D strided bounds, trichotomy, `2 ^ k`, and `div`/`mod` -/

/-- Tagged bucket-start helper for testing `@[wram_arith]` unfolding inside `stride_omega`. -/
@[wram_arith, expose] def bucketBase (base b S : ℕ) : ℕ := base + b * S
/-- Tagged total-end helper for testing `@[wram_arith]` unfolding inside `stride_omega`. -/
@[wram_arith, expose] def totalEnd (base B S : ℕ) : ℕ := base + B * S

section StrideOmegaTests

variable {a b B s r r' e₁ e₂ w q n D : ℕ}

-- 2D strided bounds across all four factor orientations (`a * s`, `s * a`)
example (hab : a < b) (hr : r < s) : a * s + r < b * s := by
  fail_if_success omega
  stride_omega

example (hab : a < b) (hr : r < s) : s * a + r < b * s := by stride_omega

example (hab : a < b) (hr : r < s) : a * s + r < s * b := by stride_omega

example (hab : a < b) (hr : r < s) : s * a + r < s * b := by stride_omega

example (hab : a ≤ b) : s * a ≤ b * s := by stride_omega

-- `@[wram_arith]` unfolding combined with 2D strided bounds
example (hb : b < B) (hr : r < s) : bucketBase a b s + r < totalEnd a B s := by
  stride_omega

-- Strided trichotomy: injectivity and disequality without knowing the order of `(a, b)`
example (hr : r < s) (hr' : r' < s) (heq : a * s + r = b * s + r') : a = b ∧ r = r' := by
  constructor <;> stride_omega

example (hr : r < s) (hr' : r' < s) (hne : ¬(a = b ∧ r = r')) :
    a * s + r ≠ s * b + r' := by
  stride_omega

-- Monotone `2 ^ k` bounds, doubling step `2 * 2 ^ e₁ ≤ 2 ^ e₂`, and order injectivity
example (h : e₁ < e₂) : 2 ^ e₁ + 2 ^ e₁ ≤ 2 ^ e₂ := by
  fail_if_success omega
  stride_omega

example (h : e₁ ≤ e₂) (hx : a < 2 ^ e₁) : Fits e₂ a := by stride_omega

example (heq : 2 ^ e₁ = 2 ^ e₂) : e₁ = e₂ := by stride_omega

-- Chained strided product inside `2 ^ (…)` exponent
example (ha : a < b) (hfit : 2 ^ (b * s) ≤ 2 ^ w) (hx : r < 2 ^ ((a + 1) * s)) :
    Fits w r := by
  stride_omega

-- Variable-divisor `div`/`mod`: `div_le_self`, `mod_le`, `mod_lt` (via product positivity),
-- Euclidean `(q * s + r) / s = q` & `% s = r` in all 4 sum/product orientations, and `div < m`
example (hfit : Fits w q) : Fits w (q / n % D) ∧ Fits w (q % D / n) :=
  ⟨by stride_omega, by stride_omega⟩

example (hlt : q < n * D) : q / D < n ∧ q % n < n :=
  ⟨by stride_omega, by stride_omega⟩

example (hr : r < s) :
    (q * s + r) / s = q ∧ (q * s + r) % s = r ∧
    (s * q + r) / s = q ∧ (s * q + r) % s = r ∧
    (r + q * s) / s = q ∧ (r + q * s) % s = r ∧
    (r + s * q) / s = q ∧ (r + s * q) % s = r := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> stride_omega

-- Right-aligned `(a / s) * s + a % s = a` and quotient-product coupling in strided bounds:
-- quotient substitution, div/mod reconstruction, `Fin (n / s)` indexing, indirect Euclidean
-- uniqueness without rewriting, predecessor division, and exact multiples.
example : a / s * s + a % s = a ∧ a / s * s ≤ a :=
  ⟨by stride_omega, by stride_omega⟩

example (hk : a / s = n) : n * s + a % s = a := by stride_omega

example (hq : a / s = b / s) (hr : a % s = b % s) : a = b := by stride_omega

example (p : Fin (n / s)) (i : Fin s) : p.val * s + i.val < n := by stride_omega

example (ha : a = q * s + r) (hr : r < s) : a / s = q ∧ a % s = r :=
  ⟨by stride_omega, by stride_omega⟩

example (hs : 0 < s) (hm : a % s ≠ 0) : (a - 1) / s = a / s := by stride_omega

example (hs : 0 < s) : (q * s) / s = q ∧ (q * s) % s = 0 ∧ (s * q) / s = q ∧ (s * q) % s = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> stride_omega

end StrideOmegaTests

/-! ## 2. `update_simp` and `reduceUpdate`: linear conditional peeling & `let` sharing -/

/-- Sample map update with nested `let`-bound conditional writes, modeling `gmPushSlab`. -/
private def sampleChain (S : ℕ) (f : ℕ → ℕ) (b q p : ℕ) : ℕ → ℕ :=
  let f₁ := Function.update (Function.update f (100 + 2 * p) b) (100 + 2 * p + 1) q
  let f₂ := if 0 < q then Function.update f₁ (50 + p) 99 else f₁
  let f₃ := if q < S then Function.update f₂ (10 + b * S + q) p else f₂
  Function.update f₃ 0 (p + 1)

section UpdateSimpTests

-- Peeling a conditional chain WITHOUT splitting undecided `if` guards (`0 < q`, `q < S`)
example (S : ℕ) (f : ℕ → ℕ) (b b' q s p : ℕ)
    (hs : s < S) (hne : ¬(b' = b ∧ s = q)) :
    sampleChain S f b q p (10 + b' * S + s) =
      (if 0 < q then Function.update
        (Function.update (Function.update f (100 + 2 * p) b) (100 + 2 * p + 1) q)
        (50 + p) 99 else
        Function.update (Function.update f (100 + 2 * p) b) (100 + 2 * p + 1) q)
        (10 + b' * S + s) := by
  update_simp [sampleChain]

-- Reading disjoint low header slot `1` collapses all 4 `let`/conditional layers to `f 1`
example (S : ℕ) (f : ℕ → ℕ) (b q p : ℕ) :
    sampleChain S f b q p 1 = f 1 := by
  update_simp [sampleChain]

/-- Deep `let`-chain of 12 independent undecided conditional updates: `split_ifs` would create
`2 ^ 12 = 4096` branches, whereas `update_simp` peels linearly in `O(12)` steps. -/
private def deepChain (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ) : ℕ → ℕ :=
  let g1 := if P 1 then Function.update f 1 10 else f
  let g2 := if P 2 then Function.update g1 2 20 else g1
  let g3 := if P 3 then Function.update g2 3 30 else g2
  let g4 := if P 4 then Function.update g3 4 40 else g3
  let g5 := if P 5 then Function.update g4 5 50 else g4
  let g6 := if P 6 then Function.update g5 6 60 else g5
  let g7 := if P 7 then Function.update g6 7 70 else g6
  let g8 := if P 8 then Function.update g7 8 80 else g7
  let g9 := if P 9 then Function.update g8 9 90 else g8
  let g10 := if P 10 then Function.update g9 10 100 else g9
  let g11 := if P 11 then Function.update g10 11 110 else g10
  if P 12 then Function.update g11 12 120 else g11

example (f : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P] :
    deepChain P f 0 = f 0 := by
  update_simp [deepChain]

-- Conditional `then` and `else` updates with distinct base functions and matched indices
example (f g : ℕ → ℕ) (p : Prop) [Decidable p] (k : ℕ) :
    (if p then Function.update f (k + 1) 7 else Function.update g (k + 2) 8) k =
      (if p then f else g) k := by
  update_simp

example (f g : ℕ → ℕ) (a k : ℕ) :
    (if k = a then Function.update f a 42 else g) k = if k = a then 42 else g k := by
  update_simp

-- Nested `Function.update` inside the index argument of an outer `Function.update`
example (td dt : ℕ → ℕ) (n c t : ℕ) (ht : t < n) (hne : td t ≠ c) :
    Function.update dt c n (Function.update td n c t) = dt (td t) := by
  update_simp

example (td dt : ℕ → ℕ) (n c : ℕ) :
    Function.update dt c n (Function.update td n c n) = n := by
  update_simp

-- `Data.write` / `Data.set` projections and hypothesis rewriting `at h ⊢`
example (d : Data 4) (a : ℕ)
    (h : ((d.write (a + 1) 99).set 2 7).mem a = 5) :
    ((if a < 10 then d.write (a + 2) 88 else d.set 1 3).mem a) = 5 := by
  update_simp at h ⊢
  exact h

-- `reduceUpdate` simproc inside `simp only`
example (f : ℕ → ℕ) (i : ℕ) :
    Function.update (Function.update f (i + 1) 9) i 4 i +
      Function.update f (i + 2) 7 i = 4 + f i := by
  simp only [reduceUpdate]

-- General structure projections (`{ s with f := Function.update ... }.f k` and `let`-bound structs)
private structure ToyState where
  arr : ℕ → ℕ
  tag : ℕ

example (s : ToyState) (a : ℕ) :
    let s₁ : ToyState := { s with arr := Function.update s.arr (a + 1) 7 }
    let s₂ : ToyState := { s₁ with arr := Function.update s₁.arr (a + 2) 9 }
    s₂.arr a = s.arr a ∧ (if a < 5 then s₂ else s₁).arr a = s.arr a := by
  intro s₁ s₂
  update_simp
  exact ⟨rfl, rfl⟩

-- `let`-bound `Data.set` chains (`set y₁ := y.set ...`)
example (y : Data 4) :
    let y₁ := y.set 0 10
    let y₂ := y₁.set 1 20
    y₂.regs 2 = y.regs 2 ∧ y₂.regs 0 = 10 := by
  intro y₁ y₂
  update_simp
  exact ⟨rfl, rfl⟩

-- Local (including newly introduced) and quantified equality rewrites + recursive defs
example (x : Data 4) (b k : ℕ)
    (h : ∃ y : Data 4, y.mem = Function.update (Function.update x.mem b 11) (b + 1) 22)
    (hk : k < b) :
    ∃ y : Data 4, y.mem k = x.mem k ∧ y.mem b = 11 := by
  obtain ⟨y, hym⟩ := h
  refine ⟨y, ?_, ?_⟩
  · update_simp [hym]
  · update_simp [hym]

private def stepToy (s : ToyState) : ToyState :=
  { s with arr := Function.update (Function.update s.arr 0 1) 1 2 }

private theorem stepToy_eq (s : ToyState) :
    let next := Function.update s.arr 0 1
    (stepToy s).arr = Function.update next 1 2 := rfl

private def iterToy : ℕ → ToyState → ToyState
  | 0, s => s
  | n + 1, s => stepToy (iterToy n s)

example (s : ToyState) (n k : ℕ) (hk : 2 ≤ k) :
    (iterToy (n + 1) s).arr k = (iterToy n s).arr k := by
  update_simp [iterToy, stepToy_eq]

-- Non-instance `Decidable` and `Classical.propDecidable` on projected `ite`
example (p : Prop) (d₁ : Decidable p) [Decidable p] (s : ToyState) (a k : ℕ) (h : k ≠ a) :
    (@ite ToyState p d₁ { s with arr := Function.update s.arr a 7 } s).arr k = s.arr k ∧
    (@ite ToyState p (Classical.propDecidable p)
      { s with arr := Function.update s.arr a 7 } s).arr k = s.arr k := by
  update_simp
  exact ⟨rfl, rfl⟩

-- Dependent structure projections never crash `apply_ite` or `mkCongrArg`
private structure DepState where
  n : ℕ
  f : Fin n → ℕ

example (p : Prop) [Decidable p] (s₁ s₂ : DepState) (hs : s₁ = s₂)
    (g : ℕ → ℕ) (a k : ℕ) (h : k ≠ a) (i : Fin (if p then s₁ else s₂).n) (j : Fin s₁.n) :
    Function.update g a 7 k + (if p then s₁ else s₂).f i + s₁.f j =
      g k + (if p then s₁ else s₂).f i + s₁.f j ∧ s₁ = s₂ :=
  ⟨by update_simp [hs], hs⟩

-- Partially-applied non-recursive `def` still unfolds when `eq_1` has higher arity,
-- preserving `Simp.Result`'s reducible-defeq invariant on non-top-level and `let`-body calls
private def testMapParam (f : ℕ → ℕ) (a v k : ℕ) : ℕ := Function.update f a v k

private def testLetParam (f : ℕ → ℕ) (a v k : ℕ) : ℕ :=
  let g := Function.update f a v
  g k

example (P : ℕ → Prop) (f g : ℕ → ℕ) (a v c k : ℕ) (h : k ≠ a) (hc : f k ≠ c)
    (hP : P (f k)) (hp : P (testMapParam f a v k)) :
    testMapParam f a v k = f k ∧ P (testMapParam f a v k) ∧ P (testLetParam f a v k) ∧
      Function.update g c 99 (testMapParam f a v k) = g (f k) ∧ P (f k) := by
  update_simp [testMapParam] at hp
  refine ⟨by update_simp [testMapParam], by update_simp [testMapParam]; exact hP,
    by update_simp [testLetParam]; exact hP, by update_simp [testMapParam], hp⟩

-- Semireducible structure type alias inside `ite` never crashes `reduceProj?`
private def ToyAlias : Type := ToyState

example (p q : Prop) [Decidable p] [Decidable q] (s₁ s₂ : ToyAlias) (f g : ℕ → ℕ) (a k : ℕ)
    (h : k ≠ a) (hs : s₁ = @ite ToyAlias p _ ⟨Function.update f a 7, 0⟩ ⟨f, 0⟩) :
    Function.update g a 7 k + (if p then s₁ else s₂).arr k = g k + (if p then s₁ else s₂).arr k ∧
      Function.update g a 7 k + (if p then (if q then s₁ else s₂).arr else g) k =
        g k + (if p then (if q then s₁ else s₂).arr else g) k ∧
      s₁.arr k = f k :=
  ⟨by update_simp, by update_simp, by update_simp [hs]⟩

-- Non-`Data` nested `ite` projection with no `Function.update` makes no spurious progress
example (p q : Prop) [Decidable p] [Decidable q] (s₁ s₂ : ToyState) (g : ℕ → ℕ) (k : ℕ)
    (h : (if p then (if q then s₁ else s₂).arr else g) k = 0) :
    (if p then (if q then s₁ else s₂).arr else g) k = 0 := by
  fail_if_success update_simp
  exact h

-- Local equality hypothesis shadows global constant of the same name (`testMapParam`)
example (f g : ℕ → ℕ) (a k : ℕ) (h : k ≠ a) (testMapParam : f = Function.update g a 7) :
    f k = g k := by
  update_simp [testMapParam]

-- Ground `Fin` updates: false `k = a` checks must not emit bogus `decide` proofs (`update_simp`
-- and `reduceUpdate`), and non-reducing `Classical.propDecidable` ground guards fail safely
example (f5 : Fin 5 → ℕ) (f2 : Fin 2 → ℕ) (a b c : ℕ) :
    Function.update (Function.update (Function.update f5 2 a) 3 b) 4 c 3 = b ∧
      Function.update (Function.update f2 0 a) 1 b 0 = a ∧
      (@ite ℕ (∃ n : ℕ, n = 0) (Classical.propDecidable _) 10 20) = 10 := by
  refine ⟨by update_simp, by simp only [reduceUpdate], ?_⟩
  let _ : Decidable (∃ n : ℕ, n = 0) := Classical.propDecidable _
  fail_if_success update_simp
  simp

-- Symbolic-modulus `Fin` literals: `(2 : Fin (11 + r)) ≠ 1` discharges via `omega` without
-- calling `decide`, whereas unconstrained `Fin (n + 1)` refuses (counterexample `n = 0`)
example (r : ℕ) (f : Fin (11 + r) → ℕ) (v₁ v₂ : ℕ) :
    Function.update (Function.update f 1 v₁) 7 v₂ 2 = f 2 := by
  update_simp

example (n : ℕ) (f : Fin (n + 1) → ℕ) (v : ℕ) (h : Function.update f 1 v 2 = f 2) :
    Function.update f 1 v 2 = f 2 := by
  fail_if_success update_simp
  exact h

-- `Fin.mk`, `Fin.castAdd`, and unfolded `Fin`-returning definitions via `Fin.ne_of_val_ne`
private def testFinReg (j : Fin 3) : Fin 128 := ⟨91 + j.val, by omega⟩

example (f : Fin 128 → ℕ) (i : Fin 128) (hi : i.val < 88 ∨ 96 ≤ i.val) (v : ℕ) :
    Function.update f (testFinReg 2) v i = f i := by
  update_simp [testFinReg]

example (r : ℕ) (f : Fin (r + 5) → ℕ) (b : Fin r) (v₁ v₂ : ℕ) :
    Function.update (Function.update f ⟨r + 4, by omega⟩ v₁) ⟨r + 1, by omega⟩ v₂
      (Fin.castAdd 5 b) = f (Fin.castAdd 5 b) := by
  update_simp

-- `Data.havoc_mem` reduces directly (applied and unapplied), and `update_simp using` simplifies
-- both goal and hypothesis types before closing
example (c : Code .standard 4) (x : Data 4) (v : Fin 4 → ℕ) (m : ℕ → ℕ) (a : ℕ)
    (P : (ℕ → ℕ) → Prop) (hP : P (Data.havoc c x v m).mem) (hm : m a = 5) :
    ((Data.havoc c x v m).write (a + 1) 9).mem a = 5 ∧ P ((Data.havoc c x v m).set 0 7).mem := by
  refine ⟨by update_simp using hm, by update_simp using hP⟩

-- `let`-wrapped structure projection push (`reduceProj?` `.letE` branch)
private def letWrappedData (x : Data 4) : Data 4 :=
  let a := x.set 0 10; a.set 1 20

-- `let`-wrapped projection push and `update_simp using` elaboration (`⟨...⟩`, `.inl`, `at`+`using`,
-- `try` / `fail_if_success` recovery, explicit `?_` subgoals, and `_` rejection)
example (x : Data 4) (i : Fin 4) (_ : 2 ≤ i.val) (a b : ℕ) (h1 : x.mem a = 5) (h2 : x.regs 0 = 7)
    (ha : a < 5) (hp : ∀ k, k < 5 → x.mem k = 5) (_hbad : b = 99) :
    (letWrappedData x).regs i = x.regs i ∧
      ((x.write (a + 1) 9).mem a = 5 ∧ (x.set 1 3).regs 0 = 7) ∧
      ((x.write (a + 1) 9).mem a = 5 ∨ False) ∧
      (x.write (a + 1) 9).mem a = 5 ∧ (x.write (a + 1) 9).mem a = 5 := by
  refine ⟨by update_simp [letWrappedData], ?_, ?_, ?_, ?_⟩
  · fail_if_success update_simp at h1 using h1
    try update_simp using ⟨_hbad, _hbad⟩
    update_simp using ⟨h1, h2⟩
  · fail_if_success update_simp using .inl _hbad
    update_simp using .inl h1
  · fail_if_success update_simp using hp a _
    update_simp using hp a ?_
    exact ha
  · update_simp using ?_
    exact h1

-- Outer metavariable safety: `tryDecide?`, `tryFinValNe?`, and quantified/reducible exact
-- hint probes never assign outer mvars
example {α : Type} [DecidableEq α] (r : ℕ) (f2 : Fin 2 → ℕ) (f : Fin (r + 5) → ℕ) (b : Fin r)
    (g : α → ℕ) (p : α → α) (a k : α) (v : ℕ) (hq : ∀ j : α, p j ≠ a)
    (hfail : Function.update g a v k = g k) :
    ∃ x : ℕ, Function.update f2 0 v 1 = f2 1 ∧
      Function.update f ⟨r + 4, by omega⟩ v (Fin.castAdd 5 b) = f (Fin.castAdd 5 b) ∧
      Function.update g a v (p k) = g (p k) ∧ Function.update g a v k = g k ∧ x = 42 := by
  refine ⟨?x, ?h1, ?h2, ?h3, ?h4, ?h5⟩
  case h1 => update_simp
  case h2 => update_simp
  case h3 => update_simp [hq]
  case h4 =>
    fail_if_success update_simp [hq]
    exact hfail
  case h5 => exact rfl

-- Non-arithmetic updates (`α`): `extraHints`, symmetric `Ne`, `a = b → False` lambdas, quantified
-- hints, exotic `DecidableEq`, non-`rfl` closed `decide`, reducible `Fin.mk`, `by_cases` `¬(k = a)`
example {α : Type} (inst₁ : DecidableEq α) [DecidableEq α] (f : α → ℕ) (f2 : Fin 2 → ℕ)
    (P : ℕ → Prop) (p : α → α) (a k : α) (v n i j : ℕ) (g : Fin n → ℕ) (hi₁ hi₂ : i < n)
    (hj : j < n) (hsym : a ≠ k) (hquant : ∀ t, p t ≠ a) (hP : k = a → False) (hdec : P (f2 1))
    (hne : (⟨i, hi₁⟩ : Fin n) ≠ ⟨j, hj⟩) :
    @Function.update α (fun _ => ℕ) inst₁ f a v k = f k ∧ Function.update f a v k = f k ∧
      Function.update f a v (p k) = f (p k) ∧ P (Function.update f2 0 v 1) ∧
      Function.update g ⟨j, hj⟩ v ⟨i, hi₂⟩ = g ⟨i, hi₂⟩ ∧
      Function.update f a v k = (if k = a then v else f k) := by
  refine ⟨by update_simp [hsym], by update_simp [hP], by update_simp [hquant],
    by update_simp using hdec, by update_simp [hne], ?_⟩
  by_cases h : k = a
  · subst h
    update_simp
  · update_simp

-- Adversarial: `reduceUpdate`/`update_simp` isolate cache across `dite`/`∀` and keep memoization
-- (closed `Fin 2` `Ne`/`symm Ne`, `Bool`, open `¬ (k = a)` / `k ≠ a`, `∀`, and deep shared apps)
example {α : Type} [DecidableEq α] (f : α → ℕ) (f2 : Fin 2 → ℕ) (fb : Bool → ℕ) (g : ℕ → ℕ)
    (a k : α) (v : ℕ) (P : k ≠ a → ℕ → Prop) (Q : ℕ → Prop) :
    ((if _ : (1 : Fin 2) ≠ 0 then g (Function.update f2 0 v 1) else 0) +
        g (Function.update f2 0 v 1) = g (f2 1) + g (f2 1)) ∧
      ((if _ : (0 : Fin 2) ≠ 1 then Function.update f2 0 v 1 else 0) +
        Function.update f2 0 v 1 = f2 1 + f2 1) ∧
      ((if _ : (true : Bool) ≠ false then g (Function.update fb false v true) else 0) +
        g (Function.update fb false v true) =
        (if _ : (true : Bool) ≠ false then g (fb true) else 0) +
          g (Function.update fb false v true)) ∧
      ((if _ : ¬ (k = a) then g (Function.update f a v k) else 0) + g (Function.update f a v k) =
        (if _ : ¬ (k = a) then g (f k) else 0) + g (Function.update f a v k)) ∧
      ((if _ : k ≠ a then g (Function.update f a v k) else 0) + g (Function.update f a v k) =
        (if _ : k ≠ a then g (f k) else 0) + g (Function.update f a v k)) ∧
      (g (Function.update f a v k) + (if _ : k = a then g (Function.update f a v k) else
          g (Function.update f a v k)) =
        g (Function.update f a v k) + if _ : k = a then g v else g (f k)) ∧
      (((∀ h : k ≠ a, P h (Function.update f a v k)) ∧ Q (Function.update f a v k)) ↔
        ((∀ h : k ≠ a, P h (f k)) ∧ Q (Function.update f a v k))) ∧
      (let t x := g (g (g (g (g (g (g (g (g (g (g (g (g (g (g (g (g (g x)))))))))))))))));
        t (Function.update f2 1 v 0) = t (f2 0)) := by
  refine ⟨by simp only [reduceUpdate, dite_eq_left (by decide : (1 : Fin 2) ≠ 0)],
    by simp only [reduceUpdate, dite_eq_left (by decide : (0 : Fin 2) ≠ 1)], ?_, ?_, ?_,
    by update_simp, by update_simp using Iff.rfl, by update_simp⟩
  · fail_if_success simp only [reduceUpdate]
    simp +contextual only [reduceUpdate]
  · fail_if_success simp only [reduceUpdate]
    simp +contextual only [reduceUpdate]
  · fail_if_success simp only [reduceUpdate]
    update_simp

-- Adversarial: huge single/nested/`let`-bound powers & shifts fail fast without stalling, warnings,
-- or `Omega` crashes (`SIGFPE` / `INTERNAL PANIC`), unused huge-power hyps/lets do not block
-- unrelated goals, `update_simp using` guards `isDefEq`, and level mvars are rejected
private theorem univNe.{u} (α : Type u) (x : ℕ) : x + 1 ≠ 0 :=
  let _ := α
  Nat.succ_ne_zero x

private abbrev NoOp (P : Prop) : Prop := P → P

private abbrev UFail (fn : ℕ → ℕ) (v x : ℕ) : Prop :=
  NoOp (Function.update fn x v (x + 1) = fn (x + 1))

private abbrev UFailOpt (f : Option ℕ → ℕ) (v x : ℕ) : Prop :=
  NoOp (Function.update f (some x) v (some (x + 1)) = f (some (x + 1)))

example (f : Option ℕ → ℕ) (fn : ℕ → ℕ) (a k v y : ℕ) (_hbig : 2 ^ (2 ^ 65) ≤ y)
    (_hne : k ≠ a) (_hu : fn k = (2 ^ (2 ^ 65)) ^ 1) :
    Function.update fn 0 v (k + 1) = fn (k + 1) ∧ Function.update fn 0 v (k + 1) = fn (k + 1) ∧
    (let big := 2 ^ (2 ^ 65); let _hb : big ≤ big := le_rfl
      Function.update fn (a + 1) v a = fn a) ∧
    (let m := 1000000; UFailOpt f v (2 ^ m)) ∧
    NoOp (Function.update fn a v k = 2 ^ (2 ^ 65)) ∧
    UFailOpt f v (((((2 ^ 64) ^ 64) ^ 64) ^ 64) ^ 64) ∧
    UFail fn v (((2 ^ 10000) ^ 10000) ^ 10000) ∧ UFail fn v (2 ^ (2 ^ 65)) ∧
    UFail fn v (1 <<< 100000000000000000000) ∧
    NoOp ((if ((((((((((2 ^ 10) ^ 10) ^ 10) ^ 10) ^ 10) ^ 10) ^ 10) ^ 10) ^ 10) ^ 10) = 0
      then (1 : ℕ) else 2) = 2) := by
  refine ⟨by update_simp [univNe PUnit], by update_simp [univNe PUnit k], ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro big _hb
    update_simp
  · intro m h
    fail_if_success update_simp
    exact h
  · intro h
    fail_if_success update_simp [_hne] using _hu
    exact h
  all_goals
    intro h
    fail_if_success update_simp
    exact h

end UpdateSimpTests

/-! ## 3. `PackedSlice`: concrete nonvacuous instances and disjoint slice views -/

section PackedSliceTests

-- Nonvacuous concrete instance of `WriteOutside`, `DisjointIntervals`, `packedView_congr`,
-- and `packedView_writePacked_disjoint`
example :
    let mem : ℕ → ℕ := fun _ => 0
    let mem' := writePacked 10 4 64 mem 2 13
    let mem₂ := Function.update mem' 50 999
    WriteOutside 10 (10 + packedWords 8 4 64) mem mem' ∧
    DisjointIntervals 10 (10 + packedWords 8 4 64) 30 (30 + packedWords 8 4 64) ∧
    readPacked 10 4 64 mem' 2 = 13 ∧
    (fun i => if i < 8 then readPacked 10 4 64 mem₂ i else 0) =
      (fun i => if i < 8 then readPacked 10 4 64 mem' i else 0) ∧
    (fun i => if i < 8 then readPacked 30 4 64 mem' i else 0) =
      (fun i => if i < 8 then readPacked 30 4 64 mem i else 0) := by
  intro mem mem' mem₂
  have hw : 0 < 64 := by decide
  have hidx : 2 < 8 := by decide
  have hdisj : DisjointIntervals 10 (10 + packedWords 8 4 64) 30 (30 + packedWords 8 4 64) :=
    Or.inl (by unfold packedWords; decide)
  refine ⟨writePacked_writeOutside hw hidx le_rfl le_rfl mem, hdisj,
    readPacked_writePacked_self 10 4 64 mem 2 (by decide),
    packedView_congr hw fun addr haddr => ?_,
    packedView_writePacked_disjoint hw hidx hdisj.symm mem⟩
  have hpw : packedWords 8 4 64 = 3 := by decide
  dsimp only [mem₂]
  update_simp

end PackedSliceTests

/-! ## 4. Failure diagnostics (`#guard_msgs`) and state restoration -/

/--
error: stride_omega: could not close goal with `omega`
-/
#guard_msgs (substring := true) in
example (a b s : ℕ) (h : a ≤ b) : a * s + s ≤ b * s := by
  stride_omega

/--
error: update_simp: made no progress on target
-/
#guard_msgs in
example (f : ℕ → ℕ) (a k : ℕ) : Function.update f a 1 k = f k := by
  update_simp

-- Failed calls restore state cleanly
example (a b : ℕ) (h : a < b) : a ≤ b := by
  fail_if_success update_simp
  fail_if_success (have : b < a := by stride_omega)
  omega

end UpdateSimpStrideOmegaTest
