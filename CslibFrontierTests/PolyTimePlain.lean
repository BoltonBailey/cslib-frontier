/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
meta import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.Id
import Mathlib.Basic.NNReal.Basic

/-! Plain polynomial time, `P` and `NP` against upstream plain machines, in both directions:
upstream
machines with no tidiness or space guarantees give library certificates, and library certificates,
including the verifier for SAT, give upstream machines within polynomial time and space. The plain
predicate `Turing.MultiTapeTM.ComputableInPolyTime` is proved by `fun_prop` and `polytime` from
plain hypotheses, with the limits of `fun_prop` tested below. -/

set_option linter.privateModule false

namespace CslibFrontierTests.PolyTimePlain

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### From upstream machines to the library and back -/

/-- The words equal to `[true]`, a problem on an infinite type. -/
private def single : Set (List Bool) := {[true]}

/-- Upstream's almost-constant machine decides `single` in constant time and zero space. -/
private theorem exists_decidableInTimeAndSpace_single :
    ∃ c, DecidableInTimeAndSpace single encBits (fun _ => c) (fun _ => 0) :=
  computableInTimeAndSpace_of_exists_finite_ne ⟨false, by
    convert Set.finite_singleton [true] using 1
    ext w
    by_cases hw : w ∈ single <;> simp_all [indicator, single]⟩

/-- Words whose first bit is set. -/
private def firstBit : Set (List Bool) := {w | w.headD false = true}

private theorem firstBit_mem_P : firstBit ∈ P encBits :=
  ⟨fun w => w.headD false, by polytime, fun _ => Iff.rfl⟩

/-- Upstream's copy and almost-constant machines certify library `ComputableInPolyTime` and
`P` membership; conversely, library `P`, `polytime`, and `NP` (`SAT`) certificates yield upstream
machines within polynomial time and space, and time bounds space linearly. -/
example :
    ComputableInPolyTime (id : List Bool → List Bool) encBits encBits ∧
    single ∈ P encBits ∧
    (∃ t s : ℕ → ℕ, PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
      DecidableInTimeAndSpace firstBit encBits (fun w => t w.length) (fun w => s w.length)) ∧
    (∃ t s : ℕ → ℕ, PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
      ComputableInTimeAndSpaceOfLength
        (fun word : List Bool => word.foldl (fun reversed bit => bit :: reversed) [])
        encBits encBits t s) ∧
    (∃ (p : Polynomial ℕ) (V : Logic.PL.CNF ℕ × List Bool → Bool) (t s : ℕ → ℕ),
      PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
        ComputableInTimeAndSpaceOfLength V (encProd encCNF encBits) encBool t s ∧
          (∀ a, a ∈ SAT ↔ ∃ w : List Bool, w.length = p.eval (encCNF a).length ∧ V (a, w) = true)) ∧
    (∃ c, ComputableInTimeAndSpace (id : List Bool → List Bool) encBits encBits
      (fun w => w.length + 1) (fun w => c * (w.length + 1) + c)) := by
  refine ⟨ComputableInTimeAndSpace.computableInPolyTime (t := fun n => n + 1) (by fun_prop)
      computableInTimeAndSpace_id,
    ?_,
    mem_P_iff_exists_decidableInTimeAndSpace.mp firstBit_mem_P,
    (by polytime : ComputableInPolyTime
      (fun word : List Bool => word.foldl (fun reversed bit => bit :: reversed) [])
      encBits encBits).exists_bounds,
    mem_NP_iff_exists_computableInTimeAndSpaceOfLength.mp SAT.mem_NP,
    computableInTimeAndSpace_id.exists_space_linear⟩
  obtain ⟨c, h⟩ := exists_decidableInTimeAndSpace_single
  exact mem_P_of_decidableInTimeAndSpace (t := fun _ => c) (s := fun w => 2 ^ w.length)
    (by fun_prop) (h.mono (fun _ => le_rfl) (fun _ => Nat.zero_le _))

/-! ### Plain polynomial time -/

section Plain

variable {α : Type} {enc : α ↪ List Bool}

/-- Plain polynomial-time conversions, `fun_prop` and `polytime` closure under conditionals, pairs,
projections, list lengths, negations, and `PolyTimeReducible` / `P` membership. -/
example {β γ : Type} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f g : α → Bool} (hf : ComputableInPolyTime f enc encBool)
    (hg : ComputableInPolyTime g enc encBool)
    {count : α → ℕ} (hcount : ComputableInPolyTime count enc encNat)
    {fp : α → β × γ} (hfp : ComputableInPolyTime fp enc (encProd encB encC))
    {fl : α → List ℕ} (hfl : ComputableInPolyTime fl enc (encList encNat))
    {fnb : α → ℕ × Bool} (hfnb : ComputableInPolyTime fnb enc (encProd encNat encBool))
    {list : α → List Bool} (hlist : ComputableInPolyTime list enc encBits)
    {A : Set α} {B : Set β} {Bbool : Set Bool} (hBbool : Bbool ∈ P encBool) :
    ComputableInPolyTime (fun n : ℕ => List.replicate n true) encUnary encBits ∧
    ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool ∧
    ComputableInPolyTime (fun a => !f a) enc encBool ∧
    ComputableInPolyTime (id : List Bool → List Bool) encBits encBits ∧
    (∃ t s : ℕ → ℕ, PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
      ComputableInTimeAndSpaceOfLength (fun w : List Bool => w.headD false) encBits encBool t s) ∧
    ComputableInPolyTime (fun a => if f a then !g a else g a) enc encBool ∧
    ComputableInPolyTime (fun a => ((count a + 1, f a).2 && f a, count a)) enc
      (encProd encBool encNat) ∧
    (ComputableInPolyTime (fun a => (fp a).1) enc encB ∧
      ComputableInPolyTime (fun a => (fp a).2) enc encC) ∧
    ComputableInPolyTime (fun a => (fl a).length) enc encUnary ∧
    ComputableInPolyTime (fun a => !(fnb a).2) enc encBool ∧
    ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encNat ∧
    ComputableInPolyTime (fun a => (list a).foldl (fun reversed bit => bit :: reversed) [])
      enc encBits ∧
    firstBit ∈ P encBits ∧
    ((∃ h : α → β, ComputableInPolyTime h enc encB ∧ ∀ a, a ∈ A ↔ h a ∈ B) ↔
      PolyTimeReducible enc encB A B) ∧
    {a | f a ∈ Bbool} ∈ P enc ∧
    PolyTimeReducible encBits encBits {w : List Bool | w.headD false = true}
      {w | w.headD false = true} := by
  refine ⟨.of_eq fun _ => rfl, ?_, ?_,
    ComputableInTimeAndSpace.computableInPolyTime (t := fun n => n + 1) (s := fun w => 2 ^ w.length)
      (by fun_prop) (computableInTimeAndSpace_id.mono (fun _ => le_rfl) (fun _ => Nat.zero_le _)),
    computableInPolyTime_def.mp
      (by polytime : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool),
    by fun_prop, by fun_prop, ⟨by fun_prop, by fun_prop⟩, by fun_prop, by fun_prop,
    by fun_prop, by polytime,
    mem_P.mpr ⟨fun w => w.headD false, by polytime, fun _ => Iff.rfl⟩,
    Iff.rfl, PolyTimeReducible.mem_P ⟨f, by fun_prop, fun _ => Iff.rfl⟩ hBbool,
    ⟨id, .id', fun _ => Iff.rfl⟩⟩
  · polytime
  · fun_prop

/-- The ordinary plain scan rule certifies the complete captured callback. Both the list and
callback certificate remain necessary. -/
example {list : α → List Bool} {test : α → Bool → Bool}
    (hlist : ComputableInPolyTime list enc encBits)
    (htest : ComputableInPolyTime (fun p : α × Bool => test p.1 p.2) (encProd enc encBool)
      encBool)
    {f : α → Bool} (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun a => (list a).any (test a)) enc encBool ∧
    ComputableInPolyTime (fun a => !f a) enc encBool := by
  refine ⟨?_, ?_⟩
  · fail_if_success (clear hlist; fun_prop)
    fail_if_success (clear htest; fun_prop)
    fun_prop
  · fail_if_success (clear hf; fun_prop)
    fun_prop

end Plain

-- A callback family need not choose an encoding convention; the outer certificate may fix it.
example {α β γ : Type} {input : α ↪ List Bool} {middle : β ↪ List Bool}
    {output : γ ↪ List Bool} (f : β → γ) (g : α → β)
    (hf : ComputableInPolyTime f middle output)
    (hg : ∀ encoding : β ↪ List Bool, ComputableInPolyTime g input encoding) :
    ComputableInPolyTime (fun a => f (g a)) input output := by
  fail_if_success (clear hf; fun_prop)
  fun_prop

end CslibFrontierTests.PolyTimePlain

namespace CslibFrontierTests.PolyTimeOrdinaryClosure

open Cslib Turing.MultiTapeTM
open scoped NNReal

private def tagged (p : List Bool × List Bool) : List Bool :=
  p.2.foldl (fun state bit => p.1 ++ bit :: state) []

private theorem tagged_growth (p : List Bool × List Bool) (state : List Bool) (bit : Bool) :
    (p.1 ++ bit :: state).length ≤ state.length + (p.1.length + 1) := by
  simp [Nat.add_left_comm]

example : ComputableInPolyTime tagged (encProd encBits encBits) encBits := by
  have hpoly : PolyBounded (fun p : List Bool × List Bool =>
      (encProd encBits encBits p).length) (fun p => p.1.length + 1) :=
    ComputableInPolyTime.polyBounded (input := encProd encBits encBits) (by fun_prop)
  have hgrowth := tagged_growth
  unfold tagged
  polytime

example : tagged ([true], [false, true]) = [true, true, true, false] := by decide

-- Output degree seven does not become the runtime degree zero when lifting to plain search.
example {α : Type} {input : α ↪ List Bool} (f : α → List Bool)
    (hf : ComputableInDegree f input encBits 0 7) :
    ComputableInPolyTime (fun x => true :: f x ++ [false]) input encBits := by
  have hplain := hf.computableInPolyTime
  fail_if_success (clear hf hplain; polytime)
  polytime

example (f : ℕ → ℕ) (hf : ComputableInPolyTime f encUnary encUnary)
    (ε : ℕ → ℝ≥0) (hε : Cslib.Crypto.Negligible ε) :
    Cslib.Crypto.Negligible (fun n => (f n : ℝ≥0) * ε n) := by
  negligible

-- Canonical ordinary operations remain exported; only actually removed names are forbidden.
run_cmd do
  let env ← Lean.getEnv
  for name in [`Turing.MultiTapeTM.ComputableTidilyInPolyTime,
      `Turing.MultiTapeTM.ComputableInPolyTime.of_tidy,
      `Turing.MultiTapeTM.ComputableInPolyTime.tidy] do
    if env.contains name then throwError "removed derived calculus survives: {name}"
  for name in [`Turing.MultiTapeTM.ComputableInPolyTime.finite_cases,
      `Turing.MultiTapeTM.ComputableInPolyTime.pi_apply,
      `Turing.MultiTapeTM.ComputableInPolyTime.optionElimWithInput,
      `Turing.MultiTapeTM.ComputableInPolyTime.iterate_spec,
      `Turing.MultiTapeTM.ComputableInPolyTime.foldlWith_spec] do
    unless env.contains name do throwError "ordinary provider missing: {name}"

end CslibFrontierTests.PolyTimeOrdinaryClosure

namespace CslibFrontierTests.PowModPlain

open Turing.MultiTapeTM

example : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 ^ (p.2 + 1) % (2 * p.2 + 3))
    (encProd encNat encNat) encNat :=
  ComputableInPolyTime.binary_powMod (by fun_prop)
    (ComputableInPolyTime.binary_add' (by fun_prop) (.const 1))
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (.const 2) (by fun_prop)) (.const 3))
    fun _ => Nat.succ_pos _

example : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => powMod p.2.2 p.1 p.2.1)
    (encProd encNat (encProd encNat encNat)) encNat :=
  computableInPolyTime_powMod (by fun_prop) (by fun_prop) (by fun_prop)

example : powMod 0 7 5 = 1 := by decide +kernel
example : powMod 1 7 0 = 0 := by decide +kernel
example : powMod 13 7 5 = 11 := by decide +kernel

-- Compiled `@[csimp]` repeated-squaring checks on boundary moduli/exponents and 28-bit powers.
set_option linter.hashCommand false in
#guard
  powMod 0 3 (1 <<< 27) == 1 &&
    powMod 1 3 0 == 0 &&
    powMod 1 3 (1 <<< 27) == 0 &&
    powMod 1000000007 0 0 == 1 &&
    powMod 1000000007 0 (1 <<< 27) == 0 &&
    powMod 1000000007 3 (1 <<< 27) == 691951706 &&
    ([0, 1, 1000000006].map (powMod 1000000007 3)) == [1, 3, 1]

end CslibFrontierTests.PowModPlain

namespace CslibFrontierTests.BinaryGcdPlain

open Turing.MultiTapeTM BinaryGcd

-- Concrete `ModInvState` equality/disequality, `Inhabited`, step progression, and fixed point.
example :
    modInvStep 11 (modInvInit 3 11) = ⟨3, 2, 1, 8⟩ ∧
    (modInvStep 11)^[2] (modInvInit 3 11) = ⟨2, 1, 8, 4⟩ ∧
    (modInvStep 11)^[3] (modInvInit 3 11) = ⟨1, 0, 4, 0⟩ ∧
    modInvStep 11 ⟨1, 0, 4, 0⟩ = ⟨1, 0, 4, 0⟩ ∧
    modInvStep 11 (modInvInit 3 11) ≠ modInvInit 3 11 ∧
    (⟨3, 2, 1, 8⟩ : ModInvState) ≠ ⟨3, 2, 8, 1⟩ ∧
    (default : ModInvState) = modInvInit 0 0 := by
  decide

-- Executable `modInv` values: coprime inverse, non-coprime gcd witness, and degenerate moduli.
example :
    modInv 3 11 = 4 ∧
    3 * modInv 3 11 % 11 = 1 ∧
    modInv 6 15 = 13 ∧
    6 * modInv 6 15 % 15 = Nat.gcd 15 6 ∧
    modInv 5 1 = 0 ∧
    modInv 5 0 = 0 := by
  unfold modInv
  decide

end CslibFrontierTests.BinaryGcdPlain

namespace CslibFrontierTests.PolyTimePlainPrimitives

open Turing.MultiTapeTM

/-! Plain `fun_prop` certificates for concrete disjunctions, inequalities, searches, bounded powers
and range products, without a tidy round trip. -/

/-- A unary number is zero or above a fixed threshold. -/
example : ComputableInPolyTime (fun n : ℕ => decide (n = 0 ∨ 5 < n)) encUnary encBool := by
  fun_prop

/-- A unary number differs from a fixed value. -/
example : ComputableInPolyTime (fun n : ℕ => n != 3) encUnary encBool := by
  fun_prop

/-- The first entry of a list of unary numbers above the list's length. -/
example : ComputableInPolyTime (fun l : List ℕ => l.find? fun n => decide (l.length < n))
    (encList encUnary) (encSilentOption encUnary) := by
  fun_prop

/-- The least power of two that is at least `n`, in unary. -/
example : ComputableInPolyTime (fun n : ℕ => 2 ^ Nat.clog 2 n) encUnary encUnary := by
  fun_prop

/-- `(-2) ^ n` as a binary integer, as a product over a unary range. -/
example : ComputableInPolyTime (fun n : ℕ => ∏ _i ∈ Finset.range n, (-2 : ℤ))
    encUnary encIntBin :=
  .intBin_prod_range (f := fun _ => -2) (.const _) .id'

/-- An alternating sign, as a binary integer indexed by a unary pair. -/
private def sign (p : ℕ × ℕ) : ℤ := (-1) ^ (p.1 + p.2)

/-- `∏ i < n, (-1) ^ (n + i)` as a binary integer: `fun_prop` uses the plain range product. -/
example : ComputableInPolyTime (fun n : ℕ => ∏ i ∈ Finset.range n, sign (n, i))
    encUnary encIntBin := by
  have hsign : ComputableInPolyTime sign (encProd encUnary encUnary) encIntBin := by
    unfold sign
    fun_prop
  fun_prop

/-! The tidy-only primitives below need no plain wrapper: `fun_prop` proves their plain goals. -/

/-- `decide_ne`: a unary number differs from its double. -/
example : ComputableInPolyTime (fun n : ℕ => decide (n ≠ 2 * n)) encUnary encBool := by
  fun_prop

/-- `listTakeWithInput`: the first `n` entries of a list of length `n`, doubled. -/
example : ComputableInPolyTime (fun l : List ℕ => (l ++ l).take l.length)
    (encList encUnary) (encList encUnary) := by
  fun_prop

/-- `intBin_neg`: negate a binary integer. -/
example : ComputableInPolyTime (fun z : ℤ => -z) encIntBin encIntBin := by
  fun_prop

/-- `intBin_prod`: the product of a list of binary integers. -/
example : ComputableInPolyTime (fun l : List ℤ => l.prod) (encList encIntBin) encIntBin := by
  fun_prop

/-- `intBin_pow`: a binary integer to a unary power. -/
example : ComputableInPolyTime (fun p : ℤ × ℕ => p.1 ^ p.2) (encProd encIntBin encUnary)
    encIntBin := by
  fun_prop

/-- `intBin_pow'`: a computed binary integer to a computed unary power. -/
example : ComputableInPolyTime (fun p : ℤ × ℕ => (p.1 * p.1) ^ (p.2 + 1))
    (encProd encIntBin encUnary) encIntBin := by
  fun_prop

/-- `zipIdx`: number the entries of a list of unary numbers. -/
example : ComputableInPolyTime (fun l : List ℕ => l.zipIdx) (encList encUnary)
    (encList (encProd encUnary encUnary)) := by
  fun_prop

/-- `listIsEmpty'`: test whether a list of unary numbers is empty. -/
example : ComputableInPolyTime (fun l : List ℕ => l.isEmpty) (encList encUnary) encBool := by
  fun_prop

end CslibFrontierTests.PolyTimePlainPrimitives
