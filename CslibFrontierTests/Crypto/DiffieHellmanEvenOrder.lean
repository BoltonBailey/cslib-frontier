/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiffieHellman.Equivalents
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Crypto.Computational.DiffieHellman.CyclicGroupFamily
import CslibFrontier.Crypto.Computational.DiffieHellman.EvenOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiffieHellman.SelfReduction
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Crypto.Computational.DiffieHellman.SmallFactor
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.PMF.Uniform

/-!
# Diffie–Hellman Equivalents, Even-Order, Small-Factor, and Fixed-Group Self-Reduction Tests

Consolidated concrete instances and counterexamples for CDH/SqDH/InvDH/DivDH oracle
equivalences, even-order and small-prime-factor DDH attacks, and fixed-group DL/CDH
self-reductions.
-/

set_option linter.privateModule false

section

namespace CslibFrontierTests.Crypto.DiffieHellmanEquivalents

open Cslib Cslib.Crypto

def cdh5 (p : ZMod 5 × ZMod 5) : ZMod 5 := p.1 * p.2

theorem solvesCDH_cdh5 : SolvesCDH 5 (1 : ZMod 5) cdh5 := by
  intro α β
  simp [cdh5]

def divViaCycle (p : ZMod 5 × ZMod 5) : ZMod 5 :=
  OracleComp.evalPure cdh5 (divFromCDHProg 5 (1 : ZMod 5) p.1 p.2)

def invViaCycle (u : ZMod 5) : ZMod 5 :=
  OracleComp.evalPure divViaCycle (invFromDivProg (1 : ZMod 5) u)

def sqViaCycle (u : ZMod 5) : ZMod 5 :=
  OracleComp.evalPure invViaCycle (sqFromInvProg (1 : ZMod 5) u)

def cdhViaCycle (p : ZMod 5 × ZMod 5) : ZMod 5 :=
  OracleComp.evalPure sqViaCycle (cdhFromSqProg 5 p.1 p.2)

/-- Composing the four cycle reductions `(a) ← (d) ← (c) ← (b) ← (a)` from `cdh5` over `ZMod 5`
produces a valid CDH solver. -/
example : SolvesCDH 5 (1 : ZMod 5) cdhViaCycle := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact solvesCDH_evalPure_cdhFromSqProg 5 (1 : ZMod 5) <|
    solvesSqDH_evalPure_sqFromInvProg 5 (1 : ZMod 5) <|
      solvesInvDH_evalPure_invFromDivProg 5 (1 : ZMod 5) <|
        solvesDivDH_evalPure_divFromCDHProg 5 (1 : ZMod 5) solvesCDH_cdh5

/-- Concrete evaluations of the reductions in `ZMod 5` and `ZMod 2` by `decide` (rewriting only
`(4 : ZMod 5)⁻¹ = 4` for the odd-prime `cdhFromSqProg` coefficient). -/
example :
    cdhViaCycle (2, 3) = 1 ∧
      OracleComp.evalPure cdh5 (sqFromCDHProg (3 : ZMod 5)) = 4 ∧
      OracleComp.evalPure (fun x : ZMod 5 => x ^ 3) (sqFromInvProg (1 : ZMod 5) 2) = 4 ∧
      OracleComp.evalPure (fun p : ZMod 5 × ZMod 5 => p.1 * p.2 ^ 3)
        (invFromDivProg (1 : ZMod 5) 3) = 2 ∧
      OracleComp.evalPure cdh5 (invFromCDHProg 5 (1 : ZMod 5) 3) = 2 ∧
      OracleComp.evalPure cdh5 (divFromCDHProg 5 (1 : ZMod 5) 3 2) = 4 ∧
      OracleComp.evalPure (fun x : ZMod 2 => x ^ 2) (cdhFromSqProg 2 (1 : ZMod 2) 1) = 1 ∧
      OracleComp.evalPure (fun x : ZMod 2 => x ^ 2) (cdhFromSqProg 2 (0 : ZMod 2) 1) = 0 ∧
      OracleComp.evalPure (fun p : ZMod 2 × ZMod 2 => p.1 * p.2)
        (invFromCDHProg 2 (1 : ZMod 2) 1) = 1 := by
  have h4 : (4 : ZMod 5)⁻¹ = 4 := by
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact inv_eq_of_mul_eq_one_left (by decide)
  simp only [cdhViaCycle, cdhFromSqProg, h4]
  decide

/-- Without the `q = 2` branch, `4⁻¹ • (sq (u + v) - sq (u - v))` fails in `ZMod 2` at `α = β = 1`
because `4 = 0` in characteristic `2`, returning `0 ≠ 1 * 1`. -/
example :
    (4 : ZMod 2)⁻¹ • (((1 + 1 : ZMod 2) ^ 2) • (1 : ZMod 2) -
      ((1 - 1 : ZMod 2) ^ 2) • (1 : ZMod 2)) ≠ (1 * 1 : ZMod 2) • (1 : ZMod 2) := by
  decide

/-- For composite `q = 4`, `(q - 2)` exponentiation via `invFromCDHProg` fails on the unit
`3 : ZMod 4` (`(3 : ZMod 4)⁻¹ = 3`, whereas the program returns `3 ^ 2 = 1`), so it does not
satisfy `SolvesInvDH`, showing why `[Fact q.Prime]` is needed. -/
example :
    ¬ SolvesInvDH 4 (1 : ZMod 4)
      (fun u => OracleComp.evalPure (fun p : ZMod 4 × ZMod 4 => p.1 * p.2)
        (invFromCDHProg 4 (1 : ZMod 4) u)) ∧
      IsUnit (3 : ZMod 4) ∧
      OracleComp.evalPure (fun p : ZMod 4 × ZMod 4 => p.1 * p.2)
        (invFromCDHProg 4 (1 : ZMod 4) (3 • (1 : ZMod 4))) = (1 : ZMod 4) := by
  have hunit : IsUnit (3 : ZMod 4) := isUnit_iff_exists_inv.mpr ⟨3, by decide⟩
  have hval :
      OracleComp.evalPure (fun p : ZMod 4 × ZMod 4 => p.1 * p.2)
        (invFromCDHProg 4 (1 : ZMod 4) (3 • (1 : ZMod 4))) = (1 : ZMod 4) := by decide
  refine ⟨fun h => ?_, hunit, hval⟩
  have hinv3 : (3 : ZMod 4)⁻¹ * 3 = 1 := by
    rw [mul_comm]
    exact ZMod.mul_inv_of_unit 3 hunit
  have h3 := congrArg (· * (3 : ZMod 4)) (h 3 (by decide))
  simp only [smul_eq_mul, mul_one] at h3 ⊢
  rw [show OracleComp.evalPure (fun p : ZMod 4 × ZMod 4 => p.1 * p.2)
      (invFromCDHProg 4 (1 : ZMod 4) 3) = 1 from by simpa [smul_eq_mul] using hval,
    hinv3, one_mul] at h3
  exact (by decide : (3 : ZMod 4) ≠ 1) h3

def badZeroInv (x : ZMod 5) : ZMod 5 :=
  if x = 0 then 3 else x ^ 3

theorem solvesInvDH_badZeroInv : SolvesInvDH 5 (1 : ZMod 5) badZeroInv := by
  intro α hα
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hpow : α ^ 3 * α = 1 :=
    (by decide : ∀ x : ZMod 5, x ≠ 0 → x ^ 3 * x = 1) α hα
  simp [badZeroInv, hα, eq_inv_of_mul_eq_one_left hpow]

/-- Every query emitted by `sqFromInvProg` is nonzero (`queriesSatisfy_sqFromInvProg`), so by
`OracleComp.QueriesSatisfy.interpret_congr`, corrupting `fun x => x ^ 3` at `0` (`badZeroInv`)
produces the same output at every `u : ZMod 5` and still yields a correct Square-DH solver. -/
example :
    (∀ u : ZMod 5,
      OracleComp.evalPure badZeroInv (sqFromInvProg (1 : ZMod 5) u) =
        OracleComp.evalPure (fun x : ZMod 5 => x ^ 3) (sqFromInvProg (1 : ZMod 5) u)) ∧
      SolvesSqDH 5 (1 : ZMod 5) (fun u => OracleComp.evalPure badZeroInv (sqFromInvProg 1 u)) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨fun u => congrArg Id.run ?_,
    solvesSqDH_evalPure_sqFromInvProg 5 (1 : ZMod 5) solvesInvDH_badZeroInv⟩
  exact (queriesSatisfy_sqFromInvProg (1 : ZMod 5) u).interpret_congr fun q hq => by
    simp [badZeroInv, hq]

def badZeroDiv (p : ZMod 5 × ZMod 5) : ZMod 5 :=
  if p.2 = 0 then 4 else p.1 * p.2 ^ 3

theorem solvesDivDH_badZeroDiv : SolvesDivDH 5 (1 : ZMod 5) badZeroDiv := by
  intro α β hβ
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hpow : β ^ 3 * β = 1 :=
    (by decide : ∀ x : ZMod 5, x ≠ 0 → x ^ 3 * x = 1) β hβ
  simp [badZeroDiv, hβ, eq_inv_of_mul_eq_one_left hpow]

/-- Every query emitted by `invFromDivProg` has nonzero second coordinate
(`queriesSatisfy_invFromDivProg`), so by `OracleComp.QueriesSatisfy.interpret_congr`, corrupting
`fun p => p.1 * p.2 ^ 3` at `p.2 = 0` (`badZeroDiv`) gives the same evaluation at every
`u : ZMod 5` and still yields a correct Inverse-DH solver. -/
example :
    (∀ u : ZMod 5,
      OracleComp.evalPure badZeroDiv (invFromDivProg (1 : ZMod 5) u) =
        OracleComp.evalPure (fun p : ZMod 5 × ZMod 5 => p.1 * p.2 ^ 3)
          (invFromDivProg (1 : ZMod 5) u)) ∧
      SolvesInvDH 5 (1 : ZMod 5)
        (fun u => OracleComp.evalPure badZeroDiv (invFromDivProg 1 u)) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨fun u => congrArg Id.run ?_,
    solvesInvDH_evalPure_invFromDivProg 5 (1 : ZMod 5) solvesDivDH_badZeroDiv⟩
  exact (queriesSatisfy_invFromDivProg (1 : ZMod 5) u).interpret_congr fun p hp => by
    simp [badZeroDiv, hp]

end CslibFrontierTests.Crypto.DiffieHellmanEquivalents

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.DiffieHellmanEvenOrder

open Cslib Cslib.Probability Cslib.Crypto

/- ### The group `ZMod 6` with generator `1` -/

theorem zmod6_injective : Function.Injective fun c : ZMod 6 => c • (1 : ZMod 6) := by
  intro a b h
  simpa using h

theorem even_six : Even 6 := ⟨3, rfl⟩

-- Lemma 16.1 on the exponents `2` (even) and `3` (odd).
example : (6 / 2) • ((2 : ZMod 6) • (1 : ZMod 6)) = 0 :=
  (div_two_nsmul_smul_eq_zero_iff even_six zmod6_injective 2).mpr ⟨1, rfl⟩

example : (6 / 2) • ((3 : ZMod 6) • (1 : ZMod 6)) ≠ 0 := fun h =>
  absurd ((div_two_nsmul_smul_eq_zero_iff even_six zmod6_injective 3).mp h) (by decide)

-- Lemma 16.2: `3 * 5 = 3` in `ZMod 6` is odd, and neither `3` nor `5` is even.
example : ¬((6 / 2) • ((3 : ZMod 6) • (1 : ZMod 6)) = 0 ∨
    (6 / 2) • ((5 : ZMod 6) • (1 : ZMod 6)) = 0) := fun h =>
  absurd ((even_val_mul_iff even_six zmod6_injective 3 5).mpr h) (by decide)

-- The distinguisher accepts the Diffie–Hellman triple for `a = 3`, `b = 5` and rejects `w = 4`.
example : ddhParityDistinguisher 6 (3 : ZMod 6) 5 3 = pure true := congrArg pure (by decide)

example : ddhParityDistinguisher 6 (3 : ZMod 6) 5 4 = pure false := congrArg pure (by decide)

/-- In `ZMod 6` with `g = 1` the parity distinguisher has fixed-group DDH advantage exactly
`1 / 2`. -/
theorem ddhAdvantage_zmod6 : ddhAdvantage 6 (1 : ZMod 6) (ddhParityDistinguisher 6) = 1 / 2 :=
  ddhAdvantage_ddhParityDistinguisher 6 1 even_six zmod6_injective

/- ### Lemma 16.1 needs an even order -/

/-- In `ZMod 5` (odd order) Lemma 16.1 fails at `a = 2`: the exponent is even, yet
`(5 / 2) • (2 • 1) = 4 ≠ 0`. The element `g = 1` still has order `5`. -/
theorem not_lemma16_1_zmod5 :
    ¬((5 / 2) • ((2 : ZMod 5) • (1 : ZMod 5)) = 0 ↔ Even (2 : ZMod 5).val) := by
  decide

example : Function.Injective fun c : ZMod 5 => c • (1 : ZMod 5) := by
  intro a b h
  simpa using h

/- ### The group `(ZMod p)ˣ` -/

section Units

attribute [local instance] neZero_sub_one_of_prime zmodUnitsModule

local instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- The residue `3` as a unit modulo `7`. -/
def three : (ZMod 7)ˣ := ZMod.unitOfCoprime 3 (by norm_num)

/-- `3` generates `(ZMod 7)ˣ`: its order is `6`, the order of the group. -/
theorem three_generates : ∀ x, x ∈ Subgroup.zpowers three := by
  have horder : orderOf three = 6 := by
    rw [orderOf_eq_iff (by norm_num)]
    decide
  have htop : Subgroup.zpowers three = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, horder, Nat.card_eq_fintype_card, ZMod.card_units]
  intro x
  rw [htop]
  exact Subgroup.mem_top x

/-- In `(ZMod 7)ˣ` with generator `3`, written additively, the parity distinguisher has
fixed-group DDH advantage exactly `1 / 2`. -/
example : ddhAdvantage (7 - 1) (Additive.ofMul three) (ddhParityDistinguisher (7 - 1)) = 1 / 2 :=
  ddhAdvantage_units_ddhParityDistinguisher 7 (by norm_num) three_generates

/-- For every odd prime `p`, some generator of `(ZMod p)ˣ` exists, and with it the parity
distinguisher has fixed-group DDH advantage `1 / 2`: the hypotheses of
`ddhAdvantage_units_ddhParityDistinguisher` are satisfiable. -/
example (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ g : (ZMod p)ˣ,
      ddhAdvantage (p - 1) (Additive.ofMul g) (ddhParityDistinguisher (p - 1)) = 1 / 2 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  exact ⟨g, ddhAdvantage_units_ddhParityDistinguisher p hp hg⟩

end Units

/- ### A cyclic group family of even order -/

section Family

open Turing.MultiTapeTM

/-- Nonzero moduli, as public group parameters. -/
private abbrev ModulusDesc : Type := {q : ℕ // q ≠ 0}

/-- A modulus is encoded by its binary digits. -/
private def encModulus : ModulusDesc ↪ List Bool :=
  (Function.Embedding.subtype _).trans encNat

private theorem computableInPolyTime_modulus :
    ComputableInPolyTime (Subtype.val : ModulusDesc → ℕ) encModulus encNat :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Addition modulo `q` of binary residues. -/
private def modulusAdd : ModulusDesc × List Bool × List Bool → List Bool
  | (q, x, y) => ((ofBits x + ofBits y) % q.val).bits

/-- Multiplication modulo `q` of a binary residue by a natural number. -/
private def modulusSMul : ModulusDesc × ℕ × List Bool → List Bool
  | (q, a, x) => (a * ofBits x % q.val).bits

/-- The additive groups `ZMod q` of nonzero order `q`, with generator `1` and residues encoded in
binary. The order need not be prime. -/
private def residueGroups : CyclicGroupFamily where
  Desc := ModulusDesc
  encDesc := encModulus
  order q := q.val
  order_ne_zero q := q.property
  Carrier q := ZMod q.val
  generator _ := 1
  card_carrier q := Nat.card_zmod q.val
  smul_generator_injective _ a b h := by simpa using h
  encode _ x := x.val.bits
  encode_injective q x y h := by
    have : NeZero q.val := ⟨q.property⟩
    exact ZMod.val_injective _ (encNat.injective h)
  add := modulusAdd
  add_encode q x y := by
    have : NeZero q.val := ⟨q.property⟩
    simp only [modulusAdd, ofBits_bits, ZMod.val_add]
  smul := modulusSMul
  smul_encode q a x := by
    have : NeZero q.val := ⟨q.property⟩
    simp only [modulusSMul, ofBits_bits, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast,
      Nat.mod_mul_mod]
  computableInPolyTime_order := computableInPolyTime_modulus
  computableInPolyTime_generator := by
    simp only [ZMod.val_one_eq_one_mod]
    exact (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.const 1)
      computableInPolyTime_modulus).encoding_comp
  computableInPolyTime_add := by
    have hp := ComputableInPolyTime.id'
      (encIn := encProd encModulus (encProd encBits encBits))
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (computableInPolyTime_modulus.comp hp.fst')).encoding_comp
  computableInPolyTime_smul := by
    have hp := ComputableInPolyTime.id'
      (encIn := encProd encModulus (encProd encNat encBits))
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' hp.snd'.fst'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (computableInPolyTime_modulus.comp hp.fst')).encoding_comp

/-- The setup law that, at security parameter `n`, always produces the modulus `2 (n + 1)`. -/
private noncomputable def evenSetup (n : ℕ) : PMF residueGroups.Desc :=
  PMF.pure ⟨2 * (n + 1), by omega⟩

/-- DDH does not hold for the residue groups of even order `2 (n + 1)`: the parity test is PPT and
has advantage `1 / 2`. -/
theorem not_ddh_residueGroups : ¬ residueGroups.DDH evenSetup :=
  CyclicGroupFamily.not_ddh_of_even_order fun n d hd => by
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hd
    exact even_two_mul (n + 1)

-- Both games specialize by definition, before applying any efficiency or hardness hypothesis.
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (D : F.DDHDistinguisher) :
    F.ddhRealGame setup D = F.toCyclicGroupFamily.ddhRealGame setup D ∧
    F.ddhRandomGame setup D = F.toCyclicGroupFamily.ddhRandomGame setup D :=
  ⟨rfl, rfl⟩

-- No encoding equivalence or transport of Turing-machine witnesses is needed.
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (D : F.DDHDistinguisher) :
    (CyclicGroupFamily.DDHDistinguisher.IsPPT (F := F.toCyclicGroupFamily) D ↔ D.IsPPT) ∧
    (F.toCyclicGroupFamily.DDH setup ↔ F.DDH setup) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- A prime-order family whose setup law only produces groups of order `2` fails DDH:
`ddh_toCyclicGroupFamily_iff` transfers `not_ddh_of_even_order`. -/
theorem not_ddh_of_order_eq_two (F : PrimeOrderGroupFamily) {setup : ℕ → PMF F.Desc}
    (htwo : ∀ n, ∀ d ∈ (setup n).support, F.order d = 2) : ¬ F.DDH setup := fun h =>
  CyclicGroupFamily.not_ddh_of_even_order (F := F.toCyclicGroupFamily)
    (fun n d hd => by
      change Even (F.order d)
      rw [htwo n d hd]
      exact even_two)
    ((F.ddh_toCyclicGroupFamily_iff setup).2 h)

end Family

end CslibFrontierTests.Crypto.DiffieHellmanEvenOrder

end

section

namespace CslibFrontierTests.Crypto.DiffieHellmanSelfReduction

open Cslib Cslib.Probability Cslib.Crypto
open scoped NNReal ENNReal

/- ### The book's algorithm `B` -/

section General

variable {G : Type} [AddCommGroup G] (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G)
  [DecidableEq G]

/-- The algorithm `B` in the proof of [BonehShoup2023], Theorem 10.2 (p. 412), transcribed:
`σ ← Zq, u₁ ← u · g^σ, α₁ ← A(u₁)`, then `fail` unless `g^α₁ = u₁`, and otherwise `α₁ - σ`. -/
noncomputable def bookB (A : G → ProbComp (ZMod q)) (u : G) : ProbComp (Option (ZMod q)) := do
  let σ ← $ᵗ ZMod q
  let α₁ ← A (u + σ • g)
  if α₁ • g = u + σ • g then return some (α₁ - σ) else return none

/-- One attempt of `dlSelfReduce` has the law of the book's `B`. -/
theorem eval_dlSelfReduce_one_eq_bookB (A : G → ProbComp (ZMod q)) (u : G) :
    ProbComp.eval (dlSelfReduce q g A 1 u) = ProbComp.eval (bookB q g A u) := by
  have hiff (a σ : ZMod q) : (a - σ) • g = u ↔ a • g = u + σ • g := by
    rw [sub_smul, sub_eq_iff_eq_add]
  simp only [dlSelfReduce, dlRerandomize, bookB, OracleComp.retry_succ, OracleComp.retry_zero,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, hiff]

/-- CDH with only the first input masked: run `A` on `(u + ρ • g, v)` and subtract `ρ • v`. -/
noncomputable def cdhMaskFirst (A : G → G → ProbComp G) (u v : G) : ProbComp G := do
  let ρ ← $ᵗ ZMod q
  let w ← A (u + ρ • g) v
  return w - ρ • v

end General

/- ### The group `ZMod 5` with generator `1` -/

/-- In `ZMod 5` with `g = 1`, the map `c ↦ c • g` is the identity, hence injective. -/
theorem zmod5_smul_one_injective : Function.Injective fun c : ZMod 5 => c • (1 : ZMod 5) := by
  simp only [smul_eq_mul, mul_one]
  exact Function.injective_id

/-- Returning the challenge always wins, so one attempt returns `u` with probability `1`. -/
example (u : ZMod 5) : ProbComp.eval (dlSelfReduce 5 (1 : ZMod 5) pure 1 u) (some u) = 1 := by
  have hA : dlAdvantage 5 (1 : ZMod 5) pure = 1 := by
    simp only [dlAdvantage, Experiment.succProbability, dlExperiment, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, smul_eq_mul, mul_one, decide_true, PMF.bind_const]
    simp [Game.succProbability]
  have h := eval_dlSelfReduce_one_smul_some 5 (1 : ZMod 5) pure u
  rwa [smul_eq_mul, mul_one, hA, ENNReal.coe_one] at h

/-- Right only on the challenge `0`, and off by one elsewhere. -/
noncomputable def zeroOnly (u : ZMod 5) : ProbComp (ZMod 5) :=
  pure (if u = 0 then 0 else u + 1)

/-- `zeroOnly` wins exactly when the challenge is `0`. -/
theorem dlAdvantage_zeroOnly : dlAdvantage 5 (1 : ZMod 5) zeroOnly = 1 / 5 := by
  have h : ∀ a : ZMod 5, (if a = 0 then 0 else a + 1) = a ↔ 0 = a := by decide
  simp only [dlAdvantage, Experiment.succProbability, dlExperiment, zeroOnly, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind, smul_eq_mul, mul_one, h]
  rw [Game.succProbability, PMF.uniformOfFintype_bind_decide_eq_apply_true, ZMod.card,
    ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, one_div, Nat.cast_ofNat]

/-- `zeroOnly` never returns the logarithm `3` of `3`. -/
example : ProbComp.eval (zeroOnly 3) 3 = 0 := by
  rw [zeroOnly, ProbComp.eval_pure, PMF.pure_apply, ite_eq_right (by decide)]

/-- Yet one masked call of `zeroOnly` on `3` returns `3` with probability `1 / 5`, its advantage. -/
example : ProbComp.eval (dlRerandomize 5 (1 : ZMod 5) zeroOnly 3) 3 = 1 / 5 := by
  have h := eval_dlRerandomize_smul_apply 5 (1 : ZMod 5) zeroOnly 3
  simp only [smul_eq_mul, mul_one] at h
  rw [h, ← Game.coe_succProbability_ennreal]
  change ((dlAdvantage 5 (1 : ZMod 5) zeroOnly : ℝ≥0) : ℝ≥0∞) = 1 / 5
  rw [dlAdvantage_zeroOnly, one_div, one_div, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]

/-- And one attempt of the self-reduction on `3` returns `3` with probability `1 / 5`. -/
example : ProbComp.eval (dlSelfReduce 5 (1 : ZMod 5) zeroOnly 1 3) (some 3) = 1 / 5 := by
  have h := eval_dlSelfReduce_one_smul_some 5 (1 : ZMod 5) zeroOnly 3
  rw [smul_eq_mul, mul_one, dlAdvantage_zeroOnly] at h
  rw [h, one_div, one_div, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]

/-- Five attempts on `3` all fail with probability `(4 / 5) ^ 5 = 1024 / 3125`. -/
example :
    (ProbComp.eval (dlSelfReduce 5 (1 : ZMod 5) zeroOnly 5 3) none).toReal = 1024 / 3125 := by
  have h := eval_dlSelfReduce_smul_none 5 (1 : ZMod 5) zmod5_smul_one_injective zeroOnly 5 3
  rw [smul_eq_mul, mul_one, dlAdvantage_zeroOnly] at h
  rw [h, ENNReal.toReal_pow, ENNReal.toReal_sub_of_le
    (ENNReal.coe_le_one_iff.2 (div_le_one_of_le₀ (by norm_num) (by norm_num)))
    ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat]
  norm_num

/-- Five attempts on `3` return `3` with probability `1 - (4 / 5) ^ 5 = 2101 / 3125`. -/
example :
    (ProbComp.eval (dlSelfReduce 5 (1 : ZMod 5) zeroOnly 5 3) (some 3)).toReal = 2101 / 3125 := by
  have h := eval_dlSelfReduce_smul_some 5 (1 : ZMod 5) zmod5_smul_one_injective zeroOnly 5 3
  rw [smul_eq_mul, mul_one, dlAdvantage_zeroOnly] at h
  rw [h, ENNReal.toReal_sub_of_le (pow_le_one₀ (by positivity) tsub_le_self) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_sub_of_le
    (ENNReal.coe_le_one_iff.2 (div_le_one_of_le₀ (by norm_num) (by norm_num)))
    ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat]
  norm_num

/-- `k` attempts on `3` all fail with probability at most `exp (-(k / 5))`. -/
example (k : ℕ) :
    (ProbComp.eval (dlSelfReduce 5 (1 : ZMod 5) zeroOnly k 3) none).toReal ≤
      Real.exp (-(k * (1 / 5 : ℝ))) := by
  have h := eval_dlSelfReduce_smul_none_le_exp_mul 5 (1 : ZMod 5) zeroOnly k 3
  rwa [smul_eq_mul, mul_one, dlAdvantage_zeroOnly, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat] at h

/-- The iteration bound with `n = 1`: `⌈1 / ε⌉ = 5` attempts fail with probability at most
`exp (-1)`. -/
example : (ProbComp.eval (dlSelfReduce 5 (1 : ZMod 5) zeroOnly 5 3) none).toReal ≤
    Real.exp (-1) := by
  have h := eval_dlSelfReduce_smul_none_le_exp 5 (1 : ZMod 5) zeroOnly
    (by rw [dlAdvantage_zeroOnly]; norm_num) 1 3
  rwa [dlAdvantage_zeroOnly, one_div, inv_inv, Nat.ceil_ofNat, one_mul, smul_eq_mul, mul_one,
    Nat.cast_one] at h

/-- ... and return `3` with probability at least `1 - exp (-1)`. -/
example : 1 - Real.exp (-1) ≤
    (ProbComp.eval (dlSelfReduce 5 (1 : ZMod 5) zeroOnly 5 3) (some 3)).toReal := by
  have h := one_sub_exp_le_eval_dlSelfReduce_smul_some 5 (1 : ZMod 5) zmod5_smul_one_injective
    zeroOnly (by rw [dlAdvantage_zeroOnly]; norm_num) 1 3
  rwa [dlAdvantage_zeroOnly, one_div, inv_inv, Nat.ceil_ofNat, one_mul, smul_eq_mul, mul_one,
    Nat.cast_one] at h

/-- Never right: always off by one. -/
noncomputable def offByOne (u : ZMod 5) : ProbComp (ZMod 5) :=
  pure (u + 1)

/-- `offByOne` never wins. -/
theorem dlAdvantage_offByOne : dlAdvantage 5 (1 : ZMod 5) offByOne = 0 := by
  have h : ∀ a : ZMod 5, a + 1 = a ↔ False := by decide
  simp only [dlAdvantage, Experiment.succProbability, dlExperiment, offByOne, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind, smul_eq_mul, mul_one, h,
    decide_false, PMF.bind_const]
  simp [Game.succProbability]

/-- With advantage `0`, every number of attempts fails with probability `1`. -/
theorem eval_dlSelfReduce_offByOne_none (k : ℕ) (u : ZMod 5) :
    ProbComp.eval (dlSelfReduce 5 (1 : ZMod 5) offByOne k u) none = 1 := by
  have h := eval_dlSelfReduce_smul_none 5 (1 : ZMod 5) zmod5_smul_one_injective offByOne k u
  rwa [smul_eq_mul, mul_one, dlAdvantage_offByOne, ENNReal.coe_zero, tsub_zero, one_pow] at h

/-- So `eval_dlSelfReduce_smul_none_le_exp` needs `0 < ε`: here `⌈1 / ε⌉₊ = 0`, and no number of
attempts brings the failure probability down to `exp (-1)`. -/
example (k : ℕ) (u : ZMod 5) :
    ¬(ProbComp.eval (dlSelfReduce 5 (1 : ZMod 5) offByOne k u) none).toReal ≤ Real.exp (-1) := by
  rw [eval_dlSelfReduce_offByOne_none, ENNReal.toReal_one, not_le]
  exact Real.exp_lt_one_iff.2 (by norm_num)

/- ### The group `ZMod 4` with the element `2`, of order `2` -/

/-- The constant guess `0` has advantage `1 / 4` for `g = 2` in `ZMod 4`. -/
theorem dlAdvantage_zmod4_const_zero :
    dlAdvantage 4 (2 : ZMod 4) (fun _ => pure 0) = 1 / 4 := by
  simp only [dlAdvantage, Experiment.succProbability, dlExperiment, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind]
  rw [Game.succProbability, PMF.uniformOfFintype_bind_decide_eq_apply_true, ZMod.card,
    ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, one_div, Nat.cast_ofNat]

/-- Without injectivity of `c ↦ c • 2`, `k` attempts on `0` still all fail with probability at most
`(1 - 1 / 4) ^ k`. -/
example (k : ℕ) :
    ProbComp.eval (dlSelfReduce 4 (2 : ZMod 4) (fun _ => pure 0) k 0) none ≤ (1 - 4⁻¹) ^ k := by
  have h := eval_dlSelfReduce_smul_none_le 4 (2 : ZMod 4) (fun _ => pure 0) k 0
  rwa [zero_smul, dlAdvantage_zmod4_const_zero, one_div, ENNReal.coe_inv (by norm_num),
    ENNReal.coe_ofNat] at h

/-- One attempt on `0` returns each of the two logarithms `0` and `2` of `0` with probability
`1 / 4`, so it does not fail with probability `1 - 1 / 4`: the exact failure probability of
`eval_dlSelfReduce_smul_none` needs `c ↦ c • g` injective. -/
example : ProbComp.eval (dlSelfReduce 4 (2 : ZMod 4) (fun _ => pure 0) 1 0) none ≠
    (1 - (dlAdvantage 4 (2 : ZMod 4) (fun _ => pure 0) : ℝ≥0∞)) ^ 1 := by
  set p := ProbComp.eval (dlSelfReduce 4 (2 : ZMod 4) (fun _ => pure 0) 1 0)
  have hε : (dlAdvantage 4 (2 : ZMod 4) (fun _ => pure 0) : ℝ≥0∞) = 4⁻¹ := by
    rw [dlAdvantage_zmod4_const_zero, one_div, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  have h0 : p (some 0) = 4⁻¹ := by
    have h := eval_dlSelfReduce_one_smul_some 4 (2 : ZMod 4) (fun _ => pure 0) 0
    rwa [zero_smul, hε] at h
  have h2 : p (some 2) = 4⁻¹ := by
    have h := eval_dlSelfReduce_one_smul_some 4 (2 : ZMod 4) (fun _ => pure 0) 2
    rwa [show (2 : ZMod 4) • (2 : ZMod 4) = 0 by decide, hε] at h
  have hsum : p none + (p (some 0) + p (some 2)) ≤ 1 := by
    rw [← p.tsum_coe]
    calc p none + (p (some 0) + p (some 2)) = ∑ x ∈ {none, some 0, some 2}, p x := by
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_singleton]
      _ ≤ ∑' x, p x := sum_le_tsum _
  intro hnone
  rw [hnone, hε, pow_one, h0, h2, ← add_assoc,
    tsub_add_cancel_of_le (ENNReal.inv_le_one.2 (by norm_num))] at hsum
  exact ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top (nonpos_iff_eq_zero.1
    (ENNReal.le_of_add_le_add_left ENNReal.one_ne_top (hsum.trans_eq (add_zero 1).symm)))

/-- An input outside the image of `c ↦ c • 2` makes every attempt fail. -/
example (A : ZMod 4 → ProbComp (ZMod 4)) (k : ℕ) :
    ProbComp.eval (dlSelfReduce 4 (2 : ZMod 4) A k 1) none = 1 := by
  have hne : ∀ x : ZMod 4, x • (2 : ZMod 4) ≠ 1 := by decide
  have hsome (x : ZMod 4) : some x ∉ (ProbComp.eval (dlSelfReduce 4 (2 : ZMod 4) A k 1)).support :=
    fun hx => hne x (smul_eq_of_mem_support_dlSelfReduce 4 2 hx)
  rw [PMF.apply_eq_one_iff, Set.eq_singleton_iff_unique_mem]
  refine ⟨?_, fun y hy => ?_⟩
  · obtain ⟨y, hy⟩ := PMF.support_nonempty (ProbComp.eval (dlSelfReduce 4 (2 : ZMod 4) A k 1))
    cases y with
    | none => exact hy
    | some x => exact absurd hy (hsome x)
  · cases y with
    | none => rfl
    | some x => exact absurd hy (hsome x)

/- ### Computational Diffie–Hellman in `ZMod 5` -/

/-- Right only when the second input is `0`, and off by one elsewhere. -/
noncomputable def secondZeroOnly (u v : ZMod 5) : ProbComp (ZMod 5) :=
  pure (if v = 0 then 0 else u * v + 1)

/-- `secondZeroOnly` wins exactly when the second exponent is `0`. -/
theorem cdhAdvantage_secondZeroOnly : cdhAdvantage 5 (1 : ZMod 5) secondZeroOnly = 1 / 5 := by
  have h : ∀ a b : ZMod 5, (if b = 0 then 0 else a * b + 1) = a * b ↔ 0 = b := by decide
  simp only [cdhAdvantage, Experiment.succProbability, cdhExperiment, secondZeroOnly,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind, smul_eq_mul,
    mul_one, h, PMF.bind_const]
  rw [Game.succProbability, PMF.uniformOfFintype_bind_decide_eq_apply_true, ZMod.card,
    ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, one_div, Nat.cast_ofNat]

/-- Masking both inputs succeeds with probability `1 / 5` on every input. -/
example (u v : ZMod 5) :
    ProbComp.eval (cdhSelfReduce 5 (1 : ZMod 5) secondZeroOnly u v) (u * v) = 1 / 5 := by
  have h := eval_cdhSelfReduce_smul_apply 5 (1 : ZMod 5) secondZeroOnly u v
  simp only [smul_eq_mul, mul_one] at h
  rw [h, ← Game.coe_succProbability_ennreal]
  change ((cdhAdvantage 5 (1 : ZMod 5) secondZeroOnly : ℝ≥0) : ℝ≥0∞) = 1 / 5
  rw [cdhAdvantage_secondZeroOnly, one_div, one_div, ENNReal.coe_inv (by norm_num),
    ENNReal.coe_ofNat]

/-- Masking the first input alone succeeds with probability `1` when the second input is `0`. -/
example (u : ZMod 5) :
    ProbComp.eval (cdhMaskFirst 5 (1 : ZMod 5) secondZeroOnly u 0) (u * 0) = 1 := by
  simp only [cdhMaskFirst, secondZeroOnly, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.pure_bind, ite_true, smul_zero, sub_zero, mul_zero,
    PMF.bind_const, PMF.pure_apply]

/-- ... and with probability `0` otherwise. -/
example (u v : ZMod 5) (hv : v ≠ 0) :
    ProbComp.eval (cdhMaskFirst 5 (1 : ZMod 5) secondZeroOnly u v) (u * v) = 0 := by
  have hout (ρ : ZMod 5) : (u + ρ • 1) * v + 1 - ρ • v = u * v + 1 := by
    simp only [smul_eq_mul, mul_one]
    ring
  have hne : u * v ≠ u * v + 1 := fun h =>
    absurd (by linear_combination -h : (1 : ZMod 5) = 0) (by decide)
  simp only [cdhMaskFirst, secondZeroOnly, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.pure_bind, ite_eq_right hv, hout, PMF.bind_const, PMF.pure_apply]
  exact ite_eq_right hne

end CslibFrontierTests.Crypto.DiffieHellmanSelfReduction

end

section

-- This regression module checks ordinary imports and exports no test fixtures.

namespace CslibFrontierTests.Crypto.DiffieHellmanSmallFactor

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

/- ### Fixed-group `ZMod 15` (`l = 3`) and parity specialization -/

private theorem zmod15_injective : Function.Injective fun c : ZMod 15 => c • (1 : ZMod 15) := by
  intro a b h
  simpa using h

-- The fixed-group distinguisher evaluates by `decide` on a DDH triple and a non-DDH triple.
example : ddhSmallFactorDistinguisher 15 3 (2 : ZMod 15) 6 12 = pure true :=
  congrArg pure (by decide)

example : ddhSmallFactorDistinguisher 15 3 (3 : ZMod 15) 4 1 = pure false :=
  congrArg pure (by decide)

example (q : ℕ) :
    ddhParityDistinguisher (G := ZMod q) q = ddhSmallFactorDistinguisher q 2 := rfl

example : (15 / 3) • ((6 : ZMod 15) • (1 : ZMod 15)) = 0 :=
  (div_nsmul_smul_eq_zero_iff (by decide : 3 ∣ 15) zmod15_injective 6).mpr ⟨2, rfl⟩

example : (15 / 3) • ((2 : ZMod 15) • (1 : ZMod 15)) ≠ 0 := fun h =>
  absurd ((div_nsmul_smul_eq_zero_iff (by decide : 3 ∣ 15) zmod15_injective 2).mp h) (by decide)

example :
    Pr[ddhRandomExperiment 15 (1 : ZMod 15) (ddhSmallFactorDistinguisher 15 3)] = 13 / 27 := by
  rw [probability_ddhRandomExperiment_ddhSmallFactorDistinguisher 15 3 1 (by decide)
    zmod15_injective]
  norm_num

/-- On `ZMod 15` (odd order `15`), `EvenOrder` does not apply, yet `l = 3` gives exact
advantage `((3 * 3 - 2) * (3 - 1)) / 3 ^ 3 = 14 / 27 ≥ 1 / 3`. -/
theorem zmod15_smallFactor_advantage :
    ¬ Even 15 ∧
      ddhAdvantage 15 (1 : ZMod 15) (ddhSmallFactorDistinguisher 15 3) = 14 / 27 ∧
      ((3 : ℝ≥0)⁻¹ ≤ ddhAdvantage 15 (1 : ZMod 15) (ddhSmallFactorDistinguisher 15 3)) := by
  have hp3 : Nat.Prime 3 := by decide
  have hd3 : 3 ∣ 15 := by decide
  refine ⟨by decide, ?_, inv_le_ddhAdvantage_ddhSmallFactorDistinguisher 15 3 1 hp3 hd3
    zmod15_injective⟩
  rw [ddhAdvantage_ddhSmallFactorDistinguisher 15 3 1 hp3 hd3 zmod15_injective, ← NNReal.coe_inj]
  simp only [Nat.cast_ofNat]
  rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub (by norm_num),
    NNReal.coe_sub (by norm_num), NNReal.coe_pow]
  norm_num

/- ### The group `(ZMod 7)ˣ` with prime factor `l = 3 ∣ 6` -/

section UnitsSmallFactor

attribute [local instance] neZero_sub_one_of_prime zmodUnitsModule

local instance : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private def zmod7Gen : (ZMod 7)ˣ := ZMod.unitOfCoprime 3 (by norm_num)

private theorem zmod7Gen_generates : ∀ x : (ZMod 7)ˣ, x ∈ Subgroup.zpowers zmod7Gen := by
  have horder : orderOf zmod7Gen = 6 := by
    rw [orderOf_eq_iff (by norm_num)]
    decide
  have htop : Subgroup.zpowers zmod7Gen = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, horder, Nat.card_eq_fintype_card, ZMod.card_units]
  intro x
  rw [htop]
  exact Subgroup.mem_top x

/-- On `(ZMod 7)ˣ` (order `6`, generated by `3`), applying
`ddhAdvantage_ddhSmallFactorDistinguisher` to `injective_smul_ofMul_units` at `l = 3` gives exact
advantage `14 / 27`. -/
theorem zmod7_units_l3_advantage :
    ddhAdvantage (7 - 1) (Additive.ofMul zmod7Gen)
        (ddhSmallFactorDistinguisher (7 - 1) 3) = 14 / 27 := by
  rw [ddhAdvantage_ddhSmallFactorDistinguisher (7 - 1) 3 (Additive.ofMul zmod7Gen)
      (by decide) (by decide) (injective_smul_ofMul_units 7 zmod7Gen_generates),
    ← NNReal.coe_inj]
  simp only [Nat.cast_ofNat]
  rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub (by norm_num),
    NNReal.coe_sub (by norm_num), NNReal.coe_pow]
  norm_num

end UnitsSmallFactor

/- ### Hypothesis counterexamples -/

section Counterexamples

/-- `dvd_val_mul_iff` and `eval_ddhRealExperiment_ddhSmallFactorDistinguisher = PMF.pure true`
fail when `l` is composite (`q = 12`, `l = 4`, `a = b = 2`). -/
theorem composite_factor_counterexample :
    (4 ∣ ((2 : ZMod 12) * 2).val ∧
      ¬ ((12 / 4) • ((2 : ZMod 12) • (1 : ZMod 12)) = 0 ∨
        (12 / 4) • ((2 : ZMod 12) • (1 : ZMod 12)) = 0)) ∧
    ProbComp.eval (ddhRealExperiment 12 (1 : ZMod 12) (ddhSmallFactorDistinguisher 12 4)) ≠
      PMF.pure true := by
  refine ⟨by decide, fun heq => ?_⟩
  have hfalse : false ∈
      (ProbComp.eval (ddhRealExperiment 12 (1 : ZMod 12)
        (ddhSmallFactorDistinguisher 12 4))).support := by
    simp only [ddhRealExperiment, ddhSmallFactorDistinguisher, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbComp.eval_uniform, PMF.mem_support_bind_iff,
      Cslib.Probability.PMF.mem_support_uniformOfFintype, PMF.mem_support_pure_iff,
      true_and]
    exact ⟨2, 2, by decide⟩
  rw [heq, PMF.mem_support_pure_iff] at hfalse
  exact Bool.false_ne_true hfalse

/-- When `l = 1` (excluded by `l.Prime`), `ddhSmallFactorDistinguisher q 1` accepts identically
in both experiments and has zero advantage (`q = 6`). -/
theorem one_factor_zero_advantage :
    ddhAdvantage 6 (1 : ZMod 6) (ddhSmallFactorDistinguisher 6 1) = 0 := by
  have h6 : ∀ x : ZMod 6, (6 / 1) • x = 0 := by decide
  have hreal : ProbComp.eval (ddhRealExperiment 6 (1 : ZMod 6)
      (ddhSmallFactorDistinguisher 6 1)) = PMF.pure true := by
    simp only [ddhRealExperiment, ddhSmallFactorDistinguisher, h6, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_const]
    congr 1
  have hrand : ProbComp.eval (ddhRandomExperiment 6 (1 : ZMod 6)
      (ddhSmallFactorDistinguisher 6 1)) = PMF.pure true := by
    simp only [ddhRandomExperiment, ddhSmallFactorDistinguisher, h6, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_const]
    congr 1
  simp only [ddhAdvantage, Experiment.advantage, hreal, hrand, Game.advantage_self]

/-- When `l ∤ q` (`q = 3`, `l = 2`), `div_nsmul_smul_eq_zero_iff` fails at `a = 2 : ZMod 3`. -/
theorem not_dvd_order_counterexample :
    ¬ ((3 / 2) • ((2 : ZMod 3) • (1 : ZMod 3)) = 0 ↔ 2 ∣ (2 : ZMod 3).val) := by
  decide

/-- When `g` is not injective (`q = 6`, `l = 3`, `g = 0 : ZMod 6`),
`div_nsmul_smul_eq_zero_iff` fails at `a = 1 : ZMod 6`. -/
theorem non_injective_generator_counterexample :
    ¬ ((6 / 3) • ((1 : ZMod 6) • (0 : ZMod 6)) = 0 ↔ 3 ∣ (1 : ZMod 6).val) := by
  decide

end Counterexamples

/- ### Concrete `CyclicGroupFamily` checks -/

section ConcreteFamilies

/-- Trivial cyclic group family of order `1` everywhere (`ZMod 1`). -/
private def trivialGroupFamily : CyclicGroupFamily where
  Desc := Unit
  encDesc := ⟨fun _ => [], fun _ _ _ => rfl⟩
  order _ := 1
  order_ne_zero _ := one_ne_zero
  Carrier _ := ZMod 1
  addCommGroup _ := inferInstance
  module _ := inferInstance
  generator _ := 0
  card_carrier _ := by simp
  smul_generator_injective _ a b _ := Subsingleton.elim a b
  encode _ _ := []
  encode_injective _ a b _ := Subsingleton.elim a b
  add _ := []
  add_encode _ _ _ := rfl
  smul _ := []
  smul_encode _ _ _ := rfl
  computableInPolyTime_order := ComputableInPolyTime.const 1
  computableInPolyTime_generator := ComputableInPolyTime.const []
  computableInPolyTime_add := ComputableInPolyTime.const []
  computableInPolyTime_smul := ComputableInPolyTime.const []

/-- In `trivialGroupFamily` (`q = 1`, `Nat.minFac 1 = 1`), `DDH` holds despite `minFac 1 ≤ 1`:
the strict `1 < F.order d` hypothesis in `not_ddh_of_polynomiallyBounded_minFac` cannot be
omitted. -/
theorem ddh_trivialGroupFamily :
    (∀ n, ∀ d ∈ ((fun _ : ℕ => PMF.pure () : ℕ → PMF trivialGroupFamily.Desc) n).support,
      (trivialGroupFamily.order d).minFac ≤ 1) ∧
    trivialGroupFamily.DDH (fun _ => PMF.pure ()) := by
  refine ⟨fun _ _ _ => by simp [trivialGroupFamily], fun D _ => ?_⟩
  have hzero : ∀ n,
      (trivialGroupFamily.ddhRealGame (fun _ => PMF.pure ()) D n).advantage
        (trivialGroupFamily.ddhRandomGame (fun _ => PMF.pure ()) D n) = 0 := by
    intro n
    have hEq :
        trivialGroupFamily.ddhRealGame (fun _ => PMF.pure ()) D n =
          trivialGroupFamily.ddhRandomGame (fun _ => PMF.pure ()) D n := by
      simp only [CyclicGroupFamily.ddhRealGame, CyclicGroupFamily.ddhRandomGame, Game.withSetup]
      congr 1; funext d
      simp only [ddhRealExperiment, ddhRandomExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
      congr 1; funext a; congr 1; funext b
      have hgen : ∀ x : trivialGroupFamily.Carrier d, x = trivialGroupFamily.generator d :=
        fun x => Subsingleton.elim (α := ZMod 1) x _
      rw [hgen ((a * b) • _), hgen (a • _), hgen (b • _)]
      symm
      calc ((PMF.uniformOfFintype (ZMod (trivialGroupFamily.order d))).bind fun c =>
              ProbComp.eval (D n d (trivialGroupFamily.generator d) (trivialGroupFamily.generator d)
                (c • trivialGroupFamily.generator d)))
          = (PMF.uniformOfFintype (ZMod (trivialGroupFamily.order d))).bind fun _ =>
              ProbComp.eval (D n d (trivialGroupFamily.generator d) (trivialGroupFamily.generator d)
                (trivialGroupFamily.generator d)) := by
            congr 1
        _ = ProbComp.eval (D n d (trivialGroupFamily.generator d) (trivialGroupFamily.generator d)
              (trivialGroupFamily.generator d)) := PMF.bind_const _ _
    rw [hEq, Game.advantage_self]
  exact negligible_zero.congr' (Filter.Eventually.of_forall fun n => (hzero n).symm)

private def oddOrder (d : ℕ) : ℕ := 3 * (2 * d + 1)

private theorem oddOrder_polyTime : ComputableInPolyTime oddOrder encNat encNat :=
  ComputableInPolyTime.binary_mul' (.const 3)
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (.const 2) .id') (.const 1))

private def oddOrderAdd : ℕ × List Bool × List Bool → List Bool
  | (d, x, y) => ((ofBits x + ofBits y) % oddOrder d).bits

private def oddOrderSMul : ℕ × ℕ × List Bool → List Bool
  | (d, a, x) => (a * ofBits x % oddOrder d).bits

/-- Concrete odd-order cyclic group family of order `3 * (2 * d + 1)`: `EvenOrder` never
applies, yet `not_ddh_of_polynomiallyBounded_minFac` refutes `DDH`. -/
private def oddFactorFamily : CyclicGroupFamily where
  Desc := ℕ
  encDesc := encNat
  order := oddOrder
  order_ne_zero d := by simp [oddOrder]
  Carrier d := ZMod (oddOrder d)
  addCommGroup d := inferInstance
  module d := inferInstance
  generator _ := 1
  card_carrier d := Nat.card_zmod (oddOrder d)
  smul_generator_injective d a b hab := by simpa using hab
  encode _ x := x.val.bits
  encode_injective d x y hxy := by
    have : NeZero (oddOrder d) := ⟨by simp [oddOrder]⟩
    exact ZMod.val_injective _ (encNat.injective hxy)
  add := oddOrderAdd
  add_encode d x y := by
    have : NeZero (oddOrder d) := ⟨by simp [oddOrder]⟩
    simp only [oddOrderAdd, ofBits_bits, ZMod.val_add]
  smul := oddOrderSMul
  smul_encode d a x := by
    have : NeZero (oddOrder d) := ⟨by simp [oddOrder]⟩
    simp only [oddOrderSMul, ofBits_bits, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast,
      Nat.mod_mul_mod]
  computableInPolyTime_order := by
    exact oddOrder_polyTime
  computableInPolyTime_generator := by
    have h1 : ∀ d : ℕ, ((1 : ZMod (oddOrder d)).val) = 1 := fun d =>
      ZMod.val_one'' (by simp [oddOrder])
    simp only [h1]
    exact ComputableInPolyTime.const _
  computableInPolyTime_add := by
    have hp := ComputableInPolyTime.id'
      (encIn := encProd encNat (encProd encBits encBits))
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (oddOrder_polyTime.comp hp.fst')).encoding_comp
  computableInPolyTime_smul := by
    have hp := ComputableInPolyTime.id'
      (encIn := encProd encNat (encProd encNat encBits))
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' hp.snd'.fst'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (oddOrder_polyTime.comp hp.fst')).encoding_comp

-- `CyclicGroupFamily.ddhSmallFactorDistinguisher` evaluates by `decide` on `oddFactorFamily` at
-- `d = 2` (order `15`), confirming `@[expose]` works across `module` imports.
example :
    let d : oddFactorFamily.Desc := show ℕ from 2
    CyclicGroupFamily.ddhSmallFactorDistinguisher oddFactorFamily (fun _ _ => 3)
        0 d (2 : ZMod 15) (6 : ZMod 15) (12 : ZMod 15) = pure true :=
  congrArg pure (by decide)

example :
    let d : oddFactorFamily.Desc := show ℕ from 2
    CyclicGroupFamily.ddhSmallFactorDistinguisher oddFactorFamily (fun _ _ => 3)
        0 d (3 : ZMod 15) (4 : ZMod 15) (1 : ZMod 15) = pure false :=
  congrArg pure (by decide)

example :
    CyclicGroupFamily.ddhParityDistinguisher oddFactorFamily =
      CyclicGroupFamily.ddhSmallFactorDistinguisher oddFactorFamily (fun _ _ => 2) := rfl

/-- `oddFactorFamily` has odd order everywhere (so `not_ddh_of_even_order` does not apply),
and fails `DDH` by `not_ddh_of_polynomiallyBounded_minFac` with `bound _ := 3`. -/
theorem oddFactorFamily_not_ddh :
    (∀ d : oddFactorFamily.Desc, ¬ Even (oddFactorFamily.order d)) ∧
    ¬ oddFactorFamily.DDH (fun n => PMF.pure n) := by
  refine ⟨fun d => ?_, ?_⟩
  · change ℕ at d
    simp only [oddFactorFamily, oddOrder, Nat.not_even_iff_odd]
    exact ⟨3 * d + 1, by ring⟩
  · refine CyclicGroupFamily.not_ddh_of_polynomiallyBounded_minFac oddFactorFamily (fun _ => 3)
      (polynomiallyBounded_iff_le.2 ⟨3, 0, fun _ => by simp⟩)
      (Filter.Eventually.of_forall fun n d hd => ?_).frequently
    have hdn : d = n := (PMF.mem_support_pure_iff n d).mp hd
    dsimp only [oddFactorFamily, oddOrder] at hdn ⊢
    rw [hdn]
    exact ⟨by omega, Nat.minFac_le_of_dvd (by norm_num) ⟨2 * n + 1, rfl⟩⟩

private def altFactor (d : ℕ) : ℕ := 3 + 2 * (d % 2)

private def altOrder (d : ℕ) : ℕ := altFactor d * (30 * d + 1)

private theorem altOrder_ne_zero (d : ℕ) : altOrder d ≠ 0 := by
  simp only [altOrder, altFactor, ne_eq, mul_eq_zero]
  omega

private theorem altOrder_polyTime : ComputableInPolyTime altOrder encNat encNat :=
  ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_add' (.const 3)
      (ComputableInPolyTime.binary_mul' (.const 2)
        (ComputableInPolyTime.binary_mod' .id' (.const 2))))
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (.const 30) .id') (.const 1))

private def altOrderAdd : ℕ × List Bool × List Bool → List Bool
  | (d, x, y) => ((ofBits x + ofBits y) % altOrder d).bits

private def altOrderSMul : ℕ × ℕ × List Bool → List Bool
  | (d, a, x) => (a * ofBits x % altOrder d).bits

/-- Odd-order family whose orders `(3 + 2 * (d % 2)) * (30 * d + 1)` share no constant prime
factor across `d` (`order 0 = 3`, `order 1 = 155`). -/
private def alternatingFactorFamily : CyclicGroupFamily where
  Desc := ℕ
  encDesc := encNat
  order := altOrder
  order_ne_zero := altOrder_ne_zero
  Carrier d := ZMod (altOrder d)
  addCommGroup d := inferInstance
  module d := inferInstance
  generator _ := 1
  card_carrier d := Nat.card_zmod (altOrder d)
  smul_generator_injective d a b hab := by simpa using hab
  encode _ x := x.val.bits
  encode_injective d x y hxy := by
    have : NeZero (altOrder d) := ⟨altOrder_ne_zero d⟩
    exact ZMod.val_injective _ (encNat.injective hxy)
  add := altOrderAdd
  add_encode d x y := by
    have : NeZero (altOrder d) := ⟨altOrder_ne_zero d⟩
    simp only [altOrderAdd, ofBits_bits, ZMod.val_add]
  smul := altOrderSMul
  smul_encode d a x := by
    have : NeZero (altOrder d) := ⟨altOrder_ne_zero d⟩
    simp only [altOrderSMul, ofBits_bits, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast,
      Nat.mod_mul_mod]
  computableInPolyTime_order := by
    exact altOrder_polyTime
  computableInPolyTime_generator := by
    have h1 : ∀ d : ℕ, ((1 : ZMod (altOrder d)).val) = 1 := fun d =>
      ZMod.val_one'' (by
        refine ne_of_gt ?_
        calc
          1 < 3 := by omega
          _ ≤ 3 + 2 * (d % 2) := by omega
          _ ≤ altOrder d := Nat.le_mul_of_pos_right _ (by omega))
    simp only [h1]
    exact ComputableInPolyTime.const _
  computableInPolyTime_add := by
    have hp := ComputableInPolyTime.id'
      (encIn := encProd encNat (encProd encBits encBits))
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (altOrder_polyTime.comp hp.fst')).encoding_comp
  computableInPolyTime_smul := by
    have hp := ComputableInPolyTime.id'
      (encIn := encProd encNat (encProd encNat encBits))
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' hp.snd'.fst'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (altOrder_polyTime.comp hp.fst')).encoding_comp

/-- `alternatingFactorFamily` fails `DDH` via `not_ddh_of_prime_factor` with the non-constant
polynomial-time selector `d ↦ 3 + 2 * (d % 2)` (which outputs `3` on `d = 0` and `5` on `d = 1`).
-/
theorem alternatingFactorFamily_not_ddh :
    altFactor 0 ≠ altFactor 1 ∧
      ¬ alternatingFactorFamily.DDH (fun n => PMF.pure n) := by
  refine ⟨by decide, ?_⟩
  refine CyclicGroupFamily.not_ddh_of_prime_factor alternatingFactorFamily (fun _ d => altFactor d)
    ?_ (fun _ => 5) (polynomiallyBounded_iff_le.2 ⟨5, 0, fun _ => by simp⟩)
    (Filter.Eventually.of_forall fun n d hd => ?_).frequently
  · have hd := ComputableInPolyTime.snd encUnary encNat
    exact ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 3)
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.binary_mod' hd (ComputableInPolyTime.const 2)))
  · have hdn : d = n := (PMF.mem_support_pure_iff n d).mp hd
    rw [hdn]
    change (altFactor n).Prime ∧ altFactor n ∣ altOrder n ∧ altFactor n ≤ 5
    refine ⟨?_, ⟨30 * n + 1, rfl⟩, ?_⟩
    · simp only [altFactor]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> decide
    · simp only [altFactor]
      have := Nat.mod_lt n (by norm_num : 0 < 2)
      omega

end ConcreteFamilies

end CslibFrontierTests.Crypto.DiffieHellmanSmallFactor

end
