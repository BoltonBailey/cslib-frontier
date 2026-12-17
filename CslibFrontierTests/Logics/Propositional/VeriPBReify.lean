/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.CuttingPlanes.Reification
import CslibFrontier.Logics.Propositional.PseudoBoolean.Completeness
import CslibFrontier.Logics.Propositional.PseudoBoolean.Graph.Clique
import CslibFrontier.Logics.Propositional.PseudoBoolean.MaxSAT
import CslibFrontier.Logics.Propositional.PseudoBoolean.Print
import CslibFrontier.Logics.Propositional.PseudoBoolean.Reification
import CslibFrontier.Logics.Propositional.PseudoBoolean.Symmetry
import CslibFrontier.Logics.Propositional.PseudoBoolean.Text
import CslibFrontierTests.Logics.Propositional.VeriPBProofText
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
meta import CslibFrontier.Logics.Propositional.PseudoBoolean.MaxSAT
meta import CslibFrontier.Logics.Propositional.PseudoBoolean.Print
meta import CslibFrontier.Logics.Propositional.PseudoBoolean.Symmetry
meta import CslibFrontier.Logics.Propositional.PseudoBoolean.Text
meta import CslibFrontierTests.Logics.Propositional.VeriPBProofText

/-! # Tests for VeriPB reification, symmetry breaking, and MaxSAT encodings -/

set_option linter.hashCommand false
set_option linter.privateModule false

/-! ## Logics/Propositional/VeriPBReify.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBReify

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB PBConstr

/-! ### Two reifications and a wrap -/

/-- `x1 ≥ 1`, `x2 ≥ 1`, `~x1 + ~x2 ≥ 1`, numbered `1` to `3`. -/
def F : List PBConstr :=
  [⟨[(1, (0, true))], 1⟩, ⟨[(1, (1, true))], 1⟩, ⟨[(1, (0, false)), (1, (1, false))], 1⟩]

/-- `x1 + x2 ≥ 2`. -/
def C₁ : PBConstr := ⟨[(1, (0, true)), (1, (1, true))], 2⟩

/-- `x3 ≥ 1`. -/
def C₂ : PBConstr := ⟨[(1, (2, true))], 1⟩

def s₀ : State := State.init F none none

/-- After `x3 ⇔ C₁`: `x3 ⇒ C₁` at `5` and `C₁ ⇒ x3` at `7`. -/
def s₁ : State :=
  (s₀.addStrengthened 5 (impl [(2, true)] C₁)).addStrengthened 7 (impl [(2, false)] C₁.negate)

/-- After `x4 ⇔ C₂`: `x4 ⇒ x3` at `9` and `x3 ⇒ x4` at `11`. -/
def s₂ : State :=
  (s₁.addStrengthened 9 (impl [(3, true)] C₂)).addStrengthened 11 (impl [(3, false)] C₂.negate)

example : runTop F none s₀ (reify 2 C₁) = some s₁ :=
  runTop_reify (by decide +kernel) (by decide +kernel) (by decide +kernel)

example : s₁.next = 8 := rfl

example : s₁.fresh 3 = true := by decide +kernel

/-- `x3` is not fresh after its own reification. -/
example : s₁.fresh 2 = false := by decide +kernel

example : runTop F none s₁ (reify 3 C₂) = some s₂ :=
  runTop_reify (by decide +kernel) (by decide +kernel) (by decide +kernel)

example : s₂.next = 12 := rfl

/-- The stored `x4 ⇒ x3` is the clause `~x4 ∨ x3`. -/
example : lookup s₂.db 9 = some (Clause.toPB [(3, false), (2, true)]).normalize := by
  decide +kernel

/-- **Wrapping**: `x3 ⇒ C₁` (`5`) plus twice `x4 ⇒ x3` (`9`) is a constraint meaning
`x4 ⇒ C₁`. -/
example : ∃ d, runStep s₂.db s₂.next (resolveGuard 5 9 C₁.degree) =
      some ((s₂.next, d) :: s₂.db, s₂.next + 1) ∧
    ∀ σ, d.Holds σ ↔ (σ 3 = true → C₁.Holds σ) := by
  obtain ⟨d, hrun, -, hd⟩ := runStep_resolveGuard_wrap (s := (3, true)) (z := 2)
    (a := 5) (b := 9) (db := s₂.db) (n := s₂.next) (c := C₁) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  refine ⟨d, hrun, fun σ => ?_⟩
  rw [hd, holds_impl]
  simp

/-- **Unwrapping**: `x3 ⇒ C₁` plus twice the unit clause `x3` is a constraint meaning `C₁`. -/
example : ∃ d, runStep [(2, C₂.normalize), (1, (impl [(2, true)] C₁).normalize)] 3
      (resolveGuard 1 2 C₁.degree) =
      some ((3, d) :: [(2, C₂.normalize), (1, (impl [(2, true)] C₁).normalize)], 4) ∧
    ∀ σ, d.Holds σ ↔ C₁.Holds σ := by
  obtain ⟨d, hrun, -, hd⟩ := runStep_resolveGuard_unwrap (z := 2) (c := C₁) (a := 1) (b := 2)
    (db := [(2, C₂.normalize), (1, (impl [(2, true)] C₁).normalize)]) (n := 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨d, hrun, hd⟩

/-! ### Guard lifting at a false guard -/

open Ineq

/-- `10 x̄₂ + x̄₁ ≥ 15`, written `-10 x₂ - x₁ ≥ 4` (variables `1` and `0`). -/
noncomputable def I₀ : Ineq ℕ := ⟨Finsupp.single 1 (-10) + Finsupp.single 0 (-1), 4⟩

/-- The partial assignment `x1 ↦ 1`. -/
def τ₀ : ℕ → Bool := fun _ => true

/-- `x1 ↦ 0`, `x2 ↦ 1`: it falsifies the guard. -/
def σ₀ : ℕ → Bool := fun v => v == 1

theorem restrict_I₀ : I₀.restrict {0} τ₀ = ⟨Finsupp.single 1 (-10), 5⟩ := by
  ext w
  · rw [coeff_restrict]
    by_cases h : w = 0 <;> simp [I₀, h, Finsupp.single_apply]
  · simp [I₀, τ₀]

theorem guard_τ₀ : guard {0} τ₀ = ⟨Finsupp.single 0 (-1), -1⟩ := by
  ext w
  · rw [coeff_guard]
    by_cases h : w = 0 <;> simp [τ₀, h]
  · simp [bound_guard, τ₀]

/-- The restriction `10 x̄₂ ≥ 15` has degree `15`. -/
theorem degree_restrict_I₀ : (I₀.restrict {0} τ₀).degree = 15 := by
  refine le_antisymm (degree_le_iff.2 fun σ => ?_) ?_
  · rw [restrict_I₀, lhs_mk_single]; cases σ 1 <;> simp
  · have := bound_sub_lhs_le_degree σ₀ ⟨Finsupp.single 1 (-10), 5⟩
    rw [lhs_mk_single, show (σ₀ 1).toInt = 1 from rfl] at this
    rw [restrict_I₀]
    dsimp only at this
    omega

/-- A false guard, so the implication `x1 ⇒ I₀` holds at `σ₀`. -/
example : (∀ v ∈ ({0} : Finset ℕ), σ₀ v = τ₀ v) → I₀.Holds σ₀ := fun h =>
  absurd (h 0 (Finset.mem_singleton_self 0)) (by decide)

/-- With the coefficient `2`, below the degree, the lifted line fails at `σ₀`: `-10 ≥ 3`. -/
example : ¬ (I₀.restrict {0} τ₀ + 2 • guard {0} τ₀).Holds σ₀ := by
  rw [restrict_I₀, guard_τ₀]
  unfold Ineq.Holds
  rw [lhs_add, lhs_nsmul, lhs_mk_single, lhs_mk_single, bound_add, bound_nsmul]
  simp [σ₀]

/-- With a coefficient at least the degree, the lifted line holds at `σ₀`, as the implication
does. -/
example : (I₀.restrict {0} τ₀ + 15 • guard {0} τ₀).Holds σ₀ :=
  (holds_restrict_add_guard degree_restrict_I₀.le).2 fun h =>
    absurd (h 0 (Finset.mem_singleton_self 0)) (by decide)

/-- `guardLiftBound` covers the degree. -/
example : 15 ≤ guardLiftBound {0} τ₀ I₀ :=
  degree_restrict_I₀ ▸ degree_restrict_le_guardLiftBound I₀

/-- **A wrapped derivation means the implication**: if `D` follows from `C` and `z` is in
neither, every assignment satisfying `z ⇒ C`, with a coefficient `K₀` at least the degree of `C`,
satisfies `z ⇒ D`. -/
example {C D : Ineq ℕ} {z s : ℕ} (hC : C.coeff z = 0) (hD : D.coeff z = 0) (K₀ : ℕ)
    (hK₀ : C.degree ≤ K₀) (h : CuttingPlanes.DerivableInSize {C} D s) (σ : ℕ → Bool)
    (hσ : σ z = true → C.Holds σ) : σ z = true → D.Holds σ := by
  have hCr : C.restrict {z} (fun _ => true) = C := restrict_of_coeff_eq_zero (by simpa using hC)
  have hDr : D.restrict {z} (fun _ => true) = D := restrict_of_coeff_eq_zero (by simpa using hD)
  obtain ⟨K, hK, hd⟩ := h.wrap hC hD K₀
  have hlift := hd.holds (σ := σ) fun J hJ => by
    rw [Set.mem_singleton_iff.1 hJ, ← hCr]
    exact (holds_restrict_add_guard (by rwa [hCr])).2 (by simpa using hσ)
  rw [← hDr] at hlift
  simpa using (holds_restrict_add_guard (by rwa [hDr])).1 hlift

end CslibFrontierTests.Logics.Propositional.VeriPBReify
end

/-! ## Logics/Propositional/VeriPBReifyDecide.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBReifyDecide

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB PBConstr

/-! ### Reification of a fresh variable -/

/-- `2 x1 + x2 ≥ 2`. -/
def C₀ : PBConstr := ⟨[(2, (0, true)), (1, (1, true))], 2⟩

/-- `x1 + x2 ≥ 1`, with the objective `x1 - x2` and the preserved set `{x1}`. -/
def F₀ : List PBConstr := [⟨[(1, (0, true)), (1, (1, true))], 1⟩]

def f₀ : Objective := ⟨[(0, 1), (1, -1)], 0⟩

def s₀ : State := State.init F₀ (some f₀) (some [0])

example : s₀.fresh 2 = true := by decide +kernel

/-- The reification of `x3` adds `x3 ⇒ C₀` and `C₀ ⇒ x3` at `3` and `5`, as `runTop_reify`
predicts. -/
example : runTop F₀ (some f₀) s₀ (reify 2 C₀) =
    some ((s₀.addStrengthened 3 (impl [(2, true)] C₀)).addStrengthened 5
      (impl [(2, false)] C₀.negate)) :=
  runTop_reify (by decide +kernel) (by decide +kernel) (by decide +kernel)

example : (runTop F₀ (some f₀) s₀ (reify 2 C₀)).isSome = true := by decide +kernel

/-- `x2` is not fresh: it is in the formula, and the reification is rejected. -/
example : runTop F₀ (some f₀) s₀ (reify 1 C₀) = none := by decide +kernel

/-- With `x3` preserved, the witness may not touch it, and the reification is rejected. -/
example : runTop F₀ none (State.init F₀ none (some [2])) [reifyFwd 2 C₀] = none := by
  decide +kernel

/-! ### Wrapping and unwrapping -/

/-- `x1 ≥ 1`, `x2 ≥ 1`, `~x1 + ~x2 ≥ 1`. -/
def F₁ : List PBConstr :=
  [⟨[(1, (0, true))], 1⟩, ⟨[(1, (1, true))], 1⟩, ⟨[(1, (0, false)), (1, (1, false))], 1⟩]

/-- `x1 + x2 ≥ 2`. -/
def C₁ : PBConstr := ⟨[(1, (0, true)), (1, (1, true))], 2⟩

/-- Reify `x3 ⇔ C₁` (constraints `5` and `7`), wrap `x3` from `7` and the unit clauses `1` and
`2` (`8`, `9`), unwrap `C₁` from `5` and `9` (`10`), and add `3` (`11`, a contradiction). -/
def reifySteps : List TopStep :=
  reify 2 C₁ ++ [.step (resolveGuard 7 1 1), .step (resolveGuard 8 2 1),
    .step (resolveGuard 5 9 2), .step (.pol [.id 10, .id 3, .add])]

example : checkRed F₁ none ⟨reifySteps, .unsat 11⟩ = true := by decide +kernel

/-- The wrapped constraint `9` is `x3 ≥ 1`, and the unwrapped `10` is `C₁`. -/
example : (runTop F₁ none (State.init F₁ none none) reifySteps).map
    (fun s => (lookup s.db 9, lookup s.db 10)) =
    some (some ⟨[(1, (2, true))], 1⟩, some C₁) := by decide +kernel

def reifyText : String :=
  "pseudo-Boolean proof version 3.0\nf 3 ;\n" ++
  "red 2 ~x3 1 x1 1 x2 >= 2 : x3 -> 0 : subproof\nqed ;\n" ++
  "red 1 x3 1 ~x2 1 ~x1 >= 1 : x3 -> 1 : subproof\nqed ;\n" ++
  "pol 7 1 1 * + ;\npol 8 2 1 * + ;\npol 5 9 2 * + ;\npol 10 3 + ;\n" ++
  "output NONE ;\nconclusion UNSAT : 11 ;\nend pseudo-Boolean proof ;\n"

def F₁Text : String :=
  "* #variable= 2 #constraint= 3\n1 x1 >= 1 ;\n1 x2 >= 1 ;\n1 ~x1 1 ~x2 >= 1 ;\n"

example : Text.checkOPB F₁Text reifyText = some (.unsat 11) := by decide +kernel

end CslibFrontierTests.Logics.Propositional.VeriPBReifyDecide
end

/-! ## Logics/Propositional/VeriPBSymmetry.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBSymmetry

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.VeriPB.Graph
open CslibFrontierTests.Logics.Propositional.VeriPBProofText (pbpText)

/-! ### Pigeonhole -/

/-- The variable of pigeon `i` in hole `j`, with `n` holes. -/
def php.var (n i j : ℕ) : ℕ := i * n + j

/-- The pairs of pigeons `i < i'` among `m`, in order. -/
def php.pairs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun i => (List.range' (i + 1) (m - (i + 1))).map fun i' => (i, i')

/-- `PHP(m, n)`: every pigeon in some hole, then for each hole and pair of pigeons, not both. -/
def php (m n : ℕ) : List PBConstr :=
  (List.range m).map (fun i => ⟨(List.range n).map fun j => (1, (php.var n i j, true)), 1⟩) ++
    (List.range n).flatMap fun j => (php.pairs m).map fun p =>
      ⟨[(1, (php.var n p.1 j, false)), (1, (php.var n p.2 j, false))], 1⟩

/-- The swap of pigeons `i` and `i + 1`. -/
def php.swap (n i : ℕ) : List (ℕ × Literal ℕ) :=
  (List.range n).flatMap fun j =>
    [(php.var n i j, (php.var n (i + 1) j, true)), (php.var n (i + 1) j, (php.var n i j, true))]

/-- The adjacent pigeon swaps. -/
def php.swaps (m n : ℕ) : List (List (ℕ × Literal ℕ)) := (List.range (m - 1)).map (php.swap n)

/-- The number of the constraint "not both `i` and `i'` in hole `j`". -/
def php.pairId (m j i i' : ℕ) : ℕ :=
  m + j * (php.pairs m).length + (php.pairs m).idxOf (i, i') + 1

/-- One step of `php.amo`: from `∑_{i < k} ¬xᵢⱼ ≥ k - 1`, numbered `t`, multiplied by `k - 1`,
and the pairs `(i, k)`, divide by `k` to get `∑_{i ≤ k} ¬xᵢⱼ ≥ k`, numbered `c`. -/
def php.amoStep (m j : ℕ) : List TopStep × ℕ × ℕ → ℕ → List TopStep × ℕ × ℕ
  | (ss, t, c), k =>
    (ss ++ [.step (.pol ([.id t, .mul (k - 1)] ++
      ((List.range k).flatMap fun i => [.id (php.pairId m j i k), .add]) ++ [.div k]))],
      c, c + 1)

/-- The cutting-planes derivation of "at most one pigeon in hole `j`", `∑ᵢ ¬xᵢⱼ ≥ m - 1`, from
the next number `c`: its steps, the number of the result, and the next number after it. -/
def php.amo (m j c : ℕ) : List TopStep × ℕ × ℕ :=
  (List.range' 2 (m - 2)).foldl (php.amoStep m j) ([], php.pairId m j 0 1, c)

/-- The cutting-planes refutation of `PHP(m, n)` for `m = n + 1`, from the next number `c`: the
at-most-one constraints of the holes, then the sum of every pigeon and hole constraint, which is
a contradiction. Returns the steps and the number of the contradiction. -/
def php.refutation (m n c : ℕ) : List TopStep × ℕ :=
  match (List.range n).foldl (fun (acc : List TopStep × List ℕ × ℕ) j =>
      match acc, php.amo m j acc.2.2 with
      | (ss, ts, _), (ss', t, c') => (ss ++ ss', ts ++ [t], c')) ([], [], c) with
  | (ss, ts, c') =>
    (ss ++ [.step (.pol ([.id 1] ++ ((List.range' 2 (m - 1)).flatMap fun i => [.id i, .add]) ++
      ts.flatMap fun t => [.id t, .add]))], c')

/-- The symmetry-breaking prefix of `PHP(m, m - 1)`: the lexicographic order over all its
variables, and the adjacent pigeon swaps. -/
def php.prefix (m : ℕ) : List TopStep :=
  symmetryBreaking "lex" (List.range (m * (m - 1))) (php.swaps m (m - 1))
    ((php m (m - 1)).length + 1)

/-- The whole proof: the prefix, then the refutation. -/
def php.proof (m : ℕ) : RedProof :=
  let r := php.refutation m (m - 1) ((php m (m - 1)).length + 1 + 6 * (m - 1))
  ⟨php.prefix m ++ r.1, .unsat r.2⟩

-- The swaps are symmetries, as `MapsInto` decides.
example : ∀ π ∈ php.swaps 3 2, MapsInto (php 3 2) π = true := by decide +kernel
example : ∀ π ∈ php.swaps 4 3, MapsInto (php 4 3) π = true := by decide +kernel

/-- **PHP(m, m - 1) with its pigeon symmetries broken is refuted**, for `m = 3, 4`: the prefix is
accepted by `runTop_symmetryBreaking` and the refutation is decided from the state it gives. -/
theorem php_checkRed (m : ℕ) (hm : m = 3 ∨ m = 4) :
    checkRed (php m (m - 1)) none (php.proof m) = true := by
  have hsym : ∀ π ∈ php.swaps m (m - 1), MapsInto (php m (m - 1)) π = true := by
    rcases hm with rfl | rfl <;> decide +kernel
  have hpre := runTop_symmetryBreaking (F := php m (m - 1)) (obj := none) (pres := none)
    (name := "lex") (xs := List.range (m * (m - 1))) hsym (fun _ _ => rfl)
    (fun _ _ _ h => nomatch h)
  simp only [checkRed, php.proof, php.prefix]
  rw [runTop_append, hpre, Option.bind_some]
  rcases hm with rfl | rfl <;> decide +kernel

/-- So PHP(4, 3) has no solution. -/
example : ¬ ∃ σ, ∀ c ∈ php 4 3, c.Holds σ := fun ⟨σ, hσ⟩ =>
  not_satisfiable_of_checkRed (obj := none) (P := php.proof 4) (pres := none)
    (php_checkRed 4 (.inr rfl)) rfl σ hσ

/-! ### A wrong symmetry -/

/-- Swapping pigeon `0` in hole `0` with pigeon `1` in hole `1` does not map PHP(3, 2) into
itself. -/
def wrongSwap : List (ℕ × Literal ℕ) := [(php.var 2 0 0, (php.var 2 1 1, true)),
  (php.var 2 1 1, (php.var 2 0 0, true))]

example : MapsInto (php 3 2) wrongSwap = false := by decide +kernel

-- Its `dom` step is rejected.
example : runTop (php 3 2) none (State.init (php 3 2) none none)
    (symmetryBreaking "lex" (List.range 6) [wrongSwap] 10) = none := by
  decide +kernel

/-! ### Maximum clique on the 5-cycle -/

/-- The rotation `v ↦ v + 1` of the 5-cycle. -/
def rot5 : List (ℕ × Literal ℕ) := (List.range 5).map fun v => (v, ((v + 1) % 5, true))

/-- The constraints of the clique encoding of the 5-cycle. -/
abbrev c5F : List PBConstr := (encodeClique (SimpleGraph.cycleGraph 5)).constraints

example : MapsInto c5F rot5 = true := by decide +kernel

/-- Maximum clique on the 5-cycle with its rotation broken: the lex-leader constraint of the
rotation over `x1 … x5` is `11`; the lex-leading clique `{4, 5}` is logged, adding the improving
constraint `12`, `f ≤ 2`; the sum of the five non-edges, halved, is `∑ ¬x ≥ 3`, which with `12`
is the contradiction `13`. -/
def c5Proof : RedProof :=
  ⟨symmetryBreaking "lex" (List.range 5) [rot5] 6 ++
    [.soli [(0, false), (1, false), (2, false), (3, true), (4, true)],
      .step (.pol [.id 1, .id 2, .add, .id 3, .add, .id 4, .add, .id 5, .add, .div 2, .id 12,
        .add])],
    .bounds (some 3) 13 (some 3) none⟩

/-- The proof as VeriPB text, as `pbpText` prints it (checked below): the kernel evaluates the
text checker on a string literal, not the printer. VeriPB 3.0.2 and CakePB accept it against the
printed encoding (`s VERIFIED BOUNDS 3 <= obj <= 3`), and `cake_pb_clique` against the 5-cycle as
a DIMACS graph (`|CLIQUE| = 2`). -/
def c5ProofText : String := "pseudo-Boolean proof version 3.0
f 5 ;
def_order lex
vars
left u1 u2 u3 u4 u5;
right v1 v2 v3 v4 v5;
aux;
end;
def
16 ~u1 16 v1 8 ~u2 8 v2 4 ~u3 4 v3 2 ~u4 2 v4 1 ~u5 1 v5 >= 31;
end;
transitivity
vars
fresh_right w1 w2 w3 w4 w5;
end;
proof
proofgoal #1
pol 1 2 + 3 +;
qed : 4;
qed;
end;
reflexivity
proof
proofgoal #1
qed : 5;
qed;
end;
end;
load_order lex x1 x2 x3 x4 x5;
dom 16 ~x1 16 x2 8 ~x2 8 x3 4 ~x3 4 x4 2 ~x4 2 x5 1 ~x5 1 x1 >= 31 : x1 -> x2 x2 -> x3 x3 \
  -> x4 x4 -> x5 x5 -> x1 : subproof
proofgoal #1
pol 6 7 +;
qed : 8;
proofgoal #2
pol 6 9 +;
qed : 10;
qed;
soli ~x1 ~x2 ~x3 x4 x5 ;
pol 1 2 + 3 + 4 + 5 + 2 d 12 + ;
output NONE ;
conclusion BOUNDS 3 : 13 3 ;
end pseudo-Boolean proof ;
"

#guard pbpText 5 c5Proof == c5ProofText

/-- **The clique number of the 5-cycle is `2`**, certified with its rotation broken. -/
theorem c5_checkCliqueGraph :
    checkCliqueGraph (SimpleGraph.cycleGraph 5) c5ProofText = some (2, 2) := by
  decide +kernel

example : (SimpleGraph.cycleGraph 5).cliqueNum = 2 :=
  cliqueNum_eq_of_checkCliqueGraph c5_checkCliqueGraph

end CslibFrontierTests.Logics.Propositional.VeriPBSymmetry
end

/-! ## Logics/Propositional/VeriPBMaxSAT.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.VeriPBMaxSAT

open Cslib.Logic.PL Cslib.Logic.PL.VeriPB Cslib.Logic.PL.MaxSAT
open CslibFrontierTests.Logics.Propositional.VeriPBProofText

/-! ### An optimum

The hard clauses `x₀ ∨ x₁` and `¬x₁ ∨ ¬x₂`; the soft clauses `¬x₀` of weight `5`, `¬x₁` of
weight `3`, `x₁` of weight `2` and `x₀ ∨ x₂` of weight `3`. The optimum `6` is attained by
`x₀ = x₂ = false`, `x₁ = true`, which falsifies `¬x₁` and `x₀ ∨ x₂`; every assignment with
`x₀ = true` costs at least `5 + 2`. -/

/-- The instance. -/
def inst : MaxSAT ℕ where
  hard := [[(0, true), (1, true)], [(1, false), (2, false)]]
  soft := [([(0, false)], 5), ([(1, false)], 3), ([(1, true)], 2), ([(0, true), (2, true)], 3)]

-- The encoding: the three unit soft clauses go into the objective, and the soft clause
-- `x₀ ∨ x₂` at index `3` gets the relaxation variable `3 + 3`.
example : inst.relaxBase = 3 ∧
    inst.toPBConstrs = [⟨[(1, 0, true), (1, 1, true)], 1⟩, ⟨[(1, 1, false), (1, 2, false)], 1⟩,
      ⟨[(1, 0, true), (1, 2, true), (1, 6, true)], 1⟩] ∧
    inst.toObjective = ⟨[(0, 5), (1, 3), (1, -2), (6, 3)], 2⟩ := by
  decide +kernel

/-- The proof: log the optimal solution, adding the improving constraint
`5 x₀ + x₁ + 3 x₆ + 2 ≤ 5`, normalized to `5 ¬x₀ + ¬x₁ + 3 ¬x₆ ≥ 6` (constraint `4`), and refute
it by cutting planes: `x₀ + ¬x₂ ≥ 1` (`5`), `2 x₀ + x₆ ≥ 1` (`6`), `4 ¬x₀ + 3 ¬x₆ ≥ 5` (`7`),
`2 x₀ ≥ 1` (`8`), `x₀ ≥ 1` (`9`) and `¬x₁ + 3 ¬x₆ ≥ 6` (`10`), a contradiction. -/
def proof : RedProof where
  steps := [.soli [(0, false), (1, true), (2, false), (6, true)],
    .step (.pol [.id 1, .id 2, .add]),
    .step (.pol [.id 5, .id 3, .add]),
    .step (.pol [.id 4, .id 1, .add]),
    .step (.pol [.id 7, .id 6, .mul 3, .add]),
    .step (.pol [.id 8, .div 2]),
    .step (.pol [.id 4, .id 9, .mul 5, .add])]
  conclusion := .bounds (some 6) 10 (some 6) none

/-- The checker accepts the proof for the encoding. -/
theorem accepted : checkRed inst.toPBConstrs (some inst.toObjective) proof = true := by
  decide +kernel

/-- **The optimum is `6`.** -/
theorem optimum_eq : inst.optimum = 6 :=
  optimum_eq_of_checkRed accepted rfl

-- The verified enumeration `MaxSAT.computeOptimum` agrees.
example : inst.computeOptimum = 6 := by
  decide +kernel

/-- A proof claiming the optimum `7`, with the same steps, is rejected. -/
example : checkRed inst.toPBConstrs (some inst.toObjective)
    ⟨proof.steps, .bounds (some 7) 10 (some 7) none⟩ = false := by
  decide +kernel

/-! ### Unsatisfiable hard clauses -/

/-- The hard clauses `x₀` and `¬x₀`, with the soft unit clause `x₀` of weight `4`. -/
def infeasible : MaxSAT ℕ where
  hard := [[(0, true)], [(0, false)]]
  soft := [([(0, true)], 4)]

/-- The proof: the sum of the two hard clauses, `0 ≥ 1`, is a contradiction. -/
def infeasibleProof : RedProof where
  steps := [.step (.pol [.id 1, .id 2, .add])]
  conclusion := .bounds none 3 none none

theorem infeasible_accepted :
    checkRed infeasible.toPBConstrs (some infeasible.toObjective) infeasibleProof = true := by
  decide +kernel

/-- **The hard clauses are unsatisfiable.** -/
theorem not_satisfiable : ¬ infeasible.hard.Satisfiable :=
  not_satisfiable_of_checkRed_bounds infeasible_accepted rfl

/-- **The optimum is `⊤`.** -/
theorem optimum_eq_top : infeasible.optimum = ⊤ :=
  optimum_eq_top_of_checkRed infeasible_accepted rfl

/-! ### Text

The encoding of `inst`, printed by `Text.printOPB`, and its proof, printed by `pbpText 3`:

```
* #variable= 7 #constraint= 3
min: 5 x1 3 x2 -2 x2 3 x7 2 ;
1 x1 1 x2 >= 1 ;
1 ~x2 1 ~x3 >= 1 ;
1 x1 1 x3 1 x7 >= 1 ;
```

```
pseudo-Boolean proof version 3.0
f 3 ;
soli ~x1 x2 ~x3 x7 ;
pol 1 2 + ;
pol 5 3 + ;
pol 4 1 + ;
pol 7 6 3 * + ;
pol 8 2 d ;
pol 4 9 5 * + ;
output NONE ;
conclusion BOUNDS 6 : 10 6 ;
end pseudo-Boolean proof ;
```

On these files VeriPB 3.0.2 and CakePB report `s VERIFIED BOUNDS 6 <= obj <= 6`, and on the
printed texts of `infeasible` and `infeasibleProof` `s VERIFIED BOUNDS INF <= obj <= INF`. -/

/-- The text front end accepts the printed proof against the printed encoding. -/
def textAccepts (φ : MaxSAT ℕ) (P : RedProof) : Bool :=
  Text.checkOPB (Text.printOPB ⟨φ.toPBConstrs, some φ.toObjective, none⟩)
    (pbpText φ.toPBConstrs.length P) == some P.conclusion

#guard textAccepts inst proof
#guard textAccepts infeasible infeasibleProof

end CslibFrontierTests.Logics.Propositional.VeriPBMaxSAT
end
