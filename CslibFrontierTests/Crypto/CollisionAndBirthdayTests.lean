/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial
import CslibFrontier.Crypto.Computational.CollisionResistant.Birthday
import CslibFrontier.Crypto.Computational.CollisionResistant.BruteForce
import CslibFrontier.Crypto.Computational.CollisionResistant.GenericAttacks
import CslibFrontier.Crypto.Computational.CollisionResistantToOneWay
import CslibFrontier.Crypto.Computational.TargetCollisionResistant.Concrete
import CslibFrontier.Crypto.Computational.TCRSignature.Concrete
import CslibFrontier.Crypto.Primitives.PRP.BirthdayAttack
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Probability.IID.FunctionCollision

/-!
# Collision-resistance, brute-force, and birthday-attack tests

Consolidated concrete `decide` checks and hypothesis-necessity counterexamples for PRP birthday
attacks, birthday and brute-force collision finders, generic attacks, and CRHF-to-OWF slicing.
-/

set_option linter.privateModule false

/-! ## BirthdayAttack -/

section BirthdayAttackSection

namespace CslibFrontierTests.Crypto.BirthdayAttack

open Cslib Cslib.Crypto
open scoped NNReal

private def boolQueries : Fin 2 → Bool := ![false, true]

private theorem bijective_boolQueries : Function.Bijective boolQueries := by
  decide

private def boolFlipCipher : Bool → Equiv.Perm Bool
  | false => Equiv.refl Bool
  | true => Equiv.swap false true

-- Exact `1/2` advantage and bijective `1/2` lower bound on `Bool`.
example : (PRF.advantage (fun k => ⇑(boolFlipCipher k))
    (PRP.birthdayDistinguisher boolQueries) : ℝ) = 1 / 2 := by
  rw [PRP.coe_advantage_birthdayDistinguisher boolFlipCipher bijective_boolQueries.injective,
    Fintype.card_bool]
  norm_num [Nat.descFactorial]

example : (1 / 2 : ℝ) ≤ PRF.advantage (fun k => ⇑(boolFlipCipher k))
    (PRP.birthdayDistinguisher boolQueries) :=
  PRP.half_le_advantage_birthdayDistinguisher_of_bijective boolFlipCipher bijective_boolQueries
    (by simp)

-- Sub-domain `Q = 3` and full `Q = 4` on `Fin 4` exercise both branches of `min (_ / _) 0.63`.
private def fin4Triple : Fin 3 → Fin 4 := Fin.castLE (by omega)

private theorem injective_fin4Triple : Function.Injective fin4Triple :=
  Fin.castLE_injective (by omega)

example (Key : Type) [Fintype Key] [Nonempty Key] (E : Key → Equiv.Perm (Fin 4)) :
    (3 / 8 : ℝ) ≤ (PRF.advantage (fun k => ⇑(E k))
      (PRP.birthdayDistinguisher fin4Triple) : ℝ) := by
  have h := PRP.min_le_advantage_birthdayDistinguisher E injective_fin4Triple
  rw [Fintype.card_fin] at h
  norm_num at h
  exact h

example (Key : Type) [Fintype Key] [Nonempty Key] (E : Key → Equiv.Perm (Fin 4)) :
    (0.63 : ℝ) ≤ (PRF.advantage (fun k => ⇑(E k))
      (PRP.birthdayDistinguisher (id : Fin 4 → Fin 4)) : ℝ) := by
  have h := PRP.min_le_advantage_birthdayDistinguisher E Function.injective_id
  rw [Fintype.card_fin] at h
  exact le_trans (by norm_num) h

-- Degenerate `Q = 1` gives `0` advantage cleanly.
example (Key : Type) [Fintype Key] [Nonempty Key] (E : Key → Equiv.Perm Bool) :
    (PRF.advantage (fun k => ⇑(E k))
      (PRP.birthdayDistinguisher (fun _ : Fin 1 => false)) : ℝ) = 0 := by
  rw [PRP.coe_advantage_birthdayDistinguisher E (Function.injective_of_subsingleton _),
    Fintype.card_bool]
  norm_num [Nat.descFactorial]

-- Hypothesis necessity: dropping injectivity of `x` lets `PRF.advantage` be `0 < 1/4`.
example : PRF.advantage (fun k => ⇑(boolFlipCipher k))
    (PRP.birthdayDistinguisher (fun _ : Fin 2 => false)) = 0 := by
  have hconst : ∀ f : Bool → Bool,
      decide (¬ Function.Injective (f ∘ (fun _ : Fin 2 => false))) = true := by
    intro f
    refine decide_eq_true fun hinj => ?_
    exact absurd (@hinj 0 1 rfl) (by decide)
  have hreal : ProbComp.eval (PRF.realExperiment (fun k => ⇑(boolFlipCipher k))
      (PRP.birthdayDistinguisher (fun _ : Fin 2 => false))) = PMF.pure true := by
    simp only [PRF.realExperiment, ProbComp.eval_bind, PRP.run_birthdayDistinguisher,
      ProbComp.eval_pure, (fun k => hconst ⇑(boolFlipCipher k)), ProbComp.eval_uniform,
      PMF.bind_const]
  have hideal : ProbComp.eval (PRF.idealExperiment
      (PRP.birthdayDistinguisher (fun _ : Fin 2 => false))) = PMF.pure true := by
    simp only [PRF.idealExperiment, ProbComp.eval_bind, PRP.run_birthdayDistinguisher,
      ProbComp.eval_pure, hconst, ProbComp.eval_uniform, PMF.bind_const]
  rw [PRF.advantage, hreal, hideal, Game.advantage_self]

-- Hypothesis necessity: a non-permutation constant keyed function on `Fin 4` has advantage
-- `3/32 < 1/2`.
example : (PRF.advantage (fun (_ : Unit) (_ : Fin 4) => (0 : Fin 4))
    (PRP.birthdayDistinguisher (id : Fin 4 → Fin 4)) : ℝ) = 3 / 32 := by
  have hcoll : ¬ Function.Injective (fun _ : Fin 4 => (0 : Fin 4)) := fun hinj =>
    absurd (@hinj 0 1 rfl) (by decide)
  have hreal : ProbComp.eval (PRF.realExperiment (fun (_ : Unit) (_ : Fin 4) => (0 : Fin 4))
      (PRP.birthdayDistinguisher (id : Fin 4 → Fin 4))) = PMF.pure true := by
    have htrue : decide (¬ Function.Injective ((fun _ : Fin 4 => (0 : Fin 4)) ∘
        (id : Fin 4 → Fin 4))) = true :=
      decide_eq_true (by simp only [Function.comp_id]; exact hcoll)
    simp only [PRF.realExperiment, ProbComp.eval_bind, PRP.run_birthdayDistinguisher,
      ProbComp.eval_pure, htrue, ProbComp.eval_uniform, PMF.bind_const]
  have hideal : (Game.succProbability (ProbComp.eval (PRF.idealExperiment
      (PRP.birthdayDistinguisher (id : Fin 4 → Fin 4)))) : ℝ) = 29 / 32 := by
    rw [PRP.succProbability_idealExperiment_birthdayDistinguisher Function.injective_id,
      Fintype.card_fin]
    norm_num [Nat.descFactorial]
  rw [PRF.advantage, hreal, Game.coe_advantage_pure_true_left, ← Game.coe_succProbability, hideal]
  norm_num

-- Hypothesis necessity: `2 ≤ Fintype.card D` is required for `1/2 ≤ PRF.advantage`.
example : PRF.advantage (fun (_ : Unit) => ⇑(Equiv.refl Unit))
    (PRP.birthdayDistinguisher (fun _ : Fin 1 => ())) = 0 := by
  rw [← NNReal.coe_inj, PRP.coe_advantage_birthdayDistinguisher _
    (Function.injective_of_subsingleton _), Fintype.card_unit]
  norm_num [Nat.descFactorial]

end CslibFrontierTests.Crypto.BirthdayAttack

end BirthdayAttackSection

/-! ## BirthdayFinder -/

section BirthdayFinderSection

namespace CslibFrontierTests.BirthdayFinder

open Cslib Cslib.Crypto

/-! ## The search -/

example : collidingPair? ![(0 : ℕ), 1, 2, 1] ![(5 : ℕ), 7, 5, 7] = some (0, 2, 5) := by decide

/-- Equal digests that come from equal messages are not a collision. -/
example : collidingPair? ![(1 : ℕ), 1] ![(7 : ℕ), 7] = none := by decide

example : collidingPair? ![(1 : ℕ), 2, 3] ![(7 : ℕ), 8, 9] = none := by decide

/-- Injective digests give no pair. -/
example {s : ℕ} (ms : Fin s → ℕ) {ds : Fin s → ℕ} (hd : Function.Injective ds) :
    collidingPair? ms ds = none := by
  rw [← Option.not_isSome_iff_eq_none, isSome_collidingPair?_iff]
  rintro ⟨i, j, hij, hm⟩
  exact hm (congrArg ms (hd hij))

/-- Constant messages give no pair, whatever the digests. -/
example {s : ℕ} (m : ℕ) (ds : Fin s → ℕ) : collidingPair? (fun _ => m) ds = none := by
  cases h : collidingPair? (fun _ : Fin s => m) ds with
  | none => rfl
  | some p =>
    obtain ⟨m₁, m₂, d⟩ := p
    obtain ⟨hne, i, j, rfl, rfl, -, -⟩ := collidingPair?_eq_some h
    exact absurd rfl hne

/-! ## The finder on bytes

The finder below asks its oracle for the value of each sampled byte. -/

/-- The finder that queries its oracle once per byte. -/
noncomputable abbrev byteFinder (s : ℕ) :
    ProbOracleComp (fun _ : BitString 8 => Bool) (Option (BitString 8 × BitString 8 × Bool)) :=
  birthdayFinder (fun m => ProbOracleComp.query m) (ProbComp.uniform (BitString 8)) s

/-- The certificate: `s` samples cost at most `s` oracle calls. -/
example (s : ℕ) : ProbOracleComp.IsQueryBounded (byteFinder s) s := by
  simpa using isQueryBounded_birthdayFinder (fun m => ProbOracleComp.IsQueryBounded.query m) _ s

/-- One sample cannot collide: the finder with `s = 1` returns `none`. -/
example (O : BitString 8 → Bool) :
    ProbComp.eval ((byteFinder 1).run fun x => pure (O x)) = PMF.pure none := by
  have h : ∀ ms : Fin 1 → BitString 8, collidingPair? ms (fun i => O (ms i)) = none := by
    intro ms
    rw [← Option.not_isSome_iff_eq_none, isSome_collidingPair?_iff]
    rintro ⟨i, j, -, hm⟩
    exact hm (congrArg ms (Subsingleton.elim i j))
  rw [eval_run_birthdayFinder O O (fun m => ProbOracleComp.run_query _ _)]
  simp only [h]
  exact PMF.map_const _ _

/-- Every pair the finder returns is two different bytes with the value it reports. -/
example (O : BitString 8 → Bool) (s : ℕ) {m m' : BitString 8} {d : Bool}
    (ho : some (m, m', d) ∈ (ProbComp.eval ((byteFinder s).run fun x => pure (O x))).support) :
    m ≠ m' ∧ O m = d ∧ O m' = d := by
  have hc := birthdayFinder_sound O O (fun m => ProbOracleComp.run_query _ _) _ s ho (by simp)
  simp only [collisionOutputs, Set.mem_ofPred_eq, Option.some.injEq, Prod.mk.injEq] at hc
  obtain ⟨a, a', hne, heq, rfl, rfl, rfl⟩ := hc
  exact ⟨hne, rfl, heq⟩

/-- Lemma 8.2 with explicit error terms on bytes: for every predicate `O`, five samples give two
different bytes with one value with probability at least `1 - 1/32 - 10/256 = 119/128`. -/
example (O : BitString 8 → Bool) :
    (119 / 128 : ℝ) ≤
      ((ProbComp.eval ((byteFinder 5).run fun x => pure (O x))).toOuterMeasure
        (collisionOutputs O)).toReal := by
  refine le_trans ?_ (birthdayFinder_success O O (fun m => ProbOracleComp.run_query _ _)
    Finset.univ (fun _ => Finset.mem_univ _) 5)
  have he : Real.exp (-(((5 : ℕ) : ℝ) * (((5 : ℕ) : ℝ) - 1) /
      (2 * ((Finset.univ : Finset Bool).card : ℝ)))) ≤ 1 / 32 := by
    refine (Real.exp_le_half_pow 5 ?_).trans_eq (by norm_num)
    simp only [Finset.card_univ, Fintype.card_bool]
    norm_num
  have hc : ((Nat.choose 5 2 : ℕ) : ℝ) * ((Fintype.card (BitString 8) : ℕ) : ℝ)⁻¹ = 10 / 256 := by
    rw [BitString.card]
    norm_num [Nat.choose]
  rw [hc]
  linarith

/-- Lemma 8.2 with the book's sample count: for every predicate `O` on bytes, `⌈2 √2⌉ + 1`
samples give two different bytes with one value with probability at least `1/2`. Here
`|M| = 256 ≥ 100 * 2`. -/
example (O : BitString 8 → Bool) :
    (1 / 2 : ℝ) ≤
      ((ProbComp.eval ((byteFinder
        (⌈2 * Real.sqrt ((Finset.univ : Finset Bool).card : ℝ)⌉₊ + 1)).run
          fun x => pure (O x))).toOuterMeasure (collisionOutputs O)).toReal :=
  birthdayFinder_success_book O O (fun m => ProbOracleComp.run_query _ _) Finset.univ
    (fun _ => Finset.mem_univ _) (by rw [BitString.card]; decide)

/-- `|M| ≥ 100 N` cannot be dropped from `birthdayFinder_success_book`: an injective digest has
no collision, so the finder never succeeds. -/
example : collisionOutputs (id : Bool → Bool) = ∅ := by
  ext o
  simp only [collisionOutputs, id, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨m, m', hne, heq, -⟩
  exact hne heq.symm

/-! ## Collisions of a function on uniform samples -/

/-- The bound of `one_sub_exp_neg_sub_choose_le_iid_uniformOfFintype_exists_collision` for a
predicate on bytes, as a statement about the samples alone. -/
example (O : BitString 8 → Bool) (s : ℕ) :
    1 - Real.exp (-(s * (s - 1) / (2 * 2))) - s.choose 2 * (256 : ℝ)⁻¹ ≤
      ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype (BitString 8))
        s).toOuterMeasure {x | ∃ i j, O (x i) = O (x j) ∧ x i ≠ x j}).toReal := by
  have h :=
    Cslib.Probability.PMF.one_sub_exp_neg_sub_choose_le_iid_uniformOfFintype_exists_collision O
      Finset.univ (fun _ => Finset.mem_univ _) s
  rw [Finset.card_univ, Fintype.card_bool, BitString.card] at h
  norm_num at h ⊢
  exact h

/-- The book's parameters for `N = 2` and `K = 256`. -/
example : (1 / 2 : ℝ) ≤ 1 - Real.exp (-(((⌈2 * Real.sqrt 2⌉₊ + 1 : ℕ) : ℝ) *
    (((⌈2 * Real.sqrt 2⌉₊ + 1 : ℕ) : ℝ) - 1) / (2 * 2))) -
      (⌈2 * Real.sqrt 2⌉₊ + 1).choose 2 * (256 : ℝ)⁻¹ := by
  exact_mod_cast
    Cslib.Probability.PMF.half_le_one_sub_exp_neg_sub_choose_of_hundred_mul_le (N := 2) (K := 256)
      (by norm_num) (by norm_num)

end CslibFrontierTests.BirthdayFinder

end BirthdayFinderSection

/-! ## BruteForceCollision -/

section BruteForceCollisionSection

namespace CslibFrontierTests.BruteForceCollision

open Cslib Cslib.Crypto

/-! ## Concrete search and sharpness on `ℓ = 2` -/

/-- For `ℓ = 2`, the first `2 ^ 2 = 4` three-bit words have distinct `2`-bit prefixes, so `4`
evaluations do not find a collision. -/
example :
    collidingPair? (fun i : Fin 4 => BitString.lowBits 3 i)
      (fun i : Fin 4 => (BitString.lowBits 3 i).take 2) = none := by decide

/-- Adding a fifth three-bit word (`2 ^ 2 + 1 = 5` evaluations) forces a collision between
`[false, false, false]` (`i = 0`) and `[false, false, true]` (`i = 4`) at digest
`[false, false]`. -/
example :
    collidingPair? (fun i : Fin 5 => BitString.lowBits 3 i)
      (fun i : Fin 5 => (BitString.lowBits 3 i).take 2) =
        some ([false, false, false], [false, false, true], [false, false]) := by decide

/-! ## Sharpness of `D.card < s` for every digest length `ℓ` -/

/-- `s = 2 ^ ℓ` evaluations do not suffice for any `ℓ : ℕ`: the `2 ^ ℓ` distinct `ℓ`-bit words
`BitString.lowBits ℓ` have distinct `ℓ`-bit digests under `id`, so `collidingPair?` returns `none`
and `bruteForceFinder` succeeds with probability `0`. -/
example (ℓ : ℕ) :
    let ms : Fin (2 ^ ℓ) → List Bool := fun i => BitString.lowBits ℓ i
    Function.Injective ms ∧
      (∀ i, (id (ms i)).length = ℓ) ∧
      collidingPair? ms (fun i => id (ms i)) = none ∧
      (ProbComp.eval ((bruteForceFinder
        (spec := fun _ : List Bool => List Bool) ProbOracleComp.query ms).run
          fun m => pure (id m))).toOuterMeasure (collisionOutputs id) = 0 := by
  intro ms
  have hinj : Function.Injective ms := fun i j hij =>
    Fin.ext (BitString.lowBits_injective_of_lt i.isLt j.isLt hij)
  have hnone : collidingPair? ms (fun i => id (ms i)) = none := by
    rw [← Option.not_isSome_iff_eq_none, isSome_collidingPair?_iff]
    rintro ⟨i, j, hij, hne⟩
    exact hne hij
  refine ⟨hinj, fun i => BitString.length_lowBits ℓ i, hnone, ?_⟩
  rw [eval_run_bruteForceFinder id id (fun i => ProbOracleComp.run_query (ms i) _), hnone,
    PMF.toOuterMeasure_pure_apply, ite_eq_right]
  rintro ⟨m, m', -, -, ⟨⟩⟩

/-! ## General domain (`Fin n`), soundness, and multi-query digests -/

/-- General pigeonhole (`isSome_collidingPair?_of_card_lt` and `bruteForceFinder_success`) on
`n + 1` natural numbers mapped into `Fin n`. -/
example {n : ℕ} (f : ℕ → Fin n) :
    (collidingPair? (s := n + 1) Fin.val (fun i => f i.val)).isSome ∧
      (ProbComp.eval ((bruteForceFinder
        (spec := fun _ : ℕ => Fin n) ProbOracleComp.query (s := n + 1) Fin.val).run
          fun x => pure (f x))).toOuterMeasure (collisionOutputs f) = 1 :=
  ⟨isSome_collidingPair?_of_card_lt Fin.val_injective (fun _ => Finset.mem_univ _)
      (by simp),
    bruteForceFinder_success f f Fin.val_injective (fun _ => ProbOracleComp.run_query _ _)
      Finset.univ (fun _ => Finset.mem_univ _) (by simp)⟩

/-- Soundness (`bruteForceFinder_sound`) and run characterization (`eval_run_bruteForceFinder`):
every pair returned by `bruteForceHashFinder ℓ` consists of two distinct `(ℓ + 1)`-bit messages
with the reported digest. -/
example (ℓ : ℕ) (H : List Bool → List Bool) {m m' d : List Bool}
    (ho : some (m, m', d) ∈
      (ProbComp.eval ((bruteForceHashFinder ℓ).run fun x => pure (H x))).support) :
    m ≠ m' ∧ m.length = ℓ + 1 ∧ m'.length = ℓ + 1 ∧ H m = d ∧ H m' = d := by
  have hc := bruteForceFinder_sound H H (fun _ => ProbOracleComp.run_query _ _) ho (by simp)
  rw [bruteForceHashFinder,
    eval_run_bruteForceFinder H H (fun _ => ProbOracleComp.run_query _ _),
    PMF.mem_support_pure_iff] at ho
  obtain ⟨hne, i, j, rfl, rfl, rfl, hd⟩ := collidingPair?_eq_some ho.symm
  simp only [collisionOutputs, Set.mem_ofPred_eq] at hc
  exact ⟨hne, BitString.length_lowBits _ _, BitString.length_lowBits _ _, rfl, hd⟩

/-- Multi-call digest (`c = 2`): hashing twice per message (`H ∘ H`) costs at most
`(2 ^ ℓ + 1) * 2` oracle calls and finds a collision of `H ∘ H` with probability `1`. -/
example (ℓ : ℕ) (H : List Bool → List Bool) (hlen : ∀ m, (H m).length = ℓ) :
    let doubleDigest : List Bool → ProbOracleComp (fun _ : List Bool => List Bool) (List Bool) :=
      fun m => do
        let d ← ProbOracleComp.query m
        ProbOracleComp.query d
    let ms : Fin (2 ^ ℓ + 1) → List Bool := fun i => BitString.lowBits (ℓ + 1) i
    ProbOracleComp.IsQueryBounded (bruteForceFinder doubleDigest ms) ((2 ^ ℓ + 1) * 2) ∧
      (ProbComp.eval ((bruteForceFinder doubleDigest ms).run fun x => pure (H x))).toOuterMeasure
        (collisionOutputs fun m => H (H m)) = 1 := by
  intro doubleDigest ms
  have hle : 2 ^ ℓ + 1 ≤ 2 ^ (ℓ + 1) := by
    rw [Nat.pow_succ]
    have := Nat.one_le_two_pow (n := ℓ)
    omega
  have hinj : Function.Injective ms := fun i j hij =>
    Fin.ext (BitString.lowBits_injective_of_lt (i.isLt.trans_le hle) (j.isLt.trans_le hle) hij)
  refine ⟨isQueryBounded_bruteForceFinder fun i =>
      (ProbOracleComp.IsQueryBounded.query (ms i)).bind (m := 1) fun d =>
        ProbOracleComp.IsQueryBounded.query d,
    bruteForceFinder_two_pow_succ_success H (fun m => H (H m)) hinj ?_ fun _ => hlen _⟩
  intro i
  simp only [doubleDigest, ProbOracleComp.run_bind, ProbOracleComp.run_query, pure_bind]

/-! ## Edge case `ℓ = 0` and Boneh–Shoup's `ℓ = 16` example (`2 ^ 16 + 1 = 65537`) -/

/-- Edge case `ℓ = 0`: `bruteForceHashFinder 0` makes at most `2 ^ 0 + 1 = 2` hash evaluations and
finds a collision with probability `1` for every `0`-bit hash on `1`-bit words. -/
example (H : List Bool → List Bool) (hlen : ∀ m, m.length = 1 → (H m).length = 0) :
    ProbOracleComp.IsQueryBounded (bruteForceHashFinder 0) 2 ∧
      (ProbComp.eval ((bruteForceHashFinder 0).run fun m => pure (H m))).toOuterMeasure
        (collisionOutputs H) = 1 :=
  ⟨isQueryBounded_bruteForceHashFinder 0, bruteForceHashFinder_success 0 H hlen⟩

/-- Concrete `ℓ = 0` run: the unique `0`-bit digest `[]` collides on `[false]` and `[true]`. -/
example :
    collidingPair? (fun i : Fin (2 ^ 0 + 1) => BitString.lowBits 1 i)
      (fun _ : Fin (2 ^ 0 + 1) => ([] : List Bool)) =
        some ([false], [true], []) := by decide

/-- **[BonehShoup2023], §8.3, printed p. 294**: for `16`-bit digests, `bruteForceHashFinder 16`
uses at most `2 ^ 16 + 1 = 65537` hash evaluations and finds a collision with probability `1` for
every hash `H : List Bool → List Bool` outputting `16`-bit digests. -/
example (H : List Bool → List Bool) (hlen : ∀ m, (H m).length = 16) :
    ProbOracleComp.IsQueryBounded (bruteForceHashFinder 16) 65537 ∧
      (ProbComp.eval ((bruteForceHashFinder 16).run fun m => pure (H m))).toOuterMeasure
        (collisionOutputs H) = 1 :=
  ⟨isQueryBounded_bruteForceHashFinder 16, bruteForceHashFinder_success 16 H fun m _ => hlen m⟩

end CslibFrontierTests.BruteForceCollision

end BruteForceCollisionSection

/-! ## CollisionResistantGenericAttacks -/

section CollisionResistantGenericAttacksSection

namespace CslibFrontierTests.CollisionResistantGenericAttacks

open Cslib Cslib.Crypto Turing.MultiTapeTM

/-! ### Hypotheses that cannot be dropped -/

/-- `hnd`: three copies of one message under a constant 1-bit hash are not a collision, although
`3 > 2 ^ 1`. -/
example : collidingPairList? (fun _ : List Bool => [false]) [[], [], []] = none := by
  decide

/-- The first pair with equal digests is the repeated message `[]`. Steps 4 and 5 of Algorithm
BirthdayAttack would stop there and fail; the search skips it and returns the next pair. -/
example :
    collidingPairList? (fun _ : List Bool => [false]) [[], [], [true]] = some ([], [true]) := by
  decide

/-- `hlt` is strict: `2 ^ ℓ` distinct messages need not collide (`ℓ = 1`). -/
example : collidingPairList? (fun m : List Bool => m) [[false], [true]] = none := by
  decide

/-- The brute-force `hlen`: with digests of other lengths, `3 > 2 ^ 1` distinct messages need not
collide (the identity hash). -/
example : collidingPairList? (fun m : List Bool => m) [[], [false], [true]] = none := by
  decide

/-- The birthday `hlen` and `hM`: the identity hash has no collision at all. It satisfies `hlen`
with `ℓ = msgLen` (then `hM` fails) and `hM` with `msgLen = ℓ + 7` (then `hlen` fails). -/
example (valid : ℕ → List Bool → Bool) (n : ℕ) (k a b : List Bool) :
    isCollision (fun _ m => m) valid n k a b = false := by
  by_cases h : a = b <;> simp [isCollision, h]

/-- `hvalid`: if `valid` rejects the messages, nothing is a collision. -/
example (H : List Bool → List Bool → List Bool) (n : ℕ) (k a b : List Bool) :
    isCollision H (fun _ _ => false) n k a b = false := by
  simp [isCollision]

/-- `hN`: digests as long as the security parameter, `ℓ n = n`, fail it. -/
example : ¬ ComputableInPolyTime (fun n : ℕ => 2 ^ n) encUnary encUnary := by
  intro h
  have hb : PolyBounded (fun n : ℕ => n) (fun n : ℕ => 2 ^ n) := by
    simpa [encUnary_apply] using h.polyBounded
  obtain ⟨n, hn⟩ := (Cslib.PolynomiallyBounded.eventually_lt_two_pow
    (PolyBounded.polynomiallyBounded (f := fun n => 2 ^ n) hb)).exists
  exact lt_irrefl _ hn

/-! ### The book's 16-bit example -/

/-- 16-bit digests are not collision resistant, by brute force. -/
example {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k m, (H k m).length = 16) : ¬ CollisionResistant H :=
  not_collisionResistant_of_two_pow_polyTime (ℓ := fun _ => 16) hH (.const _) hlen

/-- The same by the birthday attack, with 23-bit messages (`2 ^ 23 ≥ 100 · 2 ^ 16`). -/
example {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k m, (H k m).length = 16) : ¬ CollisionResistant H :=
  not_collisionResistantOn_of_birthday (ℓ := fun _ => 16) (msgLen := fun _ => 23) hH
    (.const _) (.const _) (fun k m _ => hlen k m) (fun _ _ _ => rfl) (fun _ => by norm_num)

/-- The birthday finder then samples `⌈2 √(2 ^ 16)⌉ + 1 = 513` messages. -/
example : ⌈2 * Real.sqrt ((2 ^ 16 : ℕ) : ℝ)⌉₊ + 1 = 513 := by
  rw [show ((2 ^ 16 : ℕ) : ℝ) = 256 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    show (2 : ℝ) * 256 = ((512 : ℕ) : ℝ) by norm_num, Nat.ceil_natCast]

/-! ### Logarithmic digest length -/

/-- `ℓ n = Nat.clog 2 n` satisfies `hN`. -/
example : ComputableInPolyTime (fun n : ℕ => 2 ^ Nat.clog 2 n) encUnary encUnary := by
  fun_prop

/-- Digests of `⌈log₂ n⌉` bits are not collision resistant, by brute force. -/
example {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k m, (H k m).length = Nat.clog 2 k.length) : ¬ CollisionResistant H :=
  not_collisionResistant_of_two_pow_polyTime (ℓ := fun n => Nat.clog 2 n) hH (by fun_prop) hlen

/-- The same by the birthday attack, with messages 7 bits longer than the digests. -/
example {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k m, (H k m).length = Nat.clog 2 k.length) : ¬ CollisionResistant H :=
  not_collisionResistantOn_of_birthday (ℓ := fun n => Nat.clog 2 n)
    (msgLen := fun n => Nat.clog 2 n + 7) hH (by fun_prop) (by fun_prop)
    (fun k m _ => hlen k m) (fun _ _ _ => rfl) (fun n => by rw [pow_add]; omega)

end CslibFrontierTests.CollisionResistantGenericAttacks

end CollisionResistantGenericAttacksSection

/-! ## CollisionResistantToOneWay -/

section CollisionResistantToOneWaySection

namespace CslibFrontierTests.Crypto.CollisionResistantToOneWay

open Cslib.Crypto Cslib.Crypto.CollisionResistantToOneWay

/-- A toy keyed function with key-length digests: XOR the key into the first bits of the message,
padding with `false`. It is not collision-resistant; it only exercises the slicing in
`keyDigest`. -/
def xorPrefix (key message : List Bool) : List Bool :=
  List.zipWith Bool.xor key message ++ List.replicate (key.length - message.length) false

theorem length_xorPrefix (key message : List Bool) :
    (xorPrefix key message).length = key.length := by
  simp only [xorPrefix, List.length_append, List.length_zipWith, List.length_replicate]
  omega

/-! ### Concrete evaluation -/

/-- At length `6` the key is the first two bits and the message the remaining four. -/
example : keyDigest xorPrefix [true, false, true, true, false, false] =
    [true, false, false, true] := by decide

/-- At length `7 = 3 * 2 + 1` the key still has two bits and the message has five. -/
example : keyDigest xorPrefix [true, true, false, true, false, true, true] =
    [true, true, true, false] := by decide

/-- At length `8 = 3 * 2 + 2` the output still has twice the key's length. -/
example : (keyDigest xorPrefix [true, false, true, true, false, false, true, false]).length =
    4 := by decide

example (H : List Bool → List Bool → List Bool) (key message : List Bool)
    (hmessage : message.length = 2 * key.length + 2) :
    keyDigest H (key ++ message) = key ++ H key message :=
  keyDigest_append H hmessage (by norm_num)

/-- The candidate `[true, true, false]` has the same image as the key `[true]` followed by the
message `[true, true]`, so its message part either collides with `[true, true]` or equals it. -/
example :
    isCollision xorPrefix (fun _ _ => true) 1 [true] [true, true]
      ([true, true, false].drop ([true, true, false].length / 3)) = true ∨
    [true, true, false].drop ([true, true, false].length / 3) = [true, true] :=
  isCollision_or_eq_of_keyDigest_eq length_xorPrefix 1 (by decide)

/-- Here the message part `[true, false]` differs from `[true, true]`, so it is a collision. -/
example : isCollision xorPrefix (fun _ _ => true) 1 [true] [true, true] [true, false] = true := by
  decide


end CslibFrontierTests.Crypto.CollisionResistantToOneWay

end CollisionResistantToOneWaySection

/-! ## ConcreteTargetCollisionWithinMsgLen -/

section ConcreteTargetCollisionWithinMsgLenSection

namespace CslibFrontierTests.Crypto.ConcreteTargetCollisionWithinMsgLen

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

example (n : ℕ) :
    TargetCollisionFinder.WithinMsgLen (fun m => m) n (n, n)
      { choose := fun m => pure (List.replicate m false, [])
        find := fun _ _ K => pure K } := by
  refine ⟨fun choice hchoice => ?_, fun choice _ K hK m₁ hm₁ => ?_⟩
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hchoice
    subst hchoice
    simp
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm₁
    subst hm₁
    exact (BitString.length_of_mem_support_uniformList hK).le

private example (n : ℕ) :
    ¬ treeOverflowFinder.WithinMsgLen (fun m => m) n (2 ^ n, 2 ^ n) ∧
      treeOverflowFinder.WithinMsgLen (fun m => m) n (2 ^ n + 1, 2 ^ n + 1) :=
  ⟨not_withinMsgLen_treeOverflowFinder (fun m => m) n le_rfl,
    ⟨fun _ h => by simp_all, fun _ _ _ _ _ h => by simp_all⟩⟩

private example :
    appendTailKeyHash (fun _ _ m => m) 2 [false, true] [true] = [true, true] :=
  rfl

private example :
    (∀ A, Game.succProbability
        (ProbComp.eval
          (targetCollisionGame id (fun _ => targetedPairHash) (fun m x => x.length == m) A 2)) ≤
        (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
          (fun C m => ProbComp.eval
            (collisionGame targetedPairHash (fun j x => x.length == j) C m))
          (fun _ (_ : Unit) C => C = targetedPairCollisionFinder)
          (fun m _ => if m = 0 then 0 else (2 : ℝ≥0) / (2 ^ m : ℝ≥0)) ∧
      (∀ k : List Bool, ([] : List Bool) ≠ [false] ∧
        targetedPairHash k [] = targetedPairHash k [false]) ∧
      (∀ {n : ℕ}, 1 ≤ n → ∀ k : List Bool, k.length = n →
        List.replicate (2 * n) false ≠ List.replicate n false ++ List.replicate n true ∧
          targetedPairHash k (List.replicate (2 * n) false) =
            targetedPairHash k (List.replicate n false ++ List.replicate n true)) := by
  refine ⟨fun A => ?_,
    Game.SuccWithin.not_of_lt 2 () targetedPairCollisionFinder rfl ?_,
    fun k => ⟨by decide, ?_⟩,
    fun {n} hn k hk => ⟨?_, ?_⟩⟩
  · simpa only [show ((2 : ℝ≥0) / (2 ^ 2 : ℝ≥0)) = 1 / 2 by norm_num] using
      succProbability_targetCollisionGame_targetedPairHash_le A 2
  · rw [succProbability_collisionGame_targetedPairHash_eq_one (by decide : 1 ≤ 2)]
    norm_num
  · have hrow : BitString.listRow k.length 0 [false] = BitString.listRow k.length 0 [] := by
      simp [BitString.listRow, ← List.replicate_succ]
    simp [targetedPairHash, hrow]
  · rw [Nat.two_mul, List.replicate_add]
    intro heq
    have hrep := List.append_cancel_left heq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    cases hrep
  · have hrow (s : List Bool) :
        BitString.listRow k.length 0 (List.replicate n false ++ s) = List.replicate n false := by
      subst hk
      simp [BitString.listRow, List.append_assoc]
    rw [Nat.two_mul, List.replicate_add]
    simp only [targetedPairHash, hrow]

private example :
    Game.SuccWithin
        (fun A n => ProbComp.eval
          (targetCollisionGame (fun m => m + 1)
            (appendTailKeyHash (fun _ _ msg => msg)) (fun _ _ => true) A n))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      (keyFlipEnhancedAdversary [true]).IsPPT ∧
      ¬ Game.SuccWithin
          (fun E m => ProbComp.eval
            (enhancedTargetCollisionGame (fun j => j + 1)
              (appendTailKeyHash (fun _ _ msg => msg)) (fun _ _ => true) E m))
          (fun _ (_ : Unit) E => E = keyFlipEnhancedAdversary [true])
          (fun _ _ => (3 / 4 : ℝ≥0)) :=
  ⟨succWithin_targetCollisionGame_appendTailKeyHash _ _ _ _ (fun _ _ _ _ _ h => h),
    isPPT_keyFlipEnhancedAdversary [true],
    Game.SuccWithin.not_of_lt 2 () (keyFlipEnhancedAdversary [true]) rfl <| by
      rw [succProbability_enhancedTargetCollisionGame_appendTailKeyHash_eq_one (n := 2)
        (keyLen := fun j => j + 1) (f := fun _ msg => msg) (valid := fun _ _ => true)
        (by decide) rfl]
      norm_num⟩

end CslibFrontierTests.Crypto.ConcreteTargetCollisionWithinMsgLen

end ConcreteTargetCollisionWithinMsgLenSection

/-! ## TCRSignatureConcreteExposure -/

section TCRSignatureConcreteExposureSection

namespace CslibFrontierTests.Crypto.TCRSignatureConcreteExposure

open Cslib Cslib.Crypto Cslib.Probability

/-- External-module `rfl` unfolding witnesses for `TCRSignature.pairReuseIndexedForger`,
`TCRSignature.fixedKeyHashSign`, `TCRSignature.fixedKeyTargetedForger`, and
`TCRSignature.fixedKeyDecoder`. -/
private example (S : SignatureScheme) (H : KeyedHashFamily) (m₀ m₁ pk sk msg sig : List Bool)
    (replyBound : ℕ → ℕ) (n : ℕ) :
    TCRSignature.pairReuseIndexedForger m₀ m₁ replyBound n pk = (do
        let sig ← List.take (replyBound n) <$>
          ProbOracleComp.query ((), Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            Turing.MultiTapeTM.encBits (0, m₀))
        return (0, m₁, sig)) ∧
      (TCRSignature.fixedKeyHashSign S H).keyGen n = (do
        let keys ← S.keyGen (TCRSignature.otsParam H n)
        let k ← BitString.sampleList (H.keyLen n)
        return (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
            (n, keys.1, k),
          Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary
            (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
            (n, keys.2, k))) ∧
      (TCRSignature.fixedKeyHashSign S H).sign sk msg = (
        let (m, otSk, hashKey) := TCRSignature.fixedKeyDecoder.decode sk
        S.sign otSk (TCRSignature.otsMsg H m hashKey (H.eval m hashKey msg))) ∧
      (TCRSignature.fixedKeyHashSign S H).verify pk msg sig = (
        let (m, otPk, hashKey) := TCRSignature.fixedKeyDecoder.decode pk
        S.verify otPk (TCRSignature.otsMsg H m hashKey (H.eval m hashKey msg)) sig) ∧
      TCRSignature.fixedKeyTargetedForger replyBound n pk = (do
        let (_, _, hashKey) := TCRSignature.fixedKeyDecoder.decode pk
        let kFixed := BitString.listRow n 0 hashKey
        let sig ← List.take (replyBound n) <$> ProbOracleComp.query ((), kFixed)
        return (flipHeadBit kFixed, sig)) ∧
      TCRSignature.fixedKeyDecoder =
        Turing.MultiTapeTM.Decoder.unary.pair
          (Turing.MultiTapeTM.Decoder.bits.pair Turing.MultiTapeTM.Decoder.bits) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end CslibFrontierTests.Crypto.TCRSignatureConcreteExposure

end TCRSignatureConcreteExposureSection
