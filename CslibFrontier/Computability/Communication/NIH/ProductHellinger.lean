/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Communication.NIH.Protocol
public import CslibFrontier.Computability.RandomizedCost
public import CslibFrontier.Probability.Hellinger
public import CslibFrontier.Probability.JensenShannon
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.Product
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-party number-in-hand protocols and product-input transcript Hellinger inequality

This module formalizes deterministic and public-coin multi-party number-in-hand (NIH)
communication protocols together with a structural-induction product-input transcript inequality
in squared Hellinger and Jensen–Shannon divergence (a key tool for multi-party `AND` and
disjointness information-cost lower bounds, following the Hellinger cut-and-paste / direct-sum
framework of Bar-Yossef, Jayram, Kumar, and Sivakumar, 2004, and Jayram, 2009):

- Deterministic multi-party NIH protocol trees (`NIHProtocol`), leaf rectangles
  (`NIHProtocol.leaf`, `NIHProtocol.leafSide`, `NIHProtocol.leaf_eq_iff`), sequential
  composition (`NIHProtocol.bind`, `NIHProtocol.runAll`), and public-coin NIH protocols
  (`NIHPublicCoin`) instantiating `Cslib.RandomizedCost` for Yao's averaging principle and
  majority error amplification.
- Product-input transcript inequalities for arbitrary deterministic NIH protocols and two families
  of product marginals (`sq_hellingerSq_div_forty_le_sum_hellingerSq`,
  `sq_hellingerSq_div_eighty_le_sum_jensenShannon`): toggling all `k` players simultaneously
  forces the sum of single-coordinate transcript divergences to be at least
  `(hellingerSq μ₀ μ₁)² / 40` (and `/ 80` for Jensen–Shannon divergence, via
  `Cslib.Probability.PMF.half_hellingerSq_le_jensenShannon`). Neither theorem assumes a specific
  correctness predicate for `AND` or derives a communication-cost bound directly.
-/

public section

namespace Cslib.Communication.NIH

open Cslib Cslib.Probability Cslib.Probability.PMF Finset
open scoped ENNReal

/-! ## Multi-party number-in-hand communication protocols -/

universe u v w

namespace NIHProtocol

variable {ι : Type u} {X : ι → Type v} {Z Z' : Type w}

/-- Number of leaves of an NIH protocol tree. Exposed so `Fin p.leafCount` reduces structurally. -/
@[expose] def leafCount : NIHProtocol X Z → ℕ
  | output _ => 1
  | speak _ _ p₀ p₁ => p₀.leafCount + p₁.leafCount

/-- The leaf index reached on input `x`, ordered left-to-right. -/
def leaf : (p : NIHProtocol X Z) → (∀ j, X j) → Fin p.leafCount
  | output _, _ => ⟨0, Nat.one_pos⟩
  | speak j send p₀ p₁, x =>
    cond (send (x j)) (Fin.natAdd p₀.leafCount (p₁.leaf x))
      (Fin.castAdd p₁.leafCount (p₀.leaf x))

/-- Output label attached to each leaf. -/
def leafOutput : (p : NIHProtocol X Z) → Fin p.leafCount → Z
  | output z => fun _ ↦ z
  | speak _ _ p₀ p₁ => Fin.append p₀.leafOutput p₁.leafOutput

/-- The `j`-th player's side of the combinatorial rectangle corresponding to leaf `ℓ`. -/
def leafSide [DecidableEq ι] : (p : NIHProtocol X Z) → Fin p.leafCount → (j : ι) → Set (X j)
  | output _ => fun _ _ ↦ Set.univ
  | speak r send p₀ p₁ =>
    Fin.append
      (fun ℓ j ↦ (if h : j = r then {a | send (h ▸ a) = false} else Set.univ) ∩ p₀.leafSide ℓ j)
      (fun ℓ j ↦ (if h : j = r then {a | send (h ▸ a) = true} else Set.univ) ∩ p₁.leafSide ℓ j)

@[simp] theorem leafCount_output (z : Z) : (output z : NIHProtocol X Z).leafCount = 1 := rfl

@[simp] theorem leafCount_speak (j : ι) (send : X j → Bool) (p₀ p₁ : NIHProtocol X Z) :
    (speak j send p₀ p₁).leafCount = p₀.leafCount + p₁.leafCount := rfl

@[simp] theorem leaf_output (z : Z) (x : ∀ j, X j) :
    (output z : NIHProtocol X Z).leaf x = ⟨0, Nat.one_pos⟩ := by rw [leaf]

@[simp] theorem leaf_speak (j : ι) (send : X j → Bool) (p₀ p₁ : NIHProtocol X Z)
    (x : ∀ i, X i) :
    (speak j send p₀ p₁).leaf x =
      cond (send (x j)) (Fin.natAdd p₀.leafCount (p₁.leaf x))
        (Fin.castAdd p₁.leafCount (p₀.leaf x)) := by
  rw [leaf]
  cases send (x j) <;> rfl

@[simp] theorem leafOutput_output (z : Z) (ℓ : Fin (output z : NIHProtocol X Z).leafCount) :
    (output z : NIHProtocol X Z).leafOutput ℓ = z := by rw [leafOutput]

@[simp] theorem leafOutput_speak_castAdd (j : ι) (send : X j → Bool) (p₀ p₁ : NIHProtocol X Z)
    (ℓ : Fin p₀.leafCount) :
    (speak j send p₀ p₁).leafOutput (Fin.castAdd p₁.leafCount ℓ) = p₀.leafOutput ℓ :=
  Fin.append_left _ _ ℓ

@[simp] theorem leafOutput_speak_natAdd (j : ι) (send : X j → Bool) (p₀ p₁ : NIHProtocol X Z)
    (ℓ : Fin p₁.leafCount) :
    (speak j send p₀ p₁).leafOutput (Fin.natAdd p₀.leafCount ℓ) = p₁.leafOutput ℓ :=
  Fin.append_right _ _ ℓ

/-- Every NIH protocol has at least one leaf. -/
theorem leafCount_pos (p : NIHProtocol X Z) : 0 < p.leafCount := by
  induction p with
  | output _ => exact Nat.one_pos
  | speak _ _ _ _ ih₀ _ => exact Nat.add_pos_left ih₀ _

/-- An NIH protocol of depth `d` has at most `2 ^ d` leaves. -/
theorem leafCount_le_two_pow_depth (p : NIHProtocol X Z) : p.leafCount ≤ 2 ^ p.depth := by
  induction p with
  | output _ => simp
  | speak _ _ _ _ ih₀ ih₁ => exact Nat.add_le_two_pow_max_succ ih₀ ih₁

/-- An input reaches leaf `ℓ` if and only if every player's component lies in `leafSide ℓ`. -/
theorem leaf_eq_iff [DecidableEq ι] {p : NIHProtocol X Z} {x : ∀ j, X j}
    {ℓ : Fin p.leafCount} :
    p.leaf x = ℓ ↔ ∀ j, x j ∈ p.leafSide ℓ j := by
  induction p with
  | output _ =>
    simp only [leaf, leafSide, Set.mem_univ, implies_true, iff_true]
    exact Subsingleton.elim (α := Fin 1) _ _
  | speak r send p₀ p₁ ih₀ ih₁ =>
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) ℓ
    · have hside : (speak r send p₀ p₁).leafSide (Fin.castAdd p₁.leafCount i) =
          fun j ↦ (if h : j = r then {a | send (h ▸ a) = false} else Set.univ) ∩
            p₀.leafSide i j := Fin.append_left _ _ i
      rw [hside]
      cases h : send (x r)
      · rw [leaf_speak, h, Bool.cond_false]
        refine ⟨fun heq j ↦ ⟨?_, (ih₀.mp (Fin.castAdd_injective _ _ heq)) j⟩,
          fun hall ↦ congrArg (Fin.castAdd p₁.leafCount) (ih₀.mpr fun j ↦ (hall j).2)⟩
        split_ifs with hj
        · subst hj; simpa using h
        · trivial
      · rw [leaf_speak, h, Bool.cond_true]
        have hne : Fin.natAdd p₀.leafCount (p₁.leaf x) ≠ Fin.castAdd p₁.leafCount i :=
          fun heq ↦ by
            have hv := congrArg Fin.val heq
            simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
            omega
        refine ⟨fun heq ↦ (hne heq).elim, fun hall ↦ ?_⟩
        have hr : send (x r) = false := by
          have := (hall r).1
          simpa using this
        rw [h] at hr
        exact False.elim (Bool.noConfusion hr)
    · have hside : (speak r send p₀ p₁).leafSide (Fin.natAdd p₀.leafCount i) =
          fun j ↦ (if h : j = r then {a | send (h ▸ a) = true} else Set.univ) ∩
            p₁.leafSide i j := Fin.append_right _ _ i
      rw [hside]
      cases h : send (x r)
      · rw [leaf_speak, h, Bool.cond_false]
        have hne : Fin.castAdd p₁.leafCount (p₀.leaf x) ≠ Fin.natAdd p₀.leafCount i :=
          fun heq ↦ by
            have hv := congrArg Fin.val heq
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
            omega
        refine ⟨fun heq ↦ (hne heq).elim, fun hall ↦ ?_⟩
        have hr : send (x r) = true := by
          have := (hall r).1
          simpa using this
        rw [h] at hr
        exact False.elim (Bool.noConfusion hr)
      · rw [leaf_speak, h, Bool.cond_true]
        refine ⟨fun heq j ↦ ⟨?_, (ih₁.mp (Fin.natAdd_injective _ _ heq)) j⟩,
          fun hall ↦ congrArg (Fin.natAdd p₀.leafCount) (ih₁.mpr fun j ↦ (hall j).2)⟩
        split_ifs with hj
        · subst hj; simpa using h
        · trivial

/-- The output of `p` on `x` is the label of the leaf `p.leaf x`. -/
theorem run_eq_leafOutput_leaf (p : NIHProtocol X Z) (x : ∀ j, X j) :
    p.run x = p.leafOutput (p.leaf x) := by
  induction p with
  | output _ => rfl
  | speak j send p₀ p₁ ih₀ ih₁ =>
    cases h : send (x j) <;> simp [h, ih₀, ih₁]

/-- Every leaf rectangle is monochromatic under `p.run`. -/
theorem run_eq_leafOutput [DecidableEq ι] {p : NIHProtocol X Z} {x : ∀ j, X j}
    {ℓ : Fin p.leafCount} (hx : ∀ j, x j ∈ p.leafSide ℓ j) :
    p.run x = p.leafOutput ℓ := by
  rw [run_eq_leafOutput_leaf, leaf_eq_iff.mpr hx]

/-- Sequential composition of NIH protocols. -/
def bind : NIHProtocol X Z → (Z → NIHProtocol X Z') → NIHProtocol X Z'
  | output z, cont => cont z
  | speak j send p₀ p₁, cont => speak j send (p₀.bind cont) (p₁.bind cont)

/-- Run `m` NIH protocols sequentially and combine their outputs via `combine`. -/
def runAll : {m : ℕ} → (Fin m → NIHProtocol X Z) → ((Fin m → Z) → Z') → NIHProtocol X Z'
  | 0, _, combine => output (combine Fin.elim0)
  | _ + 1, ps, combine =>
    (ps 0).bind fun z₀ ↦ runAll (fun t ↦ ps t.succ) fun rest ↦ combine (Fin.cons z₀ rest)

theorem run_bind (p : NIHProtocol X Z) (cont : Z → NIHProtocol X Z') (x : ∀ j, X j) :
    (p.bind cont).run x = (cont (p.run x)).run x := by
  induction p with
  | output z => rfl
  | speak j send p₀ p₁ ih₀ ih₁ =>
    cases h : send (x j) <;> simp [bind, h, ih₀, ih₁]

theorem depth_bind_le (p : NIHProtocol X Z) (cont : Z → NIHProtocol X Z') {d : ℕ}
    (hd : ∀ z, (cont z).depth ≤ d) :
    (p.bind cont).depth ≤ p.depth + d := by
  induction p with
  | output z => simpa [bind] using hd z
  | speak j send p₀ p₁ ih₀ ih₁ =>
    simp only [bind, depth_speak]
    omega

/-- Running `runAll ps combine` evaluates each protocol on `x` and applies `combine`. -/
theorem run_runAll : ∀ {m : ℕ} (ps : Fin m → NIHProtocol X Z) (combine : (Fin m → Z) → Z')
    (x : ∀ j, X j), (runAll ps combine).run x = combine fun t ↦ (ps t).run x
  | 0, _, combine, _ => congrArg combine (Subsingleton.elim _ _)
  | _ + 1, ps, combine, x => by
    simp only [runAll, run_bind, run_runAll]
    congr 1
    funext t
    refine Fin.cases rfl (fun _ ↦ rfl) t

/-- The depth of `runAll ps combine` is at most the sum of the component depths. -/
theorem depth_runAll_le : ∀ {m : ℕ} (ps : Fin m → NIHProtocol X Z) (combine : (Fin m → Z) → Z'),
    (runAll ps combine).depth ≤ ∑ t, (ps t).depth
  | 0, _, _ => by simp [runAll]
  | _ + 1, ps, combine => by
    rw [Fin.sum_univ_succ]
    exact depth_bind_le (ps 0) _ fun z₀ ↦ depth_runAll_le (fun t ↦ ps t.succ) _

/-- If every protocol in `ps` has depth at most `d`, then `runAll ps combine` has depth at most
`m * d`. -/
theorem depth_runAll_le_mul {m d : ℕ} {ps : Fin m → NIHProtocol X Z}
    (combine : (Fin m → Z) → Z') (h : ∀ t, (ps t).depth ≤ d) :
    (runAll ps combine).depth ≤ m * d :=
  (depth_runAll_le ps combine).trans <|
    calc ∑ t, (ps t).depth ≤ ∑ _ : Fin m, d := Finset.sum_le_sum fun t _ ↦ h t
      _ = m * d := by simp

/-- A deterministic NIH protocol solves relation `R` on promise set `A`. -/
def Solves (p : NIHProtocol X Z) (R : (∀ j, X j) → Z → Prop) (A : Set (∀ j, X j)) : Prop :=
  ∀ x ∈ A, R x (p.run x)

theorem solves_iff {p : NIHProtocol X Z} {R : (∀ j, X j) → Z → Prop} {A : Set (∀ j, X j)} :
    p.Solves R A ↔ ∀ x ∈ A, R x (p.run x) := by rw [Solves]

theorem solves_apply {p : NIHProtocol X Z} {R : (∀ j, X j) → Z → Prop} {A : Set (∀ j, X j)}
    (hp : p.Solves R A) {x : ∀ j, X j} (hx : x ∈ A) : R x (p.run x) :=
  solves_iff.mp hp x hx

/-- Deterministic NIH communication complexity of relation `R` on promise set `A`. -/
noncomputable def ecomplexity (R : (∀ j, X j) → Z → Prop) (A : Set (∀ j, X j)) : ℕ∞ :=
  ⨅ p : {p : NIHProtocol X Z // p.Solves R A}, (p.val.depth : ℕ∞)

/-- Lower bounds on NIH deterministic communication complexity reduce to bounding the depth
of every solving protocol. -/
theorem le_ecomplexity_iff {R : (∀ j, X j) → Z → Prop} {A : Set (∀ j, X j)} {d : ℕ∞} :
    d ≤ ecomplexity R A ↔ ∀ p : NIHProtocol X Z, p.Solves R A → d ≤ p.depth :=
  ENat.le_iInf_subtype_natCast_iff

/-- Deterministic NIH protocols as a `Cslib.RandomizedCost` model. -/
def randomizedCost (X : ι → Type v) (Z : Type w) :
    RandomizedCost (NIHProtocol X Z) (∀ j, X j) Z where
  eval := NIHProtocol.run
  cost := NIHProtocol.depth

/-- Distributional error of a deterministic NIH protocol on input distribution `ν`. -/
noncomputable def distributionalError (p : NIHProtocol X Z) (ν : PMF (∀ j, X j))
    (R : (∀ j, X j) → Z → Prop) : ℝ :=
  (randomizedCost X Z).distributionalError p ν R

theorem distributionalError_eq (p : NIHProtocol X Z) (ν : PMF (∀ j, X j))
    (R : (∀ j, X j) → Z → Prop) :
    p.distributionalError ν R = (ν.toOuterMeasure {x | ¬R x (p.run x)}).toReal := by
  rw [distributionalError, RandomizedCost.distributionalError, randomizedCost,
    Probability.PMF.errorProb]

/-- Distributional NIH communication complexity under input distribution `ν`. -/
noncomputable def distributionalComplexity (ε : ℝ) (R : (∀ j, X j) → Z → Prop)
    (ν : PMF (∀ j, X j)) : ℕ∞ :=
  (randomizedCost X Z).distributionalComplexity ε R ν

theorem le_distributionalComplexity_iff {ε : ℝ} {R : (∀ j, X j) → Z → Prop}
    {ν : PMF (∀ j, X j)} {d : ℕ∞} :
    d ≤ distributionalComplexity ε R ν ↔
      ∀ p : NIHProtocol X Z, p.distributionalError ν R ≤ ε → d ≤ p.depth :=
  RandomizedCost.le_distributionalComplexity_iff

end NIHProtocol

/-- A public-coin randomized NIH protocol is a distribution over deterministic NIH protocols. -/
abbrev NIHPublicCoin {ι : Type u} (X : ι → Type v) (Z : Type w) : Type (max u v w) :=
  PMF (NIHProtocol X Z)

namespace NIHPublicCoin

variable {ι : Type u} {X : ι → Type v} {Z : Type w}

/-- Worst-case communication depth of a public-coin NIH protocol. -/
noncomputable def depth (μ : NIHPublicCoin X Z) : ℕ∞ :=
  Probability.PMF.maxCost NIHProtocol.depth μ

/-- Per-input error probability of a public-coin NIH protocol. -/
noncomputable def errorProb (μ : NIHPublicCoin X Z) (R : (∀ j, X j) → Z → Prop)
    (x : ∀ j, X j) : ℝ :=
  (NIHProtocol.randomizedCost X Z).errorProb μ R x

/-- A public-coin NIH protocol solves `R` on promise set `A` with error at most `ε`. -/
def Solves (μ : NIHPublicCoin X Z) (ε : ℝ) (R : (∀ j, X j) → Z → Prop)
    (A : Set (∀ j, X j)) : Prop :=
  (NIHProtocol.randomizedCost X Z).Solves μ ε R A

/-- Public-coin randomized NIH communication complexity of `R` on promise set `A` with error `ε`. -/
noncomputable def ecomplexity (ε : ℝ) (R : (∀ j, X j) → Z → Prop) (A : Set (∀ j, X j)) : ℕ∞ :=
  (NIHProtocol.randomizedCost X Z).ecomplexity ε R A

/-- Yao's averaging principle for public-coin NIH protocols: distributional complexity under any
distribution supported on `A` lower-bounds public-coin communication complexity on `A`. -/
theorem distributionalComplexity_le_ecomplexity {ε : ℝ} {R : (∀ j, X j) → Z → Prop}
    {A : Set (∀ j, X j)} {ν : PMF (∀ j, X j)} (hν : ∀ x ∈ ν.support, x ∈ A) :
    NIHProtocol.distributionalComplexity ε R ν ≤ ecomplexity ε R A :=
  RandomizedCost.distributionalComplexity_le_ecomplexity hν

/-- Majority error amplification for Boolean public-coin NIH protocols: reducing error `ε ≤ 1 / 2`
to `(4 * ε * (1 - ε)) ^ r` multiplies complexity by at most `2 * r`. -/
theorem ecomplexity_le_two_mul_mul {ε : ℝ} {f : (∀ j, X j) → Bool} {A : Set (∀ j, X j)}
    (hε : ε ≤ 1 / 2) (r : ℕ) :
    ecomplexity ((4 * ε * (1 - ε)) ^ r) (fun x b ↦ f x = b) A ≤
      2 * r * ecomplexity ε (fun x b ↦ f x = b) A :=
  @RandomizedCost.ecomplexity_le_two_mul_mul _ _ (NIHProtocol.randomizedCost X Bool)
    NIHProtocol.runAll f A ε NIHProtocol.run_runAll
    (fun h ↦ NIHProtocol.depth_runAll_le_mul _ h)
    ⟨.output true, @NIHProtocol.depth_output _ X Bool true⟩ hε r

/-- Error monotonicity: larger error budget cannot increase public-coin NIH complexity. -/
theorem ecomplexity_anti {ε ε' : ℝ} {R : (∀ j, X j) → Z → Prop} {A : Set (∀ j, X j)}
    (hε : ε ≤ ε') :
    ecomplexity ε' R A ≤ ecomplexity ε R A :=
  RandomizedCost.ecomplexity_anti hε

/-- Any deterministic NIH protocol solving `R` on `A` gives an upper bound on `ecomplexity ε` for
any `0 ≤ ε`. -/
theorem ecomplexity_le_depth_of_solves {p : NIHProtocol X Z} {ε : ℝ}
    {R : (∀ j, X j) → Z → Prop} {A : Set (∀ j, X j)} (hp : p.Solves R A) (hε : 0 ≤ ε) :
    ecomplexity ε R A ≤ p.depth := by
  have hsol : (NIHProtocol.randomizedCost X Z).Solves (PMF.pure p) ε R A :=
    RandomizedCost.solves_pure (fun x hx ↦ NIHProtocol.solves_apply hp hx) hε
  exact (RandomizedCost.ecomplexity_le_maxCost hsol).trans (by
    rw [Probability.PMF.maxCost_pure]; rfl)

end NIHPublicCoin

section MultiPartyHellinger

variable {k : ℕ} {X : Fin k → Type*} [∀ j, Finite (X j)] {Z : Type*}

/-- Leaf distribution of an NIH protocol `p` when players hold independent inputs drawn from
`ν : ∀ j, PMF (X j)`. -/
noncomputable def NIHProtocol.leafDist (p : NIHProtocol X Z) (ν : ∀ j, PMF (X j)) :
    PMF (Fin p.leafCount) :=
  (Cslib.Probability.PMF.pi ν).map p.leaf

theorem NIHProtocol.leafDist_eq (p : NIHProtocol X Z) (ν : ∀ j, PMF (X j)) :
    p.leafDist ν = (Cslib.Probability.PMF.pi ν).map p.leaf := by
  rw [NIHProtocol.leafDist]

/-- Conditioning a finite PMF `μ` on a Boolean event `send a = b` (returning `μ` when the event
has zero probability). -/
private noncomputable def condBool {α : Type*} (μ : PMF α) (send : α → Bool) (b : Bool) : PMF α :=
  conditionalSnd (μ.map fun a ↦ (send a, a)) b

/-- Branch probability `Pr_{a ~ μ}[send a = b]` as a nonnegative real. -/
private noncomputable def branchProb {α : Type*} (μ : PMF α) (send : α → Bool) (b : Bool) : ℝ :=
  ((μ.map send) b).toReal

private theorem branchProb_nonneg {α : Type*} (μ : PMF α) (send : α → Bool) (b : Bool) :
    0 ≤ branchProb μ send b :=
  ENNReal.toReal_nonneg

private theorem branchProb_false_add_true {α : Type*} (μ : PMF α) (send : α → Bool) :
    branchProb μ send false + branchProb μ send true = 1 := by
  have hsum := sum_toReal (μ.map send)
  simpa [branchProb, Fintype.sum_bool, add_comm] using hsum

/-- Conditioning on `send (x s) = b` in a product distribution `pi ν` only modifies player `s`'s
marginal `ν s` to `condBool (ν s) send b`. -/
private theorem pi_apply_eq_branch_mul_cond (ν : ∀ j, PMF (X j)) (s : Fin k)
    (send : X s → Bool) (b : Bool) (x : ∀ j, X j) :
    (if send (x s) = b then (Cslib.Probability.PMF.pi ν x).toReal else 0) =
      branchProb (ν s) send b *
        (Cslib.Probability.PMF.pi (Function.update ν s (condBool (ν s) send b)) x).toReal := by
  classical
  have hcond : (if send (x s) = b then (ν s (x s)).toReal else 0) =
      branchProb (ν s) send b * (condBool (ν s) send b (x s)).toReal := by
    by_cases hb : (ν s).map send b = 0
    · have hzero : send (x s) = b → ν s (x s) = 0 := by
        intro hsb
        have hle := le_map_apply (ν s) send (x s)
        rw [hsb, hb] at hle
        exact le_antisymm hle bot_le
      by_cases hsb : send (x s) = b
      · simp [branchProb, hb, hsb, hzero hsb]
      · simp [branchProb, hb, hsb]
    · have happly := conditionalSnd_map_prodMk_apply (ν s) send hb (x s)
      have hmul : (ν s).map send b * condBool (ν s) send b (x s) =
          if send (x s) = b then ν s (x s) else 0 := by
        rw [condBool, happly, mul_comm, ENNReal.div_mul_cancel hb (PMF.apply_ne_top _ _)]
      have hreal := congrArg ENNReal.toReal hmul
      rw [ENNReal.toReal_mul] at hreal
      have hite : (if send (x s) = b then (ν s (x s)).toReal else 0) =
          (if send (x s) = b then ν s (x s) else 0).toReal := by
        split_ifs <;> simp
      rw [hite, ← hreal]
      rfl
  have hprod_split (ν' : ∀ j, PMF (X j)) :
      (Cslib.Probability.PMF.pi ν' x).toReal =
        (ν' s (x s)).toReal * ∏ j ∈ Finset.univ.erase s, (ν' j (x j)).toReal := by
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ (ν' j (x j)).toReal) (Finset.mem_univ s)]
  rw [hprod_split ν, hprod_split (Function.update ν s (condBool (ν s) send b))]
  have hrest :
      ∏ j ∈ Finset.univ.erase s,
          (Function.update ν s (condBool (ν s) send b) j (x j)).toReal =
        ∏ j ∈ Finset.univ.erase s, (ν j (x j)).toReal := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self]
  by_cases hsb : send (x s) = b
  · rw [ite_eq_left hsb]
    have hc := hcond
    rw [ite_eq_left hsb] at hc
    rw [hc, mul_assoc]
  · rw [ite_eq_right hsb]
    have hc := hcond
    rw [ite_eq_right hsb] at hc
    rw [← mul_assoc, ← hc, zero_mul]

private theorem leafDist_speak_branch (s : Fin k) (send : X s → Bool)
    (p₀ p₁ : NIHProtocol X Z) (ν : ∀ j, PMF (X j))
    (b : Bool) (pb : NIHProtocol X Z)
    (inj : Fin pb.leafCount → Fin (p₀.leafCount + p₁.leafCount))
    (hinj : ∀ (x : ∀ j, X j) (ℓ : Fin pb.leafCount),
      inj ℓ = (NIHProtocol.speak s send p₀ p₁).leaf x ↔ send (x s) = b ∧ pb.leaf x = ℓ)
    (ℓ : Fin pb.leafCount) :
    ((NIHProtocol.speak s send p₀ p₁).leafDist ν (inj ℓ)).toReal =
      branchProb (ν s) send b *
        (pb.leafDist (Function.update ν s (condBool (ν s) send b)) ℓ).toReal := by
  classical
  have : ∀ j, Fintype (X j) := fun j ↦ Fintype.ofFinite (X j)
  have hlhs : ((NIHProtocol.speak s send p₀ p₁).leafDist ν (inj ℓ)).toReal =
      ∑ x : ∀ j, X j,
        if send (x s) = b ∧ pb.leaf x = ℓ then (Cslib.Probability.PMF.pi ν x).toReal else 0 := by
    let ℓ' : Fin (NIHProtocol.speak s send p₀ p₁).leafCount := inj ℓ
    change (PMF.map (NIHProtocol.speak s send p₀ p₁).leaf
      (Cslib.Probability.PMF.pi ν) ℓ').toReal = _
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ ↦ by
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change (if inj ℓ = (NIHProtocol.speak s send p₀ p₁).leaf x then
        Cslib.Probability.PMF.pi ν x else 0).toReal = _
    by_cases h : send (x s) = b ∧ pb.leaf x = ℓ
    · rw [ite_eq_left ((hinj x ℓ).mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt (hinj x ℓ).mp h), ite_eq_right h, ENNReal.toReal_zero]
  have hrhs : (pb.leafDist (Function.update ν s (condBool (ν s) send b)) ℓ).toReal =
      ∑ x : ∀ j, X j,
        if pb.leaf x = ℓ then
          (Cslib.Probability.PMF.pi (Function.update ν s (condBool (ν s) send b)) x).toReal
        else 0 := by
    rw [NIHProtocol.leafDist, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ ↦ by
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hleaf : pb.leaf x = ℓ
    · subst hleaf; simp
    · simp [hleaf, Ne.symm hleaf]
  rw [hlhs, hrhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hleaf : pb.leaf x = ℓ
  · simp only [hleaf, and_true, ↓reduceIte]
    exact pi_apply_eq_branch_mul_cond ν s send b x
  · simp [hleaf]

/-- Leaf mass at a `speak` node splits cleanly across the left (`castAdd`) and right (`natAdd`)
children by weighting with `branchProb (ν s) send false / true`. -/
private theorem leafDist_speak_castAdd (s : Fin k) (send : X s → Bool)
    (p₀ p₁ : NIHProtocol X Z) (ν : ∀ j, PMF (X j)) (ℓ : Fin p₀.leafCount) :
    ((NIHProtocol.speak s send p₀ p₁).leafDist ν (Fin.castAdd p₁.leafCount ℓ)).toReal =
      branchProb (ν s) send false *
        (p₀.leafDist (Function.update ν s (condBool (ν s) send false)) ℓ).toReal :=
  leafDist_speak_branch s send p₀ p₁ ν false p₀ (Fin.castAdd p₁.leafCount) (fun x ℓ ↦ by
    rw [NIHProtocol.leaf_speak]
    cases h : send (x s)
    · simp only [Bool.cond_false, Fin.castAdd_inj, true_and, eq_comm]
    · have hne : Fin.castAdd p₁.leafCount ℓ ≠ Fin.natAdd p₀.leafCount (p₁.leaf x) := fun heq ↦ by
        have hv := congrArg Fin.val heq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      simp [hne]) ℓ

private theorem leafDist_speak_natAdd (s : Fin k) (send : X s → Bool)
    (p₀ p₁ : NIHProtocol X Z) (ν : ∀ j, PMF (X j)) (ℓ : Fin p₁.leafCount) :
    ((NIHProtocol.speak s send p₀ p₁).leafDist ν (Fin.natAdd p₀.leafCount ℓ)).toReal =
      branchProb (ν s) send true *
        (p₁.leafDist (Function.update ν s (condBool (ν s) send true)) ℓ).toReal :=
  leafDist_speak_branch s send p₀ p₁ ν true p₁ (Fin.natAdd p₀.leafCount) (fun x ℓ ↦ by
    rw [NIHProtocol.leaf_speak]
    cases h : send (x s)
    · have hne : Fin.natAdd p₀.leafCount ℓ ≠ Fin.castAdd p₁.leafCount (p₀.leaf x) := fun heq ↦ by
        have hv := congrArg Fin.val heq
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
      simp [hne]
    · simp only [Bool.cond_true, Fin.natAdd_inj, true_and, eq_comm]) ℓ

/-- Bhattacharyya coefficient of `leafDist` splits across the two children of a `speak` node. -/
private theorem bhattacharyya_leafDist_speak (s : Fin k) (send : X s → Bool)
    (p₀ p₁ : NIHProtocol X Z) (μ ν : ∀ j, PMF (X j)) :
    bhattacharyya ((NIHProtocol.speak s send p₀ p₁).leafDist μ)
        ((NIHProtocol.speak s send p₀ p₁).leafDist ν) =
      Real.sqrt (branchProb (μ s) send false * branchProb (ν s) send false) *
        bhattacharyya (p₀.leafDist (Function.update μ s (condBool (μ s) send false)))
          (p₀.leafDist (Function.update ν s (condBool (ν s) send false))) +
      Real.sqrt (branchProb (μ s) send true * branchProb (ν s) send true) *
        bhattacharyya (p₁.leafDist (Function.update μ s (condBool (μ s) send true)))
          (p₁.leafDist (Function.update ν s (condBool (ν s) send true))) := by
  rw [bhattacharyya_eq_sum]
  have hsplit :
      (∑ a : Fin (NIHProtocol.speak s send p₀ p₁).leafCount,
          Real.sqrt ((((NIHProtocol.speak s send p₀ p₁).leafDist μ) a).toReal *
            (((NIHProtocol.speak s send p₀ p₁).leafDist ν) a).toReal)) =
        (∑ ℓ : Fin p₀.leafCount,
          Real.sqrt ((((NIHProtocol.speak s send p₀ p₁).leafDist μ)
              (Fin.castAdd p₁.leafCount ℓ)).toReal *
            (((NIHProtocol.speak s send p₀ p₁).leafDist ν)
              (Fin.castAdd p₁.leafCount ℓ)).toReal)) +
        (∑ ℓ : Fin p₁.leafCount,
          Real.sqrt ((((NIHProtocol.speak s send p₀ p₁).leafDist μ)
              (Fin.natAdd p₀.leafCount ℓ)).toReal *
            (((NIHProtocol.speak s send p₀ p₁).leafDist ν)
              (Fin.natAdd p₀.leafCount ℓ)).toReal)) :=
    Fin.sum_univ_add (f := fun a : Fin (p₀.leafCount + p₁.leafCount) ↦
      Real.sqrt ((((NIHProtocol.speak s send p₀ p₁).leafDist μ) a).toReal *
        (((NIHProtocol.speak s send p₀ p₁).leafDist ν) a).toReal))
  rw [hsplit, bhattacharyya_eq_sum, bhattacharyya_eq_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [leafDist_speak_castAdd, leafDist_speak_castAdd]
    rw [show branchProb (μ s) send false *
          (p₀.leafDist (Function.update μ s (condBool (μ s) send false)) ℓ).toReal *
          (branchProb (ν s) send false *
          (p₀.leafDist (Function.update ν s (condBool (ν s) send false)) ℓ).toReal) =
        (branchProb (μ s) send false * branchProb (ν s) send false) *
          ((p₀.leafDist (Function.update μ s (condBool (μ s) send false)) ℓ).toReal *
          (p₀.leafDist (Function.update ν s (condBool (ν s) send false)) ℓ).toReal) by ring]
    exact Real.sqrt_mul (mul_nonneg (branchProb_nonneg _ _ _) (branchProb_nonneg _ _ _)) _
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [leafDist_speak_natAdd, leafDist_speak_natAdd]
    rw [show branchProb (μ s) send true *
          (p₁.leafDist (Function.update μ s (condBool (μ s) send true)) ℓ).toReal *
          (branchProb (ν s) send true *
          (p₁.leafDist (Function.update ν s (condBool (ν s) send true)) ℓ).toReal) =
        (branchProb (μ s) send true * branchProb (ν s) send true) *
          ((p₁.leafDist (Function.update μ s (condBool (μ s) send true)) ℓ).toReal *
          (p₁.leafDist (Function.update ν s (condBool (ν s) send true)) ℓ).toReal) by ring]
    exact Real.sqrt_mul (mul_nonneg (branchProb_nonneg _ _ _) (branchProb_nonneg _ _ _)) _

/-- Weighted product probabilities at a node:
`P₀ = ∏ w₀`, `P₁ = ∏ w₁`, and `P_r = w₁ r * ∏_{j ≠ r} w₀`. -/
private def prodW (w : Fin k → ℝ) : ℝ := ∏ j : Fin k, w j

private def prodAt (w₀ w₁ : Fin k → ℝ) (r : Fin k) : ℝ :=
  prodW (Function.update w₀ r (w₁ r))

private theorem prodW_nonneg {w : Fin k → ℝ} (hw : ∀ j, 0 ≤ w j) : 0 ≤ prodW w :=
  Finset.prod_nonneg fun j _ ↦ hw j

private theorem prodAt_nonneg {w₀ w₁ : Fin k → ℝ} (h₀ : ∀ j, 0 ≤ w₀ j) (h₁ : ∀ j, 0 ≤ w₁ j)
    (r : Fin k) : 0 ≤ prodAt w₀ w₁ r :=
  prodW_nonneg fun j ↦ by by_cases h : j = r <;> simp [h, h₀, h₁]

private theorem prodW_update_mul (w : Fin k → ℝ) (s : Fin k) (c : ℝ) :
    prodW (Function.update w s (w s * c)) = prodW w * c := by
  classical
  unfold prodW
  rw [← Finset.mul_prod_erase Finset.univ (Function.update w s (w s * c)) (Finset.mem_univ s),
    ← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ s), Function.update_self]
  have hrest : ∏ j ∈ Finset.univ.erase s, Function.update w s (w s * c) j =
      ∏ j ∈ Finset.univ.erase s, w j :=
    Finset.prod_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  rw [hrest]; ring

private theorem prodAt_update_self_mul (w₀ w₁ : Fin k → ℝ) (s : Fin k) (a b : ℝ) :
    prodAt (Function.update w₀ s (w₀ s * a)) (Function.update w₁ s (w₁ s * b)) s =
      prodAt w₀ w₁ s * b := by
  unfold prodAt
  have heq : Function.update (Function.update w₀ s (w₀ s * a)) s
        (Function.update w₁ s (w₁ s * b) s) =
      Function.update (Function.update w₀ s (w₁ s)) s (Function.update w₀ s (w₁ s) s * b) := by
    funext j
    by_cases h : j = s <;> simp [h]
  rw [heq, prodW_update_mul]

private theorem prodAt_update_ne_mul (w₀ w₁ : Fin k → ℝ) {s r : Fin k} (hne : r ≠ s) (a b : ℝ) :
    prodAt (Function.update w₀ s (w₀ s * a)) (Function.update w₁ s (w₁ s * b)) r =
      prodAt w₀ w₁ r * a := by
  unfold prodAt
  have heq : Function.update (Function.update w₀ s (w₀ s * a)) r
        (Function.update w₁ s (w₁ s * b) r) =
      Function.update (Function.update w₀ r (w₁ r)) s (Function.update w₀ r (w₁ r) s * a) := by
    funext j
    by_cases hjr : j = r
    · subst hjr; simp [hne]
    · by_cases hjs : j = s
      · subst hjs; simp [hne.symm]
      · simp [hjr, hjs]
  rw [heq, prodW_update_mul]

/-- Node-level Hellinger accumulation `∑ r, ((P₀ + P_r) / 2 - √(P₀ P_r))`. -/
private noncomputable def nodeH (w₀ w₁ : Fin k → ℝ) : ℝ :=
  ∑ r : Fin k, ((prodW w₀ + prodAt w₀ w₁ r) / 2 - Real.sqrt (prodW w₀ * prodAt w₀ w₁ r))

/-- Subtree Hellinger accumulation `∑ r, √(P₀ P_r) * h²(μ_{e₀}, μ_{e_r})`. -/
private noncomputable def treeH (p : NIHProtocol X Z) (w₀ w₁ : Fin k → ℝ)
    (ν₀ ν₁ : ∀ j, PMF (X j)) : ℝ :=
  ∑ r : Fin k, Real.sqrt (prodW w₀ * prodAt w₀ w₁ r) *
    (1 - bhattacharyya (p.leafDist ν₀) (p.leafDist (Function.update ν₀ r (ν₁ r))))

private theorem nodeH_nonneg {w₀ w₁ : Fin k → ℝ} (h₀ : ∀ j, 0 ≤ w₀ j) (h₁ : ∀ j, 0 ≤ w₁ j) :
    0 ≤ nodeH w₀ w₁ := by
  refine Finset.sum_nonneg fun r _ ↦ ?_
  have ha := prodW_nonneg h₀
  have hb := prodAt_nonneg h₀ h₁ r
  rw [Real.sqrt_mul ha]
  nlinarith [sq_nonneg (Real.sqrt (prodW w₀) - Real.sqrt (prodAt w₀ w₁ r)),
    Real.sq_sqrt ha, Real.sq_sqrt hb]

private theorem treeH_nonneg (p : NIHProtocol X Z) (w₀ w₁ : Fin k → ℝ)
    (ν₀ ν₁ : ∀ j, PMF (X j)) :
    0 ≤ treeH p w₀ w₁ ν₀ ν₁ :=
  Finset.sum_nonneg fun _r _ ↦
    mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (bhattacharyya_le_one _ _))

/-- Key inductive stopping-time inequality on any NIH protocol tree `p` with nonnegative party
weights `w₀, w₁` and threshold `M ≥ 1`:
`√(P₀ P₁) · h²(μ_0, μ_1) ≤ P₁ / M + 8 M · nodeH(w₀, w₁) + 10 M · treeH(p, w₀, w₁, ν₀, ν₁)`. -/
private theorem stopping_hellinger_aux (M : ℝ) (hM : 1 ≤ M) :
    ∀ (p : NIHProtocol X Z) (w₀ w₁ : Fin k → ℝ) (_h₀ : ∀ j, 0 ≤ w₀ j) (_h₁ : ∀ j, 0 ≤ w₁ j)
      (ν₀ ν₁ : ∀ j, PMF (X j)),
      Real.sqrt (prodW w₀ * prodW w₁) *
          (1 - bhattacharyya (p.leafDist ν₀) (p.leafDist ν₁)) ≤
        prodW w₁ / M + 8 * M * nodeH w₀ w₁ + 10 * M * treeH p w₀ w₁ ν₀ ν₁
  | .output z, w₀, w₁, h₀, h₁, ν₀, ν₁ => by
    have hleaf : (.output z : NIHProtocol X Z).leafDist ν₀ = PMF.pure ⟨0, Nat.one_pos⟩ ∧
        (.output z : NIHProtocol X Z).leafDist ν₁ = PMF.pure ⟨0, Nat.one_pos⟩ := by
      constructor <;>
      · unfold NIHProtocol.leafDist
        rw [show (NIHProtocol.output z : NIHProtocol X Z).leaf = fun _ ↦ ⟨0, Nat.one_pos⟩ from
          funext fun _ ↦ NIHProtocol.leaf_output z _]
        exact PMF.map_const _ _
    rw [hleaf.1, hleaf.2, bhattacharyya_self, sub_self, mul_zero]
    have h1 := prodW_nonneg h₁
    have h2 := nodeH_nonneg h₀ h₁
    have h3 := treeH_nonneg (.output z) w₀ w₁ ν₀ ν₁
    positivity
  | .speak s send p₀ p₁, w₀, w₁, h₀, h₁, ν₀, ν₁ => by
    set P₀ := prodW w₀
    set P₁ := prodW w₁
    have hP₀ : 0 ≤ P₀ := prodW_nonneg h₀
    have hP₁ : 0 ≤ P₁ := prodW_nonneg h₁
    have hbc_le1 : bhattacharyya ((NIHProtocol.speak s send p₀ p₁).leafDist ν₀)
        ((NIHProtocol.speak s send p₀ p₁).leafDist ν₁) ≤ 1 := bhattacharyya_le_one _ _
    have hbc_nn : 0 ≤ bhattacharyya ((NIHProtocol.speak s send p₀ p₁).leafDist ν₀)
        ((NIHProtocol.speak s send p₀ p₁).leafDist ν₁) := bhattacharyya_nonneg _ _
    have hnodeH : 0 ≤ nodeH w₀ w₁ := nodeH_nonneg h₀ h₁
    have htreeH : 0 ≤ treeH (.speak s send p₀ p₁) w₀ w₁ ν₀ ν₁ :=
      treeH_nonneg _ w₀ w₁ ν₀ ν₁
    -- Stopping case 0: `P₀ = 0`.
    by_cases hS0 : P₀ = 0
    · rw [hS0, zero_mul, Real.sqrt_zero, zero_mul]
      positivity
    have hP₀_pos : 0 < P₀ := lt_of_le_of_ne hP₀ (Ne.symm hS0)
    -- Stopping case 1: `M^2 * P₀ ≤ P₁`.
    by_cases hS1 : M ^ 2 * P₀ ≤ P₁
    · have hsq : Real.sqrt (P₀ * P₁) ≤ P₁ / M := by
        rw [le_div_iff₀ (by linarith only [hM])]
        have h1 : (Real.sqrt (P₀ * P₁) * M) ^ 2 ≤ P₁ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hP₀ hP₁)]
          nlinarith only [hS1, hP₁]
        nlinarith only [h1, hP₁, hM, Real.sqrt_nonneg (P₀ * P₁)]
      have hlhs : Real.sqrt (P₀ * P₁) *
          (1 - bhattacharyya ((NIHProtocol.speak s send p₀ p₁).leafDist ν₀)
            ((NIHProtocol.speak s send p₀ p₁).leafDist ν₁)) ≤ Real.sqrt (P₀ * P₁) := by
        nlinarith only [hbc_nn, Real.sqrt_nonneg (P₀ * P₁)]
      nlinarith only [hsq, hlhs, hM, hnodeH, htreeH]
    push Not at hS1
    -- Stopping case 2: `∃ r, 4 * w₁ r ≤ w₀ r`.
    by_cases hS2 : ∃ r : Fin k, 4 * w₁ r ≤ w₀ r
    · obtain ⟨r, hr⟩ := hS2
      have hPr_le : 4 * prodAt w₀ w₁ r ≤ P₀ := by
        classical
        unfold prodAt prodW
        change 4 * (∏ j, Function.update w₀ r (w₁ r) j) ≤ ∏ j, w₀ j
        rw [← Finset.mul_prod_erase Finset.univ (Function.update w₀ r (w₁ r)) (Finset.mem_univ r),
          ← Finset.mul_prod_erase Finset.univ w₀ (Finset.mem_univ r), Function.update_self]
        have hrest : ∏ j ∈ Finset.univ.erase r, Function.update w₀ r (w₁ r) j =
            ∏ j ∈ Finset.univ.erase r, w₀ j :=
          Finset.prod_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
        rw [hrest, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hr (Finset.prod_nonneg fun j _ ↦ h₀ j)
      have hPr_nn : 0 ≤ prodAt w₀ w₁ r := prodAt_nonneg h₀ h₁ r
      have hsqrt_r : 2 * Real.sqrt (prodAt w₀ w₁ r) ≤ Real.sqrt P₀ := by
        have h1 : (2 * Real.sqrt (prodAt w₀ w₁ r)) ^ 2 ≤ (Real.sqrt P₀) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hPr_nn, Real.sq_sqrt hP₀]; linarith only [hPr_le]
        nlinarith only [h1, Real.sqrt_nonneg (prodAt w₀ w₁ r), Real.sqrt_nonneg P₀]
      have hterm_r : P₀ / 8 ≤ (P₀ + prodAt w₀ w₁ r) / 2 - Real.sqrt (P₀ * prodAt w₀ w₁ r) := by
        rw [Real.sqrt_mul hP₀]
        have hsq : (Real.sqrt P₀ - Real.sqrt (prodAt w₀ w₁ r)) ^ 2 =
            P₀ + prodAt w₀ w₁ r - 2 * (Real.sqrt P₀ * Real.sqrt (prodAt w₀ w₁ r)) := by
          nlinarith only [Real.sq_sqrt hP₀, Real.sq_sqrt hPr_nn]
        have hdiff : Real.sqrt P₀ / 2 ≤ Real.sqrt P₀ - Real.sqrt (prodAt w₀ w₁ r) := by
          linarith only [hsqrt_r]
        have hsq_ge : (Real.sqrt P₀ / 2) ^ 2 ≤ (Real.sqrt P₀ - Real.sqrt (prodAt w₀ w₁ r)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdiff 2
        rw [div_pow, Real.sq_sqrt hP₀] at hsq_ge
        linarith only [hsq, hsq_ge]
      have hnode_ge : P₀ / 8 ≤ nodeH w₀ w₁ := by
        unfold nodeH
        have hsum := Finset.single_le_sum
          (f := fun j : Fin k ↦ (P₀ + prodAt w₀ w₁ j) / 2 - Real.sqrt (P₀ * prodAt w₀ w₁ j))
          (fun j _ ↦ by
            have hb := prodAt_nonneg h₀ h₁ j
            rw [Real.sqrt_mul hP₀]
            nlinarith only [sq_nonneg (Real.sqrt P₀ - Real.sqrt (prodAt w₀ w₁ j)),
              Real.sq_sqrt hP₀, Real.sq_sqrt hb])
          (Finset.mem_univ r)
        exact hterm_r.trans hsum
      have hMP₀ : Real.sqrt (P₀ * P₁) ≤ M * P₀ := by
        have h1 : (Real.sqrt (P₀ * P₁)) ^ 2 ≤ (M * P₀) ^ 2 := by
          rw [Real.sq_sqrt (mul_nonneg hP₀ hP₁), mul_pow]
          nlinarith only [hS1, hP₀]
        have hMP₀_nn : 0 ≤ M * P₀ := mul_nonneg (by linarith only [hM]) hP₀
        nlinarith only [h1, hMP₀_nn, Real.sqrt_nonneg (P₀ * P₁)]
      have hlhs : Real.sqrt (P₀ * P₁) *
          (1 - bhattacharyya ((NIHProtocol.speak s send p₀ p₁).leafDist ν₀)
            ((NIHProtocol.speak s send p₀ p₁).leafDist ν₁)) ≤ Real.sqrt (P₀ * P₁) := by
        nlinarith only [hbc_nn, Real.sqrt_nonneg (P₀ * P₁)]
      have hdiv_nn : 0 ≤ P₁ / M := by positivity
      nlinarith only [hMP₀, hnode_ge, hlhs, hdiv_nn, hM, htreeH]
    -- Non-stopped internal node: recurse on both children `p₀` and `p₁`!
    push Not at hS2
    set a₀ := branchProb (ν₀ s) send false
    set a₁ := branchProb (ν₀ s) send true
    set b₀ := branchProb (ν₁ s) send false
    set b₁ := branchProb (ν₁ s) send true
    have ha₀ : 0 ≤ a₀ := branchProb_nonneg _ _ _
    have ha₁ : 0 ≤ a₁ := branchProb_nonneg _ _ _
    have hb₀ : 0 ≤ b₀ := branchProb_nonneg _ _ _
    have hb₁ : 0 ≤ b₁ := branchProb_nonneg _ _ _
    have ha_sum : a₀ + a₁ = 1 := branchProb_false_add_true (ν₀ s) send
    have hb_sum : b₀ + b₁ = 1 := branchProb_false_add_true (ν₁ s) send
    let w₀L := Function.update w₀ s (w₀ s * a₀)
    let w₀R := Function.update w₀ s (w₀ s * a₁)
    let w₁L := Function.update w₁ s (w₁ s * b₀)
    let w₁R := Function.update w₁ s (w₁ s * b₁)
    let ν₀L := Function.update ν₀ s (condBool (ν₀ s) send false)
    let ν₀R := Function.update ν₀ s (condBool (ν₀ s) send true)
    let ν₁L := Function.update ν₁ s (condBool (ν₁ s) send false)
    let ν₁R := Function.update ν₁ s (condBool (ν₁ s) send true)
    have hw₀L : ∀ j, 0 ≤ w₀L j := fun j ↦ by
      by_cases h : j = s
      · subst h; simp only [w₀L, Function.update_self]; exact mul_nonneg (h₀ j) ha₀
      · simp [w₀L, h, h₀]
    have hw₀R : ∀ j, 0 ≤ w₀R j := fun j ↦ by
      by_cases h : j = s
      · subst h; simp only [w₀R, Function.update_self]; exact mul_nonneg (h₀ j) ha₁
      · simp [w₀R, h, h₀]
    have hw₁L : ∀ j, 0 ≤ w₁L j := fun j ↦ by
      by_cases h : j = s
      · subst h; simp only [w₁L, Function.update_self]; exact mul_nonneg (h₁ j) hb₀
      · simp [w₁L, h, h₁]
    have hw₁R : ∀ j, 0 ≤ w₁R j := fun j ↦ by
      by_cases h : j = s
      · subst h; simp only [w₁R, Function.update_self]; exact mul_nonneg (h₁ j) hb₁
      · simp [w₁R, h, h₁]
    have ih₀ := stopping_hellinger_aux M hM p₀ w₀L w₁L hw₀L hw₁L ν₀L ν₁L
    have ih₁ := stopping_hellinger_aux M hM p₁ w₀R w₁R hw₀R hw₁R ν₀R ν₁R
    -- Product identities at the children.
    have hP₀L : prodW w₀L = P₀ * a₀ := prodW_update_mul w₀ s a₀
    have hP₀R : prodW w₀R = P₀ * a₁ := prodW_update_mul w₀ s a₁
    have hP₁L : prodW w₁L = P₁ * b₀ := prodW_update_mul w₁ s b₀
    have hP₁R : prodW w₁R = P₁ * b₁ := prodW_update_mul w₁ s b₁
    have hP₁_sum : prodW w₁L + prodW w₁R = P₁ := by
      rw [hP₁L, hP₁R, ← mul_add, hb_sum, mul_one]
    -- One-step increment `η = 1 - √(a₀ b₀) - √(a₁ b₁) ≥ 0`.
    set η := 1 - Real.sqrt (a₀ * b₀) - Real.sqrt (a₁ * b₁)
    have hη_nn : 0 ≤ η := by
      have h0 : Real.sqrt (a₀ * b₀) ≤ (a₀ + b₀) / 2 := by
        rw [Real.sqrt_mul ha₀]
        nlinarith [sq_nonneg (Real.sqrt a₀ - Real.sqrt b₀), Real.sq_sqrt ha₀, Real.sq_sqrt hb₀]
      have h1 : Real.sqrt (a₁ * b₁) ≤ (a₁ + b₁) / 2 := by
        rw [Real.sqrt_mul ha₁]
        nlinarith [sq_nonneg (Real.sqrt a₁ - Real.sqrt b₁), Real.sq_sqrt ha₁, Real.sq_sqrt hb₁]
      linarith
    -- Splitting `√(P₀ P₁) * (1 - BC(0, 1))`.
    have hroot_01 :
        Real.sqrt (P₀ * P₁) *
            (1 - bhattacharyya ((NIHProtocol.speak s send p₀ p₁).leafDist ν₀)
              ((NIHProtocol.speak s send p₀ p₁).leafDist ν₁)) =
          Real.sqrt (P₀ * P₁) * η +
            Real.sqrt (prodW w₀L * prodW w₁L) *
              (1 - bhattacharyya (p₀.leafDist ν₀L) (p₀.leafDist ν₁L)) +
            Real.sqrt (prodW w₀R * prodW w₁R) *
              (1 - bhattacharyya (p₁.leafDist ν₀R) (p₁.leafDist ν₁R)) := by
      rw [bhattacharyya_leafDist_speak s send p₀ p₁ ν₀ ν₁, hP₀L, hP₀R, hP₁L, hP₁R]
      have hL : Real.sqrt (P₀ * a₀ * (P₁ * b₀)) = Real.sqrt (P₀ * P₁) * Real.sqrt (a₀ * b₀) := by
        rw [show P₀ * a₀ * (P₁ * b₀) = (P₀ * P₁) * (a₀ * b₀) by ring]
        exact Real.sqrt_mul (mul_nonneg hP₀ hP₁) _
      have hR : Real.sqrt (P₀ * a₁ * (P₁ * b₁)) = Real.sqrt (P₀ * P₁) * Real.sqrt (a₁ * b₁) := by
        rw [show P₀ * a₁ * (P₁ * b₁) = (P₀ * P₁) * (a₁ * b₁) by ring]
        exact Real.sqrt_mul (mul_nonneg hP₀ hP₁) _
      rw [hL, hR]
      change _ = _
      ring
    -- Splitting `nodeH` and `treeH` across children `p₀`, `p₁`.
    set ΔH := Real.sqrt (P₀ * prodAt w₀ w₁ s) * η
    have hsqrt_self : ∀ r : Fin k, r = s →
        Real.sqrt (prodW w₀L * prodAt w₀L w₁L r) =
          Real.sqrt (P₀ * prodAt w₀ w₁ r) * Real.sqrt (a₀ * b₀) ∧
        Real.sqrt (prodW w₀R * prodAt w₀R w₁R r) =
          Real.sqrt (P₀ * prodAt w₀ w₁ r) * Real.sqrt (a₁ * b₁) := by
      intro r hrs
      subst hrs
      rw [hP₀L, hP₀R, prodAt_update_self_mul, prodAt_update_self_mul]
      refine ⟨?_, ?_⟩
      · rw [show P₀ * a₀ * (prodAt w₀ w₁ r * b₀) = (P₀ * prodAt w₀ w₁ r) * (a₀ * b₀) by ring]
        exact Real.sqrt_mul (mul_nonneg hP₀ (prodAt_nonneg h₀ h₁ r)) _
      · rw [show P₀ * a₁ * (prodAt w₀ w₁ r * b₁) = (P₀ * prodAt w₀ w₁ r) * (a₁ * b₁) by ring]
        exact Real.sqrt_mul (mul_nonneg hP₀ (prodAt_nonneg h₀ h₁ r)) _
    have hsqrt_ne : ∀ r : Fin k, r ≠ s →
        Real.sqrt (prodW w₀L * prodAt w₀L w₁L r) =
          Real.sqrt (P₀ * prodAt w₀ w₁ r) * a₀ ∧
        Real.sqrt (prodW w₀R * prodAt w₀R w₁R r) =
          Real.sqrt (P₀ * prodAt w₀ w₁ r) * a₁ := by
      intro r hrs
      rw [hP₀L, hP₀R, prodAt_update_ne_mul _ _ hrs, prodAt_update_ne_mul _ _ hrs]
      refine ⟨?_, ?_⟩
      · rw [show P₀ * a₀ * (prodAt w₀ w₁ r * a₀) = (P₀ * prodAt w₀ w₁ r) * (a₀ * a₀) by ring,
          Real.sqrt_mul (mul_nonneg hP₀ (prodAt_nonneg h₀ h₁ r)), Real.sqrt_mul_self ha₀]
      · rw [show P₀ * a₁ * (prodAt w₀ w₁ r * a₁) = (P₀ * prodAt w₀ w₁ r) * (a₁ * a₁) by ring,
          Real.sqrt_mul (mul_nonneg hP₀ (prodAt_nonneg h₀ h₁ r)), Real.sqrt_mul_self ha₁]
    have hnode_split : nodeH w₀L w₁L + nodeH w₀R w₁R = nodeH w₀ w₁ + ΔH := by
      classical
      unfold nodeH
      rw [← Finset.sum_add_distrib]
      have hterm (r : Fin k) :
          ((prodW w₀L + prodAt w₀L w₁L r) / 2 - Real.sqrt (prodW w₀L * prodAt w₀L w₁L r)) +
            ((prodW w₀R + prodAt w₀R w₁R r) / 2 - Real.sqrt (prodW w₀R * prodAt w₀R w₁R r)) =
          ((P₀ + prodAt w₀ w₁ r) / 2 - Real.sqrt (P₀ * prodAt w₀ w₁ r)) +
            if r = s then ΔH else 0 := by
        by_cases hrs : r = s
        · obtain ⟨hL, hR⟩ := hsqrt_self r hrs
          rw [hL, hR, ite_eq_left hrs]
          subst hrs
          rw [hP₀L, hP₀R, prodAt_update_self_mul, prodAt_update_self_mul]
          have h1 : P₀ * a₀ + P₀ * a₁ = P₀ := by rw [← mul_add, ha_sum, mul_one]
          have h2 : prodAt w₀ w₁ r * b₀ + prodAt w₀ w₁ r * b₁ = prodAt w₀ w₁ r := by
            rw [← mul_add, hb_sum, mul_one]
          simp only [ΔH, η]
          linarith
        · obtain ⟨hL, hR⟩ := hsqrt_ne r hrs
          rw [hL, hR, ite_eq_right hrs, add_zero, hP₀L, hP₀R, prodAt_update_ne_mul _ _ hrs,
            prodAt_update_ne_mul _ _ hrs]
          have h1 : P₀ * a₀ + P₀ * a₁ = P₀ := by rw [← mul_add, ha_sum, mul_one]
          have h2 : prodAt w₀ w₁ r * a₀ + prodAt w₀ w₁ r * a₁ = prodAt w₀ w₁ r := by
            rw [← mul_add, ha_sum, mul_one]
          have h3 : Real.sqrt (P₀ * prodAt w₀ w₁ r) * a₀ +
              Real.sqrt (P₀ * prodAt w₀ w₁ r) * a₁ = Real.sqrt (P₀ * prodAt w₀ w₁ r) := by
            rw [← mul_add, ha_sum, mul_one]
          linarith
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ s, ite_eq_left (Finset.mem_univ s)]
    have htree_split :
        treeH (NIHProtocol.speak s send p₀ p₁) w₀ w₁ ν₀ ν₁ =
          ΔH + treeH p₀ w₀L w₁L ν₀L ν₁L + treeH p₁ w₀R w₁R ν₀R ν₁R := by
      classical
      unfold treeH
      rw [add_assoc, ← Finset.sum_add_distrib]
      have hterm (r : Fin k) :
          Real.sqrt (P₀ * prodAt w₀ w₁ r) *
              (1 - bhattacharyya ((NIHProtocol.speak s send p₀ p₁).leafDist ν₀)
                ((NIHProtocol.speak s send p₀ p₁).leafDist (Function.update ν₀ r (ν₁ r)))) =
            (if r = s then ΔH else 0) +
              (Real.sqrt (prodW w₀L * prodAt w₀L w₁L r) *
                  (1 - bhattacharyya (p₀.leafDist ν₀L)
                    (p₀.leafDist (Function.update ν₀L r (ν₁L r)))) +
                Real.sqrt (prodW w₀R * prodAt w₀R w₁R r) *
                  (1 - bhattacharyya (p₁.leafDist ν₀R)
                    (p₁.leafDist (Function.update ν₀R r (ν₁R r))))) := by
        rw [bhattacharyya_leafDist_speak s send p₀ p₁ ν₀ (Function.update ν₀ r (ν₁ r))]
        by_cases hrs : r = s
        · obtain ⟨hL, hR⟩ := hsqrt_self r hrs
          rw [hL, hR, ite_eq_left hrs]
          subst hrs
          simp only [Function.update_self]
          have huL : Function.update (Function.update ν₀ r (ν₁ r)) r (condBool (ν₁ r) send false) =
              Function.update ν₀L r (ν₁L r) := by
            simp only [ν₀L, ν₁L, Function.update_idem, Function.update_self]
          have huR : Function.update (Function.update ν₀ r (ν₁ r)) r (condBool (ν₁ r) send true) =
              Function.update ν₀R r (ν₁R r) := by
            simp only [ν₀R, ν₁R, Function.update_idem, Function.update_self]
          rw [huL, huR]
          simp only [ΔH, η, a₀, a₁, b₀, b₁, ν₀L, ν₀R]
          ring
        · obtain ⟨hL, hR⟩ := hsqrt_ne r hrs
          rw [hL, hR, ite_eq_right hrs, zero_add, Function.update_of_ne (Ne.symm hrs)]
          have huL : Function.update (Function.update ν₀ r (ν₁ r)) s (condBool (ν₀ s) send false) =
              Function.update ν₀L r (ν₁L r) := by
            simp only [ν₀L, ν₁L, Function.update_of_ne hrs, Function.update_comm hrs]
          have huR : Function.update (Function.update ν₀ r (ν₁ r)) s (condBool (ν₀ s) send true) =
              Function.update ν₀R r (ν₁R r) := by
            simp only [ν₀R, ν₁R, Function.update_of_ne hrs, Function.update_comm hrs]
          rw [huL, huR, Real.sqrt_mul_self ha₀, Real.sqrt_mul_self ha₁]
          have hsum_bc :
              Real.sqrt (P₀ * prodAt w₀ w₁ r) *
                  (1 - (a₀ * bhattacharyya (p₀.leafDist ν₀L)
                      (p₀.leafDist (Function.update ν₀L r (ν₁L r))) +
                    a₁ * bhattacharyya (p₁.leafDist ν₀R)
                      (p₁.leafDist (Function.update ν₀R r (ν₁R r))))) =
                Real.sqrt (P₀ * prodAt w₀ w₁ r) * a₀ *
                  (1 - bhattacharyya (p₀.leafDist ν₀L)
                    (p₀.leafDist (Function.update ν₀L r (ν₁L r)))) +
                Real.sqrt (P₀ * prodAt w₀ w₁ r) * a₁ *
                  (1 - bhattacharyya (p₁.leafDist ν₀R)
                    (p₁.leafDist (Function.update ν₀R r (ν₁R r)))) := by
            have h1 : a₀ + a₁ = 1 := ha_sum
            calc
              _ = Real.sqrt (P₀ * prodAt w₀ w₁ r) *
                    (a₀ + a₁ - (a₀ * bhattacharyya (p₀.leafDist ν₀L)
                        (p₀.leafDist (Function.update ν₀L r (ν₁L r))) +
                      a₁ * bhattacharyya (p₁.leafDist ν₀R)
                        (p₁.leafDist (Function.update ν₀R r (ν₁R r))))) := by rw [h1]
              _ = _ := by ring
          exact hsum_bc
      change (∑ r : Fin k, Real.sqrt (P₀ * prodAt w₀ w₁ r) *
          (1 - bhattacharyya ((NIHProtocol.speak s send p₀ p₁).leafDist ν₀)
            ((NIHProtocol.speak s send p₀ p₁).leafDist (Function.update ν₀ r (ν₁ r))))) = _
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ s, ite_eq_left (Finset.mem_univ s)]
    -- Compare one-step increment: `√(P₀ P₁) ≤ 2 M * √(P₀ * P_s)` since `¬S1` and `¬S2`.
    have hPs_ge : P₀ < 4 * prodAt w₀ w₁ s := by
      classical
      have hs_lt : w₀ s < 4 * w₁ s := hS2 s
      have hrest_pos : 0 < ∏ j ∈ Finset.univ.erase s, w₀ j := by
        have hmul : w₀ s * ∏ j ∈ Finset.univ.erase s, w₀ j = P₀ :=
          Finset.mul_prod_erase Finset.univ w₀ (Finset.mem_univ s)
        have hnn : 0 ≤ ∏ j ∈ Finset.univ.erase s, w₀ j := Finset.prod_nonneg fun j _ ↦ h₀ j
        rcases eq_or_lt_of_le hnn with h0' | hpos'
        · rw [← h0', mul_zero] at hmul; linarith only [hmul, hP₀_pos]
        · exact hpos'
      unfold prodAt prodW
      change ∏ j, w₀ j < 4 * ∏ j, Function.update w₀ s (w₁ s) j
      rw [← Finset.mul_prod_erase Finset.univ (Function.update w₀ s (w₁ s)) (Finset.mem_univ s),
        ← Finset.mul_prod_erase Finset.univ w₀ (Finset.mem_univ s), Function.update_self]
      have hrest : ∏ j ∈ Finset.univ.erase s, Function.update w₀ s (w₁ s) j =
          ∏ j ∈ Finset.univ.erase s, w₀ j :=
        Finset.prod_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [hrest, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hs_lt hrest_pos
    have hcoeff : Real.sqrt (P₀ * P₁) ≤ 2 * M * Real.sqrt (P₀ * prodAt w₀ w₁ s) := by
      have h1 : P₀ * P₁ ≤ (2 * M) ^ 2 * (P₀ * prodAt w₀ w₁ s) := by
        calc P₀ * P₁ ≤ P₀ * (M ^ 2 * P₀) := mul_le_mul_of_nonneg_left hS1.le hP₀
          _ = M ^ 2 * P₀ * P₀ := by ring
          _ ≤ M ^ 2 * P₀ * (4 * prodAt w₀ w₁ s) :=
              mul_le_mul_of_nonneg_left hPs_ge.le (mul_nonneg (sq_nonneg M) hP₀)
          _ = (2 * M) ^ 2 * (P₀ * prodAt w₀ w₁ s) := by ring
      have h2 : (Real.sqrt (P₀ * P₁)) ^ 2 ≤ (2 * M * Real.sqrt (P₀ * prodAt w₀ w₁ s)) ^ 2 := by
        rw [Real.sq_sqrt (mul_nonneg hP₀ hP₁), mul_pow,
          Real.sq_sqrt (mul_nonneg hP₀ (prodAt_nonneg h₀ h₁ s))]
        exact h1
      have h2Mnn : 0 ≤ 2 * M * Real.sqrt (P₀ * prodAt w₀ w₁ s) :=
        mul_nonneg (by linarith only [hM]) (Real.sqrt_nonneg _)
      nlinarith only [h2, h2Mnn, Real.sqrt_nonneg (P₀ * P₁)]
    have hstep_le : Real.sqrt (P₀ * P₁) * η ≤ 2 * M * ΔH := by
      simpa [ΔH, mul_assoc] using mul_le_mul_of_nonneg_right hcoeff hη_nn
    rw [hroot_01]
    have hcomb : prodW w₁L / M + prodW w₁R / M = P₁ / M := by rw [← add_div, hP₁_sum]
    have hn_mul : 8 * M * nodeH w₀L w₁L + 8 * M * nodeH w₀R w₁R =
        8 * M * nodeH w₀ w₁ + 8 * M * ΔH := by rw [← mul_add, hnode_split]; ring
    have ht_mul : 10 * M * treeH (.speak s send p₀ p₁) w₀ w₁ ν₀ ν₁ =
        10 * M * ΔH + 10 * M * treeH p₀ w₀L w₁L ν₀L ν₁L + 10 * M * treeH p₁ w₀R w₁R ν₀R ν₁R := by
      rw [htree_split]; ring
    linarith only [ih₀, ih₁, hn_mul, ht_mul, hstep_le, hcomb]

/-- **Stopping-time Hellinger bound (parameterized form)**: for any `M ≥ 1` and any deterministic
`k`-party NIH protocol `p` with independent input distributions `ν₀, ν₁`,
`hellingerSq μ_0 μ_1 ≤ 1 / M + 10 * M * ∑ j, hellingerSq μ_0 μ_j`. -/
theorem hellingerSq_all_le_inv_add_sum (p : NIHProtocol X Z) (ν₀ ν₁ : ∀ j : Fin k, PMF (X j))
    {M : ℝ} (hM : 1 ≤ M) :
    hellingerSq (p.leafDist ν₀) (p.leafDist ν₁) ≤
      1 / M + 10 * M * ∑ j : Fin k, hellingerSq (p.leafDist ν₀)
        (p.leafDist (Function.update ν₀ j (ν₁ j))) := by
  have h := stopping_hellinger_aux M hM p (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) ν₀ ν₁
  have hP0 : prodW (fun _ : Fin k ↦ (1 : ℝ)) = 1 := by simp [prodW]
  have hPat (r : Fin k) : prodAt (fun _ : Fin k ↦ (1 : ℝ)) (fun _ ↦ 1) r = 1 := by
    simp [prodAt, prodW]
  have hnode : nodeH (fun _ : Fin k ↦ (1 : ℝ)) (fun _ ↦ 1) = 0 := by
    simp [nodeH, hP0, hPat]
  have htree : treeH p (fun _ : Fin k ↦ 1) (fun _ ↦ 1) ν₀ ν₁ =
      ∑ r : Fin k, hellingerSq (p.leafDist ν₀) (p.leafDist (Function.update ν₀ r (ν₁ r))) := by
    simp [treeH, hP0, hPat, hellingerSq_eq_one_sub_bhattacharyya]
  simpa [hP0, hnode, htree, hellingerSq_eq_one_sub_bhattacharyya] using h

/-- **Product-input transcript Hellinger inequality** (a tool for multi-party `AND` lower
bounds): for any deterministic `k`-party NIH protocol `p` and two families of product marginals
`ν₀, ν₁`, `(hellingerSq μ_0 μ_1)^2 / 40 ≤ ∑ j, hellingerSq μ_0 μ_j`. -/
theorem sq_hellingerSq_div_forty_le_sum_hellingerSq (p : NIHProtocol X Z)
    (ν₀ ν₁ : ∀ j : Fin k, PMF (X j)) :
    hellingerSq (p.leafDist ν₀) (p.leafDist ν₁) ^ 2 / 40 ≤
      ∑ j : Fin k, hellingerSq (p.leafDist ν₀) (p.leafDist (Function.update ν₀ j (ν₁ j))) := by
  set h := hellingerSq (p.leafDist ν₀) (p.leafDist ν₁)
  set S := ∑ j : Fin k, hellingerSq (p.leafDist ν₀) (p.leafDist (Function.update ν₀ j (ν₁ j)))
  have hh0 : 0 ≤ h := hellingerSq_nonneg _ _
  have hh1 : h ≤ 1 := hellingerSq_le_one _ _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ hellingerSq_nonneg _ _
  rcases eq_or_lt_of_le hh0 with h0 | hpos
  · rw [← h0]; simpa using hS0
  have hM : 1 ≤ 2 / h := by
    rw [le_div_iff₀ hpos]; linarith
  have hbound := hellingerSq_all_le_inv_add_sum p ν₀ ν₁ hM
  have hinv : 1 / (2 / h) = h / 2 := by field_simp [hpos.ne']
  rw [hinv] at hbound
  have hhalf : h / 2 ≤ 10 * (2 / h) * S := by linarith
  have hmul := mul_le_mul_of_nonneg_left hhalf hpos.le
  have hlhs : h * (h / 2) = h ^ 2 / 2 := by ring
  have hrhs : h * (10 * (2 / h) * S) = 20 * S := by field_simp [hpos.ne']; ring
  linarith

/-- **Product-input transcript Jensen–Shannon inequality** (a tool for multi-party `AND` lower
bounds): combining `sq_hellingerSq_div_forty_le_sum_hellingerSq` with
`half_hellingerSq_le_jensenShannon` gives
`(hellingerSq μ_0 μ_1)^2 / 80 ≤ ∑ j, jensenShannon μ_0 μ_j`. -/
theorem sq_hellingerSq_div_eighty_le_sum_jensenShannon (p : NIHProtocol X Z)
    (ν₀ ν₁ : ∀ j : Fin k, PMF (X j)) :
    hellingerSq (p.leafDist ν₀) (p.leafDist ν₁) ^ 2 / 80 ≤
      ∑ j : Fin k, jensenShannon (p.leafDist ν₀) (p.leafDist (Function.update ν₀ j (ν₁ j))) := by
  have h1 := sq_hellingerSq_div_forty_le_sum_hellingerSq p ν₀ ν₁
  have h2 : (∑ j : Fin k, hellingerSq (p.leafDist ν₀)
        (p.leafDist (Function.update ν₀ j (ν₁ j)))) / 2 ≤
      ∑ j : Fin k, jensenShannon (p.leafDist ν₀) (p.leafDist (Function.update ν₀ j (ν₁ j))) := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun j _ ↦ half_hellingerSq_le_jensenShannon _ _
  linarith

end MultiPartyHellinger


end Cslib.Communication.NIH
