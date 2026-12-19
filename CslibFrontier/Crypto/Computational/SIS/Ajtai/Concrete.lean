/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant.GenericAttacks
public import CslibFrontier.Crypto.Computational.SIS.Ajtai
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Boundary Attacks and Refutations for SIS and Ajtai Hashing

Provides concrete `Game` wrappers (`sisFixedGame`, `sisConcreteGame`, `ajtaiWordCollisionGame`),
computable boundary attacks (`qBasisFixedSolver`, `qBasisSolver`, `compressingAjtaiCollider`),
and unconditional lower bounds (`succProbability = 1`) refuting `Game.SuccWithin` (for arbitrary
admissible `(Within, ε)` and security parameter `κ`) and asymptotic `SIS`:

* **Trivial norm regime (`q ≤ β`, `0 < m`)**: the deterministic solver returning `q · e₀` is a
  valid short kernel vector for every matrix, yields `succProbability = 1` in both fixed-dimension
  `sisFixedGame` and family `sisConcreteGame`, is uniform strict PPT when `P.m` and `P.q` are
  computable in polynomial time (`isPPT_qBasisSolver`), and refutes asymptotic `SIS P` whenever
  `0 < P.m κ ∧ P.q κ ≤ P.β κ` holds infinitely often (`not_sis_of_q_le_beta`).
* **Compressing pigeonhole regime (`q ^ n < 2 ^ m`)**: `compressingAjtaiCollider` performs a
  computable brute-force search over all `2 ^ P.m κ` length-`P.m κ` bitstrings (`BitString.enumList`
  and `collidingPairList?`). By the pigeonhole principle on `{0, 1}^m → ℤ_q^n`, it succeeds in
  `ajtaiWordCollisionGame` with probability `1`, refuting `Game.SuccWithin` for any `(Within, ε)`
  admitting this exponential-time search (such as unbounded adversaries) with `ε κ r < 1`. It is
  not claimed to be polynomial time.

## Main definitions

* `Cslib.Crypto.sisFixedGame`, `Cslib.Crypto.sisConcreteGame`,
  `Cslib.Crypto.ajtaiWordCollisionGame`: concrete `Game` wrappers for fixed SIS, family SIS, and
  family Ajtai word collisions.
* `Cslib.Crypto.qBasisVec`, `Cslib.Crypto.qBasisFixedSolver`, `Cslib.Crypto.qBasisSolver`:
  deterministic `q · e₀` SIS solver for the `q ≤ β` regime.
* `Cslib.Crypto.compressingAjtaiCollider`: computable exponential-time brute-force collision finder
  for compressing Ajtai parameters (`q ^ n < 2 ^ m`).

## Main results

* `Cslib.Crypto.isSolution_qBasisVec`: shared correctness lemma for `q · e₀` in the `q ≤ β`
  regime.
* `Cslib.Crypto.succProbability_sisFixedGame_qBasisFixedSolver`,
  `Cslib.Crypto.not_sisFixed_succWithin_of_q_le_beta`: fixed-dimension `q ≤ β` probability-`1` law
  and `Game.SuccWithin` refutation.
* `Cslib.Crypto.succProbability_sisConcreteGame_qBasisSolver`,
  `Cslib.Crypto.not_sisConcreteGame_succWithin_of_q_le_beta`,
  `Cslib.Crypto.isPPT_qBasisSolver`, `Cslib.Crypto.not_sis_of_q_le_beta`: family-level `q ≤ β`
  concrete and asymptotic `¬ SIS P` refutations.
* `Cslib.Crypto.succProbability_ajtaiWordCollisionGame_compressing`,
  `Cslib.Crypto.not_ajtaiWordCollision_succWithin_of_compressing`: compressing Ajtai probability-`1`
  collision law and `Game.SuccWithin` refutation.

## References

* [M. Ajtai, *Generating Hard Instances of Lattice Problems*][Ajtai1996]
* [O. Goldreich, S. Goldwasser, S. Halevi, *Collision-Free Hashing from Lattice
  Problems*][GoldreichGoldwasserHalevi1996]
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped _root_.Matrix NNReal

/-! ### Concrete games and explicit boundary solvers -/

section GamesAndSolvers

/-- Fixed-dimension SIS experiment packaged as a `Game`. -/
@[expose] noncomputable def sisFixedGame (q n m β : ℕ) [NeZero q]
    (S : Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ)) (_ : ℕ) : Game :=
  ProbComp.eval (sisExperiment q β S)

/-- Family-indexed SIS experiment packaged as a `Game` at security parameter `κ`. -/
@[expose] noncomputable def sisConcreteGame (P : SISParams) (S : P.Solver) (κ : ℕ) : Game :=
  sisFixedGame (P.q κ) (P.n κ) (P.m κ) (P.β κ) (S κ) κ

/-- Parameter-family Ajtai word collision experiment `collisionGameFor` at security parameter
`κ`. -/
@[expose] noncomputable def ajtaiWordCollisionGame (P : SISParams)
    (F : CollisionFinderFor P.Input) (κ : ℕ) : Game :=
  collisionGameFor (ajtaiSetup P) (ajtaiWordHash P)
    (fun _ d s => s.length == P.m d.secParam) F κ

/-- The first standard basis vector scaled by `q`, namely `q · e₀ ∈ ℤ^m`. -/
@[expose] def qBasisVec (q m : ℕ) : Fin m → ℤ :=
  fun i => if i.val = 0 then (q : ℤ) else 0

/-- Deterministic SIS solver returning `q · e₀` on every fixed-dimension matrix. -/
@[expose] def qBasisFixedSolver (q : ℕ) {n : ℕ} (m : ℕ) :
    Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ) :=
  fun _ => pure (qBasisVec q m)

/-- Family-indexed deterministic `q · e₀` SIS solver. -/
@[expose] def qBasisSolver (P : SISParams) : P.Solver :=
  fun κ => qBasisFixedSolver (P.q κ) (P.m κ)

/-- **Compressing Ajtai pigeonhole lemma**: whenever `q ^ n < 2 ^ m`, every `n × m` matrix over
`ZMod q` admits two distinct length-`m` bitstrings with the same `ajtaiHash`. -/
theorem exists_compressing_ajtaiWordCollision {q n m : ℕ} [NeZero q]
    (A : Matrix (Fin n) (Fin m) (ZMod q)) (hqn : q ^ n < 2 ^ m) :
    ∃ p : List Bool × List Bool, p.1.length = m ∧ p.2.length = m ∧ p.1 ≠ p.2 ∧
      ajtaiHash A (binaryVec m p.1) = ajtaiHash A (binaryVec m p.2) := by
  have hcard : Fintype.card (Fin n → ZMod q) < Fintype.card (Fin m → Bool) := by
    simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_bool] using hqn
  obtain ⟨v₁, v₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun v : Fin m → Bool => ajtaiHash A fun i => if v i then 1 else 0) hcard
  refine ⟨(List.ofFn v₁, List.ofFn v₂), by simp, by simp, ?_, ?_⟩
  · intro hlist
    apply hne
    ext i
    simpa using congrArg (fun l => l.getD i.val false) hlist
  · have hbin : ∀ v : Fin m → Bool,
        binaryVec m (List.ofFn v) = fun i => if v i then 1 else 0 := fun v => funext fun i => by
      simp only [binaryVec, BitString.ofList, List.getD, List.getElem?_ofFn, i.isLt, dite_true,
        Option.getD_some]
      cases v i <;> rfl
    rw [hbin v₁, hbin v₂]
    exact heq

/-- Computable brute-force collision finder for `ajtaiWordHash`: enumerates all
`2 ^ (P.m x.secParam)` bitstrings of length `P.m x.secParam` (`BitString.enumList`) and returns the
first colliding pair under `ajtaiWordHash P x` via `collidingPairList?`, or `([], [])` if none
exists. This is an exponential-time search and is not claimed to be polynomial time. -/
@[expose] def compressingAjtaiCollider (P : SISParams) :
    CollisionFinderFor P.Input :=
  fun _ x =>
    pure <|
      (collidingPairList? (ajtaiWordHash P x) (BitString.enumList (P.m x.secParam))).getD ([], [])

end GamesAndSolvers

/-! ### `q ≤ β` boundary attacks and asymptotic `¬ SIS P` converse -/

section QLeBeta

/-- Whenever `0 < m` and `q ≤ β`, `q · e₀` is a valid `ℓ_∞`-SIS solution for every matrix `A`. -/
theorem isSolution_qBasisVec {q n m β : ℕ} [NeZero q] (hm : 0 < m) (hqβ : q ≤ β)
    (A : Matrix (Fin n) (Fin m) (ZMod q)) : SIS.IsSolution A β (qBasisVec q m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    have h0 := congrFun hzero ⟨0, hm⟩
    exact NeZero.ne q (by simpa [qBasisVec] using Int.natCast_eq_zero.mp h0)
  · intro i
    dsimp only [qBasisVec]
    split_ifs
    · rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hqβ
    · simp
  · ext i
    simp [Matrix.mulVec, dotProduct, qBasisVec]

/-- Whenever `0 < m` and `q ≤ β`, `qBasisFixedSolver q m` succeeds in `sisFixedGame q n m β` with
probability `1` at every security parameter `κ`. -/
theorem succProbability_sisFixedGame_qBasisFixedSolver {q n m β : ℕ} [NeZero q]
    (hm : 0 < m) (hqβ : q ≤ β) (κ : ℕ) :
    Game.succProbability (sisFixedGame q n m β (qBasisFixedSolver q m) κ) = 1 := by
  rw [sisFixedGame, sisExperiment]
  simp only [qBasisFixedSolver, ProbComp.eval_bind, ProbComp.eval_pure]
  exact Game.succProbability_bind_eq_of_support _ fun A _ =>
    Game.succProbability_eq_one_iff.mpr (by simp [isSolution_qBasisVec hm hqβ A])

/-- Unconditional fixed-dimension `q ≤ β` refutation: for any `(Within, ε)` admitting
`qBasisFixedSolver q m` at `(κ, r)` with `ε κ r < 1`, `Game.SuccWithin` fails. -/
theorem not_sisFixed_succWithin_of_q_le_beta {q n m β : ℕ} [NeZero q] {Resource : Type*}
    {Within : ℕ → Resource → (Matrix (Fin n) (Fin m) (ZMod q) → ProbComp (Fin m → ℤ)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource) (hm : 0 < m) (hqβ : q ≤ β)
    (hadmit : Within κ r (qBasisFixedSolver q m)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (sisFixedGame q n m β) Within ε := by
  intro h
  have hle := h κ r (qBasisFixedSolver q m) hadmit
  rw [succProbability_sisFixedGame_qBasisFixedSolver hm hqβ κ] at hle
  exact not_lt_of_ge hle hε

/-- Whenever `0 < P.m κ` and `P.q κ ≤ P.β κ`, `qBasisSolver P` succeeds in `sisConcreteGame P`
with probability `1` at `κ`. -/
theorem succProbability_sisConcreteGame_qBasisSolver (P : SISParams) (κ : ℕ)
    (hm : 0 < P.m κ) (hqβ : P.q κ ≤ P.β κ) :
    Game.succProbability (sisConcreteGame P (qBasisSolver P) κ) = 1 :=
  succProbability_sisFixedGame_qBasisFixedSolver hm hqβ κ

/-- Unconditional family `q ≤ β` refutation: for any `κ`, `r`, and `(Within, ε)` admitting
`qBasisSolver P` with `ε κ r < 1`, `Game.SuccWithin (sisConcreteGame P) Within ε` fails. -/
theorem not_sisConcreteGame_succWithin_of_q_le_beta (P : SISParams) {Resource : Type*}
    {Within : ℕ → Resource → P.Solver → Prop} {ε : ℕ → Resource → ℝ≥0}
    (κ : ℕ) (r : Resource) (hm : 0 < P.m κ) (hqβ : P.q κ ≤ P.β κ)
    (hadmit : Within κ r (qBasisSolver P)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (sisConcreteGame P) Within ε := by
  intro h
  have hle := h κ r (qBasisSolver P) hadmit
  rw [succProbability_sisConcreteGame_qBasisSolver P κ hm hqβ] at hle
  exact not_lt_of_ge hle hε

/-- `qBasisSolver P` is uniform strict PPT whenever `P.m` is computable in unary polynomial time
and `P.q` is computable in binary polynomial time from the unary security parameter. -/
theorem isPPT_qBasisSolver (P : SISParams)
    (hm : ComputableInPolyTime P.m encUnary encUnary)
    (hq : ComputableInPolyTime P.q encUnary encNat) :
    (qBasisSolver P).IsPPT := by
  have _ := SISParams.computableInPolyTime_secParam (P := P)
  have hlist : ComputableInPolyTime
      (fun x : P.Input => (List.range (P.m x.secParam)).map fun i =>
        if i == 0 then (P.q x.secParam : ℤ) else 0)
      P.encInput (encList encIntBin) := by
    realize_ppt
  have hcomp : ComputableInPolyTime
      (fun x : P.Input => SIS.encodeVec (qBasisVec (P.q x.secParam) (P.m x.secParam)))
      P.encInput encBits := by
    convert hlist.encoding_comp using 1
    funext x
    refine congrArg (encList encIntBin) (List.ext_getElem (by simp) fun _ _ _ => ?_)
    simp [qBasisVec]
  simpa [SISParams.Solver.IsPPT, qBasisSolver, qBasisFixedSolver] using hcomp.isPPTOn

/-- **Asymptotic `q ≤ β` converse (`¬ SIS P`)**: whenever `P.m` (in unary) and `P.q` (in binary)
are computable in polynomial time from `κ` and `0 < P.m κ ∧ P.q κ ≤ P.β κ` holds for infinitely
many `κ`, `SIS P` fails. -/
theorem not_sis_of_q_le_beta (P : SISParams)
    (hm : ComputableInPolyTime P.m encUnary encUnary)
    (hq : ComputableInPolyTime P.q encUnary encNat)
    (hfreq : ∃ᶠ κ in Filter.atTop, 0 < P.m κ ∧ P.q κ ≤ P.β κ) :
    ¬ SIS P := by
  intro hSIS
  have hev : ∀ᶠ κ in Filter.atTop,
      Game.succProbability (ProbComp.eval (sisExperiment (P.q κ) (P.β κ) (qBasisSolver P κ))) <
        1 := by
    simpa using (hSIS (qBasisSolver P) (isPPT_qBasisSolver P hm hq) 0).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1))
  obtain ⟨κ, ⟨hmκ, hqβ⟩, hlt1⟩ := (hfreq.and_eventually hev).exists
  have h1 :
      Game.succProbability (ProbComp.eval (sisExperiment (P.q κ) (P.β κ) (qBasisSolver P κ))) =
        1 :=
    succProbability_sisConcreteGame_qBasisSolver P κ hmκ hqβ
  rw [h1] at hlt1
  exact lt_irrefl 1 hlt1

end QLeBeta

/-! ### Compressing Ajtai collision boundary (`q ^ n < 2 ^ m`) -/

section CompressingAjtai

/-- Whenever `P.q κ ^ P.n κ < 2 ^ P.m κ`, the brute-force collider `compressingAjtaiCollider P`
finds a valid length-`P.m κ` word collision in `ajtaiWordCollisionGame P` with probability `1`. -/
theorem succProbability_ajtaiWordCollisionGame_compressing (P : SISParams) (κ : ℕ)
    (hqn : P.q κ ^ P.n κ < 2 ^ P.m κ) :
    Game.succProbability (ajtaiWordCollisionGame P (compressingAjtaiCollider P) κ) = 1 := by
  rw [ajtaiWordCollisionGame, collisionGameFor, Game.withSetup, ajtaiSetup]
  simp only [collisionExperiment, compressingAjtaiCollider, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_map, Function.comp_def]
  refine Game.succProbability_bind_eq_of_support _ fun A _ =>
    Game.succProbability_eq_one_iff.mpr ?_
  obtain ⟨⟨w₁, w₂⟩, hw₁, hw₂, hne, hhash⟩ := exists_compressing_ajtaiWordCollision A hqn
  have hsome :
      (collidingPairList? (ajtaiWordHash P ⟨κ, A⟩) (BitString.enumList (P.m κ))).isSome :=
    isSome_collidingPairList?_iff.mpr
      ⟨w₁, BitString.mem_enumList.mpr hw₁, w₂, BitString.mem_enumList.mpr hw₂, hne, hhash⟩
  obtain ⟨⟨a, b⟩, hab⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨ha, hb, hab_ne, hab_hash⟩ := collidingPairList?_eq_some hab
  have hcol : isCollisionFor (ajtaiWordHash P) (fun _ d s => s.length == P.m d.secParam) κ
      ⟨κ, A⟩ a b = true := by
    rw [isCollisionFor_eq_true_iff]
    exact ⟨beq_iff_eq.mpr (BitString.mem_enumList.mp ha),
      beq_iff_eq.mpr (BitString.mem_enumList.mp hb), hab_ne, hab_hash⟩
  simp [hab, hcol]

/-- Brute-force compressing pigeonhole refutation for `ajtaiWordCollisionGame`: whenever
`P.q κ ^ P.n κ < 2 ^ P.m κ`, any `(Within, ε)` admitting the exponential-time search
`compressingAjtaiCollider P` at `(κ, r)` (for instance, unbounded adversaries) with `ε κ r < 1`
refutes `Game.SuccWithin`. -/
theorem not_ajtaiWordCollision_succWithin_of_compressing (P : SISParams) {Resource : Type*}
    {Within : ℕ → Resource → CollisionFinderFor P.Input → Prop} {ε : ℕ → Resource → ℝ≥0}
    (κ : ℕ) (r : Resource) (hqn : P.q κ ^ P.n κ < 2 ^ P.m κ)
    (hadmit : Within κ r (compressingAjtaiCollider P)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (ajtaiWordCollisionGame P) Within ε := by
  intro h
  have hle := h κ r (compressingAjtaiCollider P) hadmit
  rw [succProbability_ajtaiWordCollisionGame_compressing P κ hqn] at hle
  exact not_lt_of_ge hle hε

end CompressingAjtai

end Cslib.Crypto
