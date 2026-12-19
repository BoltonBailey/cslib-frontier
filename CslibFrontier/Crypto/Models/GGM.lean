/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.GenericGroup.Relabel
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Models.AGM
import CslibFrontier.Crypto.Computational.GenericGroup.LinearGame
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.TotalDegree
import CslibFrontier.Tactic.UniformRelabel

/-!
# Generic Group Model (GGM) DDH Lower Bounds and AGM Bridge

Extends the generic-group formalization in `CslibFrontier/Crypto/Computational/GenericGroup/`
(`Basic`, `LinearGame`) with:

1. **Decisional Diffie–Hellman in the GGM (`ggmDdhRealGame`, `ggmDdhRandomGame`,
   `advantage_ggmDdh_le_choose`, `advantage_ggmDdh_le`, `le_of_half_le_advantage_ggmDdh`,
   `indistinguishableWithError_ggmDdh`):** proves the generic-group DDH lower bound
   `3 * C(3T + 4, 2) / q ≤ 3 * (3T + 4)² / (2q)` via the general distribution-comparison bound
   `Cslib.Crypto.GenericGroup.advantage_distGame_le` and bivariate degree-2 Schwartz–Zippel
   (`MvPolynomial.card_filter_eval_eq_zero_mul_card_le`), in the generic-group framework of
   [BonehShoup2023], Section 16.3 (original formalization in this library's `GenericGroup` setting).
2. **Structural GGM-to-AGM bridge (`runGroupOracle`, `IsTrackedGGMProg`, `compileGGMToAGM`,
   `map_fst_compileGGMToAGM_eq_runGroupOracle`,
   `isValidAlgebraicRep_of_mem_support_compileGGMToAGM`,
   `exists_some_isValidAlgebraicRep_of_mem_support_compileGGMToAGM`):** compiles any
   `ProbOracleComp (GroupOracleSpec q G) G` running against `GenericGroup.groupAnswer q g` into a
   stateful representation-tracking execution with the exact same output distribution. Whenever the
   compiler returns `(z, some coeffs)`, `coeffs` is a valid `AGM.IsValidAlgebraicRep` of `z` over
   `g :: rest`; under the unrandomized `groupAnswer q g` oracle, an untracked program that emits an
   unqueried group element yields `(z, none)`, whereas every *tracked* program
   (`IsTrackedGGMProg g {x | x ∈ g :: rest} prog`) whose `.op` operands and returned output come
   from the initial basis or prior oracle replies is guaranteed to yield `(z, some coeffs)` (never
   `none`) with a valid representation (motivated by [FuchsbauerKiltzLoss2018]; original
   formalization).

## Main definitions

* `Cslib.Crypto.Models.GGM.ggmDdhRealGame`, `Cslib.Crypto.Models.GGM.ggmDdhRandomGame`:
  generic-group Decisional Diffie–Hellman real and random games.
* `Cslib.Crypto.Models.GGM.runGroupOracle`, `Cslib.Crypto.Models.GGM.IsTrackedGGMProg`,
  `Cslib.Crypto.Models.GGM.compileGGMToAGM`: concrete group-oracle evaluator, inductive tracked
  generic-group program predicate, and online GGM-to-AGM linear representation compiler.

## Main results

* `Cslib.Crypto.Models.GGM.advantage_ggmDdh_le_choose`,
  `Cslib.Crypto.Models.GGM.advantage_ggmDdh_le`,
  `Cslib.Crypto.Models.GGM.le_of_half_le_advantage_ggmDdh`,
  `Cslib.Crypto.Models.GGM.indistinguishableWithError_ggmDdh`: sharp binomial, rounded quadratic,
  half-advantage order bound, and family `Game.IndistinguishableWithError` bound for GGM DDH.
* `Cslib.Crypto.Models.GGM.map_fst_compileGGMToAGM_eq_runGroupOracle`,
  `Cslib.Crypto.Models.GGM.isValidAlgebraicRep_of_mem_support_compileGGMToAGM`,
  `Cslib.Crypto.Models.GGM.exists_some_isValidAlgebraicRep_of_mem_support_compileGGMToAGM`:
  distributional equivalence, soundness, and tracked-program completeness of GGM-to-AGM compilation.

## References

* Generic-group model framework: [D. Boneh, V. Shoup, *A Graduate Course in Applied
  Cryptography*][BonehShoup2023], Section 16.3, p. 693.
* Background motivation for the GGM-to-AGM bridge (primary PDF not locally inspected for section
  locators): [G. Fuchsbauer, E. Kiltz, and J. Loss, *The Algebraic Group Model and its
  Applications*][FuchsbauerKiltzLoss2018], IACR ePrint 2017/620.
-/

public section

namespace Cslib.Crypto.Models.GGM

open Cslib Cslib.Crypto Cslib.Crypto.GenericGroup Cslib.Crypto.Models.AGM
open Cslib.Probability OracleComp
open scoped BigOperators ENNReal NNReal

/-! ### Decisional Diffie–Hellman (DDH) in the Generic Group Model -/

section DDH

variable {q : ℕ} {S : Type}

/-- The real-world DDH game in the generic group model: draws a uniform injective labeling `L` and
uniform `a, b : ZMod q`, gives `(L 1, L a, L b, L (a * b))` to the distinguisher `A`, runs it
against `answer L`, and returns its Boolean decision. -/
@[expose] noncomputable def ggmDdhRealGame [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (A : S → S → S → S → ProbOracleComp (GroupOracleSpec q S) Bool) : Game := do
  let L ← PMF.uniformOfFintype (ZMod q ↪ S)
  let a ← PMF.uniformOfFintype (ZMod q)
  let b ← PMF.uniformOfFintype (ZMod q)
  GenericGroup.runLabeled L (A (L 1) (L a) (L b) (L (a * b)))

/-- The random-world DDH game in the generic group model: draws a uniform injective labeling `L`
and independent uniform `a, b, c : ZMod q`, gives `(L 1, L a, L b, L c)` to the distinguisher `A`,
runs it against `answer L`, and returns its Boolean decision. -/
@[expose] noncomputable def ggmDdhRandomGame [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (A : S → S → S → S → ProbOracleComp (GroupOracleSpec q S) Bool) : Game := do
  let L ← PMF.uniformOfFintype (ZMod q ↪ S)
  let a ← PMF.uniformOfFintype (ZMod q)
  let b ← PMF.uniformOfFintype (ZMod q)
  let c ← PMF.uniformOfFintype (ZMod q)
  GenericGroup.runLabeled L (A (L 1) (L a) (L b) (L c))

private noncomputable def ddhRealLaw [NeZero q] : PMF (Fin 3 → ZMod q) :=
  (PMF.uniformOfFintype (Fin 2 → ZMod q)).map fun u => ![u 0, u 1, u 0 * u 1]

private noncomputable def ddhRandomLaw [NeZero q] : PMF (Fin 3 → ZMod q) :=
  PMF.uniformOfFintype (Fin 3 → ZMod q)

private theorem ggmDdhRealGame_eq_distGame [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (A : S → S → S → S → ProbOracleComp (GroupOracleSpec q S) Bool) :
    ggmDdhRealGame A =
      GenericGroup.distGame ddhRealLaw fun g u => A g (u 0) (u 1) (u 2) := by
  unfold ggmDdhRealGame GenericGroup.distGame ddhRealLaw
  simp only [PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  refine congrArg (PMF.bind _) (funext fun L => ?_)
  relabel_uniform (piFinTwoEquiv fun _ => ZMod q).symm

private theorem ggmDdhRandomGame_eq_distGame [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (A : S → S → S → S → ProbOracleComp (GroupOracleSpec q S) Bool) :
    ggmDdhRandomGame A =
      GenericGroup.distGame ddhRandomLaw fun g u => A g (u 0) (u 1) (u 2) := by
  unfold ggmDdhRandomGame GenericGroup.distGame ddhRandomLaw
  simp only [PMF.monad_bind_eq_bind]
  refine congrArg (PMF.bind _) (funext fun L => ?_)
  relabel_uniform (⟨fun t => ![t.1, t.2.1, t.2.2], fun u => (u 0, u 1, u 2),
    fun ⟨_, _, _⟩ => rfl, fun u => funext fun i => by fin_cases i <;> rfl⟩ :
    (ZMod q × ZMod q × ZMod q) ≃ (Fin 3 → ZMod q))

private theorem ddhRealLaw_collision_le [NeZero q] (hq : q.Prime)
    {K K' : (Fin 3 → ZMod q) × ZMod q} (hK : K ≠ K') :
    Game.succProbability (ddhRealLaw.bind fun x =>
      PMF.pure (decide (∑ i : Fin 3, K.1 i * x i + K.2 = ∑ i : Fin 3, K'.1 i * x i + K'.2))) ≤
      2 / (q : ℝ≥0) := by
  have : Fact q.Prime := ⟨hq⟩
  let d₀ := K.1 0 - K'.1 0
  let d₁ := K.1 1 - K'.1 1
  let d₂ := K.1 2 - K'.1 2
  let d₃ := K.2 - K'.2
  let p : MvPolynomial (Fin 2) (ZMod q) :=
    MvPolynomial.C d₀ * MvPolynomial.X 0 + MvPolynomial.C d₁ * MvPolynomial.X 1 +
      MvPolynomial.C d₂ * (MvPolynomial.X 0 * MvPolynomial.X 1) + MvPolynomial.C d₃
  have hp_ne : p ≠ 0 := fun h0 => hK <| by
    have he (u : Fin 2 → ZMod q) : MvPolynomial.eval u p = 0 := by rw [h0, map_zero]
    have h3 : d₃ = 0 := by simpa [p] using he ![0, 0]
    have h0' : d₀ = 0 := by simpa [p, h3] using he ![1, 0]
    have h1 : d₁ = 0 := by simpa [p, h3] using he ![0, 1]
    have h2 : d₂ = 0 := by simpa [p, h3, h0', h1] using he ![1, 1]
    exact Prod.ext (funext fun i => sub_eq_zero.mp (by fin_cases i <;> assumption))
      (sub_eq_zero.mp h3)
  have hdeg : p.totalDegree ≤ 2 := by total_degree
  have hcard : (Finset.univ.filter fun u : Fin 2 → ZMod q => MvPolynomial.eval u p = 0).card ≤
      2 * q := by
    have hsz := MvPolynomial.card_filter_eval_eq_zero_mul_card_le hp_ne hdeg
    rw [ZMod.card, sq] at hsz
    exact Nat.le_of_mul_le_mul_right (by simpa [mul_assoc] using hsz) hq.pos
  have hle : (ddhRealLaw.bind fun x => PMF.pure (decide
      (∑ i : Fin 3, K.1 i * x i + K.2 = ∑ i : Fin 3, K'.1 i * x i + K'.2))) true ≤
      (2 : ℝ≥0∞) / q := by
    unfold ddhRealLaw
    rw [PMF.bind_map, Function.comp_def, PMF.bind_pure_decide_apply_true,
      PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fun, Fintype.card_fin, ZMod.card, sq]
    have heq : (Finset.univ.filter fun u : Fin 2 → ZMod q =>
        ∑ i : Fin 3, K.1 i * (![u 0, u 1, u 0 * u 1] : Fin 3 → ZMod q) i + K.2 =
          ∑ i : Fin 3, K'.1 i * (![u 0, u 1, u 0 * u 1] : Fin 3 → ZMod q) i + K'.2) =
        Finset.univ.filter fun u : Fin 2 → ZMod q => MvPolynomial.eval u p = 0 := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, p, map_add, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X, d₀, d₁, d₂, d₃]
      exact ⟨fun hu => by linear_combination hu, fun hu => by linear_combination hu⟩
    simp only [Set.mem_ofPred_eq]
    rw [heq]
    have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) zero_le).trans_eq ?_
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      ENNReal.mul_inv (Or.inl hq0) (Or.inl (ENNReal.natCast_ne_top q)), mul_assoc,
      ← mul_assoc (q : ℝ≥0∞), ENNReal.mul_inv_cancel hq0 (ENNReal.natCast_ne_top q), one_mul,
      div_eq_mul_inv]
  ennreal_to_nnreal [Game.succProbability] using hle

/-- **Generic-group DDH lower bound, sharp binomial form**: for prime `q` and any distinguisher `A`
making at most `T` group oracle queries on every path,
`Game.advantage (ggmDdhRealGame A) (ggmDdhRandomGame A) ≤ 3 * (3T + 4).choose 2 / q`. -/
theorem advantage_ggmDdh_le_choose [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (hq : q.Prime) {T : ℕ}
    {A : S → S → S → S → ProbOracleComp (GroupOracleSpec q S) Bool}
    (hA : ∀ g u v w, (A g u v w).IsQueryBounded T) :
    Game.advantage (ggmDdhRealGame A) (ggmDdhRandomGame A) ≤
      (3 * ((3 * T + 4).choose 2 : ℕ) : ℝ≥0) / q := by
  rw [ggmDdhRealGame_eq_distGame, ggmDdhRandomGame_eq_distGame]
  have h := GenericGroup.advantage_distGame_le
    (A := fun g u => A g (u 0) (u 1) (u 2)) (fun g u => hA g (u 0) (u 1) (u 2))
    (fun _ _ hne => ddhRealLaw_collision_le hq hne)
    (fun _ _ hne => GenericGroup.succProbability_uniform_linearForm_eq_le hq hne)
  refine h.trans_eq ?_
  rw [Fintype.card_fin, ← add_div, show (2 : ℝ≥0) + 1 = 3 by norm_num]
  ring

/-- **Generic-group DDH lower bound, quadratic form**: for prime `q` and any `T`-query
distinguisher `A`, `Game.advantage (ggmDdhRealGame A) (ggmDdhRandomGame A) ≤ 3 * (3T + 4)² / (2q)`.
-/
theorem advantage_ggmDdh_le [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (hq : q.Prime) {T : ℕ}
    {A : S → S → S → S → ProbOracleComp (GroupOracleSpec q S) Bool}
    (hA : ∀ g u v w, (A g u v w).IsQueryBounded T) :
    Game.advantage (ggmDdhRealGame A) (ggmDdhRandomGame A) ≤
      3 * (3 * T + 4 : ℝ≥0) ^ 2 / (2 * q) := by
  refine (advantage_ggmDdh_le_choose hq hA).trans ?_
  have h := Nat.choose_le_pow_div (α := ℝ≥0) 2 (3 * T + 4)
  rw [Nat.factorial_two] at h
  push_cast at h ⊢
  calc 3 * ((3 * T + 4).choose 2 : ℝ≥0) / q
      ≤ 3 * ((3 * T + 4 : ℝ≥0) ^ 2 / 2) / q := by gcongr
    _ = 3 * (3 * T + 4 : ℝ≥0) ^ 2 / (2 * q) := by
        rw [mul_div_assoc, div_div, mul_comm (2 : ℝ≥0) (q : ℝ≥0)]
        ring

/-- **DDH half-advantage order bound**: achieving GGM DDH advantage at least `1 / 2` in `T` queries
requires `q ≤ 3 * (3T + 4)²`. -/
theorem le_of_half_le_advantage_ggmDdh [NeZero q] [Fintype S] [Nonempty (ZMod q ↪ S)]
    (hq : q.Prime) {T : ℕ}
    {A : S → S → S → S → ProbOracleComp (GroupOracleSpec q S) Bool}
    (hA : ∀ g u v w, (A g u v w).IsQueryBounded T)
    (h : 1 / 2 ≤ Game.advantage (ggmDdhRealGame A) (ggmDdhRandomGame A)) :
    q ≤ 3 * (3 * T + 4) ^ 2 := by
  have hpos : (0 : ℝ≥0) < 2 * q := mul_pos two_pos (Nat.cast_pos.mpr hq.pos)
  have h' := (le_div_iff₀ hpos).mp (h.trans (advantage_ggmDdh_le hq hA))
  have h'' : ((1 / 2 * (2 * q) : ℝ≥0) : ℝ) ≤ ((3 * (3 * T + 4 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) := h'
  exact_mod_cast (by cast_linarith : (q : ℝ) ≤ (3 * (3 * T + 4) ^ 2 : ℕ))

/-- Family-indexed `Game.IndistinguishableWithError` packaging of the generic-group DDH lower
bound for query schedule `T : ℕ → ℕ`. -/
theorem indistinguishableWithError_ggmDdh (q : ℕ → ℕ) (S : ℕ → Type)
    [∀ n, NeZero (q n)] [∀ n, Fintype (S n)] [∀ n, Nonempty (ZMod (q n) ↪ S n)]
    (hq : ∀ n, (q n).Prime) (T : ℕ → ℕ) :
    Game.IndistinguishableWithError
      (fun (A : ∀ n, S n → S n → S n → S n → ProbOracleComp (GroupOracleSpec (q n) (S n)) Bool)
          n => ggmDdhRealGame (A n))
      (fun A n => ggmDdhRandomGame (A n))
      (fun A => ∀ n g u v w, (A n g u v w).IsQueryBounded (T n))
      (fun n => (3 * ((3 * T n + 4).choose 2 : ℕ) : ℝ≥0) / q n) :=
  fun _ hA n => advantage_ggmDdh_le_choose (hq n) (hA n)

end DDH

/-! ### Structural bridge: GGM query transcripts to AGM linear representations -/

section GGMToAGMBridge

variable {q : ℕ}

private def linCombVec (κ₁ : ZMod q) (v₁ : List (ZMod q)) (κ₂ : ZMod q)
    (v₂ : List (ZMod q)) : List (ZMod q) :=
  List.zipWith (fun a b => κ₁ * a + κ₂ * b) v₁ v₂

private def unitBasisVec (q len idx : ℕ) : List (ZMod q) :=
  (List.range len).map fun i => if i = idx then (1 : ZMod q) else 0

private def initRepTable {G : Type} (basis : List G) : List (G × List (ZMod q)) :=
  (List.range basis.length).zipWith (fun i x => (x, unitBasisVec q basis.length i)) basis

private def IsValidRepTable {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    (basis : List G) (tab : List (G × List (ZMod q))) : Prop :=
  ∀ p ∈ tab, AGM.IsValidAlgebraicRep p.2 basis p.1

private theorem isValidAlgebraicRep_linCombVec {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    {basis : List G} {v₁ v₂ : List (ZMod q)} {elem₁ elem₂ : G}
    (h₁ : AGM.IsValidAlgebraicRep v₁ basis elem₁) (h₂ : AGM.IsValidAlgebraicRep v₂ basis elem₂)
    (κ₁ κ₂ : ZMod q) :
    AGM.IsValidAlgebraicRep (linCombVec κ₁ v₁ κ₂ v₂) basis (κ₁ • elem₁ + κ₂ • elem₂) := by
  refine ⟨by simp [linCombVec, h₁.1, h₂.1], ?_⟩
  have hcomb : linCombVec κ₁ v₁ κ₂ v₂ =
      List.zipWith (· + ·) (v₁.map (κ₁ * ·)) (v₂.map (κ₂ * ·)) := by
    apply List.ext_getElem (by simp [linCombVec])
    intro i hi _
    simp only [linCombVec, List.length_zipWith] at hi
    simp [linCombVec]
  rw [hcomb, AGM.evalLinearRep_add (by simp [h₁.1, h₂.1]), AGM.evalLinearRep_smul,
    AGM.evalLinearRep_smul, h₁.2, h₂.2]

private theorem isValidRepTable_initRepTable {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    (basis : List G) :
    IsValidRepTable (q := q) basis (initRepTable basis) := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  simp only [initRepTable, List.length_zipWith, List.length_range, min_self] at hi
  simp only [initRepTable, List.getElem_zipWith, List.getElem_range]
  refine ⟨by simp [unitBasisVec], ?_⟩
  have hzip : List.zipWith (· • ·) (unitBasisVec q basis.length i) basis =
      List.ofFn fun j : Fin basis.length =>
        (if j.val = i then (1 : ZMod q) else 0) • basis[j.val] := by
    apply List.ext_getElem (by simp [unitBasisVec])
    intro k hk _
    simp [unitBasisVec]
  rw [AGM.evalLinearRep, hzip, List.sum_ofFn,
    Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => by simp [Fin.ext_iff.not.mp hj]) (by simp)]
  simp

private theorem lookup_initRepTable_isSome {G : Type} [DecidableEq G] (basis : List G)
    {x : G} (hx : x ∈ basis) :
    ((initRepTable (q := q) basis).lookup x).isSome := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [Option.isSome_iff_ne_none, ne_eq, List.lookup_eq_none_iff]
  intro hall
  have hmem : (basis[i], unitBasisVec q basis.length i) ∈ initRepTable (q := q) basis := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [initRepTable, hi], by simp [initRepTable]⟩
  simpa using hall _ hmem

/-- Evaluate a `ProbOracleComp (GroupOracleSpec q G)` against the concrete group oracle
`GenericGroup.groupAnswer q g`. -/
@[expose] noncomputable def runGroupOracle {G α : Type} [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (prog : ProbOracleComp (GroupOracleSpec q G) α) : PMF α :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun query =>
      PMF.pure (GenericGroup.groupAnswer q g query))
    prog

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α]
    {a : α} {b : β} {l : List (α × β)} (h : l.lookup a = some b) : (a, b) ∈ l := by
  obtain ⟨before, after, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  simp

private noncomputable def agmTrackStep {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (g : G) (rest : List G) :
    (query : GroupQuery q G) →
      StateT (List (G × List (ZMod q))) PMF (GroupOracleSpec q G query)
  | .label β => fun tab =>
      PMF.pure (β • g, (β • g, β :: List.replicate rest.length 0) :: tab)
  | .op ℓ₁ ℓ₂ κ₁ κ₂ => fun tab =>
      let res := κ₁ • ℓ₁ + κ₂ • ℓ₂
      let tab' :=
        match tab.lookup ℓ₁, tab.lookup ℓ₂ with
        | some v₁, some v₂ => (res, linCombVec κ₁ v₁ κ₂ v₂) :: tab
        | _, _ => tab
      PMF.pure (some res, tab')

private noncomputable def agmTrackHandler {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (g : G) (rest : List G) :
    (i : ℕ ⊕ GroupQuery q G) →
      StateT (List (G × List (ZMod q))) PMF (probOracleSpec (GroupOracleSpec q G) i) :=
  OracleComp.sumHandler
    (fun i s => (ProbComp.unifOracle i).map fun r => (r, s))
    (agmTrackStep g rest)

private theorem evalLinearRep_replicate_zero {G : Type} [AddCommGroup G] [Module (ZMod q) G] :
    ∀ (bs : List G), AGM.evalLinearRep (List.replicate bs.length (0 : ZMod q)) bs = 0
  | [] => by simp
  | _ :: bs => by simp [List.replicate_succ, evalLinearRep_replicate_zero bs]

private theorem isValidRepTable_agmTrackStep {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (g : G) (rest : List G) (query : GroupQuery q G)
    {tab tab' : List (G × List (ZMod q))} (htab : IsValidRepTable (g :: rest) tab)
    {res : GroupOracleSpec q G query}
    (hmem : (res, tab') ∈ (agmTrackStep g rest query tab).support) :
    IsValidRepTable (g :: rest) tab' := by
  cases query with
  | label β =>
    simp only [agmTrackStep, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨-, rfl⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨by simp, by simp [evalLinearRep_replicate_zero]⟩
    · exact htab p hp'
  | op ℓ₁ ℓ₂ κ₁ κ₂ =>
    simp only [agmTrackStep, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨-, rfl⟩
    cases h₁ : tab.lookup ℓ₁ with
    | none => exact htab
    | some v₁ =>
      cases h₂ : tab.lookup ℓ₂ with
      | none => exact htab
      | some v₂ =>
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact isValidAlgebraicRep_linCombVec
            (htab (ℓ₁, v₁) (mem_of_lookup_eq_some h₁))
            (htab (ℓ₂, v₂) (mem_of_lookup_eq_some h₂)) κ₁ κ₂
        · exact htab p hp'

/-- Inductive characterization of a *tracked* generic-group program starting from a set `known` of
previously received group elements (relative to generator `g`):
- returning `z` requires `z ∈ known`;
- drawing uniform randomness keeps `known` unchanged across all branches;
- a `.label β` query adds `β • g` to `known` for the continuation;
- a `.op ℓ₁ ℓ₂ κ₁ κ₂` query applies only to already-known operands `ℓ₁, ℓ₂ ∈ known` and adds
  `κ₁ • ℓ₁ + κ₂ • ℓ₂` to `known` for the continuation. -/
inductive IsTrackedGGMProg {G : Type} [AddCommGroup G] [Module (ZMod q) G] (g : G) :
    Set G → ProbOracleComp (GroupOracleSpec q G) G → Prop
  | pure {known : Set G} {z : G} (hz : z ∈ known) :
      IsTrackedGGMProg g known (pure z)
  | unif {known : Set G} {n : ℕ}
      {cont : Fin (n + 1) → ProbOracleComp (GroupOracleSpec q G) G}
      (hcont : ∀ r, IsTrackedGGMProg g known (cont r)) :
      IsTrackedGGMProg g known (OracleComp.query (Sum.inl n) >>= cont)
  | label {known : Set G} {β : ZMod q}
      {cont : G → ProbOracleComp (GroupOracleSpec q G) G}
      (hcont : IsTrackedGGMProg g (insert (β • g) known) (cont (β • g))) :
      IsTrackedGGMProg g known (ProbOracleComp.query (.label β) >>= cont)
  | op {known : Set G} {ℓ₁ ℓ₂ : G} {κ₁ κ₂ : ZMod q}
      (h₁ : ℓ₁ ∈ known) (h₂ : ℓ₂ ∈ known)
      {cont : Option G → ProbOracleComp (GroupOracleSpec q G) G}
      (hcont : IsTrackedGGMProg g (insert (κ₁ • ℓ₁ + κ₂ • ℓ₂) known)
        (cont (some (κ₁ • ℓ₁ + κ₂ • ℓ₂)))) :
      IsTrackedGGMProg g known (ProbOracleComp.query (.op ℓ₁ ℓ₂ κ₁ κ₂) >>= cont)

/-- Online GGM-to-AGM compiler: executes `prog` against the concrete group oracle `groupAnswer q g`
while tracking AGM linear representations over `g :: rest`, returning its output group element `z`
together with `some coeffs` if `z` was recorded in the tracked table (or `none` if `prog` returned
an untracked/unqueried group element). -/
noncomputable def compileGGMToAGM {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (g : G) (rest : List G)
    (prog : ProbOracleComp (GroupOracleSpec q G) G) : PMF (G × Option (List (ZMod q))) :=
  ((OracleComp.interpret (agmTrackHandler g rest) prog).run
    (initRepTable (g :: rest))).map fun r => (r.1, r.2.lookup r.1)

/-- **Distributional equivalence of GGM-to-AGM compilation**: forgetting the extracted
representation from `compileGGMToAGM g rest prog` yields the exact distribution of
`runGroupOracle g prog`. -/
theorem map_fst_compileGGMToAGM_eq_runGroupOracle {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (g : G) (rest : List G)
    (prog : ProbOracleComp (GroupOracleSpec q G) G) :
    (compileGGMToAGM g rest prog).map Prod.fst = runGroupOracle g prog := by
  unfold compileGGMToAGM runGroupOracle
  let oracle := OracleComp.sumHandler ProbComp.unifOracle
    fun query => PMF.pure (GenericGroup.groupAnswer q g query)
  have hmap := OracleComp.run_interpret_map_state (agmTrackHandler g rest)
    (fun i () => (fun a => (a, ())) <$> oracle i) (fun _ => ())
    (fun i s => by
      cases i with
      | inl c =>
        simp [oracle, agmTrackHandler, OracleComp.sumHandler, PMF.monad_map_eq_map, PMF.map_comp,
          Function.comp_def]
      | inr query =>
        cases query <;>
          simp [oracle, agmTrackHandler, OracleComp.sumHandler, agmTrackStep,
            GenericGroup.groupAnswer, PMF.monad_map_eq_map])
    prog (initRepTable (g :: rest))
  have hstateless := OracleComp.run_interpret_stateless (State := Unit) oracle prog ()
  have hboth := congrArg (PMF.map Prod.fst) (hmap.trans hstateless)
  have hid : ((fun a => (a, ())) <$> OracleComp.interpret oracle prog).map Prod.fst =
      OracleComp.interpret oracle prog := by
    rw [PMF.monad_map_eq_map, PMF.map_comp]
    exact PMF.map_id _
  simpa [oracle, PMF.map_comp, Function.comp_def] using hboth.trans hid

/-- **Soundness of GGM-to-AGM compilation**: whenever `compileGGMToAGM g rest prog` outputs
`(z, some coeffs)` in its support, `coeffs` is a valid AGM linear representation of `z` over
`g :: rest`. (Because `compileGGMToAGM` runs against the unrandomized `groupAnswer q g`, an
untracked program that returns an unqueried group element yields `(z, none)`; see
`exists_some_isValidAlgebraicRep_of_mem_support_compileGGMToAGM` for completeness on tracked
programs.) -/
theorem isValidAlgebraicRep_of_mem_support_compileGGMToAGM {G : Type} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] (g : G) (rest : List G)
    (prog : ProbOracleComp (GroupOracleSpec q G) G) {z : G} {coeffs : List (ZMod q)}
    (hmem : (z, some coeffs) ∈ (compileGGMToAGM g rest prog).support) :
    AGM.IsValidAlgebraicRep coeffs (g :: rest) z := by
  unfold compileGGMToAGM at hmem
  rw [PMF.mem_support_map_iff] at hmem
  obtain ⟨⟨z', tab⟩, hrun, heq⟩ := hmem
  rcases Prod.mk.inj heq with ⟨rfl, hlook⟩
  have hpres : ∀ i s, IsValidRepTable (q := q) (g :: rest) s →
      ∀ a s', (a, s') ∈ (agmTrackHandler g rest i s).support →
        IsValidRepTable (q := q) (g :: rest) s' := by
    intro i s hs a s' hsupp
    cases i with
    | inl c =>
      simp only [agmTrackHandler, OracleComp.sumHandler, PMF.mem_support_map_iff] at hsupp
      obtain ⟨r, -, hr⟩ := hsupp
      exact (Prod.mk.inj hr).2 ▸ hs
    | inr query =>
      exact isValidRepTable_agmTrackStep g rest query hs hsupp
  have htab := OracleComp.run_interpret_invariant _ (IsValidRepTable (g :: rest)) hpres prog
    (initRepTable (g :: rest)) (isValidRepTable_initRepTable (g :: rest)) z' tab hrun
  exact htab (z', coeffs) (mem_of_lookup_eq_some hlook)

private theorem lookup_isSome_of_isTrackedGGMProg {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] (g : G) (rest : List G) {known : Set G}
    {prog : ProbOracleComp (GroupOracleSpec q G) G} (htrack : IsTrackedGGMProg g known prog)
    {tab : List (G × List (ZMod q))} (hcov : ∀ x ∈ known, (tab.lookup x).isSome)
    {z : G} {tab' : List (G × List (ZMod q))}
    (hmem : (z, tab') ∈ ((OracleComp.interpret (agmTrackHandler g rest) prog).run tab).support) :
    (tab'.lookup z).isSome := by
  induction htrack generalizing tab with
  | pure hz =>
    simp only [OracleComp.run_interpret_pure] at hmem
    supp_cases hmem
    exact hcov _ hz
  | unif _ ih =>
    simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query, agmTrackHandler,
      OracleComp.sumHandler] at hmem
    supp_cases hmem with ⟨_, ⟨r, -, rfl⟩, hcont⟩
    exact ih r hcov hcont
  | @label _ β _ _ ih =>
    simp only [ProbOracleComp.query, OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      agmTrackHandler, OracleComp.sumHandler, agmTrackStep] at hmem
    supp_cases hmem
    refine ih (fun x hx => ?_) hmem
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · simp
    · by_cases hxq : x = β • g
      · simp [hxq]
      · simpa only [List.lookup, beq_eq_false_iff_ne.mpr hxq] using hcov x hx'
  | @op _ ℓ₁ ℓ₂ κ₁ κ₂ h₁ h₂ _ _ ih =>
    obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.mp (hcov _ h₁)
    obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.mp (hcov _ h₂)
    simp only [ProbOracleComp.query, OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      agmTrackHandler, OracleComp.sumHandler, agmTrackStep, hv₁, hv₂] at hmem
    supp_cases hmem
    refine ih (fun x hx => ?_) hmem
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · simp
    · by_cases hxq : x = κ₁ • ℓ₁ + κ₂ • ℓ₂
      · simp [hxq]
      · simpa only [List.lookup, beq_eq_false_iff_ne.mpr hxq] using hcov x hx'

/-- **Completeness and soundness of GGM-to-AGM compilation**: for every tracked generic-group
program `prog` starting from the initial basis `g :: rest`, every outcome `(z, rep)` in the
support of `compileGGMToAGM g rest prog` succeeds with `rep = some coeffs` (never `none`), where
`coeffs` is a valid AGM linear representation of `z` over `g :: rest`. -/
theorem exists_some_isValidAlgebraicRep_of_mem_support_compileGGMToAGM {G : Type} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] (g : G) (rest : List G)
    {prog : ProbOracleComp (GroupOracleSpec q G) G}
    (htrack : IsTrackedGGMProg g {x | x ∈ g :: rest} prog)
    {z : G} {rep : Option (List (ZMod q))}
    (hmem : (z, rep) ∈ (compileGGMToAGM g rest prog).support) :
    ∃ coeffs, rep = some coeffs ∧ AGM.IsValidAlgebraicRep coeffs (g :: rest) z := by
  have hsome : rep.isSome := by
    unfold compileGGMToAGM at hmem
    rw [PMF.mem_support_map_iff] at hmem
    obtain ⟨⟨z', tab⟩, hrun, heq⟩ := hmem
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact lookup_isSome_of_isTrackedGGMProg g rest htrack
      (fun x hx => lookup_initRepTable_isSome (g :: rest) hx) hrun
  obtain ⟨coeffs, rfl⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨coeffs, rfl, isValidAlgebraicRep_of_mem_support_compileGGMToAGM g rest prog hmem⟩

private example :
    let prog : ProbOracleComp (GroupOracleSpec 11 (ZMod 11)) (ZMod 11) := do
      let r ← ProbOracleComp.query (spec := GroupOracleSpec 11 (ZMod 11)) (.op 4 7 2 3)
      pure (r.getD 0)
    ((7 : ZMod 11), some [(0 : ZMod 11), 2, 3]) ∈
      (compileGGMToAGM (q := 11) (1 : ZMod 11) [4, 7] prog).support ∧
    ((5 : ZMod 11), none) ∈
      (compileGGMToAGM (q := 11) (1 : ZMod 11) [4, 7] (pure (5 : ZMod 11))).support := by
  constructor
  · unfold compileGGMToAGM
    rw [PMF.mem_support_map_iff]
    refine ⟨((7 : ZMod 11),
      ((7 : ZMod 11), [(0 : ZMod 11), 2, 3]) :: initRepTable (q := 11) [(1 : ZMod 11), 4, 7]),
      ?_, by decide⟩
    simp only [ProbOracleComp.query, OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      OracleComp.run_interpret_pure, agmTrackHandler, OracleComp.sumHandler, agmTrackStep,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.mem_support_pure_iff]
    decide
  · unfold compileGGMToAGM
    rw [PMF.mem_support_map_iff]
    exact ⟨((5 : ZMod 11), initRepTable (q := 11) [(1 : ZMod 11), 4, 7]),
      by simp, by decide⟩

end GGMToAGMBridge

end Cslib.Crypto.Models.GGM
