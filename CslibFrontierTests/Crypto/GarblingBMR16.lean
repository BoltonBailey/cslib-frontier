/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Primitives.Garbling.BMR16.CCR
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PolyTime

/-! # BMR16 garbling of mixed-modulus circuits: checked instances

Clients of the BMR16 API under module encapsulation, with ordinary imports. A two-gate circuit
with a projection `ℤ₂ → ℤ₃` followed by an addition modulo `3`, evaluated by computation; the
number of ciphertexts of a projection gate; correctness, simulator correctness, legality of the
reduction and the reduction identity instantiated with injective tweaks; the mixed-modulus CCR
games on an adversary that makes no query, which has advantage `0`; and a legal one-query adversary
with advantage `1 / 2` against the constant zero hash.

Word-level checks (`BMR16.Word`): admissibility, plaintext and garbled evaluation of the
three-gate circuit `wordCrossMulC` (projection, addition, multiplication) and the projection
`wordProj3To2C` from `ℤ₃` to `ℤ₂` with its `2` non-zero ciphertext rows, rejected challenges, and
instances of word-level correctness and polynomial-time evaluation. A trace test checks that the
reduction of the typed projection `proj3To2C` asks its queries under one tweak. Nonvacuity of the
asymptotic `MixedModulusCCR` assumption is checked by `not_mixedModulusCCR_constEmpty`. -/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.GarblingBMR16

open Cslib Cslib.Crypto Cslib.Crypto.Garbling Cslib.Crypto.Garbling.MixedModulus
  Cslib.Crypto.Garbling.BMR16

/-- Two sorts, of moduli `2` and `3`. -/
def μ : Fin 2 → ℕ := ![2, 3]

instance (i : Fin 2) : NeZero (μ i) := ⟨by fin_cases i <;> simp [μ]⟩

/-- One key coordinate per label. -/
def ℓ : Fin 2 → ℕ := fun _ => 1

/-- `y = x₀ + x₁ mod 3` for `x₀ ∈ ℤ₂` and `x₁ ∈ ℤ₃`: a projection `ℤ₂ → ℤ₃` lifts `x₀`, then an
addition modulo `3`. -/
def crossC : MixedModulusCircuit μ (Projection μ) [0, 1] [1] :=
  .proj (i := 0) (j := 1) .here (fun x => (x.val : ZMod (μ 1))) <|
    .add [.here, .there (.there .here)] <|
      .output (Env.cons .here PUnit.unit)

/-- The input `(x₀, x₁)`. -/
def input (x₀ : ZMod (μ 0)) (x₁ : ZMod (μ 1)) : Env (Residue μ) [0, 1] :=
  Env.cons x₀ (Env.cons x₁ PUnit.unit)

/-- The output `y`. -/
def output (y : ZMod (μ 1)) : Env (Residue μ) [1] := Env.cons y PUnit.unit

-- The circuit adds its inputs modulo `3`.
example : crossC.eval (input 1 1) = output 2 := rfl

example : crossC.eval (input 1 2) = output 0 := rfl

example : crossC.eval (input 0 2) = output 2 := rfl

example : crossC.size = 2 := rfl

-- The garbled tables of the circuit: one label of sort `1` per non-zero colour of the projection's
-- input in `ℤ₂`, so `2 - 1 = 1` ciphertext; the addition gate has none.
example : Tables ℓ crossC = (({c : ZMod (μ 0) // c ≠ 0} → Label μ ℓ 1) × PUnit) := rfl

example : Fintype.card {c : ZMod (μ 0) // c ≠ 0} = 1 := by decide

/-- A toy tweakable hash. It is not correlation robust; it only makes the statements concrete. -/
def toyH : MixedModulusHash (Fin 2) μ ℓ := fun t _ W j =>
  (fun _ => ((W.2.val + t.val : ℕ) : ZMod (μ j)), ((2 * W.2.val + t.val + 1 : ℕ) : ZMod (μ j)))

/-- Gate `k` has tweak `k mod 2`. -/
def tw (k : ℕ) : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by decide)⟩

theorem tw_injOn : Set.InjOn tw (Set.Iio crossC.size) := by
  intro a ha b hb h
  change a < 2 at ha
  change b < 2 at hb
  have h' := congrArg Fin.val h
  simp only [tw, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
  exact h'

-- Correctness, for every offset and zero labels.
example (δ : ∀ i, Fin (ℓ i) → ZMod (μ i)) (E : Env (Label μ ℓ) [0, 1])
    (x : Env (Residue μ) [0, 1]) :
    (Garbled.ofKeys toyH tw δ crossC E).run toyH tw x = crossC.eval x :=
  Garbled.run_ofKeys toyH tw δ crossC E x

-- Simulated views decode to the requested output.
example (y : Env (Residue μ) [1]) (A : Env (Label μ ℓ) [0, 1]) (R : Tables ℓ crossC) :
    (simulateWith toyH tw crossC y A R).run toyH tw = y :=
  View.run_simulateWith toyH tw crossC y A R

-- The reduction is a legal mixed-modulus CCR adversary.
example (x : Env (Residue μ) [0, 1]) (D : View ℓ crossC → ProbComp Bool) :
    (reduction toyH tw crossC x D).IsLegal :=
  reduction_isLegal toyH tw crossC x D tw_injOn

-- The reduction identity applies to the circuit with injective tweaks, for every distinguisher;
-- with the toy hash the right side is not small.
example (x : Env (Residue μ) [0, 1]) (D : View ℓ crossC → ProbComp Bool) :
    Game.advantage (realGame toyH tw crossC x D) (simGame toyH tw crossC x D) =
      Game.advantage (ccrRealGame toyH (reduction toyH tw crossC x D))
        (ccrIdealGame (reduction toyH tw crossC x D)) :=
  advantage_realGame_simGame toyH tw crossC x D tw_injOn

-- An adversary that makes no query is legal and has advantage zero.
example (b : Bool) : CCRAdversary.IsLegal (pure b : CCRAdversary (Fin 2) μ ℓ) := by
  rintro requests b' ⟨rfl, -⟩
  simp [CCRLegal]

example (b : Bool) :
    Game.advantage (ccrRealGame toyH (pure b : CCRAdversary (Fin 2) μ ℓ))
      (ccrIdealGame (pure b : CCRAdversary (Fin 2) μ ℓ)) = 0 := by
  have h₁ : ccrRealGame toyH (pure b : CCRAdversary (Fin 2) μ ℓ) = PMF.pure b := by
    simp only [ccrRealGame, OracleComp.interpret_pure, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_const]
  have h₂ : ccrIdealGame (pure b : CCRAdversary (Fin 2) μ ℓ) = PMF.pure b := by
    simp only [ccrIdealGame, OracleComp.interpret_pure, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_const]
  rw [h₁, h₂, Game.advantage_self]

/-- An adversary asking a query with multiplier `a = 0`. -/
def zeroQuery : CCRAdversary (Fin 2) μ ℓ := do
  let _ ← ProbOracleComp.query (spec := ccrSpec (Fin 2) μ ℓ)
    (0, { source := 0, target := 0, label := 0, a := 0, b := 0 })
  pure true

-- It is not legal.
example : ¬ zeroQuery.IsLegal := fun h =>
  (h [.inr (0, { source := 0, target := 0, label := 0, a := 0, b := 0 })] true
    ⟨0, [], rfl, rfl, rfl⟩).1
    (0, { source := 0, target := 0, label := 0, a := 0, b := 0 }) (by simp) rfl

/-- An adversary that asks two queries differing only in `b` when two private coins differ. -/
def twoCoins : CCRAdversary (Fin 2) μ ℓ := do
  let r₁ ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let r₂ ← ProbOracleComp.sample (ProbComp.unifFin 1)
  if r₁ = r₂ then pure true else do
    let _ ← ProbOracleComp.query (spec := ccrSpec (Fin 2) μ ℓ)
      (0, { source := 0, target := 0, label := 0, a := 1, b := 0 })
    let _ ← ProbOracleComp.query (spec := ccrSpec (Fin 2) μ ℓ)
      (0, { source := 0, target := 0, label := 0, a := 1, b := 1 })
    pure true

-- It is not legal: along the run whose coins differ, two calls with the same coin request get
-- different replies.
example : ¬ twoCoins.IsLegal := by
  intro h
  let q₀ : Fin 2 × CCRInput μ ℓ := (0, { source := 0, target := 0, label := 0, a := 1, b := 0 })
  let q₁ : Fin 2 × CCRInput μ ℓ := (0, { source := 0, target := 0, label := 0, a := 1, b := 1 })
  have hrun : IsRun twoCoins [.inl 1, .inl 1, .inr q₀, .inr q₁] true :=
    ⟨0, _, rfl, 1, _, rfl, 0, _, rfl, 0, _, rfl, rfl, rfl⟩
  have heq := (h _ _ hrun).2 q₀ (by simp) q₁ (by simp) rfl
  revert heq
  decide

-- Computable `DecidableEq` on `CCRInput μ ℓ` across strict `module` opacity (modular equality and
-- distinguishing changes to each of the five fields), plus computable `Fintype.card` on
-- `μ = ![2, 3]` with `![1, 0]` (`(2^2 * 2 + 3^1 * 3) * (2 + 3) = 85`).
example :
    let q : CCRInput μ ℓ := { source := 0, target := 1, label := (fun _ => 1, 0), a := 1, b := 2 }
    q = { source := 0, target := 1, label := (fun _ => 3, 2), a := 3, b := 5 } ∧
      q ≠ { source := 1, target := 1, label := (fun _ => 1, 0), a := 1, b := 2 } ∧
      q ≠ { source := 0, target := 0, label := (fun _ => 1, 0), a := 1, b := 0 } ∧
      q ≠ { q with label := (fun _ => 0, 0) } ∧
      q ≠ { q with a := 0 } ∧
      q ≠ { q with b := 1 } ∧
      Fintype.card (CCRInput μ ![1, 0]) = 85 := by
  decide

/-! ### A legal adversary with advantage `1 / 2` against the zero hash

The real oracle answers `(g, X, a, b)` with `H(g, X + a Δ_i) + b Δ_j`. For the zero hash and
`b = 0` this is `0`, whatever the offsets, while the ideal oracle's answer has a uniform colour. -/

/-- The hash that ignores its tweak and label and returns the zero label. -/
def zeroH : MixedModulusHash (Fin 2) μ ℓ := fun _ _ _ _ => 0

/-- The query `(g, X, a, b) = (0, 0, 1, 0)` from sort `0` to sort `0`. -/
private abbrev colourQuery : Fin 2 × CCRInput μ ℓ :=
  (0, { source := 0, target := 0, label := 0, a := 1, b := 0 })

/-- Ask `colourQuery` once and accept when the colour of the reply is `0`. -/
def colourTest : CCRAdversary (Fin 2) μ ℓ := do
  let reply ← ProbOracleComp.query (spec := ccrSpec (Fin 2) μ ℓ) colourQuery
  pure (decide (reply.2 = 0))

/-- One query with `a = 1` is legal. -/
private theorem colourTest_isLegal : colourTest.IsLegal := by
  rintro requests b ⟨r, rest, rfl, rfl, -⟩
  refine ⟨?_, by simp⟩
  simp only [List.filterMap_cons, Sum.getRight?_inr, List.filterMap_nil, List.mem_singleton,
    forall_eq]
  decide

/-- Against the zero hash the real reply is `0`, so `colourTest` always accepts. -/
private theorem ccrRealGame_zeroH_colourTest :
    ccrRealGame zeroH colourTest = PMF.pure true := by
  simp only [ccrRealGame, ccrOracle, zeroH, zero_add, colourTest, Fin.isValue,
    bind_pure_comp, OracleComp.interpret_map, ProbOracleComp.interpret_query, zero_smul, map_pure,
    Prod.snd_zero, decide_true, ProbComp.eval_map, ProbComp.eval_uniform]
  exact PMF.map_const _ _

/-- The ideal reply is uniform, so its colour is `0` with probability `1 / 2`. -/
private theorem ccrIdealGame_colourTest :
    ccrIdealGame colourTest = Probability.PMF.uniformOfFintype Bool := by
  simp only [ccrIdealGame, colourTest, Fin.isValue, bind_pure_comp, OracleComp.interpret_map,
    ProbOracleComp.interpret_query, map_pure, ProbComp.eval_map, ProbComp.eval_uniform]
  have h0 : (Probability.PMF.uniformOfFintype (Fin 2 → CCRTable μ ℓ)).map (fun f => f 0) =
      Probability.PMF.uniformOfFintype (CCRTable μ ℓ) := by
    rw [← @Probability.PMF.pi_uniformOfFintype (Fin 2) _ (fun _ => CCRTable μ ℓ) _ _
      (fun _ => inferInstance) _]
    exact Probability.PMF.pi_map_eval _ _
  have h1 : (Probability.PMF.uniformOfFintype (CCRTable μ ℓ)).map (fun t => t colourQuery.2) =
      Probability.PMF.uniformOfFintype (Label μ ℓ 0) := by
    rw [← Probability.PMF.pi_uniformOfFintype (α := fun r : CCRInput μ ℓ => Label μ ℓ r.target)]
    exact Probability.PMF.pi_map_eval _ _
  have h2 : (Probability.PMF.uniformOfFintype (ZMod (μ 0))).map (fun c => decide (c = 0)) =
      Probability.PMF.uniformOfFintype Bool :=
    Probability.PMF.uniformOfFintype_map_equiv
      (⟨fun c => decide (c = 0), fun b => if b then 0 else 1, fun c => by revert c; decide,
        fun b => by revert b; decide⟩ : ZMod (μ 0) ≃ Bool)
  rw [show (fun f : Fin 2 → CCRTable μ ℓ => decide ((f 0 colourQuery.2).2 = 0)) =
      (fun c => decide (c = 0)) ∘ Prod.snd ∘ (fun t : CCRTable μ ℓ => t colourQuery.2) ∘
        (fun f => f 0) from rfl, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, h0, h1,
    Probability.PMF.uniformOfFintype_prod_map_snd, h2]

/-- **The zero hash is broken by a legal adversary**: the one-query adversary `colourTest` is legal
and has mixed-modulus CCR advantage `1 / 2` against the zero hash. -/
theorem isLegal_colourTest_and_ccrAdvantage_zeroH :
    colourTest.IsLegal ∧ Game.advantage (ccrRealGame zeroH colourTest) (ccrIdealGame colourTest) =
      2⁻¹ := by
  refine ⟨colourTest_isLegal, ?_⟩
  rw [ccrRealGame_zeroH_colourTest, ccrIdealGame_colourTest, Game.advantage_pure_true_left]
  simp [Game.failProbability, Probability.PMF.uniformOfFintype_apply, ENNReal.toNNReal_ofNat]

/-! ### Word-level BMR16 garbling tests -/

section Word

open Probability Turing.MultiTapeTM

/-- Concrete 3-gate mixed-modulus word circuit `(x₀, x₁) ↦ 2 * ((x₀ mod 3) + x₁) mod 3` for
`x₀ ∈ ℤ₂`, `x₁ ∈ ℤ₃`, exercising `proj` (`kind = 2`), `add` (`kind = 0`), and `mul` (`kind = 1`). -/
def wordCrossMulC : WordBMRCircuit where
  inputSorts := [0, 1]
  gates :=
    [ ⟨2, 1, [], 0, 0, [0, 1]⟩,
      ⟨0, 1, [0, 2], 0, 0, []⟩,
      ⟨1, 0, [], 2, 0, []⟩ ]
  outputs := [0]

theorem wordCrossMulC_admissible_and_eval :
    admissibleBMR 2 [2, 3] ⟨wordCrossMulC, [1, 2]⟩ = true ∧
      evalOutputsWord [2, 3] ⟨wordCrossMulC, [1, 2]⟩ = [0] ∧
      evalOutputsWord [2, 3] ⟨wordCrossMulC, [1, 1]⟩ = [1] ∧
      evalOutputsWord [2, 3] ⟨wordCrossMulC, [0, 2]⟩ = [1] := by
  decide

theorem wordCrossMulC_garble_eval_correct :
    let h := fun (a b : List Bool) => [a.headD false != b.headD false]
    let ms := [2, 3]
    let ks := [1, 1]
    let δs := [[1], [2]]
    let E := [[1, 1], [2, 1]]
    evalGarbledWord h 2 ms ks wordCrossMulC.shape
        (garbleViewFromCoins h 2 ms ks ⟨wordCrossMulC, [1, 2]⟩ δs E) = [0] ∧
      evalGarbledWord h 2 ms ks wordCrossMulC.shape
        (garbleViewFromCoins h 2 ms ks ⟨wordCrossMulC, [1, 1]⟩ δs E) = [1] ∧
      evalGarbledWord h 2 ms ks wordCrossMulC.shape
        (garbleViewFromCoins h 2 ms ks ⟨wordCrossMulC, [0, 2]⟩ δs E) = [1] := by
  decide

theorem wordCrossMulC_negative_boundaries :
    admissibleBMR 2 [2, 3] ⟨wordCrossMulC, [2, 0]⟩ = false ∧
      admissibleBMR 1 [2, 3] ⟨wordCrossMulC, [1, 2]⟩ = false ∧
      (admissibleGates [2, 3] [0, 1]
        [⟨2, 1, [], 0, 0, [0, 1]⟩, ⟨0, 1, [1, 2], 0, 0, []⟩]).1 = false ∧
      admissibleGate [2, 3] [1, 1, 0, 1] ⟨1, 0, [], 3, 0, []⟩ = false ∧
      admissibleGate [2, 3] [0, 1] ⟨2, 1, [], 0, 0, [0]⟩ = false := by
  decide

private def testWordHash : List Bool → List Bool → List Bool := fun a _ => a

private theorem computableInPolyTime_testWordHash :
    ComputableInPolyTime (fun p : List Bool × List Bool => testWordHash p.1 p.2)
      (encProd encBits encBits) encBits := by
  simpa [testWordHash] using ComputableInPolyTime.fst encBits encBits

/-- Concrete 1-gate mixed-modulus word circuit projecting `ℤ₃ → ℤ₂` via `[0, 1, 1]`. -/
def wordProj3To2C : WordBMRCircuit where
  inputSorts := [1]
  gates := [⟨2, 0, [], 0, 0, [0, 1, 1]⟩]
  outputs := [0]

/-- At source residue `0` (and across `[0, 1, 1]`), garbling `wordProj3To2C` produces `2` nonzero
ciphertext rows and `evalGarbledWord` recovers `[0, 1, 1]`. -/
theorem wordProj3To2C_rows_and_eval :
    let h := fun (a _ : List Bool) =>
      let n := a.zipIdx.foldl (fun acc p => acc + if p.1 then p.2 + 1 else 0) 0
      List.replicate 4 (n % 2 == 1) ++ List.replicate 4 ((n / 2) % 2 == 1)
    let ms := [2, 3]
    let ks := [1, 1]
    let δs := [[1], [2]]
    let E := [[2, 1]]
    let v0 := garbleViewFromCoins h 2 ms ks ⟨wordProj3To2C, [0]⟩ δs E
    admissibleBMR 2 ms ⟨wordProj3To2C, [0]⟩ = true ∧
      evalOutputsWord ms ⟨wordProj3To2C, [0]⟩ = [0] ∧
      v0.tables.length = 1 ∧
      (v0.tables.headD []).length = 2 ∧
      (v0.tables.headD []).all (fun row => row != [0, 0]) = true ∧
      evalGarbledWord h 2 ms ks wordProj3To2C.shape v0 = [0] ∧
      evalGarbledWord h 2 ms ks wordProj3To2C.shape
        (garbleViewFromCoins h 2 ms ks ⟨wordProj3To2C, [1]⟩ δs E) = [1] ∧
      evalGarbledWord h 2 ms ks wordProj3To2C.shape
        (garbleViewFromCoins h 2 ms ks ⟨wordProj3To2C, [2]⟩ δs E) = [1] := by
  decide

/-- Single-gate typed circuit projecting `ℤ₃ → ℤ₂` via `[0, 1, 1]`. -/
def proj3To2C : MixedModulusCircuit μ (Projection μ) [1] [0] :=
  .proj (i := 1) (j := 0) .here (fun x : ZMod 3 => if x = 0 then (0 : ZMod 2) else 1) <|
    .output (Env.cons .here PUnit.unit)

private theorem isRun_pure {Q : Type} {spec : OracleSpec Q} {α : Type} (x : α) :
    IsRun (pure x : OracleComp spec α) [] x :=
  ⟨rfl, rfl⟩

private theorem isRun_bind {Q : Type} {spec : OracleSpec Q} {α β : Type}
    {p : OracleComp spec α} {k : α → OracleComp spec β}
    {r₁ r₂ : List Q} {a : α} {b : β}
    (hp : IsRun p r₁ a) (hk : IsRun (k a) r₂ b) :
    IsRun (p >>= k) (r₁ ++ r₂) b := by
  induction p using PFunctor.FreeM.induction generalizing r₁ with
  | pure x =>
    obtain ⟨rfl, rfl⟩ := hp
    exact hk
  | lift_bind q cont ih =>
    obtain ⟨r, rest, rfl, h'⟩ := hp
    exact ⟨r, rest ++ r₂, rfl, ih r h'⟩

private theorem isRun_bind_pure {Q : Type} {spec : OracleSpec Q} {α β : Type}
    {p : OracleComp spec α} {f : α → β} {r : List Q} {a : α} (hp : IsRun p r a) :
    IsRun (p >>= fun x => pure (f x)) r (f a) := by
  simpa only [List.append_nil] using isRun_bind (k := fun x => pure (f x)) hp (isRun_pure (f a))

private theorem exists_isRun_sample {T : Type} {α : Type} (p : ProbComp α) :
    ∃ requests a, IsRun (ProbOracleComp.sample (spec := ccrSpec T μ ℓ) p) requests a := by
  induction p using PFunctor.FreeM.induction with
  | pure x => exact ⟨[], x, rfl, rfl⟩
  | lift_bind q cont ih =>
    obtain ⟨rest, a, h⟩ := ih 0
    exact ⟨Sum.inl q :: rest, a, 0, rest, rfl, h⟩

private theorem exists_isRun_queryRows {T : Type} (H : MixedModulusHash T μ ℓ) (t : T)
    {i j : Fin 2} (W : Label μ ℓ i) (v : ZMod (μ i)) (φ : Projection μ i j)
    (xs : List (ZMod (μ i))) :
    ∃ requests u, IsRun (queryRows H t W v φ xs) requests u ∧
      ∀ x ∈ xs, x ≠ v →
        Sum.inr (t, { source := i, target := j, label := W, a := x - v, b := φ x - φ v }) ∈
          requests := by
  induction xs with
  | nil => exact ⟨[], 0, ⟨rfl, rfl⟩, fun _ hx => absurd hx (by simp)⟩
  | cons x xs ih =>
    obtain ⟨r_tail, u, hu, hmem⟩ := ih
    by_cases hxv : x = v
    · subst hxv
      refine ⟨r_tail, Function.update u x (H t i W j), ?_, fun y hy hyne => ?_⟩
      · simp only [queryRows, ↓reduceIte, pure_bind]
        exact isRun_bind_pure hu
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd rfl hyne
        · exact hmem y hy hyne
    · let q : T × CCRInput μ ℓ :=
        (t, { source := i, target := j, label := W, a := x - v, b := φ x - φ v })
      refine ⟨Sum.inr q :: r_tail, Function.update u x 0, ?_, fun y hy hyne => ?_⟩
      · simp only [queryRows, hxv, ↓reduceIte]
        refine ⟨(0 : Label μ ℓ j), r_tail, rfl, ?_⟩
        change IsRun (queryRows H t W v φ xs >>= fun u => pure (Function.update u x 0)) r_tail _
        exact isRun_bind_pure hu
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem y hy hyne)

/-- At source residue `0`, a typed `BMR16.reduction` run on `proj3To2C` issues both nonzero shifts
`a = 1` and `a = 2` under the same tweak `tw 0` and active label `W`. -/
theorem proj3To2C_reduction_isRun_same_tweak :
    ∃ (requests : List (ℕ ⊕ (Fin 2 × CCRInput μ ℓ))) (b : Bool) (W : Label μ ℓ 1),
      IsRun (reduction toyH tw proj3To2C (Env.cons (0 : ZMod (μ 1)) PUnit.unit) fun _ => pure false)
        requests b ∧
      (tw 0,
        { source := 1, target := 0, label := W, a := (1 : ZMod (μ 1)), b := (1 : ZMod (μ 0)) }) ∈
        requests.filterMap Sum.getRight? ∧
      (tw 0,
        { source := 1, target := 0, label := W, a := (2 : ZMod (μ 1)), b := (1 : ZMod (μ 0)) }) ∈
        requests.filterMap Sum.getRight? := by
  let x₀ : Env (Residue μ) [1] := Env.cons (0 : ZMod (μ 1)) PUnit.unit
  let φ : Projection μ 1 0 := fun x : ZMod 3 => if x = 0 then (0 : ZMod 2) else 1
  obtain ⟨r₁, A, h₁⟩ := exists_isRun_sample (T := Fin 2) (ProbComp.uniform (Env (Label μ ℓ) [1]))
  obtain ⟨r_q, u, h_q, hmem⟩ := exists_isRun_queryRows toyH (tw 0) (A.get .here) (x₀.get .here)
    φ (Finset.univ : Finset (ZMod (μ 1))).toList
  have hredM : ∃ N, IsRun (reduceM toyH tw 0 proj3To2C A x₀) r_q N := by
    simp only [proj3To2C, reduceM, pure_bind]
    exact ⟨_, isRun_bind_pure h_q⟩
  obtain ⟨N, hN⟩ := hredM
  have h_red : IsRun (reduction toyH tw proj3To2C x₀ fun _ => pure false) (r₁ ++ r_q) false := by
    refine isRun_bind h₁ (a := A) ?_
    simpa only [List.append_nil] using
      isRun_bind (k := fun _ => ProbOracleComp.sample (pure false : ProbComp Bool))
        hN (isRun_pure false)
  have h1 : (tw 0,
      { source := 1, target := 0, label := A.get .here,
        a := (1 : ZMod (μ 1)), b := (1 : ZMod (μ 0)) }) ∈
      (r₁ ++ r_q).filterMap Sum.getRight? := by
    refine List.mem_filterMap.mpr ⟨Sum.inr _, List.mem_append_right r₁ ?_, rfl⟩
    have hm1 := hmem 1 (Finset.mem_toList.mpr (Finset.mem_univ 1)) (by decide)
    simpa only [show 1 - x₀.get .here = (1 : ZMod (μ 1)) by decide,
      show φ 1 - φ (x₀.get .here) = (1 : ZMod (μ 0)) by decide] using hm1
  have h2 : (tw 0,
      { source := 1, target := 0, label := A.get .here,
        a := (2 : ZMod (μ 1)), b := (1 : ZMod (μ 0)) }) ∈
      (r₁ ++ r_q).filterMap Sum.getRight? := by
    refine List.mem_filterMap.mpr ⟨Sum.inr _, List.mem_append_right r₁ ?_, rfl⟩
    have hm2 := hmem 2 (Finset.mem_toList.mpr (Finset.mem_univ 2)) (by decide)
    simpa only [show 2 - x₀.get .here = (2 : ZMod (μ 1)) by decide,
      show φ 2 - φ (x₀.get .here) = (1 : ZMod (μ 0)) by decide] using hm2
  exact ⟨r₁ ++ r_q, false, A.get .here, h_red, h1, h2⟩

/-- Instantiation of `evalGarbledWord_garbleViewFromCoins` and
`computableInPolyTime_evalGarbledWord` on `wordCrossMulC`. -/
theorem wordCrossMulC_garble_correct_and_polyTime :
    (∀ (k : ℕ) (δs E : List (List ℕ)), admissibleBMR k [2, 3] ⟨wordCrossMulC, [1, 2]⟩ = true →
      evalGarbledWord testWordHash k [2, 3] [1, 1] wordCrossMulC.shape
        (garbleViewFromCoins testWordHash k [2, 3] [1, 1] ⟨wordCrossMulC, [1, 2]⟩ δs E) = [0]) ∧
      ComputableInPolyTime (fun p : (ℕ × List ℕ × List ℕ) × (WordBMRShape × BMRView) =>
        evalGarbledWord testWordHash p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
        (encProd (encProd encUnary (encProd (encList encUnary) (encList encUnary)))
          (encProd encWordBMRShape encBMRView)) (encList encUnary) := by
  refine ⟨fun k δs E hadm => (evalGarbledWord_garbleViewFromCoins hadm δs E).trans (by decide),
    ?_⟩
  · exact computableInPolyTime_evalGarbledWord computableInPolyTime_testWordHash
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)

/-! ### Nonvacuity of `MixedModulusCCR` -/

private def constEmptyHash : List Bool → List Bool → List Bool := fun _ _ => []

private def wordColourTest : OracleDistinguisher := fun k _ => do
  let q := encWordCCRQuery ⟨List.replicate k false, 0, 0, [0, 0], 1, 0⟩
  let raw ← List.take 10 <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), q)
  return decide ((Decoder.unary.list.decode raw).getD 1 1 = 0)

private theorem isOraclePPT_wordColourTest : IsOraclePPT encBool wordColourTest := by
  let encIn := encProd encUnary encBits
  have hq : ComputableInPolyTime
      (fun p : ℕ × List Bool => encWordCCRQuery ⟨List.replicate p.1 false, 0, 0, [0, 0], 1, 0⟩)
      encIn encBits :=
    ComputableInPolyTime.encoding_comp (by
      have hrep : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate p.1 false)
          encIn encBits :=
        (ComputableInPolyTime.bitsReplicate false).comp (ComputableInPolyTime.fst _ _)
      polytime)
  have hpost : ComputableInPolyTime
      (fun raw : List Bool => decide ((Decoder.unary.list.decode raw).getD 1 1 = 0))
      encBits encBool := by polytime
  exact ((IsOraclePPTOn.query_take () hq (ComputableInPolyTime.const 10)).map hpost).congr
    fun _ _ _ _ => by simp [wordColourTest, ProbOracleComp.runWith_map, bind_pure_comp]

private abbrev typedZeroQuery (k : ℕ) :
    BitString k × CCRInput (sortMod [2]) (sortKeyLen [1]) :=
  (tweakAt k 0, { source := 0, target := 0, label := 0, a := 1, b := 0 })

private theorem encodeQuery_typedZeroQuery (k : ℕ) :
    (codec k [2] [1]).encodeQuery (typedZeroQuery k) =
      ((), encWordCCRQuery ⟨List.replicate k false, 0, 0, [0, 0], 1, 0⟩) := by
  simp only [codec_encodeQuery, typedZeroQuery, encodeCCRQueryWord, Prod.mk.injEq, true_and]
  congr 1
  have htw : List.ofFn (tweakAt k 0) = List.replicate k false := by
    rw [ofFn_tweakAt]
    exact List.ext_getElem (by simp) fun i hi _ => by
      simp [BitString.lowBits]
  have hlbl : labelToWord [2] [1] (0 : Label (sortMod [2]) (sortKeyLen [1]) 0) = [0, 0] := by
    rw [labelToWord_zero]; rfl
  simp only [htw, hlbl, Fin.val_zero]
  rfl

private theorem isLegal_wordColourTest (k : ℕ) :
    CCRAdversary.IsLegal ((codec k [2] [1]).adapt (wordColourTest k [])) := by
  intro reqs b hrun
  simp only [wordColourTest, OracleCodec.adapt_bind, OracleCodec.adapt_map,
    OracleCodec.adapt_query, OracleCodec.adapt_pure] at hrun
  obtain ⟨r₁, raw, r₂, h₁, h₂, rfl⟩ := hrun.bind
  obtain ⟨rfl, -⟩ := h₂
  rw [List.append_nil]
  obtain ⟨r₃, raw', r₄, h₃, h₄, rfl⟩ :=
    (show IsRun (_ >>= fun x => pure (List.take 10 x)) r₁ raw from by
      simpa only [map_eq_bind_pure_comp, Function.comp_def] using h₁).bind
  obtain ⟨rfl, -⟩ := h₄
  rw [List.append_nil]
  rw [← encodeQuery_typedZeroQuery k, OracleCodec.functionOracle_encodeQuery] at h₃
  obtain ⟨_, rest, rfl, hpure⟩ := h₃
  obtain ⟨rfl, -⟩ := hpure
  refine ⟨?_, by simp⟩
  simp only [List.filterMap_cons, Sum.getRight?_inr, List.filterMap_nil, List.mem_singleton,
    forall_eq, typedZeroQuery]
  change (1 : ZMod 2) ≠ 0
  decide

private theorem labelToWord_take_10 (L : Label (sortMod [2]) (sortKeyLen [1]) 0) :
    List.take 10 (encList encUnary (labelToWord [2] [1] L)) =
      encList encUnary (labelToWord [2] [1] L) :=
  List.take_of_length_le <|
    (length_encList_unary_le (n := 2) (b := 2)
      (by simp [length_labelToWord, sortKeyLenAt])
      fun x hx => (mem_labelToWord_lt [2] [1] L hx).le).trans (by decide)

private theorem eval_wordColourTest_run (k : ℕ)
    (O : (q : BitString k × CCRInput (sortMod [2]) (sortKeyLen [1])) →
      Label (sortMod [2]) (sortKeyLen [1]) q.2.target) :
    ProbComp.eval (((codec k [2] [1]).adapt (wordColourTest k [])).run (fun q => pure (O q))) =
      PMF.pure (decide ((O (typedZeroQuery k)).2 = 0)) := by
  rw [OracleCodec.run_adapt]
  simp only [wordColourTest, ProbOracleComp.run_bind, ProbOracleComp.run_map,
    ProbOracleComp.run_query, ProbOracleComp.run_pure, ← encodeQuery_typedZeroQuery k,
    OracleCodec.functionOracle_encodeQuery, codec_encodeReply, map_pure, pure_bind,
    ProbComp.eval_pure]
  congr 1
  have htake : List.take 10 (encList encUnary (labelToWord [2] [1] (O (typedZeroQuery k)))) =
      encList encUnary (labelToWord [2] [1] (O (typedZeroQuery k))) :=
    labelToWord_take_10 (O (typedZeroQuery k))
  rw [htake, Decoder.decode_enc]
  have hcol : (labelToWord [2] [1] (O (typedZeroQuery k))).getD 1 1 =
      (O (typedZeroQuery k)).2.val := by
    have hlen : 1 < (labelToWord [2] [1] (O (typedZeroQuery k))).length := by
      simp [length_labelToWord, sortKeyLenAt]
    have hget : (labelToWord [2] [1] (O (typedZeroQuery k))).getD 1 1 =
        (labelToWord [2] [1] (O (typedZeroQuery k))).getD 1 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    rw [hget]
    exact getD_labelToWord_colour [2] [1] (O (typedZeroQuery k))
  rw [hcol]
  exact decide_eq_decide.mpr
    ⟨fun h => ZMod.val_injective (sortMod [2] 0) (by rw [ZMod.val_zero]; exact h),
     fun h => by rw [h, ZMod.val_zero]⟩

private theorem hashAt_constEmptyHash_zero (k : ℕ) (t : BitString k)
    (L : Label (sortMod [2]) (sortKeyLen [1]) 0) :
    hashAt constEmptyHash k [2] [1] t 0 L 0 = 0 := by
  have hrep : ∀ n : ℕ,
      (List.replicate n false).foldl (fun v (b : Bool) => 2 * v + b.toNat) 0 = 0 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ] using ih
  apply labelToWord_injective [2] [1] 0
  rw [labelToWord_hashAt, labelToWord_zero]
  simp [hashWordAt, constEmptyHash, digestToWord, sortModAt, sortKeyLenAt, BitString.listRow,
    BitString.binaryValue, zeroModVec, hrep]

/-- **Nonvacuity of `MixedModulusCCR`**: the constant empty hash is distinguished from a random
oracle with advantage `1 / 2` at every security parameter by the legal oracle-PPT adversary
`wordColourTest` on the constant schedule `ms = fun _ => [2]`, `ks = fun _ => [1]`. -/
theorem not_mixedModulusCCR_constEmpty :
    ¬ MixedModulusCCR (fun _ => [2]) (fun _ => [1]) constEmptyHash := by
  intro h
  have hneg := h.secure wordColourTest ⟨isOraclePPT_wordColourTest, isLegal_wordColourTest⟩
  have hreal (k : ℕ) :
      ccrRealGame (hashAt constEmptyHash k [2] [1])
        ((codec k [2] [1]).adapt (wordColourTest k [])) = PMF.pure true := by
    simp only [ccrRealGame, ProbComp.eval_bind, ProbComp.eval_uniform]
    have hrun (δ : ∀ i : Fin ([2] : List ℕ).length,
        Fin (sortKeyLen [1] i) → ZMod (sortMod [2] i)) :
        ProbComp.eval (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin
            fun q => pure (ccrOracle (hashAt constEmptyHash k [2] [1]) δ q))
            ((codec k [2] [1]).adapt (wordColourTest k []))) = PMF.pure true := by
      change ProbComp.eval (((codec k [2] [1]).adapt (wordColourTest k [])).run
        (fun q => pure (ccrOracle (hashAt constEmptyHash k [2] [1]) δ q))) = _
      rw [eval_wordColourTest_run]
      simp [ccrOracle, hashAt_constEmptyHash_zero, Prod.snd_zero]
    simp_rw [hrun]
    exact PMF.bind_const _ _
  have hideal (k : ℕ) :
      ccrIdealGame ((codec k [2] [1]).adapt (wordColourTest k [])) =
        PMF.uniformOfFintype Bool := by
    simp only [ccrIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform]
    have hrun (f : BitString k → CCRTable (sortMod [2]) (sortKeyLen [1])) :
        ProbComp.eval (OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin
            fun q : BitString k × CCRInput (sortMod [2]) (sortKeyLen [1]) => pure (f q.1 q.2))
            ((codec k [2] [1]).adapt (wordColourTest k []))) =
          PMF.pure (decide ((f (typedZeroQuery k).1 (typedZeroQuery k).2).2 = 0)) :=
      eval_wordColourTest_run k (fun q => f q.1 q.2)
    simp_rw [hrun]
    change (PMF.uniformOfFintype (BitString k → CCRTable (sortMod [2]) (sortKeyLen [1]))).map
      (fun f => decide ((f (typedZeroQuery k).1 (typedZeroQuery k).2).2 = 0)) = _
    have h0 : (PMF.uniformOfFintype (BitString k → CCRTable (sortMod [2]) (sortKeyLen [1]))).map
        (fun f => f (typedZeroQuery k).1) =
        PMF.uniformOfFintype (CCRTable (sortMod [2]) (sortKeyLen [1])) := by
      rw [← @PMF.pi_uniformOfFintype (BitString k) _
        (fun _ => CCRTable (sortMod [2]) (sortKeyLen [1])) _ _ (fun _ => inferInstance) _]
      exact PMF.pi_map_eval _ _
    have h1 : (PMF.uniformOfFintype (CCRTable (sortMod [2]) (sortKeyLen [1]))).map
        (fun t => t (typedZeroQuery k).2) =
        PMF.uniformOfFintype ((Fin (sortKeyLen [1] 0) → ZMod (sortMod [2] 0)) ×
          ZMod (sortMod [2] 0)) := by
      rw [← PMF.pi_uniformOfFintype
        (α := fun r : CCRInput (sortMod [2]) (sortKeyLen [1]) =>
          Label (sortMod [2]) (sortKeyLen [1]) r.target)]
      exact PMF.pi_map_eval _ _
    have h2 : (PMF.uniformOfFintype (ZMod (sortMod [2] 0))).map (fun c => decide (c = 0)) =
        PMF.uniformOfFintype Bool :=
      PMF.uniformOfFintype_map_equiv
        (⟨fun c => decide (c = 0), fun b => if b then 0 else 1,
          fun c => by revert c; decide, fun b => by revert b; decide⟩ : ZMod (sortMod [2] 0) ≃ Bool)
    rw [show (fun f : BitString k → CCRTable (sortMod [2]) (sortKeyLen [1]) =>
          decide ((f (typedZeroQuery k).1 (typedZeroQuery k).2).2 = 0)) =
        (fun c => decide (c = 0)) ∘ Prod.snd ∘ (fun t => t (typedZeroQuery k).2) ∘
          (fun f => f (typedZeroQuery k).1) from rfl,
      ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp, h0, h1,
      PMF.uniformOfFintype_prod_map_snd, h2]
  simp_rw [hreal, hideal] at hneg
  refine not_negligible_const ?_ hneg
  norm_num [Game.advantage, Game.succProbability, PMF.uniformOfFintype_apply,
    ENNReal.toNNReal_ofNat]

end Word

end CslibFrontierTests.GarblingBMR16
