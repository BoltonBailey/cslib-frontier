/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Crypto.Protocols.PIR.Computational.GoldwasserMicaliTwoParam
import CslibFrontier.Crypto.Protocols.PIR.Computational.LWETwoParam
import CslibFrontier.Crypto.Protocols.PIR.Computational.PaillierTwoParam
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Tests for Single-Server Computational PIR Foundations

Unconditional joint non-vacuity witnesses for `SingleServerCPIR` and `SingleServerCPIRFamily`
(including `IsCompPrivate`, `IsChosenIndexPrivate`, and `IsEfficient` on growing
`Fin ((n + 1) ^ 2)` databases under binary index encodings), negative correctness check, and
concrete index-leaking refutations (`not_isCompPrivate_leakIndex`,
`not_isChosenIndexPrivate_leakIndex`, and empty-`n = 0`-fiber growing-family refutations
`not_isCompPrivate_leakIndexFamily`, `not_isChosenIndexPrivate_leakIndexFamily`, and the
nonuniform `not_isNonuniformPrivate_leakIndexFamily`) linked from
`manual/programs-crypto-and-probability/assumptions.md`, plus direct non-square advised
nonuniform-privacy refutation and non-square zero-padding, correctness, and sublinearity boundary
witnesses for `gmMatrixTwoParam`, `paillierBlockTwoParam`, and `lweBlockTwoParam`, using plain
module imports (no `import all`).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.PIR.Computational
open scoped Encryption

/-- Trivial whole-database download protocol viewed as a `SingleServerCPIR (Fin n) Bool`. -/
private def trivialDownloadCPIR (n : ℕ) : SingleServerCPIR (Fin n) Bool where
  query _ _ := pure ([], [])
  answer _ x _ := List.ofFn x
  reconstruct _ i _ ans := ans.getD i.val false

/-- Insecure fixed-shape protocol leaking whether the target index equals `1`. -/
private def leakIndexCPIR : SingleServerCPIR (Fin 2) Bool where
  query _ i := pure ([], [decide (i = 1)])
  answer _ x _ := List.ofFn x
  reconstruct _ i _ ans := ans.getD i.val false

/-- Insecure growing family on `Fin (n ^ 2)` (with empty `n = 0` fiber `Fin 0`) leaking whether
the target index is nonzero. -/
private def leakIndexCPIRFamily : SingleServerCPIRFamily (fun n => Fin (n ^ 2)) where
  query _ i := pure ([], [decide (i.val ≠ 0)])
  answer _ x _ := List.ofFn x
  reconstruct _ i _ ans := ans.getD i.val false

/-- Unconditional joint non-vacuity witness for `SingleServerCPIR`: the trivial download
protocol satisfies `IsCorrect`, `IsStatCorrect 0`, `IsCompPrivate`, `IsChosenIndexPrivate`,
and `HasCommBound (fun _ => n)`. -/
example (n : ℕ) :
    let P := trivialDownloadCPIR n
    P.IsCorrect ∧ P.IsStatCorrect 0 ∧ P.IsCompPrivate ∧
      P.IsChosenIndexPrivate (encFinEnum (Fin n)) ∧ P.HasCommBound (fun _ => n) := by
  intro P
  have hcorr : P.IsCorrect := by
    intro k x i
    simp [P, trivialDownloadCPIR, SingleServerCPIR.run_eq, pmf_norm, List.getD_eq_getElem?_getD]
  have hpriv : P.IsChosenIndexPrivate (encFinEnum (Fin n)) := by
    have hq : ∀ A k, P.chosenIndexGame A true k = P.chosenIndexGame A false k := fun A k => by
      simp [P, SingleServerCPIR.chosenIndexGame_eq, SingleServerCPIR.serverQuery_eq,
        trivialDownloadCPIR]
    unfold SingleServerCPIR.IsChosenIndexPrivate
    simpa only [hq] using
      Game.Indistinguishable.refl (fun A k => ProbComp.eval (P.chosenIndexGame A false k)) _
  refine ⟨hcorr, hcorr.isStatCorrect_zero, hpriv.isCompPrivate, hpriv, ?_⟩
  intro k x i r q hsupp
  simp only [P, trivialDownloadCPIR, pmf_norm, PMF.support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hsupp
  rcases hsupp with ⟨rfl, rfl⟩
  simp [P, trivialDownloadCPIR]

private theorem trivialDownloadFamily_isEfficient :
    (SingleServerCPIRFamily.ofSeq fun n => trivialDownloadCPIR ((n + 1) ^ 2)).IsEfficient
      (fun _ => Fin.valEmbedding.trans encNat)
      (fun _ => ⟨List.ofFn, List.ofFn_injective⟩)
      (fun _ => encBool) where
  query_isPPT := by
    simp only [SingleServerCPIRFamily.query_ofSeq, trivialDownloadCPIR]
    realize_ppt
  answer_polyTime := by
    simp only [SingleServerCPIRFamily.answer_ofSeq, trivialDownloadCPIR]
    have hview : ComputableInPolyTime
        (fun x : Σ n, (Fin ((n + 1) ^ 2) → Bool) × List Bool => (x.1, List.ofFn x.2.1, x.2.2))
        (encSigma encUnary fun _ => encProd ⟨List.ofFn, List.ofFn_injective⟩ encBits)
        (encProd encUnary (encProd encBits encBits)) :=
      ComputableInPolyTime.sigmaView encUnary (encProd encBits encBits)
        (fun n (p : (Fin ((n + 1) ^ 2) → Bool) × List Bool) => (List.ofFn p.1, p.2))
        (fun _ _ => rfl)
    exact ((ComputableInPolyTime.fst encBits encBits).comp
      (ComputableInPolyTime.snd encUnary (encProd encBits encBits))).comp hview
  reconstruct_polyTime := by
    simp only [SingleServerCPIRFamily.reconstruct_ofSeq, trivialDownloadCPIR]
    let encRec :=
      encSigma encUnary fun n =>
        encProd (Fin.valEmbedding.trans encNat : Fin ((n + 1) ^ 2) ↪ List Bool)
          (encProd encBits encBits)
    have hview : ComputableInPolyTime
        (fun x : Σ n, Fin ((n + 1) ^ 2) × List Bool × List Bool => (x.1, x.2.1.val, x.2.2))
        encRec (encProd encUnary (encProd encNat (encProd encBits encBits))) :=
      ComputableInPolyTime.sigmaView encUnary (encProd encNat (encProd encBits encBits))
        (fun n (p : Fin ((n + 1) ^ 2) × List Bool × List Bool) => (p.1.val, p.2))
        (fun _ _ => rfl)
    have hidxNat : ComputableInPolyTime
        (fun x : Σ n, Fin ((n + 1) ^ 2) × List Bool × List Bool => x.2.1.val) encRec encNat :=
      ((ComputableInPolyTime.fst encNat (encProd encBits encBits)).comp
        (ComputableInPolyTime.snd encUnary _)).comp hview
    have hn : ComputableInPolyTime
        (fun x : Σ n, Fin ((n + 1) ^ 2) × List Bool × List Bool => x.1) encRec encUnary :=
      (ComputableInPolyTime.fst encUnary _).comp hview
    have hbound : ComputableInPolyTime
        (fun x : Σ n, Fin ((n + 1) ^ 2) × List Bool × List Bool => (x.1 + 1) ^ 2)
        encRec encUnary := by
      have hsq : ComputableInPolyTime (fun n : ℕ => (n + 1) * (n + 1)) encUnary encUnary := by
        realize_ppt
      simpa only [sq, Function.comp_def] using hsq.comp hn
    have hidxU := ComputableInPolyTime.binary_to_unary_bounded hidxNat hbound
      fun x => le_of_lt x.2.1.isLt
    have hans : ComputableInPolyTime
        (fun x : Σ n, Fin ((n + 1) ^ 2) × List Bool × List Bool => x.2.2.2) encRec encBits :=
      ((ComputableInPolyTime.snd encBits encBits).comp
        ((ComputableInPolyTime.snd encNat (encProd encBits encBits)).comp
          (ComputableInPolyTime.snd encUnary _))).comp hview
    exact (ComputableInPolyTime.bitsGetDWithInput hans hidxU false).encoding_comp

/-- Joint non-vacuity of `SingleServerCPIRFamily.ofSeq` over growing `Fin ((n + 1) ^ 2)`
databases under binary index encodings: `IsCorrect`, `HasCommBound`, `IsCompPrivate`,
`IsChosenIndexPrivate`, `IsEfficient` (with input-reading `answer` and `reconstruct`), and an
input-reading PPT `ChosenIndexAdversaryFamily`. -/
example :
    let F := SingleServerCPIRFamily.ofSeq fun n => trivialDownloadCPIR ((n + 1) ^ 2)
    let encIdx : ∀ n, Fin ((n + 1) ^ 2) ↪ List Bool := fun _ => Fin.valEmbedding.trans encNat
    let A : ChosenIndexAdversaryFamily (fun n => Fin ((n + 1) ^ 2)) :=
      { choose := fun n =>
          pure (some
            { msg₀ := ⟨0, by positivity⟩
              msg₁ := ⟨(n + 1) ^ 2 - 1, Nat.sub_lt (by positivity) one_pos⟩
              state := [] })
        guess := fun _ _ q => pure (q.headD false) }
    F.IsCorrect ∧ F.HasCommBound (fun n => (n + 1) ^ 2) ∧ F.IsCompPrivate encIdx ∧
      F.IsChosenIndexPrivate encIdx ∧
      F.IsEfficient encIdx (fun _ => ⟨List.ofFn, List.ofFn_injective⟩) (fun _ => encBool) ∧
      A.IsPPT encIdx ∧ ∀ n, 1 ≤ n → 0 ≠ (n + 1) ^ 2 - 1 := by
  intro F encIdx A
  have hcorr : F.IsCorrect := SingleServerCPIRFamily.isCorrect_ofSeq fun n k x i => by
    simp [trivialDownloadCPIR, SingleServerCPIR.run_eq, pmf_norm, List.getD_eq_getElem?_getD]
  have hcomm : F.HasCommBound (fun n => (n + 1) ^ 2) :=
    SingleServerCPIRFamily.hasCommBound_ofSeq (Bs := fun n _ => (n + 1) ^ 2)
      fun n k x i r q hsupp => by
      simp only [trivialDownloadCPIR, pmf_norm, PMF.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hsupp
      rcases hsupp with ⟨rfl, rfl⟩
      simp [trivialDownloadCPIR]
  have hpriv : F.IsChosenIndexPrivate encIdx := by
    have hq : ∀ B k, F.chosenIndexGame B true k = F.chosenIndexGame B false k := fun B k => by
      simp [F, SingleServerCPIRFamily.chosenIndexGame_eq, SingleServerCPIRFamily.serverQuery_ofSeq,
        SingleServerCPIR.serverQuery_eq, trivialDownloadCPIR]
    unfold SingleServerCPIRFamily.IsChosenIndexPrivate
    simpa only [hq] using
      Game.Indistinguishable.refl (fun B k => ProbComp.eval (F.chosenIndexGame B false k)) _
  refine ⟨hcorr, hcomm, hpriv.isCompPrivate, hpriv, trivialDownloadFamily_isEfficient, ⟨?_, ?_⟩,
    fun n hn => ?_⟩
  · have hval : ComputableInPolyTime (fun n : ℕ => (n + 1) ^ 2 - 1) encUnary encNat := by
      have heq : (fun n : ℕ => (n + 1) ^ 2 - 1) = fun n => n * (n + 2) := funext fun n =>
        Nat.sub_eq_of_eq_add (by ring)
      rw [heq]
      realize_ppt
    have _ : ComputableInPolyTime (fun n : ℕ => encNat ((n + 1) ^ 2 - 1)) encUnary encBits :=
      hval.encoding_comp
    dsimp only [A]
    have hpure : ∀ n, ((Option.map fun c =>
          ({ msg₀ := encIdx n c.msg₀, msg₁ := encIdx n c.msg₁, state := c.state } :
            Encryption.ChoiceOut (List Bool))) <$>
        (pure (some
          { msg₀ := ⟨0, by positivity⟩
            msg₁ := ⟨(n + 1) ^ 2 - 1, Nat.sub_lt (by positivity) one_pos⟩
            state := [] }) : ProbComp (Option (Encryption.ChoiceOut (Fin ((n + 1) ^ 2)))))) =
        pure (some { msg₀ := encNat 0, msg₁ := encNat ((n + 1) ^ 2 - 1), state := [] }) :=
      fun _ => rfl
    simp only [hpure]
    realize_ppt
  · unfold Encryption.encGuessInput
    dsimp only [A]
    realize_ppt
  · have : 4 ≤ (n + 1) ^ 2 := by nlinarith
    omega

/-- Negative privacy witness for `SingleServerCPIR.IsCompPrivate`: `leakIndexCPIR` exposes
`decide (i = 1)` as the first query bit, distinguished with advantage `1` by an input-reading
PPT distinguisher. -/
private theorem not_isCompPrivate_leakIndex : ¬ leakIndexCPIR.IsCompPrivate := by
  intro hpriv
  let D : Distinguisher := fun _ q => pure (q.headD false)
  have hD : IsPPT encBool D := by dsimp only [D]; realize_ppt
  have hneg := hpriv 0 1 D hD
  have h0 (n : ℕ) : distinguishingGame (ProbComp.eval (leakIndexCPIR.serverQuery n 0)) (D n) =
      PMF.pure false := by
    simp [D, leakIndexCPIR, SingleServerCPIR.serverQuery_eq, distinguishingGame_eq_bind, pmf_norm]
  have h1 (n : ℕ) : distinguishingGame (ProbComp.eval (leakIndexCPIR.serverQuery n 1)) (D n) =
      PMF.pure true := by
    simp [D, leakIndexCPIR, SingleServerCPIR.serverQuery_eq, distinguishingGame_eq_bind, pmf_norm]
  simp only [h0, h1] at hneg
  rw [Game.advantage_comm, Game.advantage_pure_false] at hneg
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- Negative privacy witness for `SingleServerCPIR.IsChosenIndexPrivate`: an input-reading PPT
`ChosenIndexAdversary` distinguishes `leakIndexCPIR` queries for `0` and `1` with advantage `1`. -/
private theorem not_isChosenIndexPrivate_leakIndex :
    ¬ leakIndexCPIR.IsChosenIndexPrivate (encFinEnum (Fin 2)) := by
  intro hpriv
  let A : ChosenIndexAdversary (Fin 2) :=
    { choose := fun _ => pure { msg₀ := 0, msg₁ := 1, state := [] }
      guess := fun _ _ q => pure (q.headD false) }
  have hA : A.IsPPT (encFinEnum (Fin 2)) := by
    refine ⟨?_, ?_⟩
    · dsimp only [A]; realize_ppt
    · unfold Encryption.encGuessInput; dsimp only [A]; realize_ppt
  have hneg := hpriv A hA
  have h0 (n : ℕ) : ProbComp.eval (leakIndexCPIR.chosenIndexGame A false n) = PMF.pure false := by
    simp [A, leakIndexCPIR, SingleServerCPIR.chosenIndexGame_eq, SingleServerCPIR.serverQuery_eq,
      pmf_norm]
  have h1 (n : ℕ) : ProbComp.eval (leakIndexCPIR.chosenIndexGame A true n) = PMF.pure true := by
    simp [A, leakIndexCPIR, SingleServerCPIR.chosenIndexGame_eq, SingleServerCPIR.serverQuery_eq,
      pmf_norm]
  simp only [h0, h1] at hneg
  rw [Game.advantage_comm, Game.advantage_pure_false] at hneg
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- Negative privacy witness for `SingleServerCPIRFamily.IsCompPrivate` (#13905):
`leakIndexCPIRFamily` on `Fin (n ^ 2)` has empty `n = 0` fiber `Fin 0` and exposes
`decide (i.val ≠ 0)` as the first query bit; partial sequences abstaining for `n < 2` and choosing
`some 0` vs `some 1` for `n ≥ 2` distinguish it with advantage `1` on all `n ≥ 2`. -/
private theorem not_isCompPrivate_leakIndexFamily :
    ¬ leakIndexCPIRFamily.IsCompPrivate (fun n => encFinNat (n ^ 2)) := by
  intro hpriv
  let i₀ : ∀ n, Option (Fin (n ^ 2)) := fun n =>
    if h : 2 ≤ n then some ⟨0, by nlinarith⟩ else none
  let i₁ : ∀ n, Option (Fin (n ^ 2)) := fun n =>
    if h : 2 ≤ n then some ⟨1, by nlinarith⟩ else none
  have hi₀ : ComputableInPolyTime (fun n => (i₀ n).map (encFinNat (n ^ 2)))
      encUnary (encSilentOption encBits) := by
    have heq : (fun n => (i₀ n).map (encFinNat (n ^ 2))) =
        fun n => if decide (2 ≤ n) then some (encNat 0) else none := by
      funext n; by_cases h : 2 ≤ n <;> simp [i₀, h, encFinNat]
    rw [heq]
    realize_ppt
  have hi₁ : ComputableInPolyTime (fun n => (i₁ n).map (encFinNat (n ^ 2)))
      encUnary (encSilentOption encBits) := by
    have heq : (fun n => (i₁ n).map (encFinNat (n ^ 2))) =
        fun n => if decide (2 ≤ n) then some (encNat 1) else none := by
      funext n; by_cases h : 2 ≤ n <;> simp [i₁, h, encFinNat]
    rw [heq]
    realize_ppt
  let D : Distinguisher := fun _ q => pure (q.headD false)
  have hD : IsPPT encBool D := by dsimp only [D]; realize_ppt
  have hneg := hpriv i₀ i₁ hi₀ hi₁ D hD
  refine not_negligible_of_eventually_eq_one ?_ hneg
  refine Filter.eventually_atTop.2 ⟨2, fun n hn => ?_⟩
  dsimp only
  simp only [i₀, i₁, hn, ↓reduceDIte]
  have h0 : distinguishingGame
      (ProbComp.eval (leakIndexCPIRFamily.serverQuery n ⟨0, by nlinarith⟩)) (D n) =
      PMF.pure false := by
    simp [D, leakIndexCPIRFamily, SingleServerCPIRFamily.serverQuery_eq,
      distinguishingGame_eq_bind, pmf_norm]
  have h1 : distinguishingGame
      (ProbComp.eval (leakIndexCPIRFamily.serverQuery n ⟨1, by nlinarith⟩)) (D n) =
      PMF.pure true := by
    simp [D, leakIndexCPIRFamily, SingleServerCPIRFamily.serverQuery_eq,
      distinguishingGame_eq_bind, pmf_norm]
  rw [h0, h1, Game.advantage_comm, Game.advantage_pure_false]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

/-- Negative privacy witness for `SingleServerCPIRFamily.IsChosenIndexPrivate` (#13905): an
input-reading PPT `ChosenIndexAdversaryFamily` directly exercises `chosenIndexGame` on
`leakIndexCPIRFamily` (`Fin (n ^ 2)` with empty `n = 0` fiber), abstaining (`none`) for `n < 2`
and distinguishing `0` vs `1` with advantage `1` on all `n ≥ 2`. -/
private theorem not_isChosenIndexPrivate_leakIndexFamily :
    ¬ leakIndexCPIRFamily.IsChosenIndexPrivate (fun n => encFinNat (n ^ 2)) := by
  intro hpriv
  let A : ChosenIndexAdversaryFamily (fun n => Fin (n ^ 2)) :=
    { choose := fun n =>
        pure (if h : 2 ≤ n then
          some { msg₀ := ⟨0, by nlinarith⟩, msg₁ := ⟨1, by nlinarith⟩, state := [] } else none)
      guess := fun _ _ q => pure (q.headD false) }
  have hA : A.IsPPT (fun n => encFinNat (n ^ 2)) := by
    refine ⟨?_, ?_⟩
    · have hpure : ∀ n, ((Option.map fun c =>
          ({ msg₀ := encFinNat (n ^ 2) c.msg₀
             msg₁ := encFinNat (n ^ 2) c.msg₁
             state := c.state } : Encryption.ChoiceOut (List Bool))) <$> A.choose n) =
          pure (if decide (2 ≤ n) then
            some { msg₀ := encNat 0, msg₁ := encNat 1, state := [] } else none) := by
        intro n
        dsimp only [A]
        by_cases h : 2 ≤ n <;> simp [h, encFinNat]
      simp only [hpure]
      realize_ppt
    · unfold Encryption.encGuessInput; dsimp only [A]; realize_ppt
  have hneg := hpriv A hA
  refine not_negligible_of_eventually_eq_one ?_ hneg
  refine Filter.eventually_atTop.2 ⟨2, fun n hn => ?_⟩
  have h0 : ProbComp.eval (leakIndexCPIRFamily.chosenIndexGame A false n) = PMF.pure false := by
    simp [A, hn, leakIndexCPIRFamily, SingleServerCPIRFamily.chosenIndexGame_eq,
      SingleServerCPIRFamily.serverQuery_eq, pmf_norm]
  have h1 : ProbComp.eval (leakIndexCPIRFamily.chosenIndexGame A true n) = PMF.pure true := by
    simp [A, hn, leakIndexCPIRFamily, SingleServerCPIRFamily.chosenIndexGame_eq,
      SingleServerCPIRFamily.serverQuery_eq, pmf_norm]
  dsimp only
  rw [h0, h1, Game.advantage_comm, Game.advantage_pure_false]
  simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]

/-- Negative privacy witness for `SingleServerCPIRFamily.IsNonuniformPrivate` (#13761): the
index-leaking `leakIndexCPIRFamily` is not even uniformly private
(`not_isCompPrivate_leakIndexFamily`), and nonuniform privacy implies uniform privacy. -/
private theorem not_isNonuniformPrivate_leakIndexFamily :
    ¬ leakIndexCPIRFamily.IsNonuniformPrivate (fun n => encFinNat (n ^ 2)) := fun h =>
  not_isCompPrivate_leakIndexFamily h.isCompPrivate

/-- Insecure two-parameter protocol leaking whether the target index is nonzero. -/
private def leakIndexTwoParam : SingleServerCPIRTwoParam where
  query _ _ i := pure ([], [decide (i.val ≠ 0)])
  answer _ _ x _ := List.ofFn x
  reconstruct _ _ i _ ans := ans.getD i.val false

/-- External-`module` unfolding witness for `SingleServerCPIRTwoParam.run_eq`: `leakIndexTwoParam`
satisfies `IsCorrect` directly without `import all`. -/
private example : leakIndexTwoParam.IsCorrect := fun κ N x i => by
  simp [SingleServerCPIRTwoParam.run_eq, leakIndexTwoParam, pmf_norm, List.getD_eq_getElem?_getD]

/-- Negative privacy witness for `SingleServerCPIRTwoParam.IsCompPrivate` (#13761): restricting
`leakIndexTwoParam` to the unary polynomial-time schedule `n ↦ n ^ 2` gives `leakIndexCPIRFamily`
definitionally, discharging via `not_isCompPrivate_leakIndexFamily`. -/
private theorem not_isCompPrivate_leakIndexTwoParam : ¬ leakIndexTwoParam.IsCompPrivate :=
  fun hpriv => not_isCompPrivate_leakIndexFamily (hpriv (fun n => n ^ 2) (by realize_ppt))

/-- Negative privacy witness for `SingleServerCPIRTwoParam.IsChosenIndexPrivate` (#13761). -/
private theorem not_isChosenIndexPrivate_leakIndexTwoParam :
    ¬ leakIndexTwoParam.IsChosenIndexPrivate := fun h =>
  not_isCompPrivate_leakIndexTwoParam h.isCompPrivate

/-- Negative privacy witness for `SingleServerCPIRTwoParam.IsNonuniformPrivate` (#13761): along
the strictly non-square schedule `N κ = κ ^ 2 + 2`, an input-reading advised PPT distinguisher
`D ((κ, a), q) = pure (q.headD false)` distinguishes `leakIndexTwoParam` queries for index `0`
versus index `1` with exact advantage `1` at every `κ`. -/
private theorem not_isNonuniformPrivate_leakIndexTwoParam :
    ¬ leakIndexTwoParam.IsNonuniformPrivate := by
  intro hpriv
  let N : ℕ → ℕ := fun κ => κ ^ 2 + 2
  have hN : PolynomiallyBounded N :=
    ((PolynomiallyBounded.id.mul .id).add (.const 2)).mono_of_le fun κ => by
      simpa only [N, sq] using le_rfl
  let i₀ : ∀ κ, Option (Fin (N κ)) := fun κ => some ⟨0, Nat.succ_pos _⟩
  let i₁ : ∀ κ, Option (Fin (N κ)) := fun κ => some ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩
  have hi₀ : PolynomiallyBounded fun κ =>
      (encSilentOption encBits ((i₀ κ).map (encFinNat (N κ)))).length :=
    (PolynomiallyBounded.const 2).mono_of_le fun κ => by
      simp [i₀, encSilentOption, encFinNat]
  have hi₁ : PolynomiallyBounded fun κ =>
      (encSilentOption encBits ((i₁ κ).map (encFinNat (N κ)))).length :=
    (PolynomiallyBounded.const 3).mono_of_le fun κ => by
      have h1 : 1 % N κ = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_pos _))
      simp [i₁, encSilentOption, encFinNat, encNat_apply, h1]
  let D : (ℕ × List Bool) × List Bool → ProbComp Bool := fun ⟨_, q⟩ => pure (q.headD false)
  have hD : IsPPTOn encAdvisedInput encBool D := by
    unfold encAdvisedInput encAdvisedInputWith
    dsimp only [D]
    realize_ppt
  have hneg := hpriv N hN i₀ i₁ hi₀ hi₁ (fun _ => [])
    ((PolynomiallyBounded.const 0).mono_of_le fun _ => by simp) D hD
  have hadv (κ : ℕ) :
      Game.advantage
        (distinguishingGame (ProbComp.eval ((leakIndexTwoParam.toFamily N).serverQuery κ
          ⟨0, Nat.succ_pos _⟩)) (fun w => D ((κ, []), w)))
        (distinguishingGame (ProbComp.eval ((leakIndexTwoParam.toFamily N).serverQuery κ
          ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩)) (fun w => D ((κ, []), w))) = 1 := by
    have h0 : distinguishingGame (ProbComp.eval ((leakIndexTwoParam.toFamily N).serverQuery κ
        ⟨0, Nat.succ_pos _⟩)) (fun w => D ((κ, []), w)) = PMF.pure false := by
      simp [D, leakIndexTwoParam, SingleServerCPIRTwoParam.serverQuery_toFamily,
        distinguishingGame_eq_bind, pmf_norm]
    have h1 : distinguishingGame (ProbComp.eval ((leakIndexTwoParam.toFamily N).serverQuery κ
        ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩)) (fun w => D ((κ, []), w)) = PMF.pure true := by
      have hne : N κ ≠ 1 := by
        dsimp only [N]
        omega
      simp [D, leakIndexTwoParam, SingleServerCPIRTwoParam.serverQuery_toFamily,
        distinguishingGame_eq_bind, pmf_norm, hne]
    rw [h0, h1, Game.advantage_comm, Game.advantage_pure_false]
    simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  exact not_negligible_const one_ne_zero (hneg.congr fun κ => by simpa [i₀, i₁] using hadv κ)

/-! ### Non-Square Two-Parameter Boundary and Sublinearity Witnesses -/

private theorem ceilSqrt_eq_of_sq {N s : ℕ} (hs : 0 < s)
    (hlo : (s - 1) ^ 2 < N) (hhi : N ≤ s ^ 2) : ceilSqrt N = s := by
  have hN : N ≠ 0 := by omega
  have hlt : Nat.sqrt (N - 1) < s := Nat.sqrt_lt'.mpr (by omega)
  have hlo' : (s - 1) * (s - 1) < N := by rwa [sq] at hlo
  have hge : s - 1 ≤ Nat.sqrt (N - 1) := Nat.le_sqrt.mpr (by omega)
  simp only [ceilSqrt, hN, ↓reduceIte]
  omega

private theorem ceilSqrt_five : ceilSqrt 5 = 3 :=
  ceilSqrt_eq_of_sq (by omega) (by decide) (by decide)

private theorem two_lt_ceilSqrt_five : 2 < ceilSqrt 5 := by
  rw [ceilSqrt_five]
  omega

/-- Non-square `N = 5` zero-padding boundary check (`ceilSqrt 5 = 3`, `3 × 3` padded matrix):
index `4` (the last live entry) maps to `(1, 1)` and reads `x 4`, while padded matrix slot `(2, 2)`
(flat index `8 ≥ 5`) reads the padding default `false` even when the entire live database is `true`.
-/
example :
    ceilSqrt 0 = 0 ∧ ceilSqrt 5 = 3 ∧
      (padFlatToMatrixIdx 5 ⟨4, by omega⟩).1.val = 1 ∧
      (padFlatToMatrixIdx 5 ⟨4, by omega⟩).2.val = 1 ∧
      padFlatToMatrixDb 5 false (fun _ => true) (padFlatToMatrixIdx 5 ⟨4, by omega⟩) = true ∧
      padFlatToMatrixDb 5 false (fun _ => true)
        (⟨2, two_lt_ceilSqrt_five⟩, ⟨2, two_lt_ceilSqrt_five⟩) = false := by
  refine ⟨ceilSqrt_zero, ceilSqrt_five, ?_, ?_, ?_, ?_⟩
  · simp [ceilSqrt_five]
  · simp [ceilSqrt_five]
  · simp
  · simp [padFlatToMatrixDb, flatToMatrixDb, finProdFinEquiv_apply_val, ceilSqrt_five]

/-- Concrete Blum modulus `(3, 7)` (`3.size = 2`, `7.size = 3`, `3 ≡ 7 ≡ 3 (mod 4)`). -/
private def smallBlumModulus : ModulusDesc :=
  ⟨3, 7, by decide, by decide, by decide, by decide, by decide⟩

/-- Goldwasser–Micali two-parameter boundary check: exact correctness across all `(κ, N)`,
worst-case wire bound `gmMatrixWireBound (ceilSqrt N) (ceilSqrt N) 3`, and strict sublinearity
`gmMatrixWireBound (ceilSqrt 899) (ceilSqrt 899) 3 = 819 < 899` at non-square `N = 899`
(`ceilSqrt 899 = 30`). -/
example :
    let P := gmMatrixTwoParam (GoldwasserMicali.blumKeyGen fun _ => pure smallBlumModulus)
    P.IsCorrect ∧
      P.HasCommBound (fun _ N => gmMatrixWireBound (ceilSqrt N) (ceilSqrt N) 3) ∧
      gmMatrixWireBound (ceilSqrt 899) (ceilSqrt 899) 3 < 899 := by
  refine ⟨isCorrect_gmMatrixTwoParam_blum fun _ d hd => ?_,
    hasCommBound_gmMatrixTwoParam_blum fun _ d hd => ?_,
    gmMatrixWireBound_ceilSqrt_lt ?_⟩
  · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩
  · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    exact ⟨by decide, by decide⟩
  · have h29 : 29 ≤ Nat.sqrt (899 - 1) := Nat.le_sqrt.mpr (by decide)
    simp only [ceilSqrt, show (899 : ℕ) ≠ 0 by decide, ↓reduceIte]
    omega

/-- Concrete balanced modulus `(5, 7)` (`5.size = 7.size = 3`, `modulus = 35 ≥ 2 ^ 5`). -/
private def smallBalancedModulus : BalancedModulus.Desc :=
  ⟨(5, 7), ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩⟩

/-- Paillier two-parameter boundary check (`B = 5`, prime cap `K = 3`): exact correctness for all
`(κ, N)`, worst-case wire bound `(4 * 3 + 1) + (ceilSqrt N + ceilSqrt N) * (8 * 3 + 1)`, and strict
sublinearity `763 < 1000 = 200 * 5` at non-square `N = 200` (`ceilSqrt 200 = 15`). -/
example :
    let P := paillierBlockTwoParam (fun _ => pure smallBalancedModulus) 5
    P.IsCorrect ∧
      P.HasCommBound (fun _ N => (4 * 3 + 1) + (ceilSqrt N + ceilSqrt N) * (8 * 3 + 1)) ∧
      (4 * 3 + 1) + (ceilSqrt 200 + ceilSqrt 200) * (8 * 3 + 1) < 200 * 5 := by
  refine ⟨isCorrect_paillierBlockTwoParam fun _ d hd => ?_,
    hasCommBound_paillierBlockTwoParam 5 fun _ d hd => ?_,
    paillierBlockTwoParamComm_lt_dbBits ?_⟩
  · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    decide
  · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hd
    subst hd
    decide
  · have h14 : 14 ≤ Nat.sqrt (200 - 1) := Nat.le_sqrt.mpr (by decide)
    simp only [ceilSqrt, show (200 : ℕ) ≠ 0 by decide, ↓reduceIte]
    omega

/-- LWE two-parameter boundary check (`n = 2`, `η = 1`, `B = 8`, canonical logarithmic modulus width
`lweTwoParamWidth 8 N 1`): unconditional exact correctness for every `(κ, N)`, worst-case wire bound
`2 * ceilSqrt N * 3 * lweTwoParamWidth 8 N 1`, and strict sublinearity `4224 < 8000 = 1000 * 8` at
non-square `N = 1000` (`ceilSqrt 1000 = 32`, `lweTwoParamWidth 8 1000 1 = 22`). -/
example :
    let P := lweBlockTwoParam (fun _ _ => 2) (fun _ N => lweTwoParamWidth 8 N 1) (fun _ _ => 1) 8
    P.IsCorrect ∧
      P.HasCommBound (fun _ N => 2 * ceilSqrt N * (2 + 1) * lweTwoParamWidth 8 N 1) ∧
      lweTwoParamWidth 8 1000 1 = 22 ∧
      2 * ceilSqrt 1000 * (2 + 1) * lweTwoParamWidth 8 1000 1 < 1000 * 8 := by
  have hcs : ceilSqrt 1000 = 32 := ceilSqrt_eq_of_sq (by omega) (by decide) (by decide)
  have hsz : (32 * (2 ^ 8 - 1) * 1).size = 13 :=
    le_antisymm (Nat.size_le.mpr (by decide)) (Nat.lt_size.mpr (by decide))
  have hw : lweTwoParamWidth 8 1000 1 = 22 := by
    simp only [lweTwoParamWidth, hcs, hsz]
  refine ⟨isCorrect_lweBlockTwoParam_canonical (fun _ _ => 2) (fun _ _ => 1) 8,
    hasCommBound_lweBlockTwoParam (fun _ _ => 2) (fun _ N => lweTwoParamWidth 8 N 1)
      (fun _ _ => 1) 8,
    hw, lweBlockTwoParamComm_lt_dbBits ?_⟩
  rw [hcs, hw]
  decide

/-- Negative correctness check: a protocol that ignores the answer and always outputs `false` is
not `IsCorrect` on non-empty databases. -/
example :
    ¬ ({ query := fun _ _ => pure ([], [])
         answer := fun _ _ _ => []
         reconstruct := fun _ _ _ _ => false } : SingleServerCPIR (Fin 1) Bool).IsCorrect := by
  intro h
  have h1 := h 0 (fun _ => true) 0
  have := congrArg (fun p : PMF Bool => p false) h1
  simp [SingleServerCPIR.run_eq, pmf_norm] at this
