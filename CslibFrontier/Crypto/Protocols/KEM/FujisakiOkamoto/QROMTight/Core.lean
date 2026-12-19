/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.KEM
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Security
public import CslibFrontier.Crypto.Quantum.QROM.GamePlaying
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Table-Swap Helpers for `FO-notbot` QROM Security

This module provides the joint `(G, H, Decaps_≠c*)` QROM oracle interface, hybrid oracles,
canonical `Game` definitions (via `Cslib.Crypto.QROM.fixedOracleGame`), keyless semi-classical
detection probabilities, and measure-preserving table-swap lemmas for
`CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.QROMTight`.

## Main definitions

* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.FOQromQuery`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.FOQromResp`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.FOQromAdversary`: joint `(G, H, Decaps)` QROM
  interface and query-bounded adversary structure.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foRealOracle`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foFbOracle`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foCoupledOracle`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foKeylessOracle`: real and hybrid `FO-notbot`
  oracles.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foQromRealGame`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foQromIdealGame`: real and ideal `FO-notbot` QROM
  IND-CCA experiments.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foQromKeylessFindProbAt`,
  `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.foQromFindProb`: keyless OW-CPA semi-classical
  detection probabilities.

## Main results

* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.bind_keyTable_swap`: measure-preserving involutive
  swap between `H : M × CT → K` and `Hq : CT → K`.
* `Cslib.Crypto.Protocols.FujisakiOkamoto.QROM.bind_coinTable_update`: single-point resampling of
  `S.coinTable` at `m₀`.
-/

public section

namespace Cslib.Crypto.Protocols.FujisakiOkamoto.QROM

open Finset Cslib.Quantum Cslib.Crypto Cslib.Crypto.QROM Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Section 1: `FO-notbot` QROM Query Interface, Oracles, and Games -/

section FOQromDefs

/-- Joint query domain `(G, H, Decaps)` for the `FO-notbot` QROM IND-CCA experiment. -/
inductive FOQromQuery (M CT : Type*) where
  /-- Coherent query to the coin-derivation random oracle `G : M → R`. -/
  | hashG (m : M)
  /-- Coherent query to the key-derivation random oracle `H : M × CT → K`. -/
  | hashH (m : M) (c : CT)
  /-- Coherent query to the punctured decapsulation oracle `Decaps_≠c* : CT → Option K`. -/
  | decaps (c : CT)
  deriving DecidableEq

/-- Equivalence between `FOQromQuery M CT` and `M ⊕ (M × CT) ⊕ CT`. -/
@[expose] def foQromQueryEquiv (M CT : Type*) : FOQromQuery M CT ≃ M ⊕ (M × CT) ⊕ CT where
  toFun
    | .hashG m => Sum.inl m
    | .hashH m c => Sum.inr (Sum.inl (m, c))
    | .decaps c => Sum.inr (Sum.inr c)
  invFun
    | Sum.inl m => .hashG m
    | Sum.inr (Sum.inl (m, c)) => .hashH m c
    | Sum.inr (Sum.inr c) => .decaps c
  left_inv q := by cases q <;> rfl
  right_inv x := by rcases x with m | (⟨m, c⟩ | c) <;> rfl

instance {M CT : Type*} [Fintype M] [Fintype CT] : Fintype (FOQromQuery M CT) :=
  Fintype.ofEquiv _ (foQromQueryEquiv M CT).symm

/-- Joint response alphabet `(R, K, Option K)` for `FOQromQuery M CT`. -/
inductive FOQromResp (R K : Type*) where
  /-- Response from `G : M → R`. -/
  | respG (r : R)
  /-- Response from `H : M × CT → K`. -/
  | respH (k : K)
  /-- Response from punctured decapsulation (`none` at `c*`, `some k` otherwise). -/
  | respDecaps (ok : Option K)
  deriving DecidableEq

/-- Equivalence between `FOQromResp R K` and `R ⊕ K ⊕ Option K`. -/
@[expose] def foQromRespEquiv (R K : Type*) : FOQromResp R K ≃ R ⊕ K ⊕ Option K where
  toFun
    | .respG r => Sum.inl r
    | .respH k => Sum.inr (Sum.inl k)
    | .respDecaps ok => Sum.inr (Sum.inr ok)
  invFun
    | Sum.inl r => .respG r
    | Sum.inr (Sum.inl k) => .respH k
    | Sum.inr (Sum.inr ok) => .respDecaps ok
  left_inv r := by cases r <;> rfl
  right_inv x := by rcases x with r | (k | ok) <;> rfl

instance {R K : Type*} [Fintype R] [Fintype K] : Fintype (FOQromResp R K) :=
  Fintype.ofEquiv _ (foQromRespEquiv R K).symm

/-- A query-bounded sequential unitary QROM adversary for `FO-notbot` IND-CCA, indexed by the
classical KEM challenge `⟨pk, c*, k*⟩`. -/
structure FOQromAdversary (PK M CT V W K : Type)
    [Fintype M] [Fintype CT] [Fintype V] [Fintype W] where
  /-- Sequential unitary quantum oracle algorithm for each challenge `⟨pk, c*, k*⟩`. -/
  alg : KEM.Challenge PK CT K → QuantumOracleAlg (FOQromQuery M CT) V W
  /-- Computational-basis acceptance event for each challenge `⟨pk, c*, k*⟩`. -/
  acc : KEM.Challenge PK CT K → Finset (FOQromQuery M CT × V × W)
  /-- Uniform query budget `q` across all challenges. -/
  queryBound : ℕ
  /-- Every branch makes at most `queryBound` queries. -/
  queries_le : ∀ ch, (alg ch).queries ≤ queryBound
  /-- Every branch starts from a unit-norm quantum state. -/
  norm_init : ∀ ch, ‖(alg ch).init‖ = 1

variable {PK SK M R CT K V W : Type}

/-- Real punctured `FO-notbot` oracle: answers `G`, `H`, and decapsulation (`none` at `cStar`,
`some (S.decapsNotBot G H dk c)` otherwise). -/
@[expose] def foRealOracle [DecidableEq CT] (S : Scheme PK SK M R CT K) (dk : ImplicitSK PK SK M)
    (cStar : CT) (G : M → R) (H : M × CT → K) : FOQromQuery M CT → FOQromResp R K
  | .hashG m => .respG (G m)
  | .hashH m c => .respH (H (m, c))
  | .decaps c =>
      if c = cStar then .respDecaps none else .respDecaps (some (S.decapsNotBot G H dk c))

/-- Hybrid 1 (`O_fb`) oracle: replaces implicit-rejection keys `H(dk.fallback, c)` on rejected
ciphertexts `c ≠ cStar` with an independent ciphertext-indexed key table `Hq : CT → K`. -/
@[expose] def foFbOracle [DecidableEq CT] (S : Scheme PK SK M R CT K) (pk : PK) (sk : SK)
    (cStar : CT) (G : M → R) (H : M × CT → K) (Hq : CT → K) :
    FOQromQuery M CT → FOQromResp R K
  | .hashG m => .respG (G m)
  | .hashH m c => .respH (H (m, c))
  | .decaps c =>
      if c = cStar then .respDecaps none
      else match decT S.pke G pk sk c with
        | some m' => .respDecaps (some (H (m', c)))
        | none => .respDecaps (some (Hq c))

/-- Hybrid 2 (`O_coupled`) oracle: answers all `c ≠ cStar` decapsulation queries directly from
`Hq c` and couples `H(m, c)` to `Hq c` whenever `c ≠ cStar`, `Enc(pk, m; G(m)) = c`, and
`Dec(sk, c) = some m`. -/
@[expose] def foCoupledOracle [DecidableEq M] [DecidableEq CT] (S : Scheme PK SK M R CT K)
    (pk : PK) (sk : SK) (cStar : CT) (G : M → R) (H : M × CT → K) (Hq : CT → K) :
    FOQromQuery M CT → FOQromResp R K
  | .hashG m => .respG (G m)
  | .hashH m c =>
      if c ≠ cStar ∧ S.pke.encDet pk m (G m) = c ∧ S.pke.dec sk c = some m then .respH (Hq c)
      else .respH (H (m, c))
  | .decaps c =>
      if c = cStar then .respDecaps none else .respDecaps (some (Hq c))

/-- Hybrid 3 (`O_keyless`) oracle: completely independent of `sk` and `fallback`; answers all
`c ≠ cStar` decapsulation queries from `Hq c` and couples `H(m, c)` to `Hq c` whenever
`c ≠ cStar` and `Enc(pk, m; G(m)) = c`. -/
@[expose] def foKeylessOracle [DecidableEq CT] (S : Scheme PK SK M R CT K) (pk : PK) (cStar : CT)
    (G : M → R) (H : M × CT → K) (Hq : CT → K) : FOQromQuery M CT → FOQromResp R K
  | .hashG m => .respG (G m)
  | .hashH m c =>
      if c ≠ cStar ∧ S.pke.encDet pk m (G m) = c then .respH (Hq c)
      else .respH (H (m, c))
  | .decaps c =>
      if c = cStar then .respDecaps none else .respDecaps (some (Hq c))

/-- Target query set `S_target(m*) = {hashG m*} ∪ {hashH m* c | c : CT}` used by semi-classical
O2H to reprogram both `G(m*)` and `H(m*, c*)` simultaneously. -/
@[expose] def foTargetSet [Fintype M] [Fintype CT] [DecidableEq M] (mStar : M) :
    Finset (FOQromQuery M CT) :=
  univ.filter fun q =>
    (match q with
      | .hashG m => decide (m = mStar)
      | .hashH m _ => decide (m = mStar)
      | .decaps _ => false) = true

/-- Membership characterization for `foTargetSet`. -/
@[simp] theorem mem_foTargetSet_hashG [Fintype M] [Fintype CT] [DecidableEq M] (mStar m : M) :
    (FOQromQuery.hashG m : FOQromQuery M CT) ∈ foTargetSet mStar ↔ m = mStar := by
  simp [foTargetSet]

/-- Membership characterization for `foTargetSet` on `hashH`. -/
@[simp] theorem mem_foTargetSet_hashH [Fintype M] [Fintype CT] [DecidableEq M]
    (mStar m : M) (c : CT) :
    FOQromQuery.hashH m c ∈ foTargetSet mStar ↔ m = mStar := by
  simp [foTargetSet]

/-- Membership characterization for `foTargetSet` on `decaps`. -/
@[simp] theorem notMem_foTargetSet_decaps [Fintype M] [Fintype CT] [DecidableEq M]
    (mStar : M) (c : CT) :
    FOQromQuery.decaps c ∉ foTargetSet mStar := by
  simp [foTargetSet]

variable [Fintype M] [Fintype CT] [Fintype V] [Fintype W]

/-- Real-key (`b = false`) or random-key (`b = true`) `FO-notbot` QROM IND-CCA experiment as a
canonical `Game := PMF Bool`. -/
@[expose] noncomputable def foQromGame [DecidableEq CT]
    [Finite R] [Finite K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) : Game :=
  (ProbComp.eval S.keyGenNotBot).bind fun ⟨pk, dk⟩ =>
    S.coinTable.bind fun G =>
      (S.keyTable (M × CT)).bind fun H =>
        (ProbComp.eval S.sampleMsg).bind fun mStar =>
          (ProbComp.eval S.sampleKey).bind fun kRand =>
            let cStar := encT S.pke G pk mStar
            let kStar := if b then kRand else H (mStar, cStar)
            let ch : KEM.Challenge PK CT K := ⟨pk, cStar, kStar⟩
            fixedOracleGame step (A.alg ch) (A.norm_init ch).le
              (foRealOracle S dk cStar G H) (A.acc ch)

/-- Real `FO-notbot` QROM IND-CCA experiment (`k* = H(m*, c*)`). -/
@[expose] noncomputable def foQromRealGame [DecidableEq CT]
    [Finite R] [Finite K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) : Game :=
  foQromGame S step A false

/-- Ideal `FO-notbot` QROM IND-CCA experiment (`k* ← S.sampleKey` independent of `H`). -/
@[expose] noncomputable def foQromIdealGame [DecidableEq CT]
    [Finite R] [Finite K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) : Game :=
  foQromGame S step A true

/-- Pointwise keyless semi-classical detection probability `P_find(pk, mTarget, cStar)` averaged
over independent `(G, H, Hq, kRand)`. -/
@[expose] noncomputable def foQromKeylessFindProbAt [DecidableEq M] [DecidableEq CT]
    [Fintype R] [Fintype K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (pk : PK) (mTarget : M) (cStar : CT) : ℝ :=
  ∑ G : M → R, (S.coinTable G).toReal *
    ∑ H : M × CT → K, (S.keyTable (M × CT) H).toReal *
      ∑ Hq : CT → K, (S.keyTable CT Hq).toReal *
        ∑ kRand : K, (ProbComp.eval S.sampleKey kRand).toReal *
          semiClassicalFindProb step (A.alg ⟨pk, cStar, kRand⟩)
            (foKeylessOracle S pk cStar G H Hq) (foTargetSet mTarget)

/-- Keyless OW-CPA semi-classical detection probability `E[P_find]` for `FO-notbot`: samples
`(pk, _) ← S.pke.keyGen`, `m* ← S.sampleMsg`, and fresh encryption coins `r* ← S.pke.sampleCoins`,
and evaluates `foQromKeylessFindProbAt` on `(pk, m*, Enc(pk, m*; r*))`. -/
@[expose] noncomputable def foQromFindProb [DecidableEq M] [DecidableEq CT]
    [Fintype PK] [Fintype SK] [Fintype R] [Fintype K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) : ℝ :=
  ∑ keys : PK × SK, (ProbComp.eval S.pke.keyGen keys).toReal *
    ∑ mStar : M, (ProbComp.eval S.sampleMsg mStar).toReal *
      ∑ rStar : R, (ProbComp.eval S.pke.sampleCoins rStar).toReal *
        foQromKeylessFindProbAt S step A keys.1 mStar (S.pke.encDet keys.1 mStar rStar)

/-- `foQromKeylessFindProbAt` is always nonnegative. -/
theorem foQromKeylessFindProbAt_nonneg [DecidableEq M] [DecidableEq CT]
    [Fintype R] [Fintype K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (pk : PK) (mTarget : M) (cStar : CT) :
    0 ≤ foQromKeylessFindProbAt S step A pk mTarget cStar :=
  sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg <|
    sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg <|
      sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg <|
        sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (semiClassicalFindProb_nonneg ..)

/-- `foQromKeylessFindProbAt` is always at most `1`. -/
theorem foQromKeylessFindProbAt_le_one [DecidableEq M] [DecidableEq CT]
    [Fintype R] [Fintype K] (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (pk : PK) (mTarget : M) (cStar : CT) :
    foQromKeylessFindProbAt S step A pk mTarget cStar ≤ 1 :=
  Cslib.Probability.PMF.sum_mul_le S.coinTable _ 1 fun _ =>
    Cslib.Probability.PMF.sum_mul_le (S.keyTable (M × CT)) _ 1 fun _ =>
      Cslib.Probability.PMF.sum_mul_le (S.keyTable CT) _ 1 fun _ =>
        Cslib.Probability.PMF.sum_mul_le (ProbComp.eval S.sampleKey) _ 1 fun _ => by
          rw [← coe_qromFindProb]
          exact NNReal.coe_le_one.mpr (qromFindProb_le_one step _ (A.norm_init _).le _ _)

end FOQromDefs

/-! ### Section 2: Measure-Preserving Finite-Product Table Swaps -/

section TableSwaps

variable {PK SK M R CT K : Type}

/-- Swap `H (mOf c, c)` with `Hq c` for every `c` satisfying `pred c`. -/
@[expose] def swapKeyTables [DecidableEq M] (pred : CT → Bool) (mOf : CT → M)
    (p : (M × CT → K) × (CT → K)) : (M × CT → K) × (CT → K) :=
  (fun mc => if pred mc.2 ∧ mc.1 = mOf mc.2 then p.2 mc.2 else p.1 mc,
   fun c => if pred c then p.1 (mOf c, c) else p.2 c)

/-- `swapKeyTables` is an involution on `(M × CT → K) × (CT → K)`. -/
theorem swapKeyTables_involutive [DecidableEq M] (pred : CT → Bool) (mOf : CT → M) :
    Function.Involutive (swapKeyTables (K := K) pred mOf) := by
  rintro ⟨H, Hq⟩
  refine Prod.ext (funext fun ⟨m, c⟩ => ?_) (funext fun c => ?_)
  · dsimp only [swapKeyTables]
    by_cases hp : pred c = true <;> by_cases hm : m = mOf c <;> simp [hp, hm]
  · dsimp only [swapKeyTables]
    by_cases hp : pred c = true <;> simp [hp]

private theorem keyTable_swap_mass [Fintype M] [Fintype CT] [DecidableEq M] [Finite K]
    (d : PMF K) (pred : CT → Bool) (mOf : CT → M) (p : (M × CT → K) × (CT → K)) :
    (PMF.pi (fun _ : M × CT => d) (swapKeyTables pred mOf p).1) *
      (PMF.pi (fun _ : CT => d) (swapKeyTables pred mOf p).2) =
      (PMF.pi (fun _ : M × CT => d) p.1) * (PMF.pi (fun _ : CT => d) p.2) := by
  simp only [Cslib.Probability.PMF.pi_apply]
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type, Finset.prod_comm,
    Finset.prod_comm (f := fun m c => d (p.1 (m, c))), ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  by_cases hp : pred c = true
  · rw [← Finset.mul_prod_erase univ (fun m => d ((swapKeyTables pred mOf p).1 (m, c)))
      (mem_univ (mOf c)),
      ← Finset.mul_prod_erase univ (fun m => d (p.1 (m, c))) (mem_univ (mOf c))]
    have hrest :
        ∏ m ∈ univ.erase (mOf c), d ((swapKeyTables pred mOf p).1 (m, c)) =
          ∏ m ∈ univ.erase (mOf c), d (p.1 (m, c)) :=
      Finset.prod_congr rfl fun m hm => by simp [swapKeyTables, hp, (mem_erase.mp hm).1]
    rw [hrest]
    simp only [swapKeyTables, hp, true_and, ↓reduceIte]
    ring
  · simp [swapKeyTables, hp]

/-- Measure-preserving table swap between `H : M × CT → K` and `Hq : CT → K`. -/
theorem bind_keyTable_swap {γ : Type} [Fintype M] [Fintype CT] [DecidableEq M] [Finite K]
    (S : Scheme PK SK M R CT K) (pred : CT → Bool) (mOf : CT → M)
    (F : (M × CT → K) → (CT → K) → PMF γ) :
    (S.keyTable (M × CT)).bind (fun H => (S.keyTable CT).bind fun Hq => F H Hq) =
      (S.keyTable (M × CT)).bind fun H => (S.keyTable CT).bind fun Hq =>
        let p := swapKeyTables pred mOf (H, Hq)
        F p.1 p.2 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  let e := Function.Involutive.toPerm _ (swapKeyTables_involutive (K := K) pred mOf)
  ext y
  simp only [PMF.bind_apply, tsum_fintype]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  conv_lhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hmass := keyTable_swap_mass (ProbComp.eval S.sampleKey) pred mOf p
  simp only [Scheme.keyTable, e, Function.Involutive.coe_toPerm] at hmass ⊢
  rw [← mul_assoc, ← mul_assoc, hmass]

/-- Single-point resampling of `G : M → R` at `m₀` from `S.coinTable`. -/
theorem bind_coinTable_update {γ : Type} [Fintype M] [DecidableEq M] [Finite R]
    (S : Scheme PK SK M R CT K) (m₀ : M) (F : (M → R) → R → PMF γ) :
    S.coinTable.bind (fun G => F G (G m₀)) =
      (ProbComp.eval S.pke.sampleCoins).bind fun r₀ =>
        S.coinTable.bind fun G => F (Function.update G m₀ r₀) r₀ := by
  rw [Scheme.coinTable, ← Cslib.Probability.PMF.bind_pi_update _ m₀ (fun r G => F G r)]
  congr 1 with r₀ : 1
  rw [Cslib.Probability.PMF.pi_update_pure, PMF.bind_map]
  rfl

/-- Resamples the challenge message's `G(m*)` entry in any fixed-key FO-QROM game body using
`bind_coinTable_update`, exposing `rStar` drawn independently from `S.pke.sampleCoins`. -/
theorem foQrom_resample_coinTable {V W : Type} [Fintype M] [Fintype CT] [Fintype V] [Fintype W]
    [DecidableEq M] [Finite R] [Finite K]
    (S : Scheme PK SK M R CT K)
    (step : FOQromResp R K → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (A : FOQromAdversary PK M CT V W K) (b : Bool) (pk : PK)
    (mk : CT → (M → R) → (M × CT → K) → (CT → K) → FOQromQuery M CT → FOQromResp R K) :
    (S.coinTable.bind fun G => (S.keyTable (M × CT)).bind fun H => (S.keyTable CT).bind fun Hq =>
      (ProbComp.eval S.sampleMsg).bind fun mStar => (ProbComp.eval S.sampleKey).bind fun kRand =>
        let cStar := encT S.pke G pk mStar
        let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
        fixedOracleGame step (A.alg ch) (A.norm_init ch).le (mk cStar G H Hq) (A.acc ch)) =
    (ProbComp.eval S.sampleMsg).bind fun mStar =>
      (ProbComp.eval S.pke.sampleCoins).bind fun rStar => S.coinTable.bind fun G =>
        (S.keyTable (M × CT)).bind fun H => (S.keyTable CT).bind fun Hq =>
          (ProbComp.eval S.sampleKey).bind fun kRand =>
            let cStar := S.pke.encDet pk mStar rStar
            let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
            fixedOracleGame step (A.alg ch) (A.norm_init ch).le
              (mk cStar (Function.update G mStar rStar) H Hq) (A.acc ch) := by
  calc _ = (ProbComp.eval S.sampleMsg).bind fun mStar => S.coinTable.bind fun G =>
            (S.keyTable (M × CT)).bind fun H => (S.keyTable CT).bind fun Hq =>
              (ProbComp.eval S.sampleKey).bind fun kRand =>
                let cStar := S.pke.encDet pk mStar (G mStar)
                let ch : KEM.Challenge PK CT K :=
                  ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
                fixedOracleGame step (A.alg ch) (A.norm_init ch).le
                  (mk cStar G H Hq) (A.acc ch) := by
        simp only [encT]
        pmf_swap
    _ = _ := by
        peel_binds mStar
        exact bind_coinTable_update S mStar (fun G rStar =>
          (S.keyTable (M × CT)).bind fun H => (S.keyTable CT).bind fun Hq =>
            (ProbComp.eval S.sampleKey).bind fun kRand =>
              let cStar := S.pke.encDet pk mStar rStar
              let ch : KEM.Challenge PK CT K := ⟨pk, cStar, if b then kRand else H (mStar, cStar)⟩
              fixedOracleGame step (A.alg ch) (A.norm_init ch).le (mk cStar G H Hq) (A.acc ch))

end TableSwaps

end Cslib.Crypto.Protocols.FujisakiOkamoto.QROM
