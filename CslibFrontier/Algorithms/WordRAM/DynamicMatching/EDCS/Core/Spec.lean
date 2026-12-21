/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.BipartiteMatching
public import CslibFrontier.DataStructure.WordRAM.StateTransition

/-!
# Parameters and State-Transition Specification for Dynamic EDCS Matching

This module defines the integer parameter bundle, balanced `(3/2 + ε)` parameter instantiation,
asymptotic charge-budget bounds, and relational state-transition specification for deterministic
fully dynamic `(3/2 + ε)`-approximate maximum bipartite matching via an **Edge-Degree Constrained
Subgraph (EDCS)** (Bernstein–Stein, ICALP 2015 / SODA 2016; Assadi–Bernstein, SOSA 2019), lazy
periodic epoch rebuilding (Gupta–Peng, FOCS 2013), and truncated `K`-phase Hopcroft–Karp
augmentation ([HopcroftKarp1973]; [CLRS2009], Problem 26-6).

## Main definitions

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.Params`: integer parameter bundle `(nL, nR,
  maxEdges, beta, betaScan, gamma, phasesK, epochR)` together with derived threshold, space,
  word-width, and amortized charge quantities.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.balancedParams`: parameter instantiation achieving
  `(3/2 + 1 / invEps)` approximation and `O(invEps^2 * √(max nL nR))` target amortized update
  charge budget.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.AbstractState`, `Op`, `spec`, `initState`,
  `charge`: relational state-transition specification and target amortized charge budget.

## Main results

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.balancedParams_approx`: exact `(3/2 + 1 / invEps)`
  matching approximation inequality for `balancedParams`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.balancedParams_charge_le`: `O(invEps^2 *
  √(max nL nR))` bound on both `insertCharge` and `deleteCharge` in the standard regime
  `invEps ≤ √(max nL nR)`.

## Implementation notes

All threshold, space, word-width, and charge formulas in `Params` are marked `@[expose]` so
downstream Word-RAM layout, invariant, and maintenance proofs can unfold them directly during
address arithmetic (`omega`) and potential accounting.

## References

* [J. E. Hopcroft and R. M. Karp, *An n^{5/2} Algorithm for Maximum Matchings in Bipartite
  Graphs*][HopcroftKarp1973]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapter 17 & Problem 26-6][CLRS2009]
-/

public section

namespace Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

open Cslib.WordRAM
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.DataStructure

/-! ## Parameters and Derived Quantities -/

/-- Integer parameters for the deterministic lazy-scan EDCS dynamic bipartite matching structure. -/
structure Params where
  /-- Number of left vertices. -/
  nL : ℕ
  /-- Number of right vertices. -/
  nR : ℕ
  /-- Maximum simultaneous edge capacity (handle pool size). -/
  maxEdges : ℕ
  /-- Upper degree-sum threshold `β` of the EDCS. -/
  beta : ℕ
  /-- Scan addition threshold `β_scan` (`2γ + 1 ≤ β_scan < β`). -/
  betaScan : ℕ
  /-- Lazy-scan slack `γ ≥ 1`. -/
  gamma : ℕ
  /-- Truncated Hopcroft–Karp phase count `K ≥ 1`. -/
  phasesK : ℕ
  /-- Lazy epoch divisor `R ≥ 2` (epoch length `⌊|M₀| / R⌋`). -/
  epochR : ℕ
  /-- `β_scan ≥ 2γ + 1` ensures `β⁻ = β_scan - 2γ ≥ 1`. -/
  hBetaScan : 2 * gamma + 1 ≤ betaScan
  /-- `β ≥ β_scan + 1` ensures positive potential gap `β - β_scan ≥ 1`. -/
  hBeta : betaScan + 1 ≤ beta
  /-- Positive lazy-scan slack `γ ≥ 1`. -/
  hGamma : 1 ≤ gamma
  /-- At least one Hopcroft–Karp phase. -/
  hK : 1 ≤ phasesK
  /-- Epoch divisor at least `2`. -/
  hR : 2 ≤ epochR

namespace Params

/-- Lower EDCS degree-sum threshold `β⁻ := β_scan - 2γ ≥ 1`. -/
@[expose] def betaLo (P : Params) : ℕ := P.betaScan - 2 * P.gamma

/-- Potential decrease per internal EDCS edge flip `δ_gap := β - β_scan ≥ 1`. -/
@[expose] def deltaGap (P : Params) : ℕ := P.beta - P.betaScan

/-- Upper bound `Δ := max nL nR` on simple-graph vertex degree. -/
@[expose] def maxSide (P : Params) : ℕ := max P.nL P.nR

/-- `P.betaLo` is strictly positive (`1 ≤ P.betaLo`). -/
theorem betaLo_pos (P : Params) : 1 ≤ P.betaLo := by
  have := P.hBetaScan
  unfold betaLo
  omega

/-- Lower EDCS threshold `P.betaLo` is at most upper threshold `P.beta`. -/
theorem betaLo_le_beta (P : Params) : P.betaLo ≤ P.beta := by
  have := P.hBeta
  have := P.hBetaScan
  unfold betaLo
  omega

/-- Potential decrease gap `P.deltaGap` is strictly positive (`1 ≤ P.deltaGap`). -/
theorem deltaGap_pos (P : Params) : 1 ≤ P.deltaGap := by
  have := P.hBeta
  unfold deltaGap
  omega

/-- Numerator coefficient of the exact lazy-epoch EDCS matching approximation inequality. -/
@[expose] def approxNum (P : Params) : ℕ :=
  2 * P.phasesK * P.betaLo * (P.epochR - 1)

/-- Denominator coefficient of the exact lazy-epoch EDCS matching approximation inequality. -/
@[expose] def approxDen (P : Params) : ℕ :=
  P.epochR * ((P.phasesK + 1) * (2 * P.beta + P.betaLo)) + 2 * P.phasesK * P.betaLo

/-- Static memory block size in words (`O(nL + nR + maxEdges + (nL + nR) * betaScan)`). -/
@[expose] def space (P : Params) : ℕ :=
  64 + 14 * P.maxEdges + 17 * P.nL + 15 * P.nR +
    2 * P.nL * P.betaScan + P.nR * P.betaScan + 16

/-- Word-width envelope sufficient for all addresses, parameters, indices, and Hopcroft–Karp
scratch values during execution at base address `base`. -/
@[expose] def wordBound (P : Params) (base : ℕ) : ℕ :=
  base + P.space + 2 * P.beta + P.phasesK + P.epochR + 16

/-- Overfull-scan budget per popped vertex in `overfullStackL/R`. -/
@[expose] def cOv (P : Params) : ℕ := 80 * P.betaScan + 90

/-- Full `G`-incident-list scan cost per lazy rescan (`O(Δ)`). -/
@[expose] def cScFull (P : Params) : ℕ := 60 * P.maxSide + 100

/-- Per-unit scan potential coefficient `C_sc = ⌈(cScFull + 80) / (γ + 1)⌉ + 1`. -/
@[expose] def cSc (P : Params) : ℕ := (P.cScFull + 80 + P.gamma) / (P.gamma + 1) + 1

/-- EDCS flip potential multiplier `K_flip`. -/
@[expose] def kFlip (P : Params) : ℕ :=
  (max (320 + 2 * P.cOv) (320 + 2 * P.cSc + 160) + P.deltaGap - 1) / P.deltaGap + 1

/-- Coarse EDCS ratio multiplier `(2β + 2β⁻) / β⁻ + 1` bounding `μ(G₀) / |M₀|`. -/
@[expose] def ratioFactor (P : Params) : ℕ := (2 * P.beta + 2 * P.betaLo) / P.betaLo + 1

/-- Per-update epoch potential deposit `C_epoch`. -/
@[expose] def cEpoch (P : Params) : ℕ :=
  40 * P.epochR + (260 * P.phasesK + 300) * P.beta * (P.ratioFactor * P.epochR + 1) +
    64 * P.phasesK + 300

/-- Amortized Word-RAM instruction budget for `insertEdge`. -/
@[expose] def insertCharge (P : Params) : ℕ :=
  P.kFlip * (P.beta + P.betaScan) + 2 * P.cOv + P.cEpoch + 400

/-- Amortized Word-RAM instruction budget for `deleteEdge`. -/
@[expose] def deleteCharge (P : Params) : ℕ :=
  2 * P.cSc + 160 + P.cEpoch + 500

end Params

/-! ## Balanced `(3/2 + ε)` Parameter Regime -/

/-- Balanced parameter instantiation for target precision `ε = 1 / invEps` (`invEps ≥ 1`):
sets `γ = max 1 (⌊√Δ⌋ / invEps)`, `β⁻ = 8 * invEps * γ`, `β_scan = β⁻ + 2γ`, `β = β⁻ + 4γ`,
`K = 16 * invEps`, `R = 16 * invEps`. -/
@[expose] def balancedParams (nL nR maxEdges invEps : ℕ) (hEps : 1 ≤ invEps) : Params where
  nL := nL
  nR := nR
  maxEdges := maxEdges
  gamma := max 1 (Nat.sqrt (max nL nR) / invEps)
  betaScan := 8 * invEps * max 1 (Nat.sqrt (max nL nR) / invEps) +
    2 * max 1 (Nat.sqrt (max nL nR) / invEps)
  beta := 8 * invEps * max 1 (Nat.sqrt (max nL nR) / invEps) +
    4 * max 1 (Nat.sqrt (max nL nR) / invEps)
  phasesK := 16 * invEps
  epochR := 16 * invEps
  hBetaScan := by
    have hg : 1 ≤ max 1 (Nat.sqrt (max nL nR) / invEps) := le_max_left _ _
    nlinarith
  hBeta := by
    have hg : 1 ≤ max 1 (Nat.sqrt (max nL nR) / invEps) := le_max_left _ _
    omega
  hGamma := le_max_left _ _
  hK := by omega
  hR := by omega

/-- `balancedParams` achieves the exact `(3/2 + 1 / invEps)` matching approximation ratio:
`2 * invEps * |M'| ≤ (3 * invEps + 2) * |M|` whenever `approxNum * |M'| ≤ approxDen * |M|`. -/
theorem balancedParams_approx {nL nR maxEdges invEps : ℕ} (hEps : 1 ≤ invEps)
    {mCard optCard : ℕ}
    (happrox : (balancedParams nL nR maxEdges invEps hEps).approxNum * optCard ≤
      (balancedParams nL nR maxEdges invEps hEps).approxDen * mCard) :
    2 * invEps * optCard ≤ (3 * invEps + 2) * mCard := by
  set P := balancedParams nL nR maxEdges invEps hEps
  set g := max 1 (Nat.sqrt (max nL nR) / invEps)
  have hg : 1 ≤ g := le_max_left _ _
  have hblo : P.betaLo = 8 * invEps * g := by
    dsimp only [P, g, balancedParams, Params.betaLo]
    omega
  have hnum : P.approxNum = 2 * (16 * invEps) * (8 * invEps * g) * (16 * invEps - 1) := by
    unfold Params.approxNum
    rw [hblo]
    rfl
  have hden : P.approxDen =
      (16 * invEps) * ((16 * invEps + 1) * (2 * (8 * invEps * g + 4 * g) + 8 * invEps * g)) +
      2 * (16 * invEps) * (8 * invEps * g) := by
    unfold Params.approxDen
    rw [hblo]
    rfl
  have hnum_pos : 0 < P.approxNum := by
    rw [hnum]
    have : 1 ≤ 16 * invEps - 1 := by omega
    positivity
  -- Verify `2 * invEps * approxDen ≤ (3 * invEps + 2) * approxNum` via explicit polynomial surplus.
  have hratio : 2 * invEps * P.approxDen ≤ (3 * invEps + 2) * P.approxNum := by
    rw [hnum, hden]
    obtain ⟨e, rfl⟩ : ∃ e, invEps = e + 1 := ⟨invEps - 1, by omega⟩
    rw [show 16 * (e + 1) - 1 = 16 * e + 15 by omega]
    have hdiff : (3 * (e + 1) + 2) * (2 * (16 * (e + 1)) * (8 * (e + 1) * g) * (16 * e + 15)) =
        2 * (e + 1) * ((16 * (e + 1)) * ((16 * (e + 1) + 1) *
          (2 * (8 * (e + 1) * g + 4 * g) + 8 * (e + 1) * g)) +
          2 * (16 * (e + 1)) * (8 * (e + 1) * g)) +
        (2048 * e + 1280) * (e + 1) ^ 2 * g := by ring
    omega
  apply Nat.le_of_mul_le_mul_right _ hnum_pos
  calc 2 * invEps * optCard * P.approxNum
      = 2 * invEps * (P.approxNum * optCard) := by ring
    _ ≤ 2 * invEps * (P.approxDen * mCard) := Nat.mul_le_mul_left _ happrox
    _ = (2 * invEps * P.approxDen) * mCard := by ring
    _ ≤ ((3 * invEps + 2) * P.approxNum) * mCard := Nat.mul_le_mul_right _ hratio
    _ = (3 * invEps + 2) * mCard * P.approxNum := by ring

/-- In the standard asymptotic regime `invEps ≤ √(max nL nR)` (i.e. `√Δ ≥ 1/ε`), both
`insertCharge` and `deleteCharge` of `balancedParams` are bounded by
`O(invEps^2 * √(max nL nR))`. -/
theorem balancedParams_charge_le {nL nR maxEdges invEps : ℕ}
    (hEps : 1 ≤ invEps) (hSqrt : invEps ≤ Nat.sqrt (max nL nR)) :
    (balancedParams nL nR maxEdges invEps hEps).insertCharge ≤
      6000000 * invEps ^ 2 * Nat.sqrt (max nL nR) ∧
    (balancedParams nL nR maxEdges invEps hEps).deleteCharge ≤
      6000000 * invEps ^ 2 * Nat.sqrt (max nL nR) := by
  set P := balancedParams nL nR maxEdges invEps hEps
  set s := Nat.sqrt (max nL nR)
  -- Phase 1: Establish scale bounds on `γ`, `β`, `β_scan`, `β⁻`, and `δ_gap`.
  have hs_ge : 1 ≤ s := le_trans hEps hSqrt
  have hg_eq : P.gamma = s / invEps :=
    Nat.max_eq_right ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
  have hg_pos : 1 ≤ P.gamma := P.hGamma
  have hg_le : P.gamma * invEps ≤ s := hg_eq ▸ Nat.div_mul_le_self s invEps
  have hs_le_2g : s ≤ 2 * P.gamma * invEps := by
    have hlt := hg_eq ▸ Nat.lt_div_mul_add (a := s) (b := invEps) (by omega)
    nlinarith only [hlt, hg_pos, hEps]
  have hmax_le : P.maxSide ≤ 4 * s ^ 2 := by
    have hlt : max nL nR < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (max nL nR)
    dsimp only [P, balancedParams, Params.maxSide]
    nlinarith only [hlt, hs_ge]
  have hbeta_eq : P.beta = 8 * invEps * P.gamma + 4 * P.gamma := rfl
  have hbetaScan_eq : P.betaScan = 8 * invEps * P.gamma + 2 * P.gamma := rfl
  have hbeta_le : P.beta ≤ 12 * s := by nlinarith only [hbeta_eq, hg_le, hEps]
  have hbetaScan_le : P.betaScan ≤ 10 * s := by nlinarith only [hbetaScan_eq, hg_le, hEps]
  have hblo_eq : P.betaLo = 8 * invEps * P.gamma := by
    dsimp only [Params.betaLo]
    omega
  have hdg_eq : P.deltaGap = 2 * P.gamma := by
    dsimp only [Params.deltaGap]
    omega
  have he2_pos : 1 ≤ invEps ^ 2 := Nat.one_le_pow 2 invEps (by omega)
  have hes_pos : 1 ≤ invEps * s := Nat.mul_pos hEps hs_ge
  have hunit : 1 ≤ invEps ^ 2 * s := Nat.mul_pos he2_pos hs_ge
  have hs_es : s ≤ invEps * s := Nat.le_mul_of_pos_left s hEps
  have hs_le_e2s : s ≤ invEps ^ 2 * s := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right s he2_pos
  have hes_le_e2s : invEps * s ≤ invEps ^ 2 * s := by
    have : invEps ≤ invEps ^ 2 := by
      simpa only [sq, Nat.mul_one] using Nat.mul_le_mul_left invEps hEps
    exact Nat.mul_le_mul_right s this
  -- Phase 2: Bound the derived cost multipliers (`cOv`, `cSc`, `kFlip`, `ratioFactor`, `cEpoch`).
  have hcOv_le : P.cOv ≤ 890 * s := by
    dsimp only [Params.cOv]
    omega
  have hcScFull_le : P.cScFull ≤ 340 * s ^ 2 := by
    dsimp only [Params.cScFull]
    have : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s hs_ge
    omega
  have hcSc_le : P.cSc ≤ 690 * (invEps * s) := by
    dsimp only [Params.cSc]
    have hnum_le : P.cScFull + 80 + P.gamma ≤ (P.gamma + 1) * (689 * (invEps * s)) := by
      nlinarith only [hcScFull_le, hs_le_2g, hg_le, hg_pos, hes_pos, hs_es, hEps]
    have hdiv_le := Nat.div_le_of_le_mul hnum_le
    omega
  have hkFlip_le : P.kFlip ≤ 2200 * invEps ^ 2 := by
    dsimp only [Params.kFlip]
    rw [hdg_eq]
    have hmax_bound : max (320 + 2 * P.cOv) (320 + 2 * P.cSc + 160) ≤ 2100 * (invEps * s) :=
      max_le (by omega) (by omega)
    have hmul_s : invEps * s ≤ 2 * P.gamma * invEps ^ 2 := by nlinarith only [hs_le_2g, hEps]
    have hnum_le : max (320 + 2 * P.cOv) (320 + 2 * P.cSc + 160) + 2 * P.gamma - 1 ≤
        (2 * P.gamma) * (2199 * invEps ^ 2) := by
      have h1 : (2 * P.gamma) * (2199 * invEps ^ 2) = 2199 * (2 * P.gamma * invEps ^ 2) := by ring
      have h2 : 2 * P.gamma ≤ 2 * P.gamma * invEps ^ 2 := Nat.le_mul_of_pos_right _ he2_pos
      omega
    have hdiv_le := Nat.div_le_of_le_mul hnum_le
    omega
  have hrf_le : P.ratioFactor ≤ 6 := by
    dsimp only [Params.ratioFactor]
    have hdiv_le : (2 * P.beta + 2 * P.betaLo) / P.betaLo ≤ 5 :=
      Nat.div_le_of_le_mul (by nlinarith only [hbeta_eq, hblo_eq, hEps, hg_pos])
    omega
  have hcEpoch_le : P.cEpoch ≤ 5500000 * (invEps ^ 2 * s) := by
    dsimp only [Params.cEpoch]
    rw [show P.phasesK = 16 * invEps from rfl, show P.epochR = 16 * invEps from rfl]
    have hrfR : P.ratioFactor * (16 * invEps) + 1 ≤ 97 * invEps := by nlinarith only [hrf_le, hEps]
    have hterm : (260 * (16 * invEps) + 300) * P.beta * (P.ratioFactor * (16 * invEps) + 1) ≤
        5191440 * (invEps ^ 2 * s) := by
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul (show 260 * (16 * invEps) + 300 ≤ 4460 * invEps by
        omega) hbeta_le) hrfR
      have h2 : 4460 * invEps * (12 * s) * (97 * invEps) = 5191440 * (invEps ^ 2 * s) := by ring
      omega
    have h2 : invEps ≤ invEps ^ 2 * s := by nlinarith only [hEps, hs_ge]
    omega
  -- Phase 3: Assemble the `insertCharge` and `deleteCharge` bounds.
  have h3 : 6000000 * invEps ^ 2 * s = 6000000 * (invEps ^ 2 * s) := by ring
  refine ⟨?_, ?_⟩
  · dsimp only [Params.insertCharge]
    have h1 : P.kFlip * (P.beta + P.betaScan) ≤ (2200 * invEps ^ 2) * (22 * s) :=
      Nat.mul_le_mul hkFlip_le (by omega)
    have h2 : (2200 * invEps ^ 2) * (22 * s) = 48400 * (invEps ^ 2 * s) := by ring
    omega
  · dsimp only [Params.deleteCharge]
    omega

/-! ## Relational State-Transition Specification -/

/-- Relational abstract state for dynamic approximate bipartite matching: simple bipartite graph
`graph`, handle allocation map `handleEdge`, and a certified matching `matching ⊆ graph` meeting
the exact lazy-epoch EDCS approximation bound. -/
structure AbstractState (P : Params) where
  /-- Simple bipartite graph adjacency indicator. -/
  graph : Fin P.nL × Fin P.nR → Bool
  /-- Active edge handles (`some (u, v)` if handle is allocated, `none` if free). -/
  handleEdge : Fin P.maxEdges → Option (Fin P.nL × Fin P.nR)
  /-- Currently maintained matching. -/
  matching : Finset (Fin P.nL × Fin P.nR)
  /-- `matching` is a valid matching in `graph`. -/
  isMatching : IsMatching graph matching
  /-- Exact `(3/2 + ε)`-EDCS lazy-epoch approximation guarantee against every matching of
  `graph`. -/
  approx_bound : ∀ M' : Finset (Fin P.nL × Fin P.nR),
    IsMatching graph M' →
    P.approxNum * M'.card ≤ P.approxDen * matching.card

/-- Empty initial abstract state (zero edges, all handles free, empty matching). -/
@[expose] def initState (P : Params) : AbstractState P where
  graph := fun _ => false
  handleEdge := fun _ => none
  matching := ∅
  isMatching := ⟨fun _ h => absurd h (Finset.notMem_empty _),
    fun _ _ _ h => absurd h (Finset.notMem_empty _),
    fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
  approx_bound := fun M' hM' => by
    have h0 : M' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he => by
      have := hM'.1 e he
      simp at this
    rw [h0]
    simp

/-- Operations supported by the dynamic approximate bipartite matching structure. -/
inductive Op (P : Params) where
  /-- Insert non-present edge `(u, v)` and return its allocated edge handle. -/
  | insertEdge (u : Fin P.nL) (v : Fin P.nR)
  /-- Delete the alive edge at handle `h`. -/
  | deleteEdge (h : Fin P.maxEdges)
  /-- Query the cardinality of the maintained matching (target charge `18`). -/
  | queryCard
  /-- Query the current matched partner of left vertex `u` (target charge `18`). -/
  | queryPartner (u : Fin P.nL)

/-- Canonical `ResultType` of each dynamic matching operation. -/
@[expose] def opResultType (P : Params) : Op P → ResultType
  | .insertEdge _ _ => .fin P.maxEdges
  | .deleteEdge _ => .unit
  | .queryCard => .nat
  | .queryPartner _ => .option (.fin P.nR)

/-- Dependent result type of each dynamic matching operation. -/
abbrev Op.Result (P : Params) : Op P → Type
  | .insertEdge _ _ => Fin P.maxEdges
  | .deleteEdge _ => PUnit
  | .queryCard => ℕ
  | .queryPartner _ => Option (Fin P.nR)

/-- `Op.Result P o` agrees definitionally with `(opResultType P o).Value`. -/
theorem opResultType_eq (P : Params) (o : Op P) :
    Op.Result P o = (opResultType P o).Value := by
  cases o <;> rfl

/-- Relational state-transition specification of dynamic `(3/2 + ε)`-approximate bipartite matching.
Queries return the exact cardinality / partner of the maintained matching; updates faithfully
update `graph` and `handleEdge` and may maintain any matching satisfying `AbstractState.isMatching`
and `AbstractState.approx_bound`. -/
@[expose] def spec (P : Params) : StateTransitionSpec where
  State := AbstractState P
  Op := Op P
  Result := Op.Result P
  valid s o :=
    match o with
    | .insertEdge u v => s.graph (u, v) = false ∧ ∃ h : Fin P.maxEdges, s.handleEdge h = none
    | .deleteEdge h => ∃ e, s.handleEdge h = some e
    | .queryCard => True
    | .queryPartner _ => True
  step s o s' a :=
    match o, a with
    | .insertEdge u v, h =>
      s.handleEdge h = none ∧
      s'.handleEdge = Function.update s.handleEdge h (some (u, v)) ∧
      s'.graph = Function.update s.graph (u, v) true
    | .deleteEdge h, _ =>
      ∃ e, s.handleEdge h = some e ∧
        s'.handleEdge = Function.update s.handleEdge h none ∧
        s'.graph = Function.update s.graph e false
    | .queryCard, c => s' = s ∧ c = s.matching.card
    | .queryPartner u, res =>
      s' = s ∧
        match res with
        | none => ∀ v, (u, v) ∉ s.matching
        | some v => (u, v) ∈ s.matching

/-- Target amortized Word-RAM charge budget for `spec P` (certified on the `Basis.standard`
implementation in `EDCS.Maintenance` and `EDCS`). -/
@[expose] def charge (P : Params) : AbstractState P → Op P → ℕ
  | _, .insertEdge _ _ => P.insertCharge
  | _, .deleteEdge _ => P.deleteCharge
  | _, .queryCard => 18
  | _, .queryPartner _ => 18

end Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

end
