/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import CslibFrontier.Crypto.Protocols.MPC.Broadcast
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear

/-!
# BGW Semi-Honest Arithmetic MPC Gates and Degree-Reduction Protocol

This module formalizes the degree-reduction algebra and synchronous $m$-party
Ben-Or–Goldwasser–Wigderson (BGW) semi-honest arithmetic gate protocols over finite fields
([BenOrGoldwasserWigderson1988]; [GennaroRabinRabin1998]; [AsharovLindell2017];
[Goldreich2004]; [KatzLindell2020]), building on the Shamir secret-sharing homomorphisms and
unauthorized-coalition marginal uniformity in
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear`:

1. **BGW Multiplication Step and Degree-Reduction Algebra ($2t < |\text{Party}|$):**
   - In Asharov–Lindell ([AsharovLindell2017]; numbering as in the full version, ePrint
     2011/136), Section 4.3 (Protocol 4.5, Proposition 4.6, Protocol 4.7, Claims 4.8–4.9, and
     Proposition 4.10) presents the classical two-step
     *randomize-then-reduce* multiplication gate, where parties first add a degree-$2t$ zero-share
     (`bgwMulStep params r₁ a r₂ b r_z`, reconstructing to $a \cdot b$ via
     `reconstruct_bgwMulStep_eq_mul`) and then apply a linear degree-reduction step, whereas
     Section 6.1 explicitly describes the **Gennaro–Rabin–Rabin (GRR, [GennaroRabinRabin1998])
     one-step degree-reduction simplification**, in which each party $j$ directly reshares its
     degree-$2t$ product $a_j \cdot b_j$ using a fresh degree-$t$ Shamir polynomial and all
     parties take a Lagrange linear combination without a separate randomization step.
   - **Commutativity of Lagrange Reconstruction and Shamir Sharing (`bgwDegreeReduceShare_share`):**
     when each party $j$ reshares its intermediate value $d_j$ using fresh degree-$t$ Shamir
     randomness $r_{\text{sub}}(j)$, and each party $i$ applies Lagrange reconstruction
     (`bgwDegreeReduceShare`) to its column of received sub-shares, the result equals party $i$'s
     genuine degree-$t$ Shamir share of `Polynomial.reconstruct params.point d` under combined
     randomness `bgwReducedRandomness params r_sub`. This establishes correctness for both the
     one-step GRR resharing of $a_j \cdot b_j$ (`bgwDegreeReduceShare_mul_eq_share`,
     `reconstruct_bgwDegreeReduceShare_mul_eq_mul`) and the two-step zero-randomized intermediate
     values (`bgwDegreeReduceShare_bgwMulStep_eq_share`).
2. **1-Round Synchronous BGW/GRR Degree-Reduction Multiplication Gate
   (`bgwDegreeReductionProtocol`):**
   - Formalizes the 1-round $m$-party GRR degree-reduction multiplication gate over `noOracleSpec`
     ([GennaroRabinRabin1998]; [AsharovLindell2017], Section 6.1) using `allToAllStepsWith` and
     `receivedScheduleOfInbox` from `CslibFrontier.Crypto.Protocols.MPC.AllToAll`.
   - Every supported execution on degree-$t$ shares of $a, b$ ($2t < m$) outputs genuine
     degree-$t$ Shamir shares of $a \cdot b$ (`output_bgwDegreeReductionProtocol_eq_share_mul`,
     `reconstruct_output_bgwDegreeReductionProtocol_eq_mul`).
   - For every coalition $I$ with $|I| \le t$, the marginal distribution of $I$'s views equals
     `bgwDegreeReductionViewSim` (`map_restrict_evalWith_bgwDegreeReductionProtocol`,
     following [AsharovLindell2017], Section 3.2, Claims 3.2 and 3.4), depending only on $I$'s own
     input share pairs and independent of honest parties' inputs. This is an information-theoretic
     `ProbComp.eval` view-only step with no polynomial-time simulator certificate or joint
     view-and-honest-output simulation (#5293).
3. **2-Round Synchronous BGW Sum Protocol (`bgwSumProtocol`):**
   - Formalizes the 2-round $m$-party BGW input-sharing, local addition, and output-reconstruction
     protocol over `noOracleSpec` ([AsharovLindell2017], Section 4.2, Protocol 4.1 and Claim 4.3,
     specialized to addition gates only; general arithmetic-circuit composition with multiplication
     gates remains open in #5293).
   - Proves exact output correctness (`output_bgwSumProtocol`) and full joint view-and-output
     $t$-privacy `PerfectSemiHonestPrivateLe` (`perfectSemiHonestPrivateLe_bgwSum`,
     [AsharovLindell2017], Section 2.1, Definition 2.1) for all coalitions $I$ with $|I| \le t$,
     at the information-theoretic `ProbComp.eval` level with no polynomial-time simulator
     certificate (#5293).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.BGW.bgwMulStep`: degree-$2t$ zero-randomized BGW multiplication step.
* `Cslib.Crypto.Protocols.MPC.BGW.bgwReducedRandomness`,
  `Cslib.Crypto.Protocols.MPC.BGW.bgwDegreeReduceShare`: Lagrange-recombined degree-$t$ randomness
  and BGW degree-reduction share recombination.
* `Cslib.Crypto.Protocols.MPC.BGW.bgwDegreeReductionProtocol`,
  `Cslib.Crypto.Protocols.MPC.BGW.bgwDegreeReductionViewSim`: 1-round synchronous $m$-party
  BGW/GRR degree-reduction multiplication gate protocol and $t$-private coalition view simulator.
* `Cslib.Crypto.Protocols.MPC.BGW.bgwSumSchedule`,
  `Cslib.Crypto.Protocols.MPC.BGW.bgwSumFunctionality`,
  `Cslib.Crypto.Protocols.MPC.BGW.bgwSumProtocol`,
  `Cslib.Crypto.Protocols.MPC.BGW.bgwSumSim`: 2-round synchronous $m$-party BGW sum protocol and
  $t$-private coalition simulator.

## Main results

* `Cslib.Crypto.Protocols.MPC.BGW.bgwMulStep_eq_eval_sharingPolynomial`,
  `Cslib.Crypto.Protocols.MPC.BGW.reconstruct_bgwMulStep_eq_mul`: algebraic evaluation and
  Lagrange reconstruction of `bgwMulStep` for $2t < |\text{Party}|$.
* `Cslib.Crypto.Protocols.MPC.BGW.bgwDegreeReduceShare_share`,
  `Cslib.Crypto.Protocols.MPC.BGW.bgwDegreeReduceShare_mul_eq_share`,
  `Cslib.Crypto.Protocols.MPC.BGW.bgwDegreeReduceShare_bgwMulStep_eq_share`,
  `Cslib.Crypto.Protocols.MPC.BGW.reconstruct_bgwDegreeReduceShare_mul_eq_mul`: commutativity of
  Lagrange reconstruction with Shamir sharing and correctness of BGW degree reduction.
* `Cslib.Crypto.Protocols.MPC.BGW.output_bgwDegreeReductionProtocol_eq_share_mul`,
  `Cslib.Crypto.Protocols.MPC.BGW.reconstruct_output_bgwDegreeReductionProtocol_eq_mul`,
  `Cslib.Crypto.Protocols.MPC.BGW.map_restrict_evalWith_bgwDegreeReductionProtocol`: degree-$t$
  output correctness and coalition view simulation of `bgwDegreeReductionProtocol`.
* `Cslib.Crypto.Protocols.MPC.BGW.output_bgwSumProtocol`,
  `Cslib.Crypto.Protocols.MPC.BGW.perfectSemiHonestPrivateLe_bgwSum`: output correctness and
  full joint view-and-output $t$-privacy of `bgwSumProtocol`.

## References

* [A. Shamir, *How to Share a Secret*][Shamir1979].
* [M. Ben-Or, S. Goldwasser, A. Wigderson, *Completeness Theorems for Non-Cryptographic
  Fault-Tolerant Distributed Computation*][BenOrGoldwasserWigderson1988].
* [R. Gennaro, M. O. Rabin, T. Rabin, *Simplified VSS and Fast-Track Multiparty Computations with
  Applications to Threshold Cryptography*][GennaroRabinRabin1998].
* [G. Asharov, Y. Lindell, *A Full Proof of the BGW Protocol for Perfectly Secure Multiparty
  Computation*][AsharovLindell2017].
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Chapter 7.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.BGW

open Cslib.Probability Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.SecretSharing.Shamir
open scoped ENNReal NNReal

section DegreeReductionAlgebra

variable {F Party : Type*} [Field F] [Fintype Party]

/-! ### 1. BGW multiplication step and degree-reduction algebra -/

/-- Local BGW degree-$2t$ zero-randomized multiplication step ([AsharovLindell2017], Section 4.3,
Protocol 4.5, steps 1–2): party `i` multiplies its degree-$t$ shares of `a` and `b` and adds a
degree-$2t$ Shamir share of `0` with randomness `r_z : Fin (2 * params.threshold) → F`. -/
@[expose] noncomputable def bgwMulStep (params : Params F Party)
    (r₁ : Randomness params) (a : F) (r₂ : Randomness params) (b : F)
    (r_z : Fin (2 * params.threshold) → F) (i : Party) : F :=
  share params r₁ a i * share params r₂ b i +
    (Polynomial.sharingPolynomial 0
      (Polynomial.tailPolynomial (2 * params.threshold) r_z)).eval (params.point i)

/-- `bgwMulStep` evaluates the degree-$\le 2t$ sharing polynomial of `a * b` with tail randomness
`mulTailCoeffs a r₁ b r₂ + r_z`. -/
theorem bgwMulStep_eq_eval_sharingPolynomial (params : Params F Party)
    (r₁ : Randomness params) (a : F) (r₂ : Randomness params) (b : F)
    (r_z : Fin (2 * params.threshold) → F) (i : Party) :
    bgwMulStep params r₁ a r₂ b r_z i =
      (Polynomial.sharingPolynomial (a * b)
        (Polynomial.tailPolynomial (2 * params.threshold)
          (mulTailCoeffs a r₁ b r₂ + r_z))).eval (params.point i) := by
  rw [bgwMulStep, ← eval_sharingPolynomial_mul, ← _root_.Polynomial.eval_add,
    ← Polynomial.sharingPolynomial_add, add_zero, ← Polynomial.tailPolynomial_add]

/-- When `2 * params.threshold < Fintype.card Party` ($t < n / 2$), Lagrange reconstruction of
`bgwMulStep` across all parties recovers `a * b`. -/
theorem reconstruct_bgwMulStep_eq_mul (params : Params F Party)
    (h2t : 2 * params.threshold < Fintype.card Party)
    (r₁ : Randomness params) (a : F) (r₂ : Randomness params) (b : F)
    (r_z : Fin (2 * params.threshold) → F) :
    Polynomial.reconstruct params.point (bgwMulStep params r₁ a r₂ b r_z) = a * b := by
  rw [funext (bgwMulStep_eq_eval_sharingPolynomial params r₁ a r₂ b r_z)]
  exact Polynomial.reconstruct_sharingPolynomial_eq_secret params.point_injective <|
    (Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ
      (a * b) (2 * params.threshold) (mulTailCoeffs a r₁ b r₂ + r_z)).trans_le
      (by exact_mod_cast Nat.succ_le_of_lt h2t)

/-- Combined degree-$t$ Shamir randomness resulting from Lagrange recombination of per-party
resharing polynomials `r_sub : Party → Randomness params` ([GennaroRabinRabin1998];
[AsharovLindell2017], Section 6.1). -/
@[expose] noncomputable def bgwReducedRandomness (params : Params F Party)
    (r_sub : Party → Randomness params) : Randomness params :=
  ∑ j : Party, Polynomial.lagrangeWeightAtZero params.point j • r_sub j

/-- BGW degree-reduction recombination step ([GennaroRabinRabin1998]; [AsharovLindell2017],
Section 6.1): party `i` applies Lagrange reconstruction at zero (`Polynomial.reconstruct
params.point`) to the column `j ↦ subShares j i` of sub-shares sent to `i`. -/
@[expose] noncomputable def bgwDegreeReduceShare (params : Params F Party)
    (subShares : Party → Party → F) (i : Party) : F :=
  Polynomial.reconstruct params.point (fun j => subShares j i)

/-- **Commutativity of Lagrange Reconstruction and Shamir Sharing** ([GennaroRabinRabin1998];
[AsharovLindell2017], Section 6.1): when each party `j` shares its intermediate value `d j` using
degree-$t$ Shamir randomness `r_sub j`, applying `bgwDegreeReduceShare` at party `i` yields party
`i`'s degree-$t$ Shamir share of `Polynomial.reconstruct params.point d` under randomness
`bgwReducedRandomness params r_sub`. -/
theorem bgwDegreeReduceShare_share (params : Params F Party)
    (r_sub : Party → Randomness params) (d : Party → F) (i : Party) :
    bgwDegreeReduceShare params (fun j k => share params (r_sub j) (d j) k) i =
      share params (bgwReducedRandomness params r_sub)
        (Polynomial.reconstruct params.point d) i := by
  simp only [bgwDegreeReduceShare, bgwReducedRandomness,
    Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero]
  rw [share_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (d j), share_smul, mul_comm]

/-- When `2 * params.threshold < Fintype.card Party`, BGW degree reduction on the unmasked product
shares `d j = share params r₁ a j * share params r₂ b j` produces a genuine degree-$t$ Shamir
sharing of `a * b` ([GennaroRabinRabin1998]; [AsharovLindell2017], Section 6.1). -/
theorem bgwDegreeReduceShare_mul_eq_share (params : Params F Party)
    (h2t : 2 * params.threshold < Fintype.card Party)
    (r₁ r₂ : Randomness params) (a b : F)
    (r_sub : Party → Randomness params) (i : Party) :
    bgwDegreeReduceShare params
        (fun j k => share params (r_sub j) (share params r₁ a j * share params r₂ b j) k) i =
      share params (bgwReducedRandomness params r_sub) (a * b) i := by
  rw [bgwDegreeReduceShare_share, reconstruct_mul_share_eq_mul params h2t]

/-- When `2 * params.threshold < Fintype.card Party`, BGW degree reduction on the degree-$2t$
zero-randomized product shares `bgwMulStep params r₁ a r₂ b r_z` also produces a genuine degree-$t$
Shamir sharing of `a * b`. -/
theorem bgwDegreeReduceShare_bgwMulStep_eq_share (params : Params F Party)
    (h2t : 2 * params.threshold < Fintype.card Party)
    (r₁ : Randomness params) (a : F) (r₂ : Randomness params) (b : F)
    (r_z : Fin (2 * params.threshold) → F) (r_sub : Party → Randomness params) (i : Party) :
    bgwDegreeReduceShare params
        (fun j k => share params (r_sub j) (bgwMulStep params r₁ a r₂ b r_z j) k) i =
      share params (bgwReducedRandomness params r_sub) (a * b) i := by
  rw [bgwDegreeReduceShare_share, reconstruct_bgwMulStep_eq_mul params h2t]

/-- Any degree-$t$ authorized coalition `s` (`params.threshold + 1 ≤ s.card`) reconstructs `a * b`
from the BGW degree-reduced shares whenever `2 * params.threshold < Fintype.card Party`. -/
theorem reconstruct_bgwDegreeReduceShare_mul_eq_mul (params : Params F Party)
    (h2t : 2 * params.threshold < Fintype.card Party)
    (r₁ r₂ : Randomness params) (a b : F) (r_sub : Party → Randomness params)
    {s : Finset Party} (hs : authorized params s) :
    reconstruct params s
      (fun i : s => bgwDegreeReduceShare params
        (fun j k => share params (r_sub j) (share params r₁ a j * share params r₂ b j) k) i) =
      a * b := by
  rw [funext fun i : s => bgwDegreeReduceShare_mul_eq_share params h2t r₁ r₂ a b r_sub i]
  exact reconstruct_share_eq_secret params (bgwReducedRandomness params r_sub) (a * b) hs

end DegreeReductionAlgebra

/-! ### 2. Synchronous $m$-party BGW gate protocols and $t$-privacy -/

section Protocols

variable {F : Type} [Field F]

/-- Additive group homomorphism extracting corrupted parties' coins `I → Randomness params` and
honest parties' zero-secret sub-shares `Iᶜ → I → F` from all parties' coins
`Fin m → Randomness params`. -/
private noncomputable def degreeReductionCoinsHom {m : ℕ} (params : Params F (Fin m))
    (I : Finset (Fin m)) :
    (Fin m → Randomness params) →+
      (((i : I) → Randomness params) × ((s : (Iᶜ : Finset (Fin m))) → (I → F))) where
  toFun r := (I.restrict r, fun s i => share params (r s.val) 0 i.val)
  map_zero' := by
    refine Prod.ext rfl ?_
    ext s i
    exact share_zero params i.val
  map_add' r₁ r₂ := by
    refine Prod.ext rfl ?_
    ext s i
    simpa using share_add params (r₁ s.val) (r₂ s.val) 0 0 i.val

private theorem degreeReductionCoinsHom_surjective {m : ℕ} (params : Params F (Fin m))
    (I : Finset (Fin m)) (hI : I.card ≤ params.threshold) :
    Function.Surjective (degreeReductionCoinsHom params I) := by
  rintro ⟨rI, h0⟩
  classical
  refine ⟨fun s => if hs : s ∈ I then rI ⟨s, hs⟩ else interpCoeffs params I hI 0
    (h0 ⟨s, Finset.mem_compl.mpr hs⟩), Prod.ext ?_ ?_⟩
  · ext ⟨i, hi⟩ k
    simp [degreeReductionCoinsHom, Finset.restrict, hi]
  · ext ⟨s, hs⟩ i
    simp [degreeReductionCoinsHom, Finset.mem_compl.mp hs]

/-- Additive group homomorphism mapping `r : Fin m → Randomness params` to
`(∑ s, r s, I.restrict r, fun (s : Iᶜ.erase j₀) (i : I) => share params (r s.1) 0 i.1)`. -/
private noncomputable def bgwSumCoinsHom {m : ℕ} (params : Params F (Fin m))
    (I : Finset (Fin m)) (j₀ : Fin m) :
    (Fin m → Randomness params) →+
      (Randomness params × ((i : I) → Randomness params) ×
        ((s : (Iᶜ.erase j₀ : Finset (Fin m))) → (I → F))) where
  toFun r :=
    (∑ s : Fin m, r s, I.restrict r, fun s i => share params (r s.val) 0 i.val)
  map_zero' := by
    refine Prod.ext (by simp) (Prod.ext rfl ?_)
    ext s i
    exact share_zero params i.val
  map_add' r₁ r₂ := by
    refine Prod.ext (by simp [Finset.sum_add_distrib]) (Prod.ext rfl ?_)
    ext s i
    simpa using share_add params (r₁ s.val) (r₂ s.val) 0 0 i.val

private theorem bgwSumCoinsHom_surjective {m : ℕ} (params : Params F (Fin m))
    (I : Finset (Fin m)) (hI : I.card ≤ params.threshold)
    (j₀ : Fin m) (hj₀ : j₀ ∉ I) :
    Function.Surjective (bgwSumCoinsHom params I j₀) := by
  rintro ⟨R_tot, rI, h0⟩
  classical
  let rBase (s : Fin m) : Randomness params :=
    if hsI : s ∈ I then rI ⟨s, hsI⟩
    else if hsH : s ∈ Iᶜ.erase j₀ then interpCoeffs params I hI 0 (h0 ⟨s, hsH⟩) else 0
  refine ⟨Function.update rBase j₀ (R_tot - ∑ s' ∈ Finset.univ.erase j₀, rBase s'),
    Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · dsimp only [bgwSumCoinsHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      Finset.sum_congr rfl fun s' hs' => Function.update_of_ne (Finset.mem_erase.mp hs').1 _ rBase]
    simp
  · ext ⟨i, hi⟩ k
    simp [bgwSumCoinsHom, Finset.restrict, rBase, hi, show i ≠ j₀ from fun h => hj₀ (h ▸ hi)]
  · ext ⟨s, hsH⟩ i
    simp [bgwSumCoinsHom, rBase, (Finset.mem_erase.mp hsH).1,
      Finset.mem_compl.mp (Finset.mem_erase.mp hsH).2]

variable [Fintype F]

/-- 1-round synchronous $m$-party BGW degree-reduction multiplication gate protocol over
`noOracleSpec` ([GennaroRabinRabin1998]; [AsharovLindell2017], Section 6.1):
1. Each party `s : Fin m` holds input share pair `uv_s = (u_s, v_s) : F × F` and samples fresh
   degree-$t$ Shamir randomness `r_s : Randomness params`.
2. Each party `s` sends the sub-share `share params r_s (u_s * v_s) i` to each party `i : Fin m`
   via `allToAllStepsWith`.
3. Each party `i` outputs the Lagrange-recombined share
   `Polynomial.reconstruct params.point inbox_i`. -/
@[expose] noncomputable def bgwDegreeReductionProtocol {m : ℕ} (params : Params F (Fin m)) :
    Protocol m noOracleSpec (allToAllSchedule m (spec := noOracleSpec) F)
      (fun _ => F × F) (fun _ => Randomness params) (fun _ => F) where
  sampleCoins _ := ProbComp.uniform (Randomness params)
  steps :=
    allToAllStepsWith m (spec := noOracleSpec) (Msg := F)
      (State := fun _ => (F × F) × Randomness params)
      (Out := fun _ => F)
      (fun _ (uv_s, r_s) rcv => share params r_s (uv_s.1 * uv_s.2) rcv)
      (fun _ _ inbox => Polynomial.reconstruct params.point inbox)

/-- Construct party `i`'s `PartyView` in `bgwDegreeReductionProtocol` from its input `uv_i`,
its coins `r_i`, and its received sub-share inbox `inbox_i : Fin m → F`. -/
@[expose] def bgwDegreeReductionViewOf {m : ℕ} (params : Params F (Fin m)) (i : Fin m)
    (uv_i : F × F) (r_i : Randomness params) (inbox_i : Fin m → F) :
    PartyView (fun _ => F × F) (fun _ => Randomness params)
      (allToAllSchedule m (spec := noOracleSpec) F) i where
  input := uv_i
  coins := r_i
  received := receivedScheduleOfInbox (spec := noOracleSpec) i inbox_i (allPairs m)

theorem evalWith_bgwDegreeReductionProtocol {m : ℕ} (params : Params F (Fin m))
    (uv : Fin m → F × F) :
    (bgwDegreeReductionProtocol params).evalWith noOracleWorld uv =
      (PMF.uniformOfFintype (Fin m → Randomness params)).map fun r =>
        (fun i => bgwDegreeReductionViewOf params i (uv i) (r i)
          (fun s => share params (r s) ((uv s).1 * (uv s).2) i),
         fun i => bgwDegreeReduceShare params
          (fun s k => share params (r s) ((uv s).1 * (uv s).2) k) i) := by
  simp only [Protocol.evalWith_eq, bgwDegreeReductionProtocol, ProbComp.eval_pi_uniform,
    evalWith_allToAllStepsWith, PMF.map, Function.comp_def, PMF.pure_bind,
    Protocol.outputOfView, outputAt_allToAllStepsWith, bgwDegreeReduceShare]
  rfl

/-- Output correctness of `bgwDegreeReductionProtocol`: when `2 * params.threshold < m`
($t < m / 2$) and the inputs `uv` are degree-$t$ Shamir shares of `a` and `b`, every supported
execution outputs a genuine degree-$t$ Shamir sharing of `a * b` under
`bgwReducedRandomness params`. -/
theorem output_bgwDegreeReductionProtocol_eq_share_mul {m : ℕ} (params : Params F (Fin m))
    (h2t : 2 * params.threshold < m)
    (r₁ r₂ : Randomness params) (a b : F)
    {res : ((i : Fin m) → PartyView (fun _ => F × F) (fun _ => Randomness params)
        (allToAllSchedule m (spec := noOracleSpec) F) i) × (Fin m → F)}
    (hres : res ∈ ((bgwDegreeReductionProtocol params).evalWith noOracleWorld
        (fun i => (share params r₁ a i, share params r₂ b i))).support) :
    res.2 = fun i =>
      share params (bgwReducedRandomness params (fun j => (res.1 j).coins)) (a * b) i := by
  rw [evalWith_bgwDegreeReductionProtocol, PMF.mem_support_map_iff] at hres
  obtain ⟨r, _, rfl⟩ := hres
  ext i
  exact bgwDegreeReduceShare_mul_eq_share params (by simpa [Fintype.card_fin] using h2t)
    r₁ r₂ a b r i

/-- On any supported execution of `bgwDegreeReductionProtocol` with degree-$t$ Shamir shares of
`a` and `b` ($2t < m$), reconstructing the output shares over any degree-$t$ authorized coalition
`s` (`params.threshold + 1 ≤ s.card`) recovers `a * b`. -/
theorem reconstruct_output_bgwDegreeReductionProtocol_eq_mul {m : ℕ} (params : Params F (Fin m))
    (h2t : 2 * params.threshold < m)
    (r₁ r₂ : Randomness params) (a b : F)
    {res : ((i : Fin m) → PartyView (fun _ => F × F) (fun _ => Randomness params)
        (allToAllSchedule m (spec := noOracleSpec) F) i) × (Fin m → F)}
    (hres : res ∈ ((bgwDegreeReductionProtocol params).evalWith noOracleWorld
        (fun i => (share params r₁ a i, share params r₂ b i))).support)
    {s : Finset (Fin m)} (hs : authorized params s) :
    reconstruct params s (s.restrict res.2) = a * b := by
  rw [output_bgwDegreeReductionProtocol_eq_share_mul params h2t r₁ r₂ a b hres]
  exact reconstruct_share_eq_secret params
    (bgwReducedRandomness params (fun j => (res.1 j).coins)) (a * b) hs

/-- Coalition view simulator for `bgwDegreeReductionProtocol params` ([AsharovLindell2017],
Section 3.2, Claims 3.2 and 3.4): given only the coalition's input share pairs
`uvI : (i : I) → F × F`, samples uniform coins `rI` for `i ∈ I` and independent uniform sub-share
vectors `hCompl : Iᶜ → I → F` from honest senders `s ∉ I`, and assembles each corrupted party's
inbox. -/
@[expose] noncomputable def bgwDegreeReductionViewSim {m : ℕ} (params : Params F (Fin m))
    (I : Finset (Fin m)) (uvI : (i : I) → F × F) :
    ProbComp ((i : I) → PartyView (fun _ => F × F) (fun _ => Randomness params)
      (allToAllSchedule m (spec := noOracleSpec) F) i) := do
  let p ← ProbComp.uniform
    (((i : I) → Randomness params) × ((s : (Iᶜ : Finset (Fin m))) → (I → F)))
  let (rI, hCompl) := p
  return fun i =>
    bgwDegreeReductionViewOf params i.val (uvI i) (rI i) fun s =>
      if hs : s ∈ I then
        share params (rI ⟨s, hs⟩) ((uvI ⟨s, hs⟩).1 * (uvI ⟨s, hs⟩).2) i.val
      else
        hCompl ⟨s, Finset.mem_compl.mpr hs⟩ i

/-- **$t$-Privacy of BGW Degree-Reduction Views** (information-theoretic view-only step after
[AsharovLindell2017], Section 3.2, Claims 3.2 and 3.4; no polynomial-time simulator certificate or
joint view-and-honest-output simulation, #5293): for every coalition `I` with
`I.card ≤ params.threshold` and every input tuple `uv : Fin m → F × F`, the marginal distribution
of `I`'s views in `bgwDegreeReductionProtocol params` equals
`ProbComp.eval (bgwDegreeReductionViewSim params I (I.restrict uv))`, which depends only on
`I.restrict uv` and is independent of all honest parties' input share pairs. -/
theorem map_restrict_evalWith_bgwDegreeReductionProtocol {m : ℕ} (params : Params F (Fin m))
    (I : Finset (Fin m)) (hI : I.card ≤ params.threshold) (uv : Fin m → F × F) :
    ((bgwDegreeReductionProtocol params).evalWith noOracleWorld uv).map (fun r => I.restrict r.1) =
      ProbComp.eval (bgwDegreeReductionViewSim params I (I.restrict uv)) := by
  classical
  rw [evalWith_bgwDegreeReductionProtocol, bgwDegreeReductionViewSim]
  simp only [bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform]
  rw [← PMF.uniformOfFintype_map_equiv (Equiv.prodCongr (Equiv.refl _)
      (Equiv.addLeft fun (s : (Iᶜ : Finset (Fin m))) (_ : I) => (uv s.val).1 * (uv s.val).2)),
    ← PMF.uniformOfFintype_map_addHom (degreeReductionCoinsHom params I)
      (degreeReductionCoinsHom_surjective params I hI),
    PMF.map_comp, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun r => funext fun ⟨i, hi⟩ => ?_)
  simp only [Function.comp_def, degreeReductionCoinsHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Finset.restrict, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_fst, Prod.map_snd,
    Equiv.coe_addLeft, Pi.add_apply]
  refine congrArg (bgwDegreeReductionViewOf params i (uv i) (r i)) (funext fun s => ?_)
  by_cases hs : s ∈ I
  · simp [hs]
  · simpa [hs, add_comm] using share_add_const params (r s) 0 ((uv s).1 * (uv s).2) i

/-! ### 3. 2-round synchronous $m$-party BGW sum protocol and full joint $t$-privacy -/

end Protocols

/-- Schedule for `bgwSumProtocol params`: one all-to-all point-to-point Shamir input-sharing phase
followed by one all-to-all broadcast of summed shares. -/
@[expose, reducible] def bgwSumSchedule (m : ℕ) (F : Type) : Schedule m noOracleSpec :=
  allToAllSchedule m (spec := noOracleSpec) F ++ allToAllSchedule m (spec := noOracleSpec) F

/-- Deterministic $m$-party functionality returning the sum `∑ j : Fin m, x j` to every party. -/
@[expose] def bgwSumFunctionality {F : Type} [AddCommMonoid F] (m : ℕ) :
    Functionality m (fun _ => F) (fun _ => F) :=
  Functionality.ofDeterministic (fun x _ => ∑ j : Fin m, x j)

section SumProtocol

variable {F : Type} [Field F] [Fintype F]

/-- 2-round synchronous $m$-party BGW sum protocol over `noOracleSpec`
([AsharovLindell2017], Section 4.2, Protocol 4.1, for a circuit of addition gates):
1. Each party `s : Fin m` samples degree-$t$ Shamir randomness `r_s : Randomness params` and sends
   `share params r_s (x s) rcv` to each receiver `rcv : Fin m` via `allToAllStepsWith`.
2. Each party `k : Fin m` sums its received shares `Y_k = ∑ s : Fin m, inbox_k s` and broadcasts
   `Y_k` via `broadcastSteps`.
3. Each party reconstructs `Polynomial.reconstruct params.point Y`. -/
@[expose] noncomputable def bgwSumProtocol {m : ℕ} (params : Params F (Fin m)) :
    Protocol m noOracleSpec (bgwSumSchedule m F)
      (fun _ => F) (fun _ => Randomness params) (fun _ => F) where
  sampleCoins _ := ProbComp.uniform (Randomness params)
  steps :=
    (allToAllStepsWith m (spec := noOracleSpec) (Msg := F)
      (State := fun _ => F × Randomness params)
      (Out := fun _ => Fin m → F)
      (fun _ (x_s, r_s) rcv => share params r_s x_s rcv)
      (fun _ _ inbox => inbox)).append
    (broadcastSteps m (spec := noOracleSpec) (Msg := F)
      (State := fun _ => Fin m → F)
      (Out := fun _ => F)
      (fun _ inbox => ∑ s : Fin m, inbox s)
      (fun _ _ Y => Polynomial.reconstruct params.point Y))

/-- Construct party `i`'s `PartyView` in `bgwSumProtocol` from its input `x_i`, its coins `r_i`,
its Round 1 received share inbox `inbox_i : Fin m → F`, and the Round 2 broadcast vector
`Y : Fin m → F`. -/
@[expose] def bgwSumViewOf {m : ℕ} (params : Params F (Fin m)) (i : Fin m)
    (x_i : F) (r_i : Randomness params) (inbox_i Y : Fin m → F) :
    PartyView (fun _ => F) (fun _ => Randomness params) (bgwSumSchedule m F) i where
  input := x_i
  coins := r_i
  received :=
    Schedule.Received.append
      (sc₁ := allToAllSchedule m (spec := noOracleSpec) F)
      (sc₂ := allToAllSchedule m (spec := noOracleSpec) F)
      (receivedScheduleOfInbox (spec := noOracleSpec) i inbox_i (allPairs m))
      (receivedScheduleOfInbox (spec := noOracleSpec) i Y (allPairs m))

theorem evalWith_bgwSumProtocol {m : ℕ} (params : Params F (Fin m)) (x : Fin m → F) :
    (bgwSumProtocol params).evalWith noOracleWorld x =
      (PMF.uniformOfFintype (Fin m → Randomness params)).map fun r =>
        let inbox : Fin m → Fin m → F := fun i s => share params (r s) (x s) i
        let Y : Fin m → F := fun k => ∑ s : Fin m, share params (r s) (x s) k
        (fun i => bgwSumViewOf params i (x i) (r i) (inbox i) Y,
         fun _ => Polynomial.reconstruct params.point Y) := by
  simp only [Protocol.evalWith_eq, bgwSumProtocol, ProbComp.eval_pi_uniform,
    Steps.evalWith_append, evalWith_allToAllStepsWith, outputAt_allToAllStepsWith,
    evalWith_broadcastSteps, PMF.map, Function.comp_def, PMF.pure_bind, Protocol.outputOfView,
    Steps.outputAt_append, outputAt_broadcastSteps]
  rfl

/-- Output correctness of `bgwSumProtocol`: on every execution in the support, every party outputs
`∑ j : Fin m, x j`. -/
theorem output_bgwSumProtocol {m : ℕ} (params : Params F (Fin m)) (x : Fin m → F)
    {res : ((i : Fin m) → PartyView (fun _ => F) (fun _ => Randomness params)
        (bgwSumSchedule m F) i) × (Fin m → F)}
    (hres : res ∈ ((bgwSumProtocol params).evalWith noOracleWorld x).support) :
    res.2 = fun _ => ∑ j : Fin m, x j := by
  rw [evalWith_bgwSumProtocol, PMF.mem_support_map_iff] at hres
  obtain ⟨r, _, rfl⟩ := hres
  ext i₀
  simpa only [← share_sum Finset.univ params r x] using
    Polynomial.reconstruct_share_eq_secret params (∑ s : Fin m, r s) (∑ s : Fin m, x s)

/-- Coalition simulator for `bgwSumProtocol params` against any static coalition `I` with
`I.card ≤ params.threshold`:
1. If `I = Finset.univ` (vacuous when `I.card ≤ params.threshold < m`) or `I = ∅` (empty view),
   handles directly; otherwise picks an honest pivot party `j₀ ∉ I` and sets `H' := Iᶜ.erase j₀`.
2. Samples total Round 2 randomness `R_tot : Randomness params`, corrupted coins
   `rI : (i : I) → Randomness params`, and honest non-pivot Round 1 shares
   `hRest : (s : H') → (I → F)` uniformly.
3. Computes the Round 2 broadcast vector `Y k = share params R_tot y k` from the ideal output `y`
   and sets the pivot honest party `j₀`'s Round 1 share to `i ∈ I` so that the column of shares
   received by `i` sums to `Y i`. -/
@[expose] noncomputable def bgwSumSim {m : ℕ} (params : Params F (Fin m)) (I : Finset (Fin m)) :
    CoalitionSimulator (bgwSumSchedule m F)
      (fun _ => F) (fun _ => Randomness params) (fun _ => F) I :=
  fun xI yI =>
    open scoped Classical in
    if hI : ∃ j₀ : Fin m, j₀ ∉ I then
      if hne : I.Nonempty then
        let j₀ : Fin m := Classical.choose hI
        let H' : Finset (Fin m) := Iᶜ.erase j₀
        let y : F := yI ⟨hne.choose, hne.choose_spec⟩
        do
          let p ← ProbComp.uniform
            (Randomness params × ((i : I) → Randomness params) × ((s : H') → (I → F)))
          let (R_tot, rI, hRest) := p
          let Y : Fin m → F := fun k => share params R_tot y k
          let nonPivotShare (s : Fin m) (i : I) : F :=
            if hsI : s ∈ I then
              share params (rI ⟨s, hsI⟩) (xI ⟨s, hsI⟩) i.val
            else if hsH : s ∈ H' then
              hRest ⟨s, hsH⟩ i
            else
              0
          let inbox (i : I) (s : Fin m) : F :=
            if s = j₀ then
              Y i.val - ∑ s' ∈ Finset.univ.erase j₀, nonPivotShare s' i
            else
              nonPivotShare s i
          return fun i => bgwSumViewOf params i.val (xI i) (rI i) (inbox i) Y
      else
        pure (fun i => (hne ⟨i.val, i.property⟩).elim)
    else
      pure (fun i => bgwSumViewOf params i.val (xI i) 0 0 0)

/-- **Full Joint View-and-Output $t$-Privacy of `bgwSumProtocol`** (information-theoretic
`ProbComp.eval` step after [AsharovLindell2017], Section 4.2, Protocol 4.1 and Claim 4.3, for
addition gates only; no polynomial-time simulator certificate or full arithmetic-circuit
composition, #5293): for every static coalition `I` with `I.card ≤ params.threshold`,
`bgwSumProtocol params` privately computes `bgwSumFunctionality m` in `noOracleWorld` with simulator
`bgwSumSim params`. -/
theorem perfectSemiHonestPrivateLe_bgwSum {m : ℕ} (params : Params F (Fin m)) :
    PerfectSemiHonestPrivateLe params.threshold (bgwSumProtocol params) noOracleWorld
      (bgwSumFunctionality m) (bgwSumSim params) := by
  classical
  refine perfectSemiHonestPrivateLe_of_deterministic params.threshold
    (bgwSumProtocol params) noOracleWorld (fun x _ => ∑ j : Fin m, x j) (bgwSumSim params)
    (fun I hI x => ?_) (fun x res hres => output_bgwSumProtocol params x hres)
  have hex : ∃ j₀ : Fin m, j₀ ∉ I := by
    by_contra! h
    exact (I.card_lt_iff_ne_univ.mp (hI.trans_lt params.threshold_lt_card))
      (Finset.eq_univ_of_forall h)
  by_cases hne : I.Nonempty
  · rw [evalWith_bgwSumProtocol, bgwSumSim]
    simp only [hex, hne, ↓reduceDIte, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform]
    rw [← PMF.uniformOfFintype_map_equiv (Equiv.prodCongr (Equiv.refl _)
        (Equiv.prodCongr (Equiv.refl _)
          (Equiv.addLeft fun (s : (Iᶜ.erase (Classical.choose hex) : Finset (Fin m))) (_ : I) =>
            x s.val))),
      ← PMF.uniformOfFintype_map_addHom (bgwSumCoinsHom params I (Classical.choose hex))
        (bgwSumCoinsHom_surjective params I hI _ (Classical.choose_spec hex)),
      PMF.map_comp, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun r => funext fun ⟨i, hi⟩ => ?_)
    simp only [Function.comp_def, bgwSumCoinsHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Finset.restrict, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_fst, Prod.map_snd,
      Equiv.coe_addLeft, Pi.add_apply]
    generalize_proofs
    set j₀ := Classical.choose hex
    have hnonPivot (s : Fin m) (hs : s ≠ j₀) :
        (if hsI : s ∈ I then share params (r s) (x s) i
         else if hsH : s ∈ Iᶜ.erase j₀ then x s + share params (r s) 0 i else 0) =
          share params (r s) (x s) i := by
      by_cases hsI : s ∈ I
      · simp [hsI]
      · simpa [hsI, hs, add_comm] using (share_add_const params (r s) 0 (x s) i).symm
    congr 1
    · funext s
      by_cases hs0 : s = j₀
      · subst hs0
        simp only [↓reduceIte, share_sum Finset.univ params r x i,
          Finset.sum_congr rfl fun s' hs' => hnonPivot s' (Finset.mem_erase.mp hs').1]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), add_sub_cancel_right]
      · simp only [hs0, ↓reduceIte]
        exact hnonPivot s hs0
    · exact funext fun k => share_sum Finset.univ params r x k
  · simp only [bgwSumSim, hex, hne, ↓reduceDIte, ProbComp.eval_pure]
    exact (PMF.map_const _ _).symm.trans (congrArg (PMF.map · _)
      (funext fun _ => funext fun i => (hne ⟨i.val, i.property⟩).elim))

end SumProtocol

end Cslib.Crypto.Protocols.MPC.BGW
