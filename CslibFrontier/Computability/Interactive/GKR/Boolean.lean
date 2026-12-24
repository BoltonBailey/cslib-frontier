/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.UniformDepth
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC
public import CslibFrontier.Computability.Complexity.Classes.IP.OptimalProver
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Probabilistic.Oracle.Time.Basic
import CslibFrontier.Computability.Interactive.GKR.BooleanLayering
import CslibFrontier.Computability.Interactive.GKR.DoublyEfficient
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Tactic.PolyTime

/-!
# Doubly-efficient delegated GKR for logspace-uniform Boolean circuits and `NC`

Composes the logspace-uniform De Morgan circuit layering and modular arithmetization compiler
(`CslibFrontier/Computability/Interactive/GKR/BooleanLayering.lean`) with the self-contained
doubly-efficient GKR verifier and prover (`exists_doublyEfficientGKR_of_paddedLogSpaceWiring` in
`CslibFrontier/Computability/Interactive/GKR/DoublyEfficient.lean`) for unpadded logspace-uniform
Boolean circuit families (`Circuit.IsLogspaceUniform Boolean.encOp`), uniform depth classes
(`Boolean.LogspaceUniformDepthClass`), and logspace-uniform `NC` (`Boolean.LogspaceUniformNCAll`),
tracking `#892` (after [GoldwasserKalaiRothblum2015]; paywalled J. ACM 2015 PDF not verified
firsthand).

## Scope

* **Source-parameterized delegation:**
  `Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_isLogspaceUniform` takes a logspace-uniform De
  Morgan circuit family `C` together with a compactly computable depth bound `D` (`(C n).depth ≤
  D n` computable in binary `ComputableInPolyTime` and `O(n.size)` work space
  `ComputableInSpaceWithOutput`), and produces an interactive word verifier `V`, a deterministic
  honest prover `reply`, a `PolynomiallyBounded S` dominating `n + D n + (C n).size`, and a single
  `PolynomiallyBounded Q` achieving:
  - verifier oracle-machine time `(w.length + D w.length + 1) * Q (S w.length).log2`,
  - round count `(D w.length + 1) * Q (S w.length).log2` (`ProbOracleComp.IsQueryBounded`) and
    per-query verifier message bit-length `Q (S w.length).log2` (`ProbOracleComp.QueriesSatisfy`)
    against every stateful `Complexity.Prover Unit` (no factor linear in `w.length`; `w.length`
    enters through `D w.length` and `(S w.length).log2`, and per-query length only through
    `(S w.length).log2`),
  - on every supported honest-prover execution, round count at most both `vTime w` and
    `(D w.length + 1) * Q (S w.length).log2`, per-message verifier and prover bit-length at most
    `Q (S w.length).log2`, total two-way transcript communication at most
    `(D w.length + 1) * Q (S w.length).log2`, deterministic honest prover per-round
    `ComputableInOWithOutput` runtime `P_prov (S w.length + |enc input|)` and total work
    `P_tot (S w.length)`,
  - exact completeness `1` and soundness `≤ 1 / 3` against every unbounded stateful
    `Complexity.Prover Unit`.
* **Depth classes and `LogspaceUniformNCAll`:**
  `Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_mem_LogspaceUniformDepthClass` eliminates the
  internal circuit-size parameter into `w.length` and `w.length.log2`, delivering
  `(w.length + D w.length + 1) * Q w.length.log2` verifier time,
  `(D w.length + 1) * Q w.length.log2` rounds and honest-prover two-way communication,
  `Q w.length.log2` per-message bit-length, and deterministic `poly(w.length)` prover work;
  `Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_mem_LogspaceUniformNCAll` collapses the
  polylogarithmic depth bound into `polylog w.length`, giving `(w.length + 1) * Q w.length.log2`
  verifier time, `Q w.length.log2` (`polylog w.length`) rounds, per-message bit-length, and
  honest-prover two-way communication, and deterministic `poly(w.length)` prover work for every
  `lang ∈ Boolean.LogspaceUniformNCAll`.
* **Remaining gaps (`#892`):** the supplied `D` certificates avoid computing general Boolean DAG
  depth in logarithmic space; sublinear verifier work space and public-coin transcripts remain open
  here (`DSPACE(s)` matrix-power protocols live in
  `CslibFrontier/Computability/Interactive/GKR/DSPACE.lean`), and primary-source J. ACM 2015
  locator verification and `CslibFrontierResults` registration remain open under `#892`.

## Main results

* `Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_isLogspaceUniform`: doubly-efficient GKR for
  `Circuit.IsLogspaceUniform Boolean.encOp` families in source input length, depth, and size bounds,
  with `(D + 1) · polylog S` rounds and two-way communication and `polylog S` per-message length.
* `Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_mem_LogspaceUniformDepthClass`: specialization
  for languages in `Boolean.LogspaceUniformDepthClass Boolean.interpretation Boolean.encOp D`.
* `Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_mem_LogspaceUniformNCAll`: near-linear-in-`n`
  (`(w.length + 1) * polylog w.length`) verifier time, `polylog w.length` rounds and two-way
  communication, and polynomial prover work for `Boolean.LogspaceUniformNCAll`.

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015]
-/

public section

namespace Cslib.Interactive.GKR

open Cslib.Circuits Cslib.BitString Cslib.Complexity Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

section Helpers

/-- Any function computable on binary naturals within `O(n.size)` work space has output bit-length
bounded by `O(n.size)` and is therefore polynomially bounded. -/
private theorem polynomiallyBounded_of_spaceLinear {D : ℕ → ℕ}
    (hD : ComputableInSpaceWithOutput D encNat encNat (fun n => (encNat n).length)) :
    Cslib.PolynomiallyBounded D := by
  obtain ⟨_, c, _, hl⟩ := hD
  refine .of_forall_le (4 ^ c) c fun n => ?_
  have hsz : (D n).size ≤ c * (n.size + 1) := by simpa only [length_encNat_eq_size] using hl n
  calc D n ≤ 2 ^ (c * (n.size + 1)) :=
        (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right Nat.zero_lt_two hsz)
    _ = 2 ^ c * (2 ^ n.size) ^ c := by
        rw [mul_add, mul_one, pow_add, mul_comm c, pow_mul, mul_comm]
    _ ≤ 2 ^ c * (2 * (n + 1)) ^ c :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((Nat.two_pow_size_le n).trans (by omega)) c)
    _ = 4 ^ c * (n + 1) ^ c := by
        rw [mul_pow, ← Nat.mul_assoc, ← mul_pow]
        rfl

/-- Equivalence between `Instance.CorrectOutputFor` on a layered Boolean circuit and Boolean
evaluation at any prime modulus `p`. -/
private theorem correctOutputFor_booleanLayer_iff
    {C : (n : ℕ) → Circuit Boolean.signature n 1} {L : ℕ → LayeredCircuit}
    (heval : ∀ (p : ℕ) [NeZero p] (n : ℕ) (x : Fin n → Bool),
      (L n).output (tableFn p ((L n).width 0) (arithInput p (List.ofFn x))) =
        tableFn p ((L n).width (L n).depth) [(C n).eval Boolean.interpretation x 0 |>.toNat])
    {p : ℕ} (hp : p.Prime) (w : List Bool) :
    (⟨w.length, p, [0, 1, p - 1] ++ w.map Bool.toNat, [1]⟩ : Instance ℕ).CorrectOutputFor L ↔
      (C w.length).eval Boolean.interpretation (fun i => w[i.val]) 0 = true := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hpre : [0, 1, p - 1] ++ w.map Bool.toNat =
      arithInput p (List.ofFn fun i : Fin w.length => w[i.val]) := by
    rw [List.ofFn_getElem]
    rfl
  dsimp only [Instance.CorrectOutputFor]
  rw [hpre, heval p w.length]
  cases (C w.length).eval Boolean.interpretation (fun i => w[i.val]) 0 with
  | true => simp
  | false =>
    refine iff_of_false (fun h => ?_) (by decide)
    simpa [tableFn, List.ofFn_const] using congrFun h (fun _ => false)

/-- Absorb a constant factor `K` and a polynomially bounded `S` inside `Q (S n).log2` into a single
`PolynomiallyBounded` `Q' n.log2`. -/
private theorem exists_polyBounded_absorb_log2 {S Q : ℕ → ℕ}
    (hS : Cslib.PolynomiallyBounded S) (hQ : Cslib.PolynomiallyBounded Q) (K : ℕ) :
    ∃ Q' : ℕ → ℕ, Cslib.PolynomiallyBounded Q' ∧ ∀ n, K * Q (S n).log2 ≤ Q' n.log2 := by
  obtain ⟨e, he⟩ := hS.exists_clog_le_mul_log
  obtain ⟨a, d, ha⟩ := Cslib.polynomiallyBounded_iff_le.mp hQ
  refine ⟨fun m => K * a * (e + 1) ^ d * (m + 1) ^ d, by fun_prop, fun n => ?_⟩
  have hmul : (S n).log2 + 1 ≤ (e + 1) * (n.log2 + 1) := by
    have := (Nat.log_le_clog 2 _).trans (he n)
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two, add_mul, one_mul]
    omega
  calc K * Q (S n).log2 ≤ K * (a * ((e + 1) * (n.log2 + 1)) ^ d) :=
        Nat.mul_le_mul_left K ((ha _).trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_left hmul d)))
    _ = K * a * (e + 1) ^ d * (n.log2 + 1) ^ d := by
        rw [mul_pow]
        ring

/-- Absorb a polynomially bounded `S a` in `P (S a + b)` into a monotone `PolynomiallyBounded`
`P' (a + b)`. -/
private theorem exists_polyBounded_comp_add {S P : ℕ → ℕ}
    (hS : Cslib.PolynomiallyBounded S) (hP : Cslib.PolynomiallyBounded P) (hPm : Monotone P) :
    ∃ P' : ℕ → ℕ, Cslib.PolynomiallyBounded P' ∧ Monotone P' ∧
      ∀ a b, P (S a + b) ≤ P' (a + b) := by
  obtain ⟨A, d, hA⟩ := Cslib.polynomiallyBounded_iff_le.mp hS
  refine ⟨fun k => P (A * (k + 1) ^ d + k), by fun_prop,
    fun _ _ hab => hPm (Nat.add_le_add
      (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.succ_le_succ hab) d)) hab),
    fun a b => hPm (Nat.add_le_add
      ((hA a).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) d)))
      (Nat.le_add_left b a))⟩

end Helpers

/-! ### Source-parameterized doubly-efficient GKR endpoints -/

/-- **Doubly-efficient GKR for logspace-uniform Boolean circuit families** (intermediate
source-depth-parameterized step tracking `#892`, after
[Goldwasser, Kalai, and Rothblum][GoldwasserKalaiRothblum2015]; without sublinear verifier work
space or public-coin transcripts).

Given a logspace-uniform De Morgan circuit family `C` (`Circuit.IsLogspaceUniform Boolean.encOp`)
and a binary-computable polynomial-time and `O(n.size)`-space upper bound `D` on `(C n).depth`
(note `PolynomiallyBounded D` follows from `hD_space`), constructs a single word verifier `V` and
deterministic honest prover `reply` certified directly in the source parameters `n = w.length`,
depth bound `D n`, and polynomial size bound `S n ≥ n + D n + (C n).size` for a single
`PolynomiallyBounded Q`:
1. verifier oracle-machine time `(w.length + D w.length + 1) * Q (S w.length).log2`,
2. round count `(D w.length + 1) * Q (S w.length).log2` (`ProbOracleComp.IsQueryBounded`) and
   per-query verifier message bit-length `Q (S w.length).log2` (`ProbOracleComp.QueriesSatisfy`)
   against every stateful `Complexity.Prover Unit` (no factor linear in `w.length`; `w.length`
   enters via `D w.length` and `(S w.length).log2`),
3. deterministic honest prover per-round `ComputableInOWithOutput` time `c * (pTime x + 1)` (for
   an existential constant `c`, with `pTime x ≤ P_prov (S |w| + |enc input|)`) and, on every
   supported execution transcript, round count at most both `vTime w` and
   `(D w.length + 1) * Q (S w.length).log2`, per-message verifier and prover bit-length at most
   `Q (S w.length).log2`, total two-way transcript communication at most
   `(D w.length + 1) * Q (S w.length).log2`, and total prover work
   `∑ k, (pTime ... + 1) ≤ P_tot (S w.length)` (giving total TM runtime `≤ c * P_tot (S w.length)`),
4. exact completeness `1` when `(C w.length).eval Boolean.interpretation (fun i => w[i.val]) 0` is
   `true`, and soundness `≤ 1 / 3` against every stateful `Complexity.Prover Unit` when `false`. -/
theorem exists_doublyEfficientGKR_of_isLogspaceUniform
    (C : (n : ℕ) → Circuit Boolean.signature n 1)
    (hU : Circuit.IsLogspaceUniform Boolean.encOp C)
    (D : ℕ → ℕ)
    (hdepth : ∀ n, (C n).depth ≤ D n)
    (hD_pt : ComputableInPolyTime D encNat encNat)
    (hD_space : ComputableInSpaceWithOutput D encNat encNat (fun n => (encNat n).length)) :
    ∃ (V : List Bool → FunctionOracleComp Unit Bool)
      (reply : List Bool → Interaction.History → List Bool → List Bool)
      (vTime : List Bool → ℕ) (Q : ℕ → ℕ)
      (pTime : List Bool × (Interaction.History × List Bool) → ℕ)
      (P_prov P_tot S : ℕ → ℕ),
      Cslib.PolynomiallyBounded S ∧
      (∀ n, n + D n + (C n).size ≤ S n) ∧
      ComputesOracleInTimeOn encBits encBool vTime V ∧
      Cslib.PolynomiallyBounded Q ∧
      (∀ w, vTime w ≤ (w.length + D w.length + 1) * Q (S w.length).log2) ∧
      (∀ w, (V w).IsQueryBounded ((D w.length + 1) * Q (S w.length).log2)) ∧
      (∀ w, (V w).QueriesSatisfy fun req => req.2.length ≤ Q (S w.length).log2) ∧
      Cslib.PolynomiallyBounded P_prov ∧ Monotone P_prov ∧
      Cslib.PolynomiallyBounded P_tot ∧
      ComputableInOWithOutput (fun ⟨w, h, msg⟩ => reply w h msg)
        (Interaction.encReplyInput encBits) encBits pTime pTime ∧
      (∀ x, pTime x ≤ P_prov (S x.1.length + (Interaction.encReplyInput encBits x).length)) ∧
      (∀ (w : List Bool) (out : Bool × Interaction.History),
        out ∈ ((Complexity.Prover.ofHistoryFun (reply w)).run (V w) []).support →
        out.2.length ≤ vTime w ∧
        out.2.length ≤ (D w.length + 1) * Q (S w.length).log2 ∧
        (∀ e ∈ out.2,
          e.1.length ≤ Q (S w.length).log2 ∧ e.2.length ≤ Q (S w.length).log2) ∧
        (out.2.map fun e => e.1.length + e.2.length).sum ≤
          (D w.length + 1) * Q (S w.length).log2 ∧
        (∑ k : Fin out.2.length, (pTime (w, out.2.take k.val, (out.2[k.val]).1) + 1)) ≤
          P_tot (S w.length)) ∧
      (∀ w : List Bool,
        (C w.length).eval Boolean.interpretation (fun i => w[i.val]) 0 = true →
        acceptProb (V w) (Complexity.Prover.ofHistoryFun (reply w)) = 1) ∧
      (∀ w : List Bool,
        (C w.length).eval Boolean.interpretation (fun i => w[i.val]) 0 = false →
        ∀ P : Complexity.Prover Unit, acceptProb (V w) P ≤ 1 / 3) := by
  obtain ⟨L, S₀, wiring, hS₀_poly, hS₀n, hS₀w, hLdepth, hLwidth, hd_pt, hd_sp, hw_pt, hw_sp,
    hw_log, hw_corr, heval⟩ :=
    exists_paddedLayeredCircuit_of_isLogspaceUniform C hU D hdepth hD_pt hD_space
  have _ := polynomiallyBounded_of_spaceLinear hD_space
  have _ := hU.polynomiallyBounded_size
  obtain ⟨V, reply, vTime, Q₀, pTime, P_prov, P_tot, hV, hQ₀, hvTime, hqb, hms, hPp, hPpm, hPt,
      hpC, hpT, htot, hcomp, hsound⟩ :=
    exists_doublyEfficientGKR_of_paddedLogSpaceWiring L hd_pt
      (hd_sp.mono_le fun n => (length_encNat_eq_size n).symm ▸ Nat.le_add_right _ _)
      hw_pt
      (hw_sp.budget_unaryToNat.mono_le fun q => (length_encNat_eq_size q.1).symm ▸ by omega)
      (fun n j _ => (hLwidth n (j + 1)).trans (hLwidth n 1).symm)
      hw_log hw_corr
      (show ComputableInPolyTime (fun p : ℕ => [0, 1, p - 1]) encNat encNatList by polytime)
      (fun n => S₀ n + (3 * D n + 1) + (C n).size)
      (fun n => (hS₀n n).trans (by omega))
      (fun n => (hLdepth n).le.trans (by omega))
      (fun n i _ => (hLwidth n i ▸ hS₀w n).trans (by omega))
  have hscale (k : ℕ) (w : List Bool) :
      (k + (L w.length).depth + 1) *
          Q₀ (S₀ w.length + (3 * D w.length + 1) + (C w.length).size).log2 ≤
        (k + D w.length + 1) *
          (3 * Q₀ (S₀ w.length + (3 * D w.length + 1) + (C w.length).size).log2) :=
    (Nat.mul_le_mul_right _ (show k + (L w.length).depth + 1 ≤ 3 * (k + D w.length + 1) from
      hLdepth w.length ▸ by omega)).trans_eq (by ring)
  have hD_le (w : List Bool) :
      ((L w.length).depth + 1) *
          Q₀ (S₀ w.length + (3 * D w.length + 1) + (C w.length).size).log2 ≤
        (D w.length + 1) *
          (3 * Q₀ (S₀ w.length + (3 * D w.length + 1) + (C w.length).size).log2) := by
    simpa only [Nat.zero_add] using hscale 0 w
  have hQ₀_le (m : ℕ) : Q₀ m ≤ 3 * Q₀ m := Nat.le_mul_of_pos_left _ (Nat.succ_pos 2)
  refine ⟨V, reply, vTime, fun m => 3 * Q₀ m, pTime, P_prov, P_tot,
    fun n => S₀ n + (3 * D n + 1) + (C n).size, by fun_prop,
    fun n => by linarith [hS₀n n], hV, by fun_prop,
    fun w => (hvTime w).trans (hscale w.length w),
    fun w => (hqb w).mono (hD_le w),
    fun w => (hms w).mono fun _ h => h.trans (hQ₀_le _),
    hPp, hPpm, hPt, hpC, hpT,
    fun w out hout => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := htot w out hout
      exact ⟨h1, h2.trans (hD_le w),
        fun e he => ⟨(h3 e he).1.trans (hQ₀_le _), (h3 e he).2.trans (hQ₀_le _)⟩,
        h4.trans (hD_le w), h5⟩,
    fun w hw => hcomp w ((correctOutputFor_booleanLayer_iff heval
      (honestPrime_spec L w.length).1 w).mpr hw),
    fun w hw => hsound w fun p hp _ _ hcorr => by
      simp [(correctOutputFor_booleanLayer_iff heval hp w).mp hcorr] at hw⟩

/-- **Doubly-efficient GKR for `LogspaceUniformDepthClass`** (intermediate step tracking `#892`,
after [Goldwasser, Kalai, and Rothblum][GoldwasserKalaiRothblum2015]; without sublinear verifier
work space or public-coin transcripts): every language decided by a logspace-uniform De Morgan
circuit family of depth `O(D n)` (with binary-computable `ComputableInPolyTime` and
`O(n.size)`-space `D`) has an interactive proof with verifier time
`(w.length + D w.length + 1) * Q w.length.log2`, round count and honest-prover two-way
communication `(D w.length + 1) * Q w.length.log2`, per-message bit-length `Q w.length.log2`, and
deterministic `poly(w.length)` prover work `∑ k, (pTime ... + 1) ≤ P_tot w.length` (so actual total
TM runtime with `ComputableInOWithOutput`'s existential constant `c` is `≤ c * P_tot w.length`). -/
theorem exists_doublyEfficientGKR_of_mem_LogspaceUniformDepthClass
    {lang : Language Bool} (D : ℕ → ℕ)
    (hlang : lang ∈ Boolean.LogspaceUniformDepthClass Boolean.interpretation Boolean.encOp D)
    (hD_pt : ComputableInPolyTime D encNat encNat)
    (hD_space : ComputableInSpaceWithOutput D encNat encNat (fun n => (encNat n).length)) :
    ∃ (V : List Bool → FunctionOracleComp Unit Bool)
      (reply : List Bool → Interaction.History → List Bool → List Bool)
      (vTime : List Bool → ℕ) (Q : ℕ → ℕ)
      (pTime : List Bool × (Interaction.History × List Bool) → ℕ)
      (P_prov P_tot : ℕ → ℕ),
      ComputesOracleInTimeOn encBits encBool vTime V ∧
      Cslib.PolynomiallyBounded Q ∧
      (∀ w, vTime w ≤ (w.length + D w.length + 1) * Q w.length.log2) ∧
      (∀ w, (V w).IsQueryBounded ((D w.length + 1) * Q w.length.log2)) ∧
      (∀ w, (V w).QueriesSatisfy fun req => req.2.length ≤ Q w.length.log2) ∧
      Cslib.PolynomiallyBounded P_prov ∧ Monotone P_prov ∧
      Cslib.PolynomiallyBounded P_tot ∧
      ComputableInOWithOutput (fun ⟨w, h, msg⟩ => reply w h msg)
        (Interaction.encReplyInput encBits) encBits pTime pTime ∧
      (∀ x, pTime x ≤ P_prov (x.1.length + (Interaction.encReplyInput encBits x).length)) ∧
      (∀ (w : List Bool) (out : Bool × Interaction.History),
        out ∈ ((Complexity.Prover.ofHistoryFun (reply w)).run (V w) []).support →
        out.2.length ≤ vTime w ∧
        out.2.length ≤ (D w.length + 1) * Q w.length.log2 ∧
        (∀ e ∈ out.2,
          e.1.length ≤ Q w.length.log2 ∧ e.2.length ≤ Q w.length.log2) ∧
        (out.2.map fun e => e.1.length + e.2.length).sum ≤
          (D w.length + 1) * Q w.length.log2 ∧
        (∑ k : Fin out.2.length, (pTime (w, out.2.take k.val, (out.2[k.val]).1) + 1)) ≤
          P_tot w.length) ∧
      (∀ w ∈ lang, acceptProb (V w) (Complexity.Prover.ofHistoryFun (reply w)) = 1) ∧
      (∀ w ∉ lang, ∀ P : Complexity.Prover Unit, acceptProb (V w) P ≤ 1 / 3) := by
  obtain ⟨C, hU, c, hC⟩ := hlang
  obtain ⟨V, reply, vTime, Q₀, pTime, P_prov₀, P_tot₀, S, hS_poly, _, hV, hQ₀, hvTime, hqb, hms,
      hPp₀, hPp₀m, hPt₀, hpC, hpT, htot, hcomp, hsound⟩ :=
    exists_doublyEfficientGKR_of_isLogspaceUniform C hU (fun n => c * D n) (fun n => (hC n).2)
      (by polytime) (.budget_natMul (.budget_const c) hD_space)
  obtain ⟨Q, hQ, hQ_le⟩ := exists_polyBounded_absorb_log2 hS_poly hQ₀ (max c 1)
  obtain ⟨P_prov, hPp, hPpm, hPp_le⟩ := exists_polyBounded_comp_add hS_poly hPp₀ hPp₀m
  have hQ₀_le (n : ℕ) : Q₀ (S n).log2 ≤ Q n.log2 :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < max c 1)).trans (hQ_le n)
  have hscale (k n : ℕ) : (k + c * D n + 1) * Q₀ (S n).log2 ≤ (k + D n + 1) * Q n.log2 :=
    (Nat.mul_le_mul_right _ (by nlinarith [le_max_left c 1, le_max_right c 1] :
      k + c * D n + 1 ≤ max c 1 * (k + D n + 1))).trans
      ((by ring : _ = (k + D n + 1) * (max c 1 * Q₀ (S n).log2)).trans_le
        (Nat.mul_le_mul_left _ (hQ_le n)))
  have hD_le (w : List Bool) :
      (c * D w.length + 1) * Q₀ (S w.length).log2 ≤ (D w.length + 1) * Q w.length.log2 := by
    simpa only [Nat.zero_add] using hscale 0 w.length
  have hev_iff (w : List Bool) :
      (C w.length).eval Boolean.interpretation (fun i => w[i.val]) 0 = true ↔ w ∈ lang := by
    have hcomp := congrFun ((hC w.length).1 fun i => w[i.val]) 0
    simp only [single_apply] at hcomp
    rw [hcomp, Language.slice_eq_true_iff, List.ofFn_getElem]
  refine ⟨V, reply, vTime, Q, pTime, P_prov, fun n => P_tot₀ (S n), hV, hQ,
    fun w => (hvTime w).trans (hscale w.length w.length),
    fun w => (hqb w).mono (hD_le w),
    fun w => (hms w).mono fun _ h => h.trans (hQ₀_le w.length),
    hPp, hPpm, by fun_prop, hpC, fun x => (hpT x).trans (hPp_le _ _),
    fun w out hout => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := htot w out hout
      exact ⟨h1, h2.trans (hD_le w),
        fun e he => ⟨(h3 e he).1.trans (hQ₀_le w.length), (h3 e he).2.trans (hQ₀_le w.length)⟩,
        h4.trans (hD_le w), h5⟩,
    fun w hw => hcomp w ((hev_iff w).mpr hw),
    fun w hw => hsound w (Bool.eq_false_iff.mpr fun h => hw ((hev_iff w).mp h))⟩

/-- **Doubly-efficient GKR for `LogspaceUniformNCAll`** (intermediate step tracking `#892`, after
[Goldwasser, Kalai, and Rothblum][GoldwasserKalaiRothblum2015]; without sublinear verifier work
space or public-coin transcripts).

Every language in logspace-uniform `NC` admits a single word verifier `V` running in near-linear
time `(w.length + 1) * Q w.length.log2` with `Q w.length.log2` (`polylog w.length`) rounds and
per-query verifier message bit-length against every stateful `Complexity.Prover Unit`, and a
deterministic honest prover `reply` running in `ComputableInOWithOutput` time `c * (pTime x + 1)`
(`pTime x ≤ poly(w.length + |enc input|)`) per round and `∑ k, (pTime ... + 1) ≤ P_tot w.length`
(`poly(w.length)`, giving total TM runtime `≤ c * P_tot w.length`) across transcripts of length,
per-message bit-length, and total two-way communication at most `Q w.length.log2`, with completeness
`1` on `w ∈ lang` and soundness `≤ 1 / 3` on `w ∉ lang` against every stateful
`Complexity.Prover Unit`. -/
theorem exists_doublyEfficientGKR_of_mem_LogspaceUniformNCAll
    {lang : Language Bool} (hlang : lang ∈ Boolean.LogspaceUniformNCAll) :
    ∃ (V : List Bool → FunctionOracleComp Unit Bool)
      (reply : List Bool → Interaction.History → List Bool → List Bool)
      (vTime : List Bool → ℕ) (Q : ℕ → ℕ)
      (pTime : List Bool × (Interaction.History × List Bool) → ℕ)
      (P_prov P_tot : ℕ → ℕ),
      ComputesOracleInTimeOn encBits encBool vTime V ∧
      Cslib.PolynomiallyBounded Q ∧
      (∀ w, vTime w ≤ (w.length + 1) * Q w.length.log2) ∧
      (∀ w, (V w).IsQueryBounded (Q w.length.log2)) ∧
      (∀ w, (V w).QueriesSatisfy fun req => req.2.length ≤ Q w.length.log2) ∧
      Cslib.PolynomiallyBounded P_prov ∧ Monotone P_prov ∧
      Cslib.PolynomiallyBounded P_tot ∧
      ComputableInOWithOutput (fun ⟨w, h, msg⟩ => reply w h msg)
        (Interaction.encReplyInput encBits) encBits pTime pTime ∧
      (∀ x, pTime x ≤ P_prov (x.1.length + (Interaction.encReplyInput encBits x).length)) ∧
      (∀ (w : List Bool) (out : Bool × Interaction.History),
        out ∈ ((Complexity.Prover.ofHistoryFun (reply w)).run (V w) []).support →
        out.2.length ≤ vTime w ∧
        out.2.length ≤ Q w.length.log2 ∧
        (∀ e ∈ out.2,
          e.1.length ≤ Q w.length.log2 ∧ e.2.length ≤ Q w.length.log2) ∧
        (out.2.map fun e => e.1.length + e.2.length).sum ≤ Q w.length.log2 ∧
        (∑ k : Fin out.2.length, (pTime (w, out.2.take k.val, (out.2[k.val]).1) + 1)) ≤
          P_tot w.length) ∧
      (∀ w ∈ lang, acceptProb (V w) (Complexity.Prover.ofHistoryFun (reply w)) = 1) ∧
      (∀ w ∉ lang, ∀ P : Complexity.Prover Unit, acceptProb (V w) P ≤ 1 / 3) := by
  obtain ⟨i, hi⟩ := Boolean.mem_LogspaceUniformNCAll.mp hlang
  obtain ⟨V, reply, vTime, Q₀, pTime, P_prov, P_tot, hV, hQ₀, hvTime, hqb, hms, hPp, hPpm, hPt,
      hpC, hpT, htot, hcomp, hsound⟩ :=
    exists_doublyEfficientGKR_of_mem_LogspaceUniformDepthClass (fun n => (Nat.log 2 n + 1) ^ i) hi
      (by simpa only [one_mul] using computableInPolyTime_ncDepth 1 i)
      (by simpa only [one_mul] using computableInSpace_ncDepth 1 i)
  have hQ₀_le (m : ℕ) : Q₀ m ≤ ((m + 1) ^ i + 1) * Q₀ m :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  refine ⟨V, reply, vTime, fun m => ((m + 1) ^ i + 1) * Q₀ m, pTime, P_prov, P_tot, hV,
    by fun_prop, fun w => (hvTime w).trans ((Nat.mul_le_mul_right _ (show
      w.length + (Nat.log 2 w.length + 1) ^ i + 1 ≤
        (w.length + 1) * ((w.length.log2 + 1) ^ i + 1) by
          rw [← Nat.log2_eq_log_two, mul_add, mul_one, add_mul, one_mul]
          omega)).trans_eq (by ring)),
    fun w => (Nat.log2_eq_log_two (n := w.length)).symm ▸ hqb w,
    fun w => (hms w).mono fun _ h => h.trans (hQ₀_le w.length.log2),
    hPp, hPpm, hPt, hpC, hpT,
    fun w out hout => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := htot w out hout
      rw [← Nat.log2_eq_log_two] at h2 h4
      exact ⟨h1, h2,
        fun e he => ⟨(h3 e he).1.trans (hQ₀_le _), (h3 e he).2.trans (hQ₀_le _)⟩, h4, h5⟩,
    hcomp, hsound⟩

end Cslib.Interactive.GKR
