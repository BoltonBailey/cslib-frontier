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
tracking `#892` ([GoldwasserKalaiRothblum2015], §4.2, Theorem 1.1; paywalled J. ACM 2015 pagination
not verified firsthand).

## Scope

* **Source-parameterized delegation:**
  `Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_isLogspaceUniform` takes a logspace-uniform De
  Morgan circuit family `C` together with a compactly computable depth bound `D` (`(C n).depth ≤
  D n` computable in binary `ComputableInPolyTime` and `O(n.size)` work space
  `ComputableInSpaceWithOutput`), and produces an interactive word verifier `V` running in time
  `(w.length + D w.length + 1) * Q (S w.length).log2`, a deterministic honest prover
  `reply` running in `poly(S w.length + |enc input|)` per-round time and `poly(S w.length)` total
  work for a `PolynomiallyBounded S` dominating `n + D n + (C n).size`, exact completeness `1`, and
  soundness `≤ 1 / 3` against every unbounded stateful `Complexity.Prover Unit`.
* **Depth classes and `LogspaceUniformNCAll`:**
  `Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_mem_LogspaceUniformDepthClass` eliminates the
  internal circuit-size parameter into `w.length` and `w.length.log2`;
  `Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_mem_LogspaceUniformNCAll` collapses the
  polylogarithmic depth bound into `polylog w.length`, giving `(w.length + 1) * Q w.length.log2`
  verifier time and deterministic `poly(w.length)` prover work for every `lang ∈
  Boolean.LogspaceUniformNCAll`.
* **Remaining gaps (`#892`):** the supplied `D` certificates avoid computing general Boolean DAG
  depth in logarithmic space; while `exists_doublyEfficientGKR_of_paddedLogSpaceWiring` now
  certifies `(d + 1) · polylog S` round-count and honest-prover two-way communication bounds,
  carrying them through the public Boolean wrapper remains part of `#16480` / `#892`, and sublinear
  verifier work space and public-coin transcripts remain open here (`DSPACE(s)` matrix-power
  protocols live in `CslibFrontier/Computability/Interactive/GKR/DSPACE.lean`).

## Main results

* `Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_isLogspaceUniform`: doubly-efficient GKR for
  `Circuit.IsLogspaceUniform Boolean.encOp` families in source input length, depth, and size bounds.
* `Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_mem_LogspaceUniformDepthClass`: specialization
  for languages in `Boolean.LogspaceUniformDepthClass Boolean.interpretation Boolean.encOp D`.
* `Cslib.Interactive.GKR.exists_doublyEfficientGKR_of_mem_LogspaceUniformNCAll`: near-linear-in-`n`
  (`(w.length + 1) * polylog w.length`) verifier time and polynomial prover work for
  `Boolean.LogspaceUniformNCAll`.

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015], §4.2, Theorem 1.1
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
  refine Cslib.PolynomiallyBounded.of_forall_le (4 ^ c) c fun n => ?_
  have hsz : (D n).size ≤ c * (n.size + 1) := by
    simpa only [length_encNat_eq_size] using hl n
  have hlt : D n < 2 ^ (D n).size := Nat.lt_size_self (D n)
  have hpow : 2 ^ (D n).size ≤ 2 ^ (c * (n.size + 1)) :=
    Nat.pow_le_pow_right Nat.zero_lt_two hsz
  have hn : 2 ^ n.size ≤ 2 * (n + 1) := (Nat.two_pow_size_le n).trans (by omega)
  calc D n ≤ 2 ^ (D n).size := hlt.le
    _ ≤ 2 ^ (c * (n.size + 1)) := hpow
    _ = 2 ^ c * (2 ^ n.size) ^ c := by
        rw [mul_add, mul_one, pow_add, mul_comm c n.size, pow_mul, mul_comm]
    _ ≤ 2 ^ c * (2 * (n + 1)) ^ c := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn c)
    _ = 4 ^ c * (n + 1) ^ c := by
        have h22 : (2 : ℕ) * 2 = 4 := rfl
        rw [mul_pow, ← Nat.mul_assoc, ← mul_pow, h22]

/-- Polynomial-time computability of the `[0, 1, p - 1]` constant table prefix for `arithInput`. -/
private theorem computableInPolyTime_arithPrefix :
    ComputableInPolyTime (fun p : ℕ => [0, 1, p - 1]) encNat encNatList := by
  polytime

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
  let x : Fin w.length → Bool := fun i => w[i.val]
  have hx : List.ofFn x = w := List.ofFn_getElem
  have hpre : [0, 1, p - 1] ++ w.map Bool.toNat = arithInput p (List.ofFn x) := by
    rw [hx]
    rfl
  have hiff :
      ((⟨w.length, p, [0, 1, p - 1] ++ w.map Bool.toNat, [1]⟩ : Instance ℕ).CorrectOutputFor L) ↔
        tableFn p ((L w.length).width (L w.length).depth) [1] =
          tableFn p ((L w.length).width (L w.length).depth)
            [((C w.length).eval Boolean.interpretation x 0).toNat] := by
    rw [Instance.CorrectOutputFor, hpre]
    exact Iff.of_eq (congrArg (tableFn p ((L w.length).width (L w.length).depth) [1] = ·)
      (heval p w.length x))
  rw [hiff]
  cases hb : (C w.length).eval Boolean.interpretation x 0 with
  | true => simp only [Bool.toNat_true]
  | false =>
    refine ⟨fun h => ?_, fun h => by cases h⟩
    have h0 := congrFun h (fun _ => false)
    have hbv :
        binaryValue (List.ofFn fun _ : Fin ((L w.length).width (L w.length).depth) => false) =
          0 := by
      rw [List.ofFn_const, binaryValue_replicate_false]
    simp only [tableFn, hbv, List.getD_cons_zero, Bool.toNat_false, Nat.cast_one, Nat.cast_zero,
      one_ne_zero] at h0

/-- Absorb a constant factor `K` and a polynomially bounded `S` inside `Q (S n).log2` into a single
`PolynomiallyBounded` `Q' n.log2`. -/
private theorem exists_polyBounded_absorb_log2 {S Q : ℕ → ℕ}
    (hS : Cslib.PolynomiallyBounded S) (hQ : Cslib.PolynomiallyBounded Q) (K : ℕ) :
    ∃ Q' : ℕ → ℕ, Cslib.PolynomiallyBounded Q' ∧ ∀ n, K * Q (S n).log2 ≤ Q' n.log2 := by
  obtain ⟨e, he⟩ := hS.exists_clog_le_mul_log
  obtain ⟨a, d, ha⟩ := Cslib.polynomiallyBounded_iff_le.mp hQ
  let Q' (m : ℕ) : ℕ := K * a * (e + 1) ^ d * (m + 1) ^ d
  refine ⟨Q', by dsimp only [Q']; fun_prop, fun n => ?_⟩
  have hlog : (S n).log2 ≤ e * (n.log2 + 1) := by
    have h1 : (S n).log2 ≤ Nat.clog 2 (S n) := by
      rw [Nat.log2_eq_log_two]
      exact Nat.log_le_clog 2 (S n)
    have h2 := he n
    rw [← Nat.log2_eq_log_two] at h2
    exact h1.trans h2
  have hmul : (S n).log2 + 1 ≤ (e + 1) * (n.log2 + 1) := by
    rw [add_mul, one_mul]
    omega
  have hQle : Q (S n).log2 ≤ a * ((e + 1) * (n.log2 + 1)) ^ d :=
    (ha _).trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_left hmul d))
  calc K * Q (S n).log2 ≤ K * (a * ((e + 1) * (n.log2 + 1)) ^ d) :=
        Nat.mul_le_mul_left K hQle
    _ = Q' n.log2 := by
        dsimp only [Q']
        rw [mul_pow]
        ring

/-- Absorb a polynomially bounded `S a` in `P (S a + b)` into a monotone `PolynomiallyBounded`
`P' (a + b)`. -/
private theorem exists_polyBounded_comp_add {S P : ℕ → ℕ}
    (hS : Cslib.PolynomiallyBounded S) (hP : Cslib.PolynomiallyBounded P) (hPm : Monotone P) :
    ∃ P' : ℕ → ℕ, Cslib.PolynomiallyBounded P' ∧ Monotone P' ∧
      ∀ a b, P (S a + b) ≤ P' (a + b) := by
  obtain ⟨A, d, hA⟩ := Cslib.polynomiallyBounded_iff_le.mp hS
  let P' (k : ℕ) : ℕ := P (A * (k + 1) ^ d + k)
  have hP'_mono : Monotone P' := fun a b hab =>
    hPm (Nat.add_le_add
      (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.succ_le_succ hab) d)) hab)
  have hP'_poly : Cslib.PolynomiallyBounded P' := by
    dsimp only [P']
    fun_prop
  refine ⟨P', hP'_poly, hP'_mono, fun a b => hPm ?_⟩
  have hSa : S a ≤ A * ((a + b) + 1) ^ d :=
    (hA a).trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega) d))
  omega

/-- Absorb a polynomially bounded `S n` in `P (S n)` into a single `PolynomiallyBounded P' n`. -/
private theorem exists_polyBounded_comp {S P : ℕ → ℕ}
    (hS : Cslib.PolynomiallyBounded S) (hP : Cslib.PolynomiallyBounded P) :
    ∃ P' : ℕ → ℕ, Cslib.PolynomiallyBounded P' ∧ ∀ n, P (S n) ≤ P' n := by
  let P' (n : ℕ) : ℕ := P (S n)
  exact ⟨P', by dsimp only [P']; fun_prop, fun _ => le_rfl⟩

end Helpers

/-! ### Source-parameterized doubly-efficient GKR endpoints -/

/-- **Doubly-efficient GKR for logspace-uniform Boolean circuit families** (tracking `#892`, after
[Goldwasser, Kalai, and Rothblum][GoldwasserKalaiRothblum2015], §4.2, Theorem 1.1; intermediate
source-depth-parameterized step without `d · polylog S` round/communication bounds, sublinear
verifier work space, or public-coin transcripts).

Given a logspace-uniform De Morgan circuit family `C` (`Circuit.IsLogspaceUniform Boolean.encOp`)
and a binary-computable polynomial-time and `O(n.size)`-space upper bound `D` on `(C n).depth`
(note `PolynomiallyBounded D` follows from `hD_space`), constructs a single word verifier `V` and
deterministic honest prover `reply` certified directly in the source parameters `n = w.length`,
depth bound `D n`, and polynomial size bound `S n ≥ n + D n + (C n).size`:
1. verifier oracle-machine time `(w.length + D w.length + 1) * Q (S w.length).log2`,
2. deterministic honest prover per-round runtime `pTime x ≤ P_prov (S |w| + |enc input|)` and
   total work across at most `vTime w` rounds bounded by `P_tot (S w.length)`,
3. exact completeness `1` when `(C w.length).eval Boolean.interpretation (fun i => w[i.val]) 0` is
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
      Cslib.PolynomiallyBounded P_prov ∧ Monotone P_prov ∧
      Cslib.PolynomiallyBounded P_tot ∧
      ComputableInOWithOutput (fun ⟨w, h, msg⟩ => reply w h msg)
        (Interaction.encReplyInput encBits) encBits pTime pTime ∧
      (∀ x, pTime x ≤ P_prov (S x.1.length + (Interaction.encReplyInput encBits x).length)) ∧
      (∀ (w : List Bool) (out : Bool × Interaction.History),
        out ∈ ((Complexity.Prover.ofHistoryFun (reply w)).run (V w) []).support →
        out.2.length ≤ vTime w ∧
        (∑ k : Fin out.2.length, pTime (w, out.2.take k.val, (out.2[k.val]).1)) ≤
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
  have hD_poly := polynomiallyBounded_of_spaceLinear hD_space
  have hC_poly := hU.polynomiallyBounded_size
  let S (n : ℕ) : ℕ := S₀ n + (3 * D n + 1) + (C n).size
  have hS_poly : Cslib.PolynomiallyBounded S := by
    dsimp only [S]
    fun_prop
  have hd_sp' : ComputableInSpaceWithOutput (fun n => (L n).depth) encNat encNat
      fun n => n.size + ((L n).depth).size :=
    hd_sp.mono_le fun n => by
      rw [length_encNat_eq_size]
      exact Nat.le_add_right _ _
  have hw_sp' : ComputableInSpaceWithOutput (fun q : ℕ × ℕ => (L q.1).width q.2)
      (encProd encNat encNat) encNat fun q => q.1.size + q.2.size + (L q.1).width q.2 :=
    hw_sp.budget_unaryToNat.mono_le fun q => by
      rw [length_encNat_eq_size]
      omega
  obtain ⟨V, reply, vTime, Q₀, pTime, P_prov, P_tot, hV, hQ₀, hvTime, _, _, hPp, hPpm, hPt, hpC,
      hpT, htot, hcomp, hsound⟩ :=
    exists_doublyEfficientGKR_of_paddedLogSpaceWiring L hd_pt hd_sp' hw_pt hw_sp'
      (fun n j _ => (hLwidth n (j + 1)).trans (hLwidth n 1).symm)
      hw_log hw_corr computableInPolyTime_arithPrefix S
      (fun n => (hS₀n n).trans (by dsimp only [S]; omega))
      (fun n => by rw [hLdepth n]; dsimp only [S]; omega)
      (fun n i _ => by rw [hLwidth n i]; exact (hS₀w n).trans (by dsimp only [S]; omega))
  let Q (m : ℕ) : ℕ := 3 * Q₀ m
  have hvTime' (w : List Bool) : vTime w ≤ (w.length + D w.length + 1) * Q (S w.length).log2 := by
    have hL : w.length + (L w.length).depth + 1 ≤ 3 * (w.length + D w.length + 1) := by
      rw [hLdepth w.length]
      omega
    exact (hvTime w).trans ((Nat.mul_le_mul_right _ hL).trans_eq (by dsimp only [Q]; ring))
  refine ⟨V, reply, vTime, Q, pTime, P_prov, P_tot, S, hS_poly,
    fun n => by have := hS₀n n; dsimp only [S]; omega,
    hV, by dsimp only [Q]; fun_prop, hvTime', hPp, hPpm, hPt, hpC, hpT,
    fun w out hout => ⟨(htot w out hout).1, (htot w out hout).2.2.2.2⟩,
    fun w hw => hcomp w ((correctOutputFor_booleanLayer_iff heval
      (honestPrime_spec L w.length).1 w).mpr hw),
    fun w hw => hsound w fun p hp _ _ hcorr => by
      have htr := (correctOutputFor_booleanLayer_iff heval hp w).mp hcorr
      rw [htr] at hw
      cases hw⟩

/-- **Doubly-efficient GKR for `LogspaceUniformDepthClass`** (tracking `#892`, after
[Goldwasser, Kalai, and Rothblum][GoldwasserKalaiRothblum2015], §4.2, Theorem 1.1): every language
decided by a logspace-uniform De Morgan circuit family of depth `O(D n)` (with binary-computable
`polylog n`-time and `O(n.size)`-space `D`) has an interactive proof with verifier time
`(w.length + D w.length + 1) * Q w.length.log2` and deterministic `poly(w.length)` prover work. -/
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
      Cslib.PolynomiallyBounded P_prov ∧ Monotone P_prov ∧
      Cslib.PolynomiallyBounded P_tot ∧
      ComputableInOWithOutput (fun ⟨w, h, msg⟩ => reply w h msg)
        (Interaction.encReplyInput encBits) encBits pTime pTime ∧
      (∀ x, pTime x ≤ P_prov (x.1.length + (Interaction.encReplyInput encBits x).length)) ∧
      (∀ (w : List Bool) (out : Bool × Interaction.History),
        out ∈ ((Complexity.Prover.ofHistoryFun (reply w)).run (V w) []).support →
        out.2.length ≤ vTime w ∧
        (∑ k : Fin out.2.length, pTime (w, out.2.take k.val, (out.2[k.val]).1)) ≤
          P_tot w.length) ∧
      (∀ w ∈ lang, acceptProb (V w) (Complexity.Prover.ofHistoryFun (reply w)) = 1) ∧
      (∀ w ∉ lang, ∀ P : Complexity.Prover Unit, acceptProb (V w) P ≤ 1 / 3) := by
  obtain ⟨C, hU, c, hC⟩ := hlang
  have hcD_pt : ComputableInPolyTime (fun n => c * D n) encNat encNat := by
    have _ := hD_pt
    polytime
  have hcD_sp : ComputableInSpaceWithOutput (fun n => c * D n) encNat encNat
      fun n => (encNat n).length :=
    ComputableInSpaceWithOutput.budget_natMul (ComputableInSpaceWithOutput.budget_const c)
      hD_space
  obtain ⟨V, reply, vTime, Q₀, pTime, P_prov₀, P_tot₀, S, hS_poly, _, hV, hQ₀, hvTime,
      hPp₀, hPp₀m, hPt₀, hpC, hpT, htot, hcomp, hsound⟩ :=
    exists_doublyEfficientGKR_of_isLogspaceUniform C hU (fun n => c * D n)
      (fun n => (hC n).2) hcD_pt hcD_sp
  obtain ⟨Q, hQ, hQ_le⟩ := exists_polyBounded_absorb_log2 hS_poly hQ₀ (max c 1)
  obtain ⟨P_prov, hPp, hPpm, hPp_le⟩ := exists_polyBounded_comp_add hS_poly hPp₀ hPp₀m
  obtain ⟨P_tot, hPt, hPt_le⟩ := exists_polyBounded_comp hS_poly hPt₀
  have hvTime' (w : List Bool) : vTime w ≤ (w.length + D w.length + 1) * Q w.length.log2 := by
    have hmul : w.length + c * D w.length + 1 ≤ max c 1 * (w.length + D w.length + 1) := by
      have hc : c ≤ max c 1 := le_max_left c 1
      have h1 : 1 ≤ max c 1 := le_max_right c 1
      nlinarith
    exact (hvTime w).trans ((Nat.mul_le_mul_right _ hmul).trans
      ((by ring : max c 1 * (w.length + D w.length + 1) * Q₀ (S w.length).log2 =
        (w.length + D w.length + 1) * (max c 1 * Q₀ (S w.length).log2)) ▸
        Nat.mul_le_mul_left _ (hQ_le w.length)))
  have hev_iff (w : List Bool) :
      (C w.length).eval Boolean.interpretation (fun i => w[i.val]) 0 = true ↔ w ∈ lang := by
    let x : Fin w.length → Bool := fun i => w[i.val]
    have hcompC := congrFun ((hC w.length).1 x) 0
    simp only [single_apply] at hcompC
    rw [hcompC, Language.slice_eq_true_iff, List.ofFn_getElem]
  refine ⟨V, reply, vTime, Q, pTime, P_prov, P_tot, hV, hQ, hvTime', hPp, hPpm, hPt, hpC,
    fun x => (hpT x).trans (hPp_le _ _),
    fun w out hout => ⟨(htot w out hout).1, (htot w out hout).2.trans (hPt_le w.length)⟩,
    fun w hw => hcomp w ((hev_iff w).mpr hw),
    fun w hw => hsound w (Bool.eq_false_iff.mpr fun h => hw ((hev_iff w).mp h))⟩

/-- **Doubly-efficient GKR for `LogspaceUniformNCAll`** (tracking `#892`, after
[Goldwasser, Kalai, and Rothblum][GoldwasserKalaiRothblum2015], §4.2, Theorem 1.1; intermediate
verifier-time and prover-work endpoint without `polylog n` round/communication bounds, sublinear
verifier work space, or public-coin transcripts).

Every language in logspace-uniform `NC` admits a single word verifier `V` running in near-linear
time `(w.length + 1) * Q w.length.log2` and a deterministic honest prover `reply` running in
`poly(w.length + |enc input|)` per round and `poly(w.length)` total work across the interaction,
with completeness `1` on `w ∈ lang` and soundness `≤ 1 / 3` on `w ∉ lang` against every stateful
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
      Cslib.PolynomiallyBounded P_prov ∧ Monotone P_prov ∧
      Cslib.PolynomiallyBounded P_tot ∧
      ComputableInOWithOutput (fun ⟨w, h, msg⟩ => reply w h msg)
        (Interaction.encReplyInput encBits) encBits pTime pTime ∧
      (∀ x, pTime x ≤ P_prov (x.1.length + (Interaction.encReplyInput encBits x).length)) ∧
      (∀ (w : List Bool) (out : Bool × Interaction.History),
        out ∈ ((Complexity.Prover.ofHistoryFun (reply w)).run (V w) []).support →
        out.2.length ≤ vTime w ∧
        (∑ k : Fin out.2.length, pTime (w, out.2.take k.val, (out.2[k.val]).1)) ≤
          P_tot w.length) ∧
      (∀ w ∈ lang, acceptProb (V w) (Complexity.Prover.ofHistoryFun (reply w)) = 1) ∧
      (∀ w ∉ lang, ∀ P : Complexity.Prover Unit, acceptProb (V w) P ≤ 1 / 3) := by
  obtain ⟨i, hi⟩ := Boolean.mem_LogspaceUniformNCAll.mp hlang
  have hD_pt : ComputableInPolyTime (fun n : ℕ => (Nat.log 2 n + 1) ^ i) encNat encNat := by
    simpa only [one_mul] using computableInPolyTime_ncDepth 1 i
  have hD_sp : ComputableInSpaceWithOutput (fun n : ℕ => (Nat.log 2 n + 1) ^ i) encNat encNat
      fun n => (encNat n).length := by
    simpa only [one_mul] using computableInSpace_ncDepth 1 i
  obtain ⟨V, reply, vTime, Q₀, pTime, P_prov, P_tot, hV, hQ₀, hvTime, hPp, hPpm, hPt, hpC,
      hpT, htot, hcomp, hsound⟩ :=
    exists_doublyEfficientGKR_of_mem_LogspaceUniformDepthClass
      (fun n => (Nat.log 2 n + 1) ^ i) hi hD_pt hD_sp
  let Q (m : ℕ) : ℕ := ((m + 1) ^ i + 1) * Q₀ m
  refine ⟨V, reply, vTime, Q, pTime, P_prov, P_tot, hV, by dsimp only [Q]; fun_prop, fun w => ?_,
    hPp, hPpm, hPt, hpC, hpT, htot, hcomp, hsound⟩
  have hsum : w.length + (Nat.log 2 w.length + 1) ^ i + 1 ≤
      (w.length + 1) * ((w.length.log2 + 1) ^ i + 1) := by
    rw [← Nat.log2_eq_log_two, mul_add, mul_one, add_mul, one_mul]
    omega
  exact (hvTime w).trans ((Nat.mul_le_mul_right _ hsum).trans_eq (by dsimp only [Q]; ring))

end Cslib.Interactive.GKR
