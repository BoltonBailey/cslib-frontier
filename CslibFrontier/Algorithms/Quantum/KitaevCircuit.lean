/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.GroupTheory.OrderOfElement
import CslibFrontier.Algorithms.Quantum.HadamardTest
import CslibFrontier.Computability.Circuit.Quantum.ModularMultiplication
import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Foundations.Quantum.PhaseWalsh
import Mathlib.Data.List.GetD
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime

/-!
# Kitaev's phase-estimation circuit for order finding

Kitaev's phase estimation ([Kitaev, Shen, Vyalyi][KitaevShenVyalyi2002], §13.5;
[Nielsen, Chuang][NielsenChuang2010], §5.2) runs `t` Hadamard tests on control qubits
`0, …, t - 1` against one work register. Here the tests are one circuit over the gate set of
`Cslib.Complexity.BQP` with the phase gate `S` (`Cslib.Quantum.kitaevCodes`): Hadamard gates on
the controls, a classical circuit `C` applying `U^{∑_{j : bⱼ} eⱼ}` to the work register for
control bits `b`, `S` on the controls of the sine tests, and Hadamard gates on the controls again.
No rotation by an angle other than a multiple of `π/2` occurs.

If `C` maps `|b⟩|f 0⟩|0…0⟩` to `|b⟩|f(∑_{j : bⱼ} eⱼ)⟩|0…0⟩`, where `f` enumerates an orbit of
period `r`, then the controls are measured as `c` with probability
`r⁻¹ ∑_{s : ZMod r} ∏ⱼ (1 + Re (zⱼ ω^{s eⱼ}))/2`, where `ω = e^{2πi/r}` and `zⱼ` is `±1` for a
cosine test and `±i` for a sine test, negative when `cⱼ` is set
(`Cslib.Quantum.measureProb_kitaevCodes`). The proof evaluates the circuit layer by layer and
applies the outcome law of the Hadamard tests (`Cslib.Quantum.sum_norm_sq_hadamardTest`).

For order finding, `C` multiplies by `x ^ k mod N` (`Cslib.Quantum.exists_powModFamily`) and `f k`
is `x ^ k mod N`, an orbit whose period is the order `r` of `x` modulo `N`
(`Cslib.Quantum.exists_kitaevOrderFindingFamily`). The classical circuits `C` are uniformly
generated in polynomial time from `N`, `x` and the exponents `eⱼ` in binary.

**Scope.** The classical reconstruction of `s / r` from the outcomes, and the use of the result
for factoring, are separate steps.

## Main definitions

* `Cslib.Quantum.sCodes`: phase gates on selected control qubits.
* `Cslib.Quantum.kitaevCodes`: Kitaev's circuit of Hadamard tests around a classical circuit.

## Main results

* `Cslib.Quantum.measureProb_kitaevCodes`: the distribution of the control outcomes.
* `Cslib.Quantum.wellFormed_kitaevCodes`: Kitaev's circuit is well formed on the register.
* `Cslib.Quantum.exists_kitaevOrderFindingFamily`: the instance for order finding, with uniform
  circuits.
* `Cslib.Quantum.computableInPolyTime_kitaevCodes`: Kitaev's circuit is computed in polynomial
  time.

## References

* [Kitaev, Shen, Vyalyi, *Classical and Quantum Computation*][KitaevShenVyalyi2002]
* [M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*][NielsenChuang2010]
-/

public section

namespace Cslib.Quantum

open Finset Cslib.BitString Turing.MultiTapeTM

variable {W : ℕ}

/-- The phase gate `S` on qubit `j`, as a gate code. -/
@[expose] def sCode (j : ℕ) : PhaseGateCode := ⟨true, ⟨false, j, []⟩⟩

/-- **A layer of phase gates** on the qubits `js` multiplies a basis state `|Y⟩` by `i` for each
of them that reads one. -/
private theorem eval_ofPhaseCodes_sCode_ket {js : List ℕ} (hjs : ∀ j ∈ js, j < W)
    (Y : Fin W → Bool) :
    Circuit.eval (Circuit.ofPhaseCodes W (js.map sCode)) (ket Y) =
      (js.map fun j => if readBit Y j then Complex.I else 1).prod • ket Y := by
  induction js with
  | nil => simp [Circuit.ofPhaseCodes]
  | cons j js ih =>
    have hj : j < W := hjs j List.mem_cons_self
    rw [List.map_cons, Circuit.ofPhaseCodes_cons, Circuit.eval_append]
    have h1 : Circuit.ofPhaseCodes W [sCode j] =
        [PlacedGate.ctrlPhase false ⟨![⟨j, hj⟩], fun i i' _ => Subsingleton.elim i i'⟩] := by
      simp [Circuit.ofPhaseCodes, sCode, PhaseGateCode.toPlacedGate?, hj]
    rw [h1, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval_ctrlPhase_ket,
      LinearIsometryEquiv.map_smul, ih fun j' hj' => hjs j' (List.mem_cons_of_mem j hj'),
      smul_smul, List.map_cons, List.prod_cons]
    congr 2
    simp only [Fin.forall_fin_one, readBit_of_lt Y hj, Bool.cond_false]
    rfl

/-- Reading the first `t` qubits of `|b v⟩`. -/
private theorem inputState_ofFn_append_blockEmb {t : ℕ} (h : 0 + t ≤ W) (b : Fin t → Bool)
    (v : List Bool) (i : Fin t) : inputState W (List.ofFn b ++ v) (blockEmb 0 h i) = b i := by
  simp [inputState, List.getElem?_append_left (by simp : (i : ℕ) < (List.ofFn b).length)]

/-- Overwriting the first `t` qubits of `|c v⟩` with `b` gives `|b v⟩`. -/
private theorem glue_blockEmb_zero_inputState {t : ℕ} (h : 0 + t ≤ W) (b c : Fin t → Bool)
    (v : List Bool) :
    glue (blockEmb 0 h) b (inputState W (List.ofFn c ++ v)) = inputState W (List.ofFn b ++ v) := by
  funext i
  rw [glue_blockEmb_apply]
  split_ifs with hi
  · simp [inputState, List.getElem?_append_left (by simp; omega : (i : ℕ) < (List.ofFn b).length),
      show (i : ℕ) < t by omega]
  · simp only [inputState]
    rw [List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_append_right _ _ _ _ (by simp; omega), List.length_ofFn, List.length_ofFn]

/-- The phase gates on the qubits `j < t` with `mask j`. -/
@[expose] def sCodes (t : ℕ) (mask : List Bool) : List PhaseGateCode :=
  ((List.range t).filter fun j => mask.getD j false).map sCode

/-- **Kitaev's circuit** of `t` Hadamard tests: Hadamard gates on the control qubits `0, …, t - 1`,
the controlled operation `C`, phase gates on the controls selected by `mask`, and Hadamard gates
on the controls again. -/
@[expose] def kitaevCodes (t : ℕ) (mask : List Bool) (C : List GateCode) : List PhaseGateCode :=
  (hadamardCodes 0 t ++ C).map (fun g => ⟨false, g⟩) ++ sCodes t mask ++
    (hadamardCodes 0 t).map fun g => ⟨false, g⟩

/-- Kitaev's circuit around well-formed codes on `W` qubits, with `t ≤ W` controls, is well
formed on `W` qubits. -/
theorem wellFormed_kitaevCodes {W t : ℕ} (ht : t ≤ W) (mask : List Bool)
    {C : List GateCode} (hC : ∀ g ∈ C, g.WellFormed W) :
    ∀ c ∈ kitaevCodes t mask C, c.WellFormed W := by
  intro c hc
  simp only [kitaevCodes, sCodes, List.mem_append, List.mem_map, List.mem_filter,
    List.mem_range] at hc
  rcases hc with ((⟨g, hg | hg, rfl⟩ | ⟨j, ⟨hj, -⟩, rfl⟩) | ⟨g, hg, rfl⟩)
  · exact wellFormed_hadamardCodes (by omega) g hg
  · exact hC g hg
  · exact ⟨by simp, by simp, by simp; omega⟩
  · exact wellFormed_hadamardCodes (by omega) g hg

private theorem prod_map_filter_range {M : Type*} [CommMonoid M] (t : ℕ) (p : ℕ → Bool)
    (g : ℕ → M) :
    (((List.range t).filter p).map g).prod = ∏ j : Fin t, if p j then g j else 1 := by
  rw [Fin.prod_univ_eq_prod_range (fun j => if p j then g j else 1), ← Finset.prod_filter,
    ← List.prod_toFinset g (List.nodup_range.filter _)]
  congr 1
  ext j
  simp

private theorem inputState_inj {l l' : List Bool} (hl : l.length = l'.length) (hW : l.length ≤ W)
    (h : inputState W l = inputState W l') : l = l' := by
  have := congrArg List.ofFn h
  rw [ofFn_inputState hW, ofFn_inputState (hl ▸ hW), hl] at this
  exact List.append_cancel_right this

/-- The final state of Kitaev's circuit, before the measurement. -/
private theorem run_kitaevCodes {t : ℕ} (mask : List Bool) {C : List GateCode} (hW : t ≤ W)
    (v : (Fin t → Bool) → List Bool) (v₀ : List Bool)
    (hC : ∀ b : Fin t → Bool, Circuit.eval (Circuit.ofCodes W C)
      (ket (inputState W (List.ofFn b ++ v₀))) = ket (inputState W (List.ofFn b ++ v b))) :
    Circuit.run (Circuit.ofPhaseCodes W (kitaevCodes t mask C))
        (inputState W (List.replicate t false ++ v₀)) =
      ∑ b : Fin t → Bool, ∑ c : Fin t → Bool,
        ((2 ^ t : ℂ)⁻¹ * ∏ j, if b j then (if c j then -1 else 1) *
          (if mask.getD j false then Complex.I else 1) else 1) •
          ket (inputState W (List.ofFn c ++ v b)) := by
  have h0 : 0 + t ≤ W := by omega
  have happ : ∀ l₁ l₂ : List PhaseGateCode, Circuit.ofPhaseCodes W (l₁ ++ l₂) =
      Circuit.ofPhaseCodes W l₁ ++ Circuit.ofPhaseCodes W l₂ := fun _ _ => List.filterMap_append
  have hjs : ∀ j ∈ (List.range t).filter fun j => mask.getD j false, j < W := fun j hj => by
    simp only [List.mem_filter, List.mem_range] at hj
    omega
  have hread : ∀ (b : Fin t → Bool) (u : List Bool) (j : Fin t),
      readBit (inputState W (List.ofFn b ++ u)) j = b j := fun b u j => by
    rw [readBit_of_lt _ (by omega), ← inputState_ofFn_append_blockEmb h0 b u j]
    rfl
  rw [Circuit.run, kitaevCodes, happ, happ, Circuit.ofPhaseCodes_map, Circuit.ofPhaseCodes_map,
    Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
    ← List.ofFn_const, eval_hadamardCodes_ket h0 _
      fun i => inputState_ofFn_append_blockEmb h0 _ v₀ i]
  simp only [glue_blockEmb_zero_inputState, map_sum, map_smul, hC, sCodes,
    eval_ofPhaseCodes_sCode_ket hjs, smul_smul, eval_hadamardCodes_ket_signVal h0, smul_sum,
    prod_map_filter_range, hread]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  have hb : inputState W (List.ofFn b ++ v b) ∘ blockEmb 0 h0 = b :=
    funext (inputState_ofFn_append_blockEmb h0 b (v b))
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ t * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ t =
      (2 ^ t : ℂ)⁻¹ := by
    rw [← mul_pow, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast
    rw [inv_pow]
  congr 1
  rw [hb, dotProduct_comm, signVal_dotProduct_eq_prod]
  rw [show ∀ (A P Q : ℂ), (A * P) * (Q * A) = (A * A) * (P * Q) from fun _ _ _ => by ring, hsq,
    ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  cases b j <;> cases c j <;> cases mask.getD j false <;> simp

/-- **Measurement statistics of Kitaev's circuit.** Let `C` act on the basis states
`|b⟩|f 0⟩|0…0⟩`, with `t` control bits `b`, as `|b⟩|f(∑_{j : bⱼ} eⱼ)⟩|0…0⟩`, where `f` enumerates
an orbit of period `r` in `n`-bit values. Then the control qubits of Kitaev's circuit, started in
`|0…0⟩|f 0⟩|0…0⟩`, are measured as `c` with probability
`r⁻¹ ∑_{s : ZMod r} ∏ⱼ (1 + Re (zⱼ ω^{s eⱼ}))/2`, where `zⱼ = ±1` for a cosine test and `±i` for
a sine test (`mask j`), with sign `-` when `cⱼ` is set. -/
theorem measureProb_kitaevCodes {t n : ℕ} (mask : List Bool) {C : List GateCode}
    (hW : t + n ≤ W) {r : ℕ} [NeZero r] {f : ℕ → ℕ} (hf : ∀ k k', f k = f k' ↔ k ≡ k' [MOD r])
    (hfn : ∀ k, f k < 2 ^ n) (e : Fin t → ℕ)
    (hC : ∀ b : Fin t → Bool, Circuit.eval (Circuit.ofCodes W C)
      (ket (inputState W (List.ofFn b ++ lowBits n (f 0)))) =
        ket (inputState W (List.ofFn b ++ lowBits n (f (∑ j, if b j then e j else 0)))))
    (c : Fin t → Bool) :
    measureProb (Circuit.run (Circuit.ofPhaseCodes W (kitaevCodes t mask C))
        (inputState W (List.replicate t false ++ lowBits n (f 0))))
        (univ.filter fun X => ∀ j : Fin t, readBit X j = c j) =
      (r : ℝ)⁻¹ * ∑ s : ZMod r, ∏ j, (1 + (((if c j then -1 else 1) *
        (if mask.getD j false then Complex.I else 1)) *
          ZMod.stdAddChar (s * (e j : ZMod r))).re) / 2 := by
  have h0 : 0 + t ≤ W := by omega
  set z : Fin t → ℂ := fun j => (if c j then -1 else 1) *
    (if mask.getD j false then Complex.I else 1) with hz
  set g : ℕ → Fin W → Bool := fun k => inputState W (List.ofFn c ++ lowBits n (f k)) with hgdef
  have hlen : ∀ (d : Fin t → Bool) (k : ℕ), (List.ofFn d ++ lowBits n (f k)).length ≤ W :=
    fun d k => by simp; omega
  have hcontrols : ∀ (d : Fin t → Bool) (k : ℕ) (i : Fin t),
      readBit (inputState W (List.ofFn d ++ lowBits n (f k))) i = d i := fun d k i => by
    rw [readBit_of_lt _ (by omega), ← inputState_ofFn_append_blockEmb h0 d _ i]
    rfl
  have hg : ∀ k k', g k = g k' ↔ k ≡ k' [MOD r] := fun k k' => by
    rw [← hf]
    refine ⟨fun h => ?_, fun h => by simp only [hgdef, h]⟩
    have := List.append_cancel_left (inputState_inj (by simp) (hlen c k) h)
    rw [← lsbValue_lowBits (hfn k), this, lsbValue_lowBits (hfn k')]
  rw [run_kitaevCodes mask (by omega) (fun b => lowBits n (f (∑ j, if b j then e j else 0))) _ hC,
    ← sum_norm_sq_hadamardTest hg e (z := z) fun j => by
      simp only [hz]; cases c j <;> cases mask.getD j false <;> simp]
  have hmem : ∀ (d : Fin t → Bool) (k : ℕ),
      inputState W (List.ofFn d ++ lowBits n (f k)) ∈
        univ.filter (fun X : Fin W → Bool => ∀ j : Fin t, readBit X j = c j) ↔ d = c := by
    intro d k
    simp only [mem_filter, mem_univ, true_and, hcontrols, funext_iff]
  rw [measureProb]
  symm
  refine (sum_subset (subset_univ _) fun X _ hX => ?_).symm.trans (sum_congr rfl fun X hX => ?_)
  · have h : (∑ b : Fin t → Bool, if g (∑ j, if b j then e j else 0) = X then
        ∏ j, (if b j then z j else 1) else 0) = 0 := sum_eq_zero fun b _ =>
      ite_eq_right_iff.mpr fun h => absurd (h ▸ (hmem c _).mpr rfl) hX
    rw [h, mul_zero, norm_zero, zero_pow two_ne_zero]
  · congr 2
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, ket_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_eq_single c (fun d _ hd => ite_eq_right_iff.mpr fun h => absurd
      ((hmem d _).mp (h ▸ hX)) hd) (by simp)]
    simp only [hgdef, hz, eq_comm (a := X)]
    split_ifs
    · exact congrArg _ (prod_congr rfl fun j _ => by split_ifs <;> simp)
    · rfl

/-- **Kitaev's circuit for order finding.** For `N > 1` and `x` of positive order `r`
modulo `N`, uniform classical circuits for the controlled multiplications by `x ^ eⱼ mod N`
(`Cslib.Quantum.exists_powModFamily`) make the control outcomes of Kitaev's circuit, started in
`|0…0⟩|1⟩|0…0⟩`, distributed as the mixture over `s : ZMod r` of independent tests with
`Pr[cⱼ] = (1 + Re (zⱼ ω^{s eⱼ}))/2` (`Cslib.Quantum.measureProb_kitaevCodes`). -/
theorem exists_kitaevOrderFindingFamily :
    ∃ (w : (ℕ × ℕ) × List ℕ → ℕ) (C : (ℕ × ℕ) × List ℕ → List GateCode) (p : Polynomial ℕ),
      ComputableInPolyTime w
        (encProd (encProd encNat encNat) (encList encNat)) encUnary ∧
      ComputableInPolyTime C (encProd (encProd encNat encNat) (encList encNat))
        (encList encGateCode) ∧
      (∀ N x es, 2 * (es.length + N.size) ≤ w ((N, x), es)) ∧
      (∀ N x es, (C ((N, x), es)).length ≤
        6 * p.eval (encProd (encProd encNat encNat) (encList encNat) ((N, x), es)).length +
          5 * (es.length + N.size)) ∧
      (∀ a, GateCode.IsClassical (w a) (C a)) ∧
      ∀ (N x : ℕ) {t : ℕ} (e : Fin t → ℕ) (mask : List Bool) (W : ℕ), w ((N, x), List.ofFn e) ≤ W →
        1 < N → ∀ (r : ℕ) [NeZero r], orderOf (x : ZMod N) = r →
        ∀ c : Fin t → Bool,
        measureProb
          (Circuit.run (Circuit.ofPhaseCodes W (kitaevCodes t mask (C ((N, x), List.ofFn e))))
            (inputState W (List.replicate t false ++ lowBits N.size 1)))
            (univ.filter fun X => ∀ j : Fin t, readBit X j = c j) =
          (r : ℝ)⁻¹ * ∑ s : ZMod r, ∏ j, (1 + (((if c j then -1 else 1) *
            (if mask.getD j false then Complex.I else 1)) *
              ZMod.stdAddChar (s * (e j : ZMod r))).re) / 2 := by
  obtain ⟨w, C, p, hw, hC, hle, hlen, hcls, hket⟩ := exists_powModFamily
  refine ⟨w, C, p, hw, hC, hle, hlen, hcls, fun N x t e mask W hW hN r _ hr c => ?_⟩
  have hx : Nat.Coprime x N :=
    (ZMod.isUnit_iff_coprime x N).mp (orderOf_pos_iff.mp (by rw [hr]; exact NeZero.pos r)).isUnit
  have hWt : t + N.size ≤ W := by have := hle N x (List.ofFn e); simp at this; omega
  have hsize : 1 < 2 ^ N.size := (Nat.one_lt_two_pow_iff.mpr (by
    have := Nat.size_pos.mpr (by omega : 0 < N); omega))
  have hf0 : powMod N x 0 = 1 := by rw [powMod_of_ne_zero (by omega), pow_zero, Nat.mod_eq_of_lt hN]
  have hlt : ∀ k, powMod N x k < N := fun k => by
    rw [powMod_of_ne_zero (by omega)]
    exact Nat.mod_lt _ (by omega)
  have hCb : ∀ b : Fin t → Bool, Circuit.eval (Circuit.ofCodes W (C ((N, x), List.ofFn e)))
      (ket (inputState W (List.ofFn b ++ lowBits N.size (powMod N x 0)))) =
        ket (inputState W (List.ofFn b ++
          lowBits N.size (powMod N x (∑ j, if b j then e j else 0)))) := fun b => by
    rw [hf0, hket N x (List.ofFn e) W hW (List.ofFn b) (by simp) 1 hsize, selectedSum_ofFn]
    have hcop := coprime_powMod hx (∑ j, if b j then e j else 0)
    simp [mulModValue, hN, Nat.Coprime.gcd_eq_one hcop, Nat.mod_eq_of_lt (hlt _)]
  have key := measureProb_kitaevCodes mask hWt (powMod_eq_powMod_iff hx hr)
    (fun k => (hlt k).trans (Nat.lt_size_self N)) e hCb c
  rwa [hf0] at key

open Turing.MultiTapeTM in
/-- Kitaev's circuit is computed in polynomial time. -/
theorem computableInPolyTime_kitaevCodes {γ : Type} {enc : γ ↪ List Bool}
    {t : γ → ℕ} {mask : γ → List Bool}
    {C : γ → List GateCode} (ht : ComputableInPolyTime t enc encUnary)
    (hmask : ComputableInPolyTime mask enc (encList encBool))
    (hC : ComputableInPolyTime C enc (encList encGateCode)) :
    ComputableInPolyTime (fun a => kitaevCodes (t a) (mask a) (C a)) enc
      (encList encPhaseGateCode) := by
  have := computableInPolyTime_hadamardCodes (ComputableInPolyTime.const (encIn := enc) 0) ht
  polytime [kitaevCodes, sCodes, sCode]

end Cslib.Quantum
