/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Input
public import CslibFrontier.Computability.Circuit.Quantum.PoorMansCat.Primitives
import CslibFrontier.Computability.Circuit.Quantum.PoorMansCat.Internal.ParallelLayer
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Round-2 depth-2 coherent phase + QFT readout circuit and master measurement formula

This module defines the controlled diagonal phase gate `Cslib.Quantum.pCtrlPhaseGate`, the
Round-2 input-independent depth-2 coherent phase + QFT readout circuit
`Cslib.Quantum.catPhaseQftLayeredCircuit` on `n + n * Nat.clog 2 p` qubits, and proves the exact
master measurement formula (`Cslib.Quantum.catPhaseQft_measure_sum_mod_eq`,
`Cslib.Quantum.catPhaseQft_measure_sum_mod_eq'`) and its `p = 2` parity specialization
(`Cslib.Quantum.catPhaseQft_two_measure_parity`).

## Main definitions

* `Cslib.Quantum.pCtrlPhaseGate`: controlled diagonal phase gate on `1 + Nat.clog 2 p` qubits.
* `Cslib.Quantum.round2InEmb`, `Cslib.Quantum.round2DataEmb`, `Cslib.Quantum.round2DataRegEmb`:
  input-wire and data-register embeddings inside `n + n * Nat.clog 2 p` qubits.
* `Cslib.Quantum.catPhaseQftLayeredCircuit`, `Cslib.Quantum.catPhaseQftCircuit`: Round-2 depth-2
  coherent phase + QFT readout circuit.

## Main results

* `Cslib.Quantum.pCtrlPhaseGate_apply`: exact matrix-entry formula for `pCtrlPhaseGate`.
* `Cslib.Quantum.catPhaseQftLayeredCircuit_depth`,
  `Cslib.Quantum.catPhaseQftLayeredCircuit_arity`,
  `Cslib.Quantum.catPhaseQftLayeredCircuit_disjoint`: depth-2, arity `≤ 1 + Nat.clog 2 p`, and
  layer-wise wire disjointness.
* `Cslib.Quantum.catPhaseQft_measure_inRange_eq_one`: in-range data-register probability `1`.
* `Cslib.Quantum.catPhaseQft_measure_sum_mod_eq`,
  `Cslib.Quantum.catPhaseQft_measure_sum_mod_eq'`: exact master measurement formula over `Fin p`.
* `Cslib.Quantum.catPhaseQft_two_measure_parity`: `p = 2` parity readout specialization.
-/

public section

namespace Cslib.Quantum

open Finset Matrix Cslib.BitString Cslib.Quantum.PoorMansCat.Internal

/-! ### Controlled diagonal phase gate -/

/-- Construct a diagonal unitary gate from unit-modulus phases `d : (Fin k → Bool) → ℂ`. -/
private noncomputable def gateOfDiag {k : ℕ} (d : (Fin k → Bool) → ℂ)
    (hd : ∀ x, ‖d x‖ = 1) : Gate k :=
  ⟨Matrix.diagonal d, Matrix.diagonal_mem_unitary.mpr <| by
    have hmul (x : Fin k → Bool) : d x * star (d x) = 1 := by
      change d x * (starRingEnd ℂ) (d x) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hd x, one_pow, Complex.ofReal_one]
    rw [Unitary.mem_iff]
    constructor <;> funext x
    · exact (mul_comm _ _).trans (hmul x)
    · exact hmul x⟩

/-- Controlled diagonal phase gate on `1 + Nat.clog 2 p` qubits: maps
`|x, a⟩ ↦ (if x ∧ bitsToNat a < p then φ a else 1) |x, a⟩`. -/
noncomputable def pCtrlPhaseGate (p : ℕ) (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) :
    Gate (1 + Nat.clog 2 p) :=
  gateOfDiag
    (fun v =>
      let a := bitsToNat (fun t : Fin (Nat.clog 2 p) => v ⟨t.val + 1, by omega⟩)
      if h : v ⟨0, by omega⟩ = true ∧ a < p then φ ⟨a, h.2⟩ else 1)
    (fun v => by
      dsimp only
      split_ifs with h
      · exact hφ ⟨_, h.2⟩
      · exact norm_one)

theorem pCtrlPhaseGate_apply (p : ℕ) (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1)
    (y x : Fin (1 + Nat.clog 2 p) → Bool) :
    (pCtrlPhaseGate p φ hφ : Matrix _ _ ℂ) y x =
      if y = x then
        let a := bitsToNat (fun t : Fin (Nat.clog 2 p) => x ⟨t.val + 1, by omega⟩)
        if h : x ⟨0, by omega⟩ = true ∧ a < p then φ ⟨a, h.2⟩ else 1
      else 0 := by
  dsimp only [pCtrlPhaseGate, gateOfDiag, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h
    simp only [↓reduceIte]
  · simp only [h, ↓reduceIte]

/-! ### Wire embeddings and Round-2 layered circuit -/

/-- Embedding of the `n` input wires (`0 .. n - 1`) inside `n + n * Nat.clog 2 p` qubits. -/
@[expose] def round2InEmb (p n : ℕ) : Fin n ↪ Fin (n + n * Nat.clog 2 p) :=
  blockEmb 0 (by omega)

/-- Embedding of the `n` data registers (`n .. n + n * Nat.clog 2 p - 1`) inside
`n + n * Nat.clog 2 p` qubits. -/
@[expose] def round2DataEmb (p n : ℕ) : Fin (n * Nat.clog 2 p) ↪ Fin (n + n * Nat.clog 2 p) :=
  blockEmb n le_rfl

/-- Embedding of the `i`-th data register inside `n + n * Nat.clog 2 p` qubits. -/
@[expose] def round2DataRegEmb (p n : ℕ) (i : Fin n) :
    Fin (Nat.clog 2 p) ↪ Fin (n + n * Nat.clog 2 p) :=
  (regEmb n (Nat.clog 2 p) i).trans (round2DataEmb p n)

/-- Embedding of `(in_i, data_i)` inside `n + n * Nat.clog 2 p` qubits. -/
private def round2CtrlRegEmb (p n : ℕ) (i : Fin n) :
    Fin (1 + Nat.clog 2 p) ↪ Fin (n + n * Nat.clog 2 p) where
  toFun q :=
    if hq : q.val = 0 then
      round2InEmb p n i
    else
      round2DataRegEmb p n i ⟨q.val - 1, by omega⟩
  inj' q₁ q₂ h := by
    by_cases h1 : q₁.val = 0 <;> by_cases h2 : q₂.val = 0 <;> simp only [h1, h2, ↓reduceDIte] at h
    · exact Fin.ext (by omega)
    · exact absurd h (blockEmb_disjoint_split rfl i (regEmb n (Nat.clog 2 p) i _))
    · exact absurd h.symm (blockEmb_disjoint_split rfl i (regEmb n (Nat.clog 2 p) i _))
    · have hv : q₁.val - 1 = q₂.val - 1 := congrArg Fin.val ((round2DataRegEmb p n i).injective h)
      exact Fin.ext (by omega)

private theorem round2CtrlRegEmb_zero (p n : ℕ) (i : Fin n) :
    round2CtrlRegEmb p n i ⟨0, by omega⟩ = round2InEmb p n i :=
  rfl

private theorem round2CtrlRegEmb_succ (p n : ℕ) (i : Fin n) (t : Fin (Nat.clog 2 p)) :
    round2CtrlRegEmb p n i ⟨t.val + 1, by omega⟩ = round2DataRegEmb p n i t := by
  change (if h : t.val + 1 = 0 then round2InEmb p n i
    else round2DataRegEmb p n i ⟨t.val + 1 - 1, by omega⟩) =
    round2DataRegEmb p n i t
  rw [dite_eq_right (by omega)]
  congr 1

private theorem round2CtrlRegEmb_disjoint (p n : ℕ) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂)
    (q₁ q₂ : Fin (1 + Nat.clog 2 p)) :
    round2CtrlRegEmb p n i₁ q₁ ≠ round2CtrlRegEmb p n i₂ q₂ := by
  change (if hq₁ : q₁.val = 0 then _ else _) ≠ (if hq₂ : q₂.val = 0 then _ else _)
  split_ifs
  · exact fun h => hne ((round2InEmb p n).injective h)
  · exact blockEmb_disjoint_split rfl i₁ (regEmb n (Nat.clog 2 p) i₂ _)
  · exact (blockEmb_disjoint_split rfl i₂ (regEmb n (Nat.clog 2 p) i₁ _)).symm
  · exact fun h => regEmb_disjoint hne _ _ ((round2DataEmb p n).injective h)

private noncomputable def catPhaseQftLayer1 (p n : ℕ)
    (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) :
    List (PlacedGate (n + n * Nat.clog 2 p)) :=
  (List.finRange n).map fun i =>
    PlacedGate.mk (1 + Nat.clog 2 p) (pCtrlPhaseGate p φ hφ) (round2CtrlRegEmb p n i)

private noncomputable def catPhaseQftLayer2 (p n : ℕ) (hp : 2 ≤ p) :
    List (PlacedGate (n + n * Nat.clog 2 p)) :=
  (List.finRange n).map fun i =>
    PlacedGate.mk (Nat.clog 2 p) (pQftGate p hp) (round2DataRegEmb p n i)

/-- Round-2 coherent input-independent depth-2 Phase + QFT layered circuit on
`n + n * Nat.clog 2 p` qubits. -/
noncomputable def catPhaseQftLayeredCircuit (p n : ℕ) (hp : 2 ≤ p)
    (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) :
    List (List (PlacedGate (n + n * Nat.clog 2 p))) :=
  [catPhaseQftLayer1 p n φ hφ, catPhaseQftLayer2 p n hp]

/-- Flattened `Cslib.Quantum.Circuit` for `catPhaseQftLayeredCircuit`. -/
noncomputable abbrev catPhaseQftCircuit (p n : ℕ) (hp : 2 ≤ p)
    (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) :
    Circuit (n + n * Nat.clog 2 p) :=
  (catPhaseQftLayeredCircuit p n hp φ hφ).flatten

theorem catPhaseQftLayeredCircuit_depth (p n : ℕ) (hp : 2 ≤ p)
    (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) :
    (catPhaseQftLayeredCircuit p n hp φ hφ).length = 2 := by
  rfl

theorem catPhaseQftLayeredCircuit_arity (p n : ℕ) (hp : 2 ≤ p)
    (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) :
    ∀ L ∈ catPhaseQftLayeredCircuit p n hp φ hφ, ∀ g ∈ L, g.arity ≤ 1 + Nat.clog 2 p := by
  intro L hL g hg
  simp only [catPhaseQftLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hg
    exact le_rfl
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hg
    dsimp only
    omega

theorem catPhaseQftLayeredCircuit_disjoint (p n : ℕ) (hp : 2 ≤ p)
    (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) :
    ∀ L ∈ catPhaseQftLayeredCircuit p n hp φ hφ, IsDisjointLayer L := by
  intro L hL
  simp only [catPhaseQftLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · exact isDisjointLayer_parallelGateLayer _ _ fun _ _ hne q₁ q₂ =>
      round2CtrlRegEmb_disjoint p n hne q₁ q₂
  · exact isDisjointLayer_parallelGateLayer _ _ fun _ _ hne t₁ t₂ h =>
      regEmb_disjoint hne t₁ t₂ ((round2DataEmb p n).injective h)

/-! ### Layer-by-layer Round-2 evaluation -/

private theorem tensorInputState_ket {n m : ℕ} (x : BitString n) (d : Fin m → Bool) :
    tensorInputState x (ket d) = ket (concatBlock rfl x d) := by
  ext u
  simp only [tensorInputState, ket_apply]
  by_cases hx : u ∘ blockEmb 0 (by omega) = x
  · rw [ite_eq_left hx]
    have hiff : u ∘ blockEmb n le_rfl = d ↔ u = concatBlock rfl x d :=
      ⟨fun hd => by rw [← concatBlock_eta rfl u, hx, hd],
        fun hu => by rw [hu, concatBlock_comp_right]⟩
    exact if_congr hiff rfl rfl
  · rw [ite_eq_right hx]
    exact (ite_eq_right fun hu => hx (by rw [hu, concatBlock_comp_left])).symm

private theorem pRoot_sum {ι : Type*} (p : ℕ) (S : Finset ι) (g : ι → ℤ) :
    ∏ i ∈ S, pRoot p (g i) = pRoot p (∑ i ∈ S, g i) := by
  unfold pRoot
  rw [← Complex.exp_sum, ← Finset.sum_div, ← Finset.mul_sum, Int.cast_sum]

/-- Action of Round-2 Layer 1 (`catPhaseQftLayer1`) on a basis state `|x⟩ ⊗ |encodeRegs d⟩`. -/
private theorem eval_catPhaseQftLayer1_ket (p n : ℕ)
    (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) (x : BitString n) (d : Fin n → Fin p) :
    Circuit.eval (catPhaseQftLayer1 p n φ hφ)
        (ket (concatBlock rfl x (encodeRegs n (Nat.clog 2 p) fun i => (d i).val))) =
      (∏ i : Fin n, if x i = true then φ (d i) else 1) •
        ket (concatBlock rfl x (encodeRegs n (Nat.clog 2 p) fun i => (d i).val)) := by
  let b := Nat.clog 2 p
  let u₀ := concatBlock rfl x (encodeRegs n b fun i => (d i).val)
  have hcover (q : Fin (n + n * b)) : ∃ i r, round2CtrlRegEmb p n i r = q := by
    rcases blockEmb_cover_split (rfl : n + n * b = n + n * b) q with ⟨i, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨i, ⟨0, by omega⟩, round2CtrlRegEmb_zero p n i⟩
    · obtain ⟨i, t, rfl⟩ := regEmb_surj r
      exact ⟨i, ⟨t.val + 1, by omega⟩, round2CtrlRegEmb_succ p n i t⟩
  ext y
  rw [catPhaseQftLayer1, eval_parallelGateLayer_ket_apply (pCtrlPhaseGate p φ hφ)
    (round2CtrlRegEmb p n) (fun _ _ hne => round2CtrlRegEmb_disjoint p n hne),
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply,
    ite_eq_left fun q hq => by
      obtain ⟨i, r, hr⟩ := hcover q
      exact absurd hr (hq i r)]
  have hsingle (i : Fin n) :
      (pCtrlPhaseGate p φ hφ : Matrix _ _ ℂ)
        (y ∘ round2CtrlRegEmb p n i) (u₀ ∘ round2CtrlRegEmb p n i) =
      if y ∘ round2CtrlRegEmb p n i = u₀ ∘ round2CtrlRegEmb p n i then
        if x i = true then φ (d i) else 1
      else 0 := by
    rw [pCtrlPhaseGate_apply]
    have hx0 : (u₀ ∘ round2CtrlRegEmb p n i) ⟨0, by omega⟩ = x i := by
      rw [Function.comp_apply, round2CtrlRegEmb_zero]
      exact congrFun (concatBlock_comp_left rfl x _) i
    have hbits : bitsToNat (fun t : Fin b => (u₀ ∘ round2CtrlRegEmb p n i) ⟨t.val + 1, by omega⟩) =
        (d i).val := by
      have hreg : (fun t : Fin b => (u₀ ∘ round2CtrlRegEmb p n i) ⟨t.val + 1, by omega⟩) =
          natToBits b (d i).val := funext fun t => by
        rw [Function.comp_apply, round2CtrlRegEmb_succ]
        change ((u₀ ∘ blockEmb n le_rfl) ∘ regEmb n b i) t = _
        rw [concatBlock_comp_right, encodeRegs_comp_regEmb]
      rw [hreg, bitsToNat_natToBits (lt_of_lt_of_le (d i).isLt (Nat.le_pow_clog (by omega) p))]
    by_cases heq : y ∘ round2CtrlRegEmb p n i = u₀ ∘ round2CtrlRegEmb p n i
    · rw [ite_eq_left heq, ite_eq_left heq]
      by_cases hxi : x i = true
      · have hcond : (u₀ ∘ round2CtrlRegEmb p n i) ⟨0, by omega⟩ = true ∧
            bitsToNat (fun t : Fin b => (u₀ ∘ round2CtrlRegEmb p n i) ⟨t.val + 1, by omega⟩) < p :=
          ⟨hx0.trans hxi, hbits.symm ▸ (d i).isLt⟩
        rw [dite_eq_left hcond, ite_eq_left hxi]
        exact congrArg φ (Fin.ext hbits)
      · have hcond : ¬ ((u₀ ∘ round2CtrlRegEmb p n i) ⟨0, by omega⟩ = true ∧
            bitsToNat (fun t : Fin b => (u₀ ∘ round2CtrlRegEmb p n i) ⟨t.val + 1, by omega⟩) < p) :=
          fun hc => hxi (hx0.symm.trans hc.1)
        rw [dite_eq_right hcond, ite_eq_right hxi]
    · rw [ite_eq_right heq, ite_eq_right heq]
  rw [Finset.prod_congr rfl fun i _ => hsingle i]
  by_cases hyu : y = u₀
  · subst hyu
    simp only [u₀, b, ↓reduceIte, mul_one]
  · rw [ite_eq_right hyu, mul_zero]
    have ⟨q, hq⟩ : ∃ q, y q ≠ u₀ q := by
      by_contra hall
      push Not at hall
      exact hyu (funext hall)
    obtain ⟨i, r, rfl⟩ := hcover q
    exact Finset.prod_eq_zero (mem_univ i) (ite_eq_right fun heq => hq (congrFun heq r))

/-- Action of Round-2 Layer 2 (`catPhaseQftLayer2`) on a basis state `|x⟩ ⊗ |encodeRegs d⟩`. -/
private theorem eval_catPhaseQftLayer2_ket_apply (p n : ℕ) (hp : 2 ≤ p)
    (x : BitString n) (d : Fin n → Fin p) (u : Fin (n + n * Nat.clog 2 p) → Bool) :
    (Circuit.eval (catPhaseQftLayer2 p n hp)
        (ket (concatBlock rfl x (encodeRegs n (Nat.clog 2 p) fun i => (d i).val)))).ofLp u =
      if u ∘ round2InEmb p n = x ∧
          ∀ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i < p then
        ((Real.sqrt p : ℂ)⁻¹) ^ n *
          pRoot p (∑ i : Fin n, ((decodeRegs (u ∘ round2DataEmb p n) i : ℕ) : ℤ) * (d i).val)
      else 0 := by
  let b := Nat.clog 2 p
  let u₀ := concatBlock rfl x (encodeRegs n b fun i => (d i).val)
  rw [catPhaseQftLayer2, eval_parallelGateLayer_ket_apply (pQftGate p hp) (round2DataRegEmb p n)
    (fun _ _ hne t₁ t₂ h => regEmb_disjoint hne t₁ t₂ ((round2DataEmb p n).injective h))]
  have hcond_iff : (∀ q, (∀ i t, round2DataRegEmb p n i t ≠ q) → u q = u₀ q) ↔
      u ∘ round2InEmb p n = x := by
    simpa only [u₀, concatBlock_comp_left, round2DataRegEmb, round2DataEmb, round2InEmb] using
      off_regEmb_iff
        (fun r s => (blockEmb_disjoint_split (rfl : n + n * b = n + n * b) s r).symm)
        (fun q => (blockEmb_cover_split (rfl : n + n * b = n + n * b) q).symm) u u₀
  have hsingle (i : Fin n) :
      (pQftGate p hp : Matrix _ _ ℂ)
        (u ∘ round2DataRegEmb p n i) (u₀ ∘ round2DataRegEmb p n i) =
      if decodeRegs (u ∘ round2DataEmb p n) i < p then
        ((Real.sqrt p : ℂ)⁻¹) *
          pRoot p (((decodeRegs (u ∘ round2DataEmb p n) i : ℕ) : ℤ) * (d i).val)
      else 0 := by
    rw [pQftGate_apply]
    have hu0_val : bitsToNat (u₀ ∘ round2DataRegEmb p n i) = (d i).val := by
      have hreg : u₀ ∘ round2DataRegEmb p n i = natToBits b (d i).val := by
        change (u₀ ∘ blockEmb n le_rfl) ∘ regEmb n b i = _
        rw [concatBlock_comp_right, encodeRegs_comp_regEmb]
      rw [hreg, bitsToNat_natToBits (lt_of_lt_of_le (d i).isLt (Nat.le_pow_clog (by omega) p))]
    have huy_val : bitsToNat (u ∘ round2DataRegEmb p n i) = decodeRegs (u ∘ round2DataEmb p n) i :=
      rfl
    rw [huy_val, hu0_val]
    by_cases hy : decodeRegs (u ∘ round2DataEmb p n) i < p
    · simp only [hy, (d i).isLt, and_self, ↓reduceIte, Nat.cast_mul]
    · have hne : u ∘ round2DataRegEmb p n i ≠ u₀ ∘ round2DataRegEmb p n i := fun h =>
        hy <| by
          have hv := congrArg bitsToNat h
          rw [huy_val, hu0_val] at hv
          exact hv ▸ (d i).isLt
      simp only [hy, false_and, ↓reduceIte, hne]
  rw [if_congr hcond_iff rfl rfl]
  by_cases hx : u ∘ round2InEmb p n = x
  · rw [ite_eq_left hx, Finset.prod_congr rfl fun i _ => hsingle i]
    by_cases hy : ∀ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i < p
    · rw [ite_eq_left ⟨hx, hy⟩, Finset.prod_congr rfl fun i _ => ite_eq_left (hy i),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pRoot_sum]
    · rw [ite_eq_right fun h => hy h.2]
      push Not at hy
      obtain ⟨i₀, hi₀⟩ := hy
      exact Finset.prod_eq_zero (mem_univ i₀) (ite_eq_right (not_lt.mpr hi₀))
  · rw [ite_eq_right hx, ite_eq_right fun h => hx h.1]

/-- Exact amplitude formula for Round 2 on `tensorInputState x (shiftedCatState p n s)` when
`x` is supported on `{i | s i = c}`. -/
private theorem catPhaseQft_eval_shiftedCat_apply (p n : ℕ) (hp : 2 ≤ p)
    (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) (s : Fin n → Fin p) (c : Fin p)
    (x : BitString n) (hx : ∀ i, x i = true → s i = c)
    (u : Fin (n + n * Nat.clog 2 p) → Bool) :
    ‖(Circuit.eval (catPhaseQftCircuit p n hp φ hφ)
        (tensorInputState x (shiftedCatState p n s))).ofLp u‖ ^ 2 =
      if u ∘ round2InEmb p n = x ∧
          ∀ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i < p then
        ((p : ℝ) ^ (n + 1))⁻¹ *
          ‖∑ a : Fin p, (φ a) ^ (BitString.weight x) *
            pRoot p ((a.val *
              ((∑ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i) % p) : ℕ) : ℤ)‖ ^ 2
      else 0 := by
  let : NeZero p := ⟨by omega⟩
  let s' : Fin n → Fin p := fun i => s i - c
  let y : Fin n → ℕ := decodeRegs (u ∘ round2DataEmb p n)
  have hs'_eq : (fun i : Fin n => ⟨((s i).val + p - c.val) % p, Nat.mod_lt _ (by omega)⟩) = s' :=
    funext fun i => Fin.ext (((Fin.val_sub (s i) c).trans (congrArg (· % p) (by omega))).symm)
  rw [← shiftedCatState_sub_shift p n hp s c, hs'_eq]
  unfold catPhaseQftCircuit catPhaseQftLayeredCircuit shiftedCatState
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [tensorInputState_smul, tensorInputState_sum, Circuit.eval_append, map_smul, map_smul,
    map_sum, map_sum]
  simp_rw [← Fin.val_add, tensorInputState_ket, eval_catPhaseQftLayer1_ket, map_smul]
  have hwt (a : Fin p) :
      (∏ i : Fin n, if x i = true then φ (a + s' i) else 1) = (φ a) ^ (BitString.weight x) := by
    rw [prod_congr rfl fun i _ => show (if x i = true then φ (a + s' i) else 1) =
        if x i = true then φ a else 1 from by
        split_ifs with hxi
        · rw [show s' i = 0 from sub_eq_zero.mpr (hx i hxi), add_zero]
        · rfl,
      Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, BitString.weight]
  simp_rw [hwt]
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  simp_rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, eval_catPhaseQftLayer2_ket_apply]
  by_cases hgood : u ∘ round2InEmb p n = x ∧
      ∀ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i < p
  · rw [ite_eq_left hgood]
    have hp0 : 0 < p := by omega
    have hroot (a : Fin p) :
        pRoot p (∑ i : Fin n, ((decodeRegs (u ∘ round2DataEmb p n) i : ℕ) : ℤ) * (a + s' i).val) =
          pRoot p (∑ i : Fin n, ((y i : ℕ) : ℤ) * (s' i).val) *
            pRoot p ((a.val * ((∑ i : Fin n, y i) % p) : ℕ) : ℤ) := by
      rw [← pRoot_sum, prod_congr rfl fun i _ => show
          pRoot p (((y i : ℕ) : ℤ) * (a + s' i).val) =
            pRoot p (((y i : ℕ) : ℤ) * (s' i).val) * pRoot p (((y i : ℕ) : ℤ) * a.val) from by
          rw [Fin.val_add, ← Nat.cast_mul, ← pRoot_mod p hp0, Nat.mul_mod_mod, pRoot_mod p hp0,
            ← pRoot_add]
          congr 1
          push_cast
          ring,
        Finset.prod_mul_distrib, pRoot_sum, pRoot_sum, ← sum_mul, ← Nat.cast_sum,
        ← Nat.cast_mul, mul_comm _ a.val, ← pRoot_mod p hp0, ← Nat.mul_mod_mod, pRoot_mod p hp0]
    simp_rw [ite_eq_left hgood, hroot]
    rw [show (∑ a : Fin p, (φ a) ^ (BitString.weight x) * (((Real.sqrt p : ℂ)⁻¹) ^ n *
          (pRoot p (∑ i : Fin n, ((y i : ℕ) : ℤ) * (s' i).val) *
            pRoot p ((a.val * ((∑ i : Fin n, y i) % p) : ℕ) : ℤ)))) =
        ((Real.sqrt p : ℂ)⁻¹) ^ n * pRoot p (∑ i : Fin n, ((y i : ℕ) : ℤ) * (s' i).val) *
          ∑ a : Fin p, (φ a) ^ (BitString.weight x) *
            pRoot p ((a.val * ((∑ i : Fin n, y i) % p) : ℕ) : ℤ) from by
        rw [mul_sum]
        exact sum_congr rfl fun a _ => by ring]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pRoot, mul_one, mul_pow, mul_pow,
      ← pow_mul, pow_mul', ← mul_assoc,
      show ‖((Real.sqrt p : ℂ)⁻¹)‖ ^ 2 = (p : ℝ)⁻¹ from by
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
          Real.sq_sqrt (Nat.cast_nonneg p)],
      inv_pow, ← mul_inv, ← pow_succ']
  · simp only [ite_eq_right hgood, mul_zero, sum_const_zero, norm_zero, zero_pow two_ne_zero]

/-! ### Master measurement formula and `p = 2` parity readout -/

/-- Cardinality of tuples `y : Fin n → Fin p` whose sum modulo `p` equals `r`. -/
private theorem card_sum_mod_eq (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) (r : Fin p) :
    (Finset.univ.filter fun y : Fin n → Fin p =>
      (∑ i : Fin n, (y i).val) % p = r.val).card = p ^ (n - 1) := by
  let : NeZero p := ⟨by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hsum_val (k : ℕ) (y : Fin k → Fin p) :
      (∑ i : Fin k, y i).val = (∑ i : Fin k, (y i).val) % p := by
    induction k with
    | zero => simp
    | succ k ih => rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.val_add, ih, Nat.add_mod_mod]
  let e : (Fin m → Fin p) ≃
      {y : Fin (m + 1) → Fin p // (∑ i : Fin (m + 1), (y i).val) % p = r.val} :=
    { toFun := fun tail => ⟨Fin.cons (r - ∑ j : Fin m, tail j) tail, by
        rw [← hsum_val, Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, sub_add_cancel]⟩
      invFun := fun y => y.val ∘ Fin.succ
      left_inv := fun _ => funext fun _ => rfl
      right_inv := fun ⟨y, hy⟩ => Subtype.ext <| funext <| Fin.cases (by
        simp only [Fin.cons_zero]
        have hsum : y 0 + ∑ j : Fin m, y j.succ = r := by
          apply Fin.ext
          rw [← Fin.sum_univ_succ, hsum_val, hy]
        exact (eq_sub_of_add_eq hsum).symm) fun _ => rfl }
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

/-- Measuring the Round-2 output on `tensorInputState x (shiftedCatState p n s)` yields
`u ∘ round2InEmb = x` and all `n` data registers strictly `< p` with exact probability `1`. -/
theorem catPhaseQft_measure_inRange_eq_one (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n)
    (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) (s : Fin n → Fin p) (c : Fin p)
    (x : BitString n) (hx : ∀ i, x i = true → s i = c) :
    measureProb
      (Circuit.eval (catPhaseQftCircuit p n hp φ hφ)
        (tensorInputState x (shiftedCatState p n s)))
      (Finset.univ.filter fun u =>
        u ∘ round2InEmb p n = x ∧ ∀ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i < p) = 1 := by
  set ψ := Circuit.eval (catPhaseQftCircuit p n hp φ hφ)
    (tensorInputState x (shiftedCatState p n s))
  set S := Finset.univ.filter fun u =>
    u ∘ round2InEmb p n = x ∧ ∀ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i < p
  have hnorm : ‖ψ‖ = 1 := by
    rw [Circuit.norm_eval, norm_tensorInputState, norm_shiftedCatState p n hp hn]
  have hcompl : measureProb ψ Sᶜ = 0 := sum_eq_zero fun u hu => by
    have hnot : ¬ (u ∘ round2InEmb p n = x ∧
        ∀ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i < p) := fun hgood =>
      Finset.mem_compl.mp hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hgood⟩)
    rw [catPhaseQft_eval_shiftedCat_apply p n hp φ hφ s c x hx u, ite_eq_right hnot]
  have h := measureProb_compl ψ S
  rw [hcompl, hnorm, one_pow] at h
  exact (sub_eq_zero.mp h.symm).symm

/-- **Master Measurement Formula for Round 2**: running `catPhaseQftCircuit` on
`|x⟩ ⊗ |shiftedCatState p n s⟩` for any `x` supported on `{i | s i = c}` yields in-range data
registers summing to `r` modulo `p` with exact probability
`((p : ℝ) ^ 2)⁻¹ * ‖∑ a : Fin p, (φ a) ^ (BitString.weight x) * exp(2πi a r / p)‖ ^ 2`. -/
theorem catPhaseQft_measure_sum_mod_eq (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n)
    (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) (s : Fin n → Fin p) (c : Fin p)
    (x : BitString n) (hx : ∀ i, x i = true → s i = c) (r : Fin p) :
    measureProb
      (Circuit.eval (catPhaseQftCircuit p n hp φ hφ)
        (tensorInputState x (shiftedCatState p n s)))
      (Finset.univ.filter fun u =>
        (∀ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i < p) ∧
        (∑ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i) % p = r.val) =
      ((p : ℝ) ^ 2)⁻¹ *
        ‖∑ a : Fin p, (φ a) ^ (BitString.weight x) *
          Complex.exp (2 * Real.pi * Complex.I * ((a.val * r.val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  set ψ := Circuit.eval (catPhaseQftCircuit p n hp φ hφ)
    (tensorInputState x (shiftedCatState p n s))
  rw [measureProb]
  let Sx := Finset.univ.filter fun u : Fin (n + n * Nat.clog 2 p) → Bool =>
    u ∘ round2InEmb p n = x ∧ (∀ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i < p) ∧
    (∑ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i) % p = r.val
  rw [← sum_subset (s₁ := Sx)
    (fun u hu => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.2.1, (mem_filter.mp hu).2.2.2⟩)]
  · let T := Finset.univ.filter fun y : Fin n → Fin p => (∑ i : Fin n, (y i).val) % p = r.val
    let dec : (Fin (n + n * Nat.clog 2 p) → Bool) → Fin n → Fin p := fun u i =>
      if hi : decodeRegs (u ∘ round2DataEmb p n) i < p then
        ⟨decodeRegs (u ∘ round2DataEmb p n) i, hi⟩ else ⟨0, by omega⟩
    let enc : (Fin n → Fin p) → Fin (n + n * Nat.clog 2 p) → Bool := fun y =>
      concatBlock rfl x (encodeRegs n (Nat.clog 2 p) fun i => (y i).val)
    have hdec_enc (y : Fin n → Fin p) (i : Fin n) :
        decodeRegs (enc y ∘ round2DataEmb p n) i = (y i).val := by
      dsimp only [enc]
      rw [round2DataEmb, concatBlock_comp_right,
        decodeRegs_encodeRegs _ fun j =>
          lt_of_lt_of_le (y j).isLt (Nat.le_pow_clog (by omega) p)]
    have hsum_eq : ∑ u ∈ Sx, ‖ψ.ofLp u‖ ^ 2 =
        ∑ _y ∈ T, (((p : ℝ) ^ (n + 1))⁻¹ *
          ‖∑ a : Fin p, (φ a) ^ (BitString.weight x) *
            pRoot p ((a.val * r.val : ℕ) : ℤ)‖ ^ 2) :=
      sum_nbij' dec enc
        (fun u hu => mem_filter.mpr ⟨mem_univ _, by
          simp only [dec, (mem_filter.mp hu).2.2.1, ↓reduceDIte, (mem_filter.mp hu).2.2.2]⟩)
        (fun y hy => mem_filter.mpr ⟨mem_univ _, concatBlock_comp_left rfl x _,
          fun i => (hdec_enc y i).symm ▸ (y i).isLt,
          by simp only [hdec_enc, (mem_filter.mp hy).2]⟩)
        (fun u hu => by
          have h := (mem_filter.mp hu).2
          dsimp only [enc]
          rw [show (fun i => (dec u i).val) = decodeRegs (u ∘ round2DataEmb p n) from
              funext fun i => by simp only [dec, h.2.1 i, ↓reduceDIte],
            encodeRegs_decodeRegs, ← h.1, round2InEmb, round2DataEmb, concatBlock_eta])
        (fun y _ => funext fun i => by simp only [dec, hdec_enc, (y i).isLt, ↓reduceDIte, Fin.eta])
        (fun u hu => by
          have h := (mem_filter.mp hu).2
          rw [catPhaseQft_eval_shiftedCat_apply p n hp φ hφ s c x hx u,
            ite_eq_left ⟨h.1, h.2.1⟩, h.2.2])
    rw [hsum_eq, sum_const, card_sum_mod_eq p n hp hn r, nsmul_eq_mul, ← mul_assoc,
      show ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (n + 1))⁻¹ = ((p : ℝ) ^ 2)⁻¹ from by
        push_cast
        have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [show (p : ℝ) ^ (n + 1) = (p : ℝ) ^ (n - 1) * (p : ℝ) ^ 2 from by
          rw [← pow_add]
          congr 1
          omega, mul_inv]
        field_simp [hpne]]
    congr 2
  · intro u hu hnot
    have h := (mem_filter.mp hu).2
    rw [catPhaseQft_eval_shiftedCat_apply p n hp φ hφ s c x hx u,
      ite_eq_right fun hgood => hnot (mem_filter.mpr ⟨mem_univ _, hgood.1, h.1, h.2⟩)]

/-- Variant of `catPhaseQft_measure_sum_mod_eq` without the explicit in-range conjunct (since
out-of-range registers have probability `0`). -/
theorem catPhaseQft_measure_sum_mod_eq' (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n)
    (φ : Fin p → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) (s : Fin n → Fin p) (c : Fin p)
    (x : BitString n) (hx : ∀ i, x i = true → s i = c) (r : Fin p) :
    measureProb
      (Circuit.eval (catPhaseQftCircuit p n hp φ hφ)
        (tensorInputState x (shiftedCatState p n s)))
      (Finset.univ.filter fun u =>
        (∑ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i) % p = r.val) =
      ((p : ℝ) ^ 2)⁻¹ *
        ‖∑ a : Fin p, (φ a) ^ (BitString.weight x) *
          Complex.exp (2 * Real.pi * Complex.I * ((a.val * r.val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  rw [← catPhaseQft_measure_sum_mod_eq p n hp hn φ hφ s c x hx r]
  unfold measureProb
  symm
  refine sum_subset (fun u hu => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.2⟩)
    fun u hu hnot => ?_
  have hbad : ¬ ∀ i : Fin n, decodeRegs (u ∘ round2DataEmb p n) i < p := fun hlt =>
    hnot (mem_filter.mpr ⟨mem_univ _, hlt, (mem_filter.mp hu).2⟩)
  rw [catPhaseQft_eval_shiftedCat_apply p n hp φ hφ s c x hx u,
    ite_eq_right fun hgood => hbad hgood.2]

/-- Clean `p = 2` specialization of the Master Measurement Formula connecting directly to
`Cslib.parity`. -/
theorem catPhaseQft_two_measure_parity (n : ℕ) (hn : 1 ≤ n)
    (φ : Fin 2 → ℂ) (hφ : ∀ a, ‖φ a‖ = 1) (s : Fin n → Fin 2) (c : Fin 2)
    (x : BitString n) (hx : ∀ i, x i = true → s i = c) (b : Bool) :
    measureProb
      (Circuit.eval (catPhaseQftCircuit 2 n (by omega) φ hφ)
        (tensorInputState x (shiftedCatState 2 n s)))
      (Finset.univ.filter fun u =>
        Cslib.parity n (fun i =>
          (u ∘ round2DataEmb 2 n) (regEmb n (Nat.clog 2 2) i ⟨0, by rw [clog_two_two]; omega⟩)) =
          b) =
      (4 : ℝ)⁻¹ *
        ‖(φ 0) ^ (BitString.weight x) +
          (if b then -1 else 1) * (φ 1) ^ (BitString.weight x)‖ ^ 2 := by
  let r : Fin 2 := if b then 1 else 0
  let z0 : Fin (Nat.clog 2 2) := ⟨0, clog_two_two.symm ▸ Nat.zero_lt_one⟩
  have hfilter : (Finset.univ.filter fun u : Fin (n + n * Nat.clog 2 2) → Bool =>
      Cslib.parity n (fun i =>
        (u ∘ round2DataEmb 2 n) (regEmb n (Nat.clog 2 2) i z0)) = b) =
      Finset.univ.filter fun u =>
        (∑ i : Fin n, decodeRegs (u ∘ round2DataEmb 2 n) i) % 2 = r.val := by
    ext u
    simp only [mem_filter, mem_univ, true_and]
    have hdec (i : Fin n) :
        decodeRegs (u ∘ round2DataEmb 2 n) i =
          if (u ∘ round2DataEmb 2 n) (regEmb n (Nat.clog 2 2) i z0) = true then 1 else 0 := by
      unfold decodeRegs bitsToNat
      rw [Finset.sum_eq_single z0]
      · simp only [z0, Function.comp_apply, pow_zero]
      · intro t _ ht
        refine absurd (Fin.ext ?_) ht
        have := Nat.lt_of_lt_of_eq t.isLt clog_two_two
        dsimp only [z0]
        omega
      · exact fun h => absurd (mem_univ _) h
    have hsum : ∑ i : Fin n, decodeRegs (u ∘ round2DataEmb 2 n) i =
        #{i : Fin n | (u ∘ round2DataEmb 2 n) (regEmb n (Nat.clog 2 2) i z0) = true} := by
      simp only [hdec, Finset.sum_boole, Nat.cast_id]
    rw [hsum, Cslib.parity, Cslib.parityOn]
    cases b
    · simp only [r, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, decide_eq_false_iff_not]
      omega
    · simp only [r, ↓reduceIte, Fin.val_one, decide_eq_true_eq]
  rw [hfilter, catPhaseQft_measure_sum_mod_eq' 2 n (by omega) hn φ hφ s c x hx r,
    show (((2 : ℕ) : ℝ) ^ 2)⁻¹ = (4 : ℝ)⁻¹ by norm_num]
  congr 2
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, zero_mul, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one,
    Fin.val_one, one_mul]
  cases b
  · simp only [r, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div,
      Complex.exp_zero, mul_one, one_mul]
  · simp only [r, ↓reduceIte, Fin.val_one, Nat.cast_one, mul_one]
    rw [show 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = Real.pi * Complex.I by
        push_cast
        ring,
      Complex.exp_pi_mul_I]
    congr 1
    ring

end Cslib.Quantum
