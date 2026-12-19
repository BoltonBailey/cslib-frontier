/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PoorMansCat.Primitives
import CslibFrontier.Computability.Circuit.Quantum.PoorMansCat.Internal.ParallelLayer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Round-1 depth-3 1D poor man's `p`-cat preparation circuit

This module defines the reversible modular arithmetic gates `Cslib.Quantum.pSubGate` and
`Cslib.Quantum.pAddGate` on `2 * Nat.clog 2 p` qubits, the depth-3 1D poor man's `p`-cat layered
circuit `Cslib.Quantum.poorMansCatLayeredCircuit` on `(2 * n - 1) * Nat.clog 2 p` qubits, and the
exact post-measurement data-state and bond-probability analysis showing that every valid bond
outcome `z : Fin (n - 1) → Fin p` occurs with exact uniform probability `p^{-(n-1)}` and collapses
the data registers to `Cslib.Quantum.shiftedCatState p n (Cslib.Quantum.prefixSum p n hp z)`.

## Main definitions

* `Cslib.Quantum.pSubGate`, `Cslib.Quantum.pAddGate`: reversible modular subtraction and addition
  gates on `2 * Nat.clog 2 p` qubits.
* `Cslib.Quantum.catDataEmb`, `Cslib.Quantum.catBondEmb`: data- and bond-register embeddings inside
  `(2 * n - 1) * Nat.clog 2 p` qubits.
* `Cslib.Quantum.poorMansCatLayeredCircuit`, `Cslib.Quantum.poorMansCatCircuit`: Round-1 depth-3
  poor man's `p`-cat circuit.
* `Cslib.Quantum.prefixSum`, `Cslib.Quantum.catBasis`: prefix-sum shift vector and Round-1
  computational basis strings.
* `Cslib.Quantum.postMeasureDataState`, `Cslib.Quantum.postDataState`: unnormalized
  post-measurement data state conditioned on a bond outcome.

## Main results

* `Cslib.Quantum.poorMansCatLayeredCircuit_depth`,
  `Cslib.Quantum.poorMansCatLayeredCircuit_arity`,
  `Cslib.Quantum.poorMansCatLayeredCircuit_disjoint`: depth-3, arity `≤ 2 * Nat.clog 2 p`, and
  layer-wise wire disjointness.
* `Cslib.Quantum.poorMansCat_eval_zero`: exact final state of Round 1 on `|0⟩`.
* `Cslib.Quantum.poorMansCat_postDataState`, `Cslib.Quantum.poorMansCat_bondProb_eq`,
  `Cslib.Quantum.poorMansCat_bondProb_outOfRange`: exact post-measurement shifted `p`-cat state,
  exact uniform bond probability `p^{-(n-1)}`, and zero probability for out-of-range bond strings.
-/

public section

namespace Cslib.Quantum

open Finset Matrix Cslib.Quantum.PoorMansCat.Internal

/-! ### Reversible 2-register modular arithmetic gates -/

private theorem catSplit_eq (p n : ℕ) :
    n * Nat.clog 2 p + (n - 1) * Nat.clog 2 p = (2 * n - 1) * Nat.clog 2 p := by
  rw [← Nat.add_mul]
  congr 1
  omega

private def twoRegMap (p : ℕ) (f : Fin p → Fin p → Fin p)
    (v : Fin (2 * Nat.clog 2 p) → Bool) : Fin (2 * Nat.clog 2 p) → Bool :=
  if h : decodeRegs v 0 < p ∧ decodeRegs v 1 < p then
    encodeRegs 2 (Nat.clog 2 p)
      ![decodeRegs v 0, (f ⟨decodeRegs v 0, h.1⟩ ⟨decodeRegs v 1, h.2⟩).val]
  else v

private theorem twoRegMap_comp (p : ℕ) (f g : Fin p → Fin p → Fin p)
    (hfg : ∀ a c, g a (f a c) = c) (v : Fin (2 * Nat.clog 2 p) → Bool) :
    twoRegMap p g (twoRegMap p f v) = v := by
  unfold twoRegMap
  by_cases h : decodeRegs v 0 < p ∧ decodeRegs v 1 < p
  · rw [dite_eq_left h]
    let a : Fin 2 → ℕ := ![decodeRegs v 0, (f ⟨decodeRegs v 0, h.1⟩ ⟨decodeRegs v 1, h.2⟩).val]
    have hlt : ∀ i : Fin 2, a i < 2 ^ Nat.clog 2 p := fun i => by
      fin_cases i
      · exact lt_of_lt_of_le h.1 (Nat.le_pow_clog (by omega) p)
      · exact lt_of_lt_of_le (f _ _).isLt (Nat.le_pow_clog (by omega) p)
    have hd0 : decodeRegs (encodeRegs 2 (Nat.clog 2 p) a) 0 = decodeRegs v 0 :=
      decodeRegs_encodeRegs a hlt 0
    have hd1 : decodeRegs (encodeRegs 2 (Nat.clog 2 p) a) 1 =
        (f ⟨decodeRegs v 0, h.1⟩ ⟨decodeRegs v 1, h.2⟩).val :=
      decodeRegs_encodeRegs a hlt 1
    have h' : decodeRegs (encodeRegs 2 (Nat.clog 2 p) a) 0 < p ∧
        decodeRegs (encodeRegs 2 (Nat.clog 2 p) a) 1 < p :=
      ⟨hd0 ▸ h.1, hd1 ▸ (f _ _).isLt⟩
    rw [dite_eq_left h']
    have harg : (![decodeRegs (encodeRegs 2 (Nat.clog 2 p) a) 0,
        (g ⟨_, h'.1⟩ ⟨_, h'.2⟩).val] : Fin 2 → ℕ) = decodeRegs v := by
      funext i
      fin_cases i
      · exact hd0
      · change (g ⟨_, h'.1⟩ ⟨_, h'.2⟩).val = decodeRegs v 1
        rw [show (⟨_, h'.1⟩ : Fin p) = ⟨decodeRegs v 0, h.1⟩ from Fin.ext hd0,
          show (⟨_, h'.2⟩ : Fin p) = f ⟨decodeRegs v 0, h.1⟩ ⟨decodeRegs v 1, h.2⟩ from
            Fin.ext hd1,
          hfg]
    rw [harg, encodeRegs_decodeRegs]
  · rw [dite_eq_right h, dite_eq_right h]

/-- Construct a classical reversible 2-register permutation on `2 * Nat.clog 2 p` qubits from an
invertible family of maps on `Fin p`, acting as the identity outside `< p × < p`. -/
private def twoRegPerm (p : ℕ) (f g : Fin p → Fin p → Fin p)
    (hfg : ∀ a c, g a (f a c) = c) (hgf : ∀ a c, f a (g a c) = c) :
    Equiv.Perm (Fin (2 * Nat.clog 2 p) → Bool) where
  toFun := twoRegMap p f
  invFun := twoRegMap p g
  left_inv := twoRegMap_comp p f g hfg
  right_inv := twoRegMap_comp p g f hgf

/-- Classical reversible subtraction gate `|a, c⟩ ↦ |a, (c + p - a) % p⟩` on `2 * Nat.clog 2 p`
qubits (identity outside `< p × < p`). -/
noncomputable def pSubGate (p : ℕ) (hp : 2 ≤ p) : Gate (2 * Nat.clog 2 p) :=
  letI : NeZero p := ⟨by omega⟩
  Gate.ofPerm (twoRegPerm p (fun a c => c - a) (fun a c => c + a)
    (fun a c => sub_add_cancel c a) (fun a c => add_sub_cancel_right c a))

/-- Classical reversible addition gate `|a, c⟩ ↦ |a, (c + a) % p⟩` on `2 * Nat.clog 2 p` qubits
(identity outside `< p × < p`). -/
noncomputable def pAddGate (p : ℕ) (hp : 2 ≤ p) : Gate (2 * Nat.clog 2 p) :=
  letI : NeZero p := ⟨by omega⟩
  Gate.ofPerm (twoRegPerm p (fun a c => c + a) (fun a c => c - a)
    (fun a c => add_sub_cancel_right c a) (fun a c => sub_add_cancel c a))

/-! ### Wire embeddings and layered circuit construction -/

/-- Embedding of a pair of distinct `b`-qubit registers `(i₁, i₂)` among `k` registers. -/
private def pairRegEmb (k b : ℕ) (i₁ i₂ : Fin k) (hne : i₁ ≠ i₂) : Fin (2 * b) ↪ Fin (k * b) where
  toFun q :=
    if hq : q.val < b then
      regEmb k b i₁ ⟨q.val, hq⟩
    else
      regEmb k b i₂ ⟨q.val - b, by omega⟩
  inj' q₁ q₂ h := by
    by_cases h1 : q₁.val < b <;> by_cases h2 : q₂.val < b <;> simp only [h1, h2, ↓reduceDIte] at h
    · exact Fin.ext (congrArg (Fin.val (n := b)) ((regEmb k b i₁).injective h))
    · exact absurd h (regEmb_disjoint hne _ _)
    · exact absurd h (regEmb_disjoint hne.symm _ _)
    · have hv : q₁.val - b = q₂.val - b := congrArg Fin.val ((regEmb k b i₂).injective h)
      exact Fin.ext (by omega)

private theorem pairRegEmb_comp_regEmb_zero (k b : ℕ) (i₁ i₂ : Fin k) (hne : i₁ ≠ i₂) :
    (pairRegEmb k b i₁ i₂ hne) ∘ (regEmb 2 b 0) = regEmb k b i₁ := by
  funext t
  change (if hq : (regEmb 2 b 0 t).val < b then _ else _) = _
  have hlt : (regEmb 2 b 0 t).val < b := by
    simp only [regEmb_apply_val, Fin.val_zero, zero_mul, zero_add]
    exact t.isLt
  rw [dite_eq_left hlt]
  congr 1
  exact Fin.ext (by simp only [regEmb_apply_val, Fin.val_zero, zero_mul, zero_add])

private theorem pairRegEmb_comp_regEmb_one (k b : ℕ) (i₁ i₂ : Fin k) (hne : i₁ ≠ i₂) :
    (pairRegEmb k b i₁ i₂ hne) ∘ (regEmb 2 b 1) = regEmb k b i₂ := by
  funext t
  change (if hq : (regEmb 2 b 1 t).val < b then _ else _) = _
  have hnot : ¬ (regEmb 2 b 1 t).val < b := by
    simp only [regEmb_apply_val, Fin.val_one, one_mul]
    omega
  rw [dite_eq_right hnot]
  congr 1
  exact Fin.ext <| by
    simp only [regEmb_apply_val, Fin.val_one, one_mul]
    omega

private theorem pairRegEmb_disjoint {k b : ℕ} {i₁ i₂ j₁ j₂ : Fin k}
    (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂)
    (h11 : i₁ ≠ j₁) (h12 : i₁ ≠ j₂) (h21 : i₂ ≠ j₁) (h22 : i₂ ≠ j₂)
    (q₁ q₂ : Fin (2 * b)) :
    pairRegEmb k b i₁ i₂ hi q₁ ≠ pairRegEmb k b j₁ j₂ hj q₂ := by
  change (if hq₁ : q₁.val < b then _ else _) ≠ (if hq₂ : q₂.val < b then _ else _)
  split_ifs
  · exact regEmb_disjoint h11 _ _
  · exact regEmb_disjoint h12 _ _
  · exact regEmb_disjoint h21 _ _
  · exact regEmb_disjoint h22 _ _

private def bondPairEmb (p n : ℕ) (src : Fin (n - 1) → Fin n) (j : Fin (n - 1)) :
    Fin (2 * Nat.clog 2 p) ↪ Fin ((2 * n - 1) * Nat.clog 2 p) :=
  pairRegEmb (2 * n - 1) (Nat.clog 2 p)
    ⟨(src j).val, by omega⟩
    ⟨n + j.val, by omega⟩
    (fun h => by
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega)

private theorem bondPairEmb_disjoint (p n : ℕ) {src : Fin (n - 1) → Fin n}
    (hsrc : Function.Injective src) ⦃j₁ j₂ : Fin (n - 1)⦄ (hne : j₁ ≠ j₂)
    (q₁ q₂ : Fin (2 * Nat.clog 2 p)) :
    bondPairEmb p n src j₁ q₁ ≠ bondPairEmb p n src j₂ q₂ := by
  unfold bondPairEmb
  have h1 := (src j₁).isLt
  have h2 := (src j₂).isLt
  have hne' := Fin.val_ne_of_ne hne
  have hsrc' := Fin.val_ne_of_ne (fun h => hne (hsrc h))
  exact pairRegEmb_disjoint _ _
    (fun h => hsrc' (congrArg (Fin.val (n := 2 * n - 1)) h))
    (fun h => by
      have hv : (src j₁).val = n + j₂.val := congrArg (Fin.val (n := 2 * n - 1)) h
      omega)
    (fun h => by
      have hv : n + j₁.val = (src j₂).val := congrArg (Fin.val (n := 2 * n - 1)) h
      omega)
    (fun h => by
      have hv : n + j₁.val = n + j₂.val := congrArg (Fin.val (n := 2 * n - 1)) h
      omega)
    q₁ q₂

/-- Data-register embedding (`0 .. n * b - 1`) inside `(2 * n - 1) * b` qubits. -/
@[expose] def catDataEmb (p n : ℕ) :
    Fin (n * Nat.clog 2 p) ↪ Fin ((2 * n - 1) * Nat.clog 2 p) :=
  blockEmb 0 (by
    rw [zero_add]
    exact Nat.mul_le_mul_right _ (by omega))

/-- Bond-register embedding (`n * b .. (2 * n - 1) * b - 1`) inside `(2 * n - 1) * b` qubits. -/
@[expose] def catBondEmb (p n : ℕ) :
    Fin ((n - 1) * Nat.clog 2 p) ↪ Fin ((2 * n - 1) * Nat.clog 2 p) :=
  blockEmb (n * Nat.clog 2 p) (by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega))

private noncomputable def poorMansCatLayer1 (p n : ℕ) (hp : 2 ≤ p) :
    List (PlacedGate ((2 * n - 1) * Nat.clog 2 p)) :=
  (List.finRange n).map fun i =>
    PlacedGate.mk (Nat.clog 2 p) (pQftGate p hp)
      (regEmb (2 * n - 1) (Nat.clog 2 p) ⟨i.val, by omega⟩)

private noncomputable def poorMansCatLayer2 (p n : ℕ) (hp : 2 ≤ p) :
    List (PlacedGate ((2 * n - 1) * Nat.clog 2 p)) :=
  (List.finRange (n - 1)).map fun j =>
    PlacedGate.mk (2 * Nat.clog 2 p) (pSubGate p hp)
      (bondPairEmb p n (fun j => ⟨j.val, by omega⟩) j)

private noncomputable def poorMansCatLayer3 (p n : ℕ) (hp : 2 ≤ p) :
    List (PlacedGate ((2 * n - 1) * Nat.clog 2 p)) :=
  (List.finRange (n - 1)).map fun j =>
    PlacedGate.mk (2 * Nat.clog 2 p) (pAddGate p hp)
      (bondPairEmb p n (fun j => ⟨j.val + 1, by omega⟩) j)

/-- Round-1 depth-3 1D poor man's `p`-cat layered circuit on `(2 * n - 1) * Nat.clog 2 p` qubits:
Layer 1 prepares uniform superpositions on all `n` data registers, Layer 2 subtracts `data_j` into
`bond_j`, and Layer 3 adds `data_{j+1}` into `bond_j`. -/
noncomputable def poorMansCatLayeredCircuit (p n : ℕ) (hp : 2 ≤ p) :
    List (List (PlacedGate ((2 * n - 1) * Nat.clog 2 p))) :=
  [poorMansCatLayer1 p n hp, poorMansCatLayer2 p n hp, poorMansCatLayer3 p n hp]

/-- Flattened `Cslib.Quantum.Circuit` for `poorMansCatLayeredCircuit`. -/
noncomputable abbrev poorMansCatCircuit (p n : ℕ) (hp : 2 ≤ p) :
    Circuit ((2 * n - 1) * Nat.clog 2 p) :=
  (poorMansCatLayeredCircuit p n hp).flatten

theorem poorMansCatLayeredCircuit_depth (p n : ℕ) (hp : 2 ≤ p) :
    (poorMansCatLayeredCircuit p n hp).length = 3 := by
  rfl

theorem poorMansCatLayeredCircuit_arity (p n : ℕ) (hp : 2 ≤ p) :
    ∀ L ∈ poorMansCatLayeredCircuit p n hp, ∀ g ∈ L, g.arity ≤ 2 * Nat.clog 2 p := by
  intro L hL g hg
  simp only [poorMansCatLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hg
    dsimp only
    omega
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hg
    exact le_rfl
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hg
    exact le_rfl

theorem poorMansCatLayeredCircuit_disjoint (p n : ℕ) (hp : 2 ≤ p) :
    ∀ L ∈ poorMansCatLayeredCircuit p n hp, IsDisjointLayer L := by
  intro L hL
  simp only [poorMansCatLayeredCircuit, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl
  · refine isDisjointLayer_parallelGateLayer _ _ fun i₁ i₂ hne t₁ t₂ => ?_
    exact regEmb_disjoint (k := 2 * n - 1) (fun h => by
      have hv : i₁.val = i₂.val := congrArg (Fin.val (n := 2 * n - 1)) h
      exact hne (Fin.ext hv)) t₁ t₂
  · refine isDisjointLayer_parallelGateLayer _ _ (bondPairEmb_disjoint p n fun _ _ h => ?_)
    exact Fin.ext (congrArg (Fin.val (n := n)) h)
  · refine isDisjointLayer_parallelGateLayer _ _ (bondPairEmb_disjoint p n fun _ _ h => ?_)
    have hv := congrArg Fin.val h
    dsimp only at hv
    exact Fin.ext (by omega)

/-! ### Prefix-sum shift vector and basis strings -/

/-- Auxiliary prefix sum over `ℕ` defining `prefixSum`. -/
private def prefixSumAux (p n : ℕ) (hp : 2 ≤ p) (z : Fin (n - 1) → Fin p) : ℕ → Fin p
  | 0 => ⟨0, by omega⟩
  | k + 1 =>
    if hk : k < n - 1 then
      ⟨((prefixSumAux p n hp z k).val + (z ⟨k, hk⟩).val) % p, Nat.mod_lt _ (by omega)⟩
    else ⟨0, by omega⟩

/-- Prefix-sum shift vector `s : Fin n → Fin p` for bond measurements `z : Fin (n - 1) → Fin p`:
`s 0 = 0`, `s (j + 1) = (s j + z j) % p`. -/
def prefixSum (p n : ℕ) (hp : 2 ≤ p) (z : Fin (n - 1) → Fin p) (i : Fin n) : Fin p :=
  prefixSumAux p n hp z i.val

theorem prefixSum_zero (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) (z : Fin (n - 1) → Fin p) :
    prefixSum p n hp z ⟨0, hn⟩ = ⟨0, by omega⟩ := by
  rfl

theorem prefixSum_succ (p n : ℕ) (hp : 2 ≤ p) (z : Fin (n - 1) → Fin p) (j : Fin (n - 1)) :
    (prefixSum p n hp z ⟨j.val + 1, by have := j.isLt; omega⟩).val =
      ((prefixSum p n hp z ⟨j.val, by have := j.isLt; omega⟩).val + (z j).val) % p := by
  simp only [prefixSum, prefixSumAux, j.isLt, ↓reduceDIte, Fin.eta]

private theorem regEmb_data_eq (p n : ℕ) (i : Fin n) :
    regEmb (2 * n - 1) (Nat.clog 2 p) ⟨i.val, by omega⟩ =
      (regEmb n (Nat.clog 2 p) i).trans (catDataEmb p n) :=
  Function.Embedding.ext fun t => Fin.ext (by simp only [regEmb_apply_val,
    Function.Embedding.trans_apply, catDataEmb, blockEmb_apply_val, add_zero])

private theorem regEmb_bond_eq (p n : ℕ) (j : Fin (n - 1)) :
    regEmb (2 * n - 1) (Nat.clog 2 p) ⟨n + j.val, by omega⟩ =
      (regEmb (n - 1) (Nat.clog 2 p) j).trans (catBondEmb p n) :=
  Function.Embedding.ext fun t => Fin.ext <| by
    simp only [regEmb_apply_val, Function.Embedding.trans_apply, catBondEmb, blockEmb_apply_val,
      Nat.add_mul]
    omega

private theorem bondPairEmb_comp_zero (p n : ℕ) (src : Fin (n - 1) → Fin n) (j : Fin (n - 1)) :
    bondPairEmb p n src j ∘ regEmb 2 (Nat.clog 2 p) 0 =
      (regEmb n (Nat.clog 2 p) (src j)).trans (catDataEmb p n) :=
  (pairRegEmb_comp_regEmb_zero _ _ _ _ _).trans (congrArg DFunLike.coe (regEmb_data_eq p n (src j)))

private theorem bondPairEmb_comp_one (p n : ℕ) (src : Fin (n - 1) → Fin n) (j : Fin (n - 1)) :
    bondPairEmb p n src j ∘ regEmb 2 (Nat.clog 2 p) 1 =
      (regEmb (n - 1) (Nat.clog 2 p) j).trans (catBondEmb p n) :=
  (pairRegEmb_comp_regEmb_one _ _ _ _ _).trans (congrArg DFunLike.coe (regEmb_bond_eq p n j))

/-- Combine `n` data register values and `n - 1` bond register values into `(2 * n - 1) * b`
bits. -/
private def encodeDataBond (p n : ℕ) (d : Fin n → ℕ) (z : Fin (n - 1) → ℕ) :
    Fin ((2 * n - 1) * Nat.clog 2 p) → Bool :=
  concatBlock (catSplit_eq p n)
    (encodeRegs n (Nat.clog 2 p) d) (encodeRegs (n - 1) (Nat.clog 2 p) z)

/-- Basis string produced by Round 1 for global shift `a : Fin p` and bond outcome
`z : Fin (n - 1) → Fin p`: data register `i` holds `(a + prefixSum z i) % p` and bond register `j`
holds `z j`. -/
def catBasis (p n : ℕ) (hp : 2 ≤ p) (a : Fin p)
    (z : Fin (n - 1) → Fin p) : Fin ((2 * n - 1) * Nat.clog 2 p) → Bool :=
  encodeDataBond p n
    (fun i => (a.val + (prefixSum p n hp z i).val) % p)
    (fun j => (z j).val)

private theorem encodeDataBond_comp_dataEmb (p n : ℕ)
    (d : Fin n → ℕ) (z : Fin (n - 1) → ℕ) :
    encodeDataBond p n d z ∘ catDataEmb p n = encodeRegs n (Nat.clog 2 p) d :=
  concatBlock_comp_left (catSplit_eq p n) _ _

private theorem encodeDataBond_comp_bondEmb (p n : ℕ)
    (d : Fin n → ℕ) (z : Fin (n - 1) → ℕ) :
    encodeDataBond p n d z ∘ catBondEmb p n = encodeRegs (n - 1) (Nat.clog 2 p) z :=
  concatBlock_comp_right (catSplit_eq p n) _ _

theorem catBasis_comp_dataEmb (p n : ℕ) (hp : 2 ≤ p) (a : Fin p)
    (z : Fin (n - 1) → Fin p) :
    catBasis p n hp a z ∘ catDataEmb p n =
      encodeRegs n (Nat.clog 2 p) (fun i => (a.val + (prefixSum p n hp z i).val) % p) :=
  encodeDataBond_comp_dataEmb p n _ _

theorem catBasis_comp_bondEmb (p n : ℕ) (hp : 2 ≤ p) (a : Fin p)
    (z : Fin (n - 1) → Fin p) :
    catBasis p n hp a z ∘ catBondEmb p n =
      encodeRegs (n - 1) (Nat.clog 2 p) (fun j => (z j).val) :=
  encodeDataBond_comp_bondEmb p n _ _

/-! ### Exact Round-1 circuit evaluation -/

private theorem concatBlock_eq_iff {m₁ m₂ N : ℕ} (h : m₁ + m₂ = N)
    (x₁ x₂ : Fin m₁ → Bool) (y₁ y₂ : Fin m₂ → Bool) :
    concatBlock h x₁ y₁ = concatBlock h x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun heq => ⟨by rw [← concatBlock_comp_left h x₁ y₁, heq, concatBlock_comp_left],
      by rw [← concatBlock_comp_right h x₁ y₁, heq, concatBlock_comp_right]⟩,
    fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

/-- Evaluation of Layer 1 (`poorMansCatLayer1`) on `|0⟩`. -/
private theorem eval_poorMansCatLayer1_zero (p n : ℕ) (hp : 2 ≤ p) :
    Circuit.eval (poorMansCatLayer1 p n hp) (ket (fun _ => false)) =
      ((Real.sqrt ((p : ℝ) ^ n) : ℂ)⁻¹) •
        ∑ d : Fin n → Fin p, ket (encodeDataBond p n (fun i => (d i).val) (fun _ => 0)) := by
  let b := Nat.clog 2 p
  let e : Fin n → Fin b ↪ Fin ((2 * n - 1) * b) := fun i => (regEmb n b i).trans (catDataEmb p n)
  ext u
  rw [show poorMansCatLayer1 p n hp =
        (List.finRange n).map fun i => PlacedGate.mk b (pQftGate p hp) (e i) from
      List.map_congr_left fun i _ => congrArg _ (regEmb_data_eq p n i),
    eval_parallelGateLayer_ket_apply (pQftGate p hp) e
      (fun _ _ hne t₁ t₂ h => regEmb_disjoint hne t₁ t₂ ((catDataEmb p n).injective h)),
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  have hqft0 (v : Fin b → Bool) :
      (pQftGate p hp : Matrix (Fin b → Bool) (Fin b → Bool) ℂ) v (fun _ => false) =
        if bitsToNat v < p then ((Real.sqrt p : ℂ)⁻¹) else 0 := by
    rw [pQftGate_apply, bitsToNat_zero]
    by_cases hv : bitsToNat v < p
    · simp only [hv, show 0 < p by omega, and_self, ↓reduceIte, mul_zero, Nat.cast_zero,
        pRoot_zero, mul_one]
    · simp only [hv, false_and, ↓reduceIte]
      exact ite_eq_right fun h => hv (lt_of_eq_of_lt
        ((congrArg bitsToNat h).trans (bitsToNat_zero b)) (by omega))
  have hu_iff (d : Fin n → Fin p) :
      u = encodeDataBond p n (fun i => (d i).val) (fun _ => 0) ↔
        (∀ i : Fin n, decodeRegs (u ∘ catDataEmb p n) i = (d i).val) ∧
          u ∘ catBondEmb p n = fun _ => false := by
    conv_lhs => rw [← concatBlock_eta (catSplit_eq p n) u]
    rw [encodeDataBond, concatBlock_eq_iff,
      show encodeRegs (n - 1) b (fun _ => 0) = fun _ => false from
        funext fun _ => Nat.zero_testBit _]
    exact and_congr
      ⟨fun h i => (congrFun (congrArg decodeRegs h) i).trans
          (decodeRegs_encodeRegs _
            (fun j => lt_of_lt_of_le (d j).isLt (Nat.le_pow_clog (by omega) p)) i),
        fun h => (encodeRegs_decodeRegs _).symm.trans (congrArg (encodeRegs n b) (funext h))⟩
      Iff.rfl
  have hcond_iff : (∀ q, (∀ i t, e i t ≠ q) → u q = false) ↔
      u ∘ catBondEmb p n = fun _ => false :=
    off_regEmb_iff (blockEmb_disjoint_split (catSplit_eq p n))
      (blockEmb_cover_split (catSplit_eq p n)) u _
  simp only [Function.comp_def, hqft0]
  rw [if_congr hcond_iff rfl rfl]
  by_cases hgood : (∀ i : Fin n, decodeRegs (u ∘ catDataEmb p n) i < p) ∧
      u ∘ catBondEmb p n = fun _ => false
  · rw [ite_eq_left hgood.2,
      Finset.prod_congr rfl fun i _ => ite_eq_left (by exact hgood.1 i),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← Complex.ofReal_pow,
      ← (Real.sqrt_eq_iff_eq_sq (pow_nonneg (Nat.cast_nonneg p) n)
          (pow_nonneg (Real.sqrt_nonneg _) n)).mpr
        (by rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)])]
    let d₀ : Fin n → Fin p := fun i => ⟨decodeRegs (u ∘ catDataEmb p n) i, hgood.1 i⟩
    rw [Finset.sum_eq_single_of_mem d₀ (mem_univ d₀) fun d _ hne => by
        simp only [ket_apply, ite_eq_right fun h =>
          hne (funext fun i => Fin.ext (((hu_iff d).mp h).1 i).symm)],
      ket_apply, ite_eq_left ((hu_iff d₀).mpr ⟨fun _ => rfl, hgood.2⟩), mul_one]
  · rw [sum_eq_zero fun d _ => by
        simp only [ket_apply, ite_eq_right fun h =>
          hgood ⟨fun i => ((hu_iff d).mp h).1 i ▸ (d i).isLt, ((hu_iff d).mp h).2⟩],
      mul_zero]
    split_ifs with hbond
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp fun hall => hgood ⟨hall, hbond⟩
      exact Finset.prod_eq_zero (mem_univ i₀) (ite_eq_right hi₀)
    · rfl

/-- Parallel layer of identical permutation gates on pairwise disjoint embeddings sends `|u₀⟩` to
`|u₁⟩` whenever `u₁` agrees with `u₀` off all embeddings and applies `σ` on each embedding. -/
private theorem eval_parallelPermLayer_ket {w m N : ℕ} (σ : Equiv.Perm (Fin w → Bool))
    (e : Fin m → Fin w ↪ Fin N)
    (hdisj : ∀ ⦃i j : Fin m⦄, i ≠ j → ∀ t₁ t₂, e i t₁ ≠ e j t₂)
    (u₀ u₁ : Fin N → Bool)
    (hoff : ∀ q, (∀ i t, e i t ≠ q) → u₁ q = u₀ q)
    (hon : ∀ i, u₁ ∘ e i = σ (u₀ ∘ e i)) :
    Circuit.eval ((List.finRange m).map fun i => PlacedGate.mk w (Gate.ofPerm σ) (e i)) (ket u₀) =
      ket u₁ := by
  ext y
  rw [eval_parallelGateLayer_ket_apply (Gate.ofPerm σ) e hdisj, ket_apply]
  by_cases hy : y = u₁
  · subst hy
    simp only [ite_eq_left hoff, ↓reduceIte, Gate.ofPerm_apply,
      Finset.prod_congr rfl fun i _ => ite_eq_left (hon i), Finset.prod_const_one]
  · rw [ite_eq_right hy]
    split_ifs with h1
    · obtain ⟨q, hq⟩ := Function.ne_iff.mp hy
      by_cases hex : ∃ i t, e i t = q
      · obtain ⟨i, t, rfl⟩ := hex
        exact Finset.prod_eq_zero (mem_univ i) ((Gate.ofPerm_apply ..).trans
          (ite_eq_right fun h => hq ((congrFun h t).trans (congrFun (hon i) t).symm)))
      · have hnot : ∀ i t, e i t ≠ q := fun i t => not_exists.mp (not_exists.mp hex i) t
        exact absurd ((h1 q hnot).trans (hoff q hnot).symm) hq
    · rfl

/-- Applying a parallel layer of `twoRegPerm` gates from injective data sources `src j` to bond
registers `n + j` updates every bond register `z j` to `f (d (src j)) (z j)` while preserving all
data registers `d`. -/
private theorem eval_bond_twoRegPerm_layer (p n : ℕ)
    (f g : Fin p → Fin p → Fin p) (hfg : ∀ a c, g a (f a c) = c) (hgf : ∀ a c, f a (g a c) = c)
    (src : Fin (n - 1) → Fin n) (hsrc : Function.Injective src)
    (d : Fin n → Fin p) (z : Fin (n - 1) → Fin p) :
    Circuit.eval
        ((List.finRange (n - 1)).map fun j =>
          PlacedGate.mk (2 * Nat.clog 2 p) (Gate.ofPerm (twoRegPerm p f g hfg hgf))
            (bondPairEmb p n src j))
        (ket (encodeDataBond p n (fun i => (d i).val) (fun j => (z j).val))) =
      ket (encodeDataBond p n (fun i => (d i).val) (fun j => (f (d (src j)) (z j)).val)) := by
  let u₀ := encodeDataBond p n (fun i => (d i).val) (fun j => (z j).val)
  refine eval_parallelPermLayer_ket (twoRegPerm p f g hfg hgf) (bondPairEmb p n src)
    (bondPairEmb_disjoint p n hsrc) u₀ _ (fun q hq => ?_) (fun j => ?_)
  · rcases blockEmb_cover_split (catSplit_eq p n) q with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact (congrFun (encodeDataBond_comp_dataEmb p n _ _) r).trans
        (congrFun (encodeDataBond_comp_dataEmb p n _ _) r).symm
    · obtain ⟨j, t, rfl⟩ := regEmb_surj r
      exact absurd (congrFun (bondPairEmb_comp_one p n src j) t) (hq j (regEmb 2 _ 1 t))
  · have hdec0 : decodeRegs (u₀ ∘ bondPairEmb p n src j) 0 = (d (src j)).val := by
      rw [decodeRegs, Function.comp_assoc, bondPairEmb_comp_zero, Function.Embedding.coe_trans,
        ← Function.comp_assoc, encodeDataBond_comp_dataEmb]
      exact decodeRegs_encodeRegs _
        (fun i => lt_of_lt_of_le (d i).isLt (Nat.le_pow_clog (by omega) p)) _
    have hdec1 : decodeRegs (u₀ ∘ bondPairEmb p n src j) 1 = (z j).val := by
      rw [decodeRegs, Function.comp_assoc, bondPairEmb_comp_one, Function.Embedding.coe_trans,
        ← Function.comp_assoc, encodeDataBond_comp_bondEmb]
      exact decodeRegs_encodeRegs _
        (fun k => lt_of_lt_of_le (z k).isLt (Nat.le_pow_clog (by omega) p)) _
    have hcond : decodeRegs (u₀ ∘ bondPairEmb p n src j) 0 < p ∧
        decodeRegs (u₀ ∘ bondPairEmb p n src j) 1 < p := ⟨hdec0 ▸ (d _).isLt, hdec1 ▸ (z _).isLt⟩
    change _ = twoRegMap p f _
    unfold twoRegMap
    rw [dite_eq_left hcond,
      show (⟨_, hcond.1⟩ : Fin p) = d (src j) from Fin.ext hdec0,
      show (⟨_, hcond.2⟩ : Fin p) = z j from Fin.ext hdec1, hdec0]
    funext r
    obtain ⟨k, t, rfl⟩ := regEmb_surj r
    fin_cases k
    · change (encodeDataBond p n _ _ ∘ bondPairEmb p n src j ∘ regEmb 2 _ 0) t =
        (encodeRegs 2 _ _ ∘ regEmb 2 _ 0) t
      rw [bondPairEmb_comp_zero, Function.Embedding.coe_trans, ← Function.comp_assoc,
        encodeDataBond_comp_dataEmb, encodeRegs_comp_regEmb, encodeRegs_comp_regEmb,
        Matrix.cons_val_zero]
    · change (encodeDataBond p n _ _ ∘ bondPairEmb p n src j ∘ regEmb 2 _ 1) t =
        (encodeRegs 2 _ _ ∘ regEmb 2 _ 1) t
      rw [bondPairEmb_comp_one, Function.Embedding.coe_trans, ← Function.comp_assoc,
        encodeDataBond_comp_bondEmb, encodeRegs_comp_regEmb, encodeRegs_comp_regEmb,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- **Exact Round-1 evaluation theorem**: running `poorMansCatCircuit` on `|0⟩` produces the uniform
superposition over all bond strings `z : Fin (n - 1) → Fin p` and global shifts `a : Fin p` of
`ket (catBasis p n hp a z)`. -/
theorem poorMansCat_eval_zero (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) :
    Circuit.run (poorMansCatCircuit p n hp) (fun _ => false) =
      ((Real.sqrt ((p : ℝ) ^ n) : ℂ)⁻¹) •
        ∑ z : Fin (n - 1) → Fin p, ∑ a : Fin p, ket (catBasis p n hp a z) := by
  let : NeZero p := ⟨by omega⟩
  unfold Circuit.run poorMansCatCircuit poorMansCatLayeredCircuit
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [Circuit.eval_append, Circuit.eval_append, eval_poorMansCatLayer1_zero,
    map_smul, map_smul, map_sum, map_sum]
  congr 1
  have hstep (d : Fin n → Fin p) :
      Circuit.eval (poorMansCatLayer3 p n hp)
        (Circuit.eval (poorMansCatLayer2 p n hp)
          (ket (encodeDataBond p n (fun i => (d i).val) (fun _ => 0)))) =
      ket (encodeDataBond p n (fun i => (d i).val)
        (fun j => (d ⟨j.val + 1, by omega⟩ - d ⟨j.val, by omega⟩).val)) := by
    have hL2 := eval_bond_twoRegPerm_layer p n (fun a c => c - a) (fun a c => c + a)
      (fun a c => sub_add_cancel c a) (fun a c => add_sub_cancel_right c a)
      (fun j => ⟨j.val, by omega⟩) (fun _ _ h => Fin.ext (congrArg (Fin.val (n := n)) h))
      d (fun _ => 0)
    have hL3 := eval_bond_twoRegPerm_layer p n (fun a c => c + a) (fun a c => c - a)
      (fun a c => add_sub_cancel_right c a) (fun a c => sub_add_cancel c a)
      (fun j => ⟨j.val + 1, by omega⟩)
      (fun _ _ h => Fin.ext (Nat.succ.inj (congrArg (Fin.val (n := n)) h)))
      d (fun j => 0 - d ⟨j.val, by omega⟩)
    unfold poorMansCatLayer2 poorMansCatLayer3 pSubGate pAddGate
    rw [show (fun _ : Fin (n - 1) => 0) = fun j => ((fun _ : Fin (n - 1) => (0 : Fin p)) j).val
        from rfl, hL2, hL3]
    congr 2
    funext j
    congr 1
    simp only [zero_sub, neg_add_eq_sub]
  rw [sum_congr rfl fun d _ => hstep d]
  have hps_succ (z : Fin (n - 1) → Fin p) (j : Fin (n - 1)) :
      prefixSum p n hp z ⟨j.val + 1, by omega⟩ =
        prefixSum p n hp z ⟨j.val, by omega⟩ + z j :=
    Fin.ext ((prefixSum_succ p n hp z j).trans (Fin.val_add _ _).symm)
  let e : ((Fin (n - 1) → Fin p) × Fin p) ≃ (Fin n → Fin p) :=
    { toFun := fun ⟨z, a⟩ i => a + prefixSum p n hp z i
      invFun := fun d =>
        (fun j => d ⟨j.val + 1, by omega⟩ - d ⟨j.val, by omega⟩, d ⟨0, hn⟩)
      left_inv := fun ⟨z, a⟩ => Prod.ext (funext fun j => by
          dsimp only
          rw [hps_succ, ← add_assoc, add_sub_cancel_left])
        ((congrArg (a + ·) (prefixSum_zero p n hp hn z)).trans (add_zero a))
      right_inv := fun d => funext fun ⟨k, hk⟩ => by
        induction k with
        | zero => exact (congrArg (d ⟨0, hn⟩ + ·) (prefixSum_zero p n hp hn _)).trans (add_zero _)
        | succ k ih =>
          dsimp only at ih ⊢
          rw [hps_succ _ ⟨k, by omega⟩, ← add_assoc, ih (by omega), add_sub_cancel] }
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv e _ _ fun ⟨z, a⟩ => ?_
  congr 1
  unfold catBasis encodeDataBond
  congr 2
  funext j
  dsimp only [e, Equiv.coe_fn_mk]
  rw [hps_succ, ← add_assoc, add_sub_cancel_left]

/-! ### Post-measurement data state and bond probabilities -/

/-- Generic unnormalized post-measurement state on a data register `dataEmb` conditioned on
measuring a disjoint complementary bond register `bondEmb` in computational-basis outcome `w`. -/
@[expose] noncomputable def postMeasureDataState {m₁ outW mB : ℕ}
    (dataEmb : Fin outW ↪ Fin m₁) (bondEmb : Fin mB ↪ Fin m₁)
    (ψ : Qubits m₁) (w : Fin mB → Bool) : Qubits outW :=
  WithLp.toLp 2 fun d => ψ.ofLp (glue dataEmb d (glue bondEmb w (fun _ => false)))

theorem catDataEmb_disjoint_catBondEmb (p n : ℕ)
    (i : Fin (n * Nat.clog 2 p)) (j : Fin ((n - 1) * Nat.clog 2 p)) :
    catDataEmb p n i ≠ catBondEmb p n j :=
  blockEmb_disjoint_split (catSplit_eq p n) i j

theorem catDataEmb_cover_catBondEmb (p n : ℕ) (q : Fin ((2 * n - 1) * Nat.clog 2 p)) :
    (∃ i, catDataEmb p n i = q) ∨ (∃ j, catBondEmb p n j = q) :=
  blockEmb_cover_split (catSplit_eq p n) q

/-- Unnormalized post-measurement state on the `n` data registers conditioned on bond register
outcome `w`. -/
noncomputable def postDataState (p n : ℕ)
    (ψ : Qubits ((2 * n - 1) * Nat.clog 2 p)) (w : Fin ((n - 1) * Nat.clog 2 p) → Bool) :
    Qubits (n * Nat.clog 2 p) :=
  WithLp.toLp 2 fun d => ψ.ofLp (concatBlock (catSplit_eq p n) d w)

private theorem concatBlock_eq_glue {m₁ m₂ N : ℕ} (h : m₁ + m₂ = N)
    (x : Fin m₁ → Bool) (y : Fin m₂ → Bool) :
    concatBlock h x y =
      glue (blockEmb 0 (by omega)) x (glue (blockEmb m₁ (by omega)) y (fun _ => false)) := by
  funext q
  rcases blockEmb_cover_split h q with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [glue_apply_emb]
    exact congrFun (concatBlock_comp_left h x y) i
  · rw [glue_of_not _ _ _ fun i => blockEmb_disjoint_split h i j, glue_apply_emb]
    exact congrFun (concatBlock_comp_right h x y) j

/-- For disjoint `catDataEmb` and `catBondEmb`, `postMeasureDataState` coincides with
`postDataState`. -/
theorem postDataState_eq_postMeasureDataState (p n : ℕ)
    (ψ : Qubits ((2 * n - 1) * Nat.clog 2 p)) (w : Fin ((n - 1) * Nat.clog 2 p) → Bool) :
    postDataState p n ψ w = postMeasureDataState (catDataEmb p n) (catBondEmb p n) ψ w := by
  ext d
  exact congrArg ψ.ofLp (concatBlock_eq_glue (catSplit_eq p n) d w)

theorem norm_postDataState_sq (p n : ℕ)
    (ψ : Qubits ((2 * n - 1) * Nat.clog 2 p)) (w : Fin ((n - 1) * Nat.clog 2 p) → Bool) :
    ‖postDataState p n ψ w‖ ^ 2 =
      measureProb ψ (Finset.univ.filter fun u => u ∘ catBondEmb p n = w) := by
  rw [EuclideanSpace.norm_sq_eq, measureProb]
  refine sum_nbij' (fun d => concatBlock (catSplit_eq p n) d w) (fun u => u ∘ catDataEmb p n)
    (fun d _ => mem_filter.mpr ⟨mem_univ _, concatBlock_comp_right (catSplit_eq p n) d w⟩)
    (fun _ _ => mem_univ _)
    (fun d _ => concatBlock_comp_left (catSplit_eq p n) d w)
    (fun u hu => by rw [← (mem_filter.mp hu).2, catDataEmb, catBondEmb, concatBlock_eta])
    (fun _ _ => rfl)

/-- Exact post-measurement data state of Round 1 given bond outcome `z : Fin (n - 1) → Fin p`:
scaling by `√(p ^ (n - 1))` yields `shiftedCatState p n (prefixSum p n hp z)`. -/
theorem poorMansCat_postDataState (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n)
    (z : Fin (n - 1) → Fin p) :
    ((Real.sqrt ((p : ℝ) ^ (n - 1)) : ℂ)) •
      postDataState p n (Circuit.run (poorMansCatCircuit p n hp) (fun _ => false))
        (encodeRegs (n - 1) (Nat.clog 2 p) fun j => (z j).val) =
      shiftedCatState p n (prefixSum p n hp z) := by
  have hscale : (Real.sqrt ((p : ℝ) ^ (n - 1)) : ℂ) * ((Real.sqrt ((p : ℝ) ^ n) : ℂ)⁻¹) =
      ((Real.sqrt p : ℂ)⁻¹) := by
    have hpow : (p : ℝ) ^ n = (p : ℝ) * (p : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hpow, Real.sqrt_mul (by positivity), Complex.ofReal_mul, mul_inv]
    have hne : (Real.sqrt ((p : ℝ) ^ (n - 1)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
    field_simp [hne]
  ext d
  simp only [postDataState, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    poorMansCat_eval_zero p n hp hn, WithLp.ofLp_sum, Finset.sum_apply, shiftedCatState]
  rw [← mul_assoc, hscale]
  congr 1
  rw [Finset.sum_eq_single z]
  · refine sum_congr rfl fun a _ => ?_
    have hiff : concatBlock (catSplit_eq p n) d
        (encodeRegs (n - 1) (Nat.clog 2 p) fun j => (z j).val) = catBasis p n hp a z ↔
        d = encodeRegs n (Nat.clog 2 p) fun i => (a.val + (prefixSum p n hp z i).val) % p :=
      ⟨fun h => by
          have hd := congrArg (· ∘ catDataEmb p n) h
          rw [catBasis_comp_dataEmb, catDataEmb, concatBlock_comp_left] at hd
          exact hd,
        fun h => by
          rw [← concatBlock_eta (catSplit_eq p n) (catBasis p n hp a z), ← catDataEmb,
            ← catBondEmb, catBasis_comp_dataEmb, catBasis_comp_bondEmb, h]⟩
    simp only [ket_apply, if_congr hiff rfl rfl]
  · intro z' _ hne
    refine sum_eq_zero fun a _ => ?_
    have hne_u : concatBlock (catSplit_eq p n) d
        (encodeRegs (n - 1) (Nat.clog 2 p) fun j => (z j).val) ≠ catBasis p n hp a z' := fun h => by
      have hb := congrArg (· ∘ catBondEmb p n) h
      rw [catBasis_comp_bondEmb, catBondEmb, concatBlock_comp_right,
        encodeRegs_eq_iff (fun j => lt_of_lt_of_le (z j).isLt (Nat.le_pow_clog (by omega) p))
          (fun j => lt_of_lt_of_le (z' j).isLt (Nat.le_pow_clog (by omega) p))] at hb
      exact hne (funext fun j => Fin.ext (congrFun hb j).symm)
    simp only [ket_apply, ite_eq_right hne_u]
  · exact fun h => absurd (mem_univ z) h

/-- Every valid bond outcome `z : Fin (n - 1) → Fin p` occurs with exact uniform probability
`((p : ℝ) ^ (n - 1))⁻¹`. -/
theorem poorMansCat_bondProb_eq (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n)
    (z : Fin (n - 1) → Fin p) :
    measureProb (Circuit.run (poorMansCatCircuit p n hp) (fun _ => false))
      (Finset.univ.filter fun u =>
        u ∘ catBondEmb p n = encodeRegs (n - 1) (Nat.clog 2 p) fun j => (z j).val) =
      ((p : ℝ) ^ (n - 1))⁻¹ := by
  rw [← norm_postDataState_sq]
  have hnorm := congrArg norm (poorMansCat_postDataState p n hp hn z)
  rw [norm_smul, norm_shiftedCatState p n hp hn, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hnorm
  have hsq := congrArg (· ^ 2) hnorm
  rw [mul_pow, Real.sq_sqrt (by positivity), one_pow] at hsq
  exact eq_inv_of_mul_eq_one_right hsq

/-- Any out-of-range bond bitstring (having some register `≥ p`) occurs with probability `0`. -/
theorem poorMansCat_bondProb_outOfRange (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n)
    (w : Fin ((n - 1) * Nat.clog 2 p) → Bool) (hw : ∃ j : Fin (n - 1), p ≤ decodeRegs w j) :
    measureProb (Circuit.run (poorMansCatCircuit p n hp) (fun _ => false))
      (Finset.univ.filter fun u => u ∘ catBondEmb p n = w) = 0 := by
  rw [measureProb]
  refine sum_eq_zero fun u hu => ?_
  have hub : u ∘ catBondEmb p n = w := (mem_filter.mp hu).2
  rw [poorMansCat_eval_zero p n hp hn, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply]
  have hzero : ∑ z : Fin (n - 1) → Fin p,
      (∑ a : Fin p, ket (catBasis p n hp a z)).ofLp u = 0 :=
    sum_eq_zero fun z _ => by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine sum_eq_zero fun a _ => ?_
      have hne : u ≠ catBasis p n hp a z := fun heq => by
        obtain ⟨j, hj⟩ := hw
        have hb := congrArg (· ∘ catBondEmb p n) heq
        rw [hub, catBasis_comp_bondEmb] at hb
        have hdec := congrArg (fun x => decodeRegs x j) hb
        rw [decodeRegs_encodeRegs _
          (fun j' => lt_of_lt_of_le (z j').isLt (Nat.le_pow_clog (by omega) p))] at hdec
        have := (z j).isLt
        omega
      simp only [ket_apply, ite_eq_right hne]
  rw [hzero, mul_zero, norm_zero, zero_pow two_ne_zero]

end Cslib.Quantum
