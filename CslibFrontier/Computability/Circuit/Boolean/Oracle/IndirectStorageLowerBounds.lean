/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Computability.Circuit.Boolean.OracleFormula
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.Nechiporuk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle-augmented Nečiporuk lower bounds and `NC¹` upper bound for Indirect Storage Access

Unconditional lower bounds across three oracle-augmented models together with an explicit `NC¹`
full-binary-basis (`B₂`) upper bound for Indirect Storage Access `ISA_{a,b}` (`b ≥ 3`, `T = 2 ^ b`,
`a = ⌊log₂(T / b)⌋`, `m = 2 ^ a`):

* **Explicit `B₂` upper bound (`isaCircuit`):** `ISA_{a,b}` vanishes at `0`, achieves `2 ^ T`
  subfunctions on each of its `m` disjoint `b`-bit pointer blocks (for `ISA_{a,b}` and
  `¬ISA_{a,b}`), and has size `3 * b * (m - 1) + 3 * (T - 1) < 6 * T` and depth `< 4 * b`.
* **Internal-oracle formulas (`Formula.FanInAtMost ℓ`, `OracleFormula`):** `s_i ≤ 2` if `L_i = 0`
  and `2 ^ ℓ * s_i ≤ 2 ^ ((ℓ + 2) * L_i)` if `L_i ≥ 1`, giving `m * (T + ℓ) ≤ (ℓ + 2) * F.leafSize`.
* **Adaptive oracle branching programs (`OracleBP n ℓ`):**
  `s_i ≤ 2 ^ ((ℓ - 1) * S_i) * (S_i + 2) ^ (2 * S_i + 1)`, forcing
  `m * T ≤ ℓ * (ℓ + 6 * b) * P.internalNodeCount` and `m * T / (ℓ * (ℓ + 6 * log₂ T)) ≤ S`.
* **Unbounded-weight `TC⁰₂ ∘ O_ℓ^coord` (`DepthTwoThresholdOracleCircuit n ℓ`):**
  `s_i ≤ 2 ^ ((ℓ + b) * W_i + b + 1)`, forcing `m * (T - b - 1) ≤ ℓ * (ℓ + b) * C.bottomWireCount`.

## Main definitions

* `Cslib.Circuits.Boolean.indirectStorage`, `Cslib.Circuits.Boolean.isaBlock`,
  `Cslib.Circuits.Boolean.isaCircuit`, `Cslib.Circuits.Boolean.LocalOracleQuery`,
  `Cslib.Circuits.Boolean.OracleBP`, `Cslib.Circuits.Boolean.DepthTwoThresholdOracleCircuit`

## Main results

* `Cslib.Circuits.Boolean.isaCircuit_computes`, `Cslib.Circuits.Boolean.isaCircuit_size_lt`,
  `Cslib.Circuits.Boolean.isaCircuit_depth_lt`,
  `Cslib.Circuits.Boolean.card_subfunctions_indirectStorage`,
  `Cslib.Circuits.Boolean.card_subfunctions_le_of_fanInAtMost`,
  `Cslib.Circuits.Boolean.indirectStorage_formula_leafSize_lower_bound`,
  `Cslib.Circuits.Boolean.indirectStorage_oracleFormula_leafSize_lower_bound`,
  `Cslib.Circuits.Boolean.OracleBP.card_subfunctions_le`,
  `Cslib.Circuits.Boolean.indirectStorage_oracleBP_node_lower_bound`,
  `Cslib.Circuits.Boolean.indirectStorage_oracleBP_node_lower_bound_real`,
  `Cslib.Circuits.Boolean.DepthTwoThresholdOracleCircuit.card_subfunctions_le`,
  `Cslib.Circuits.Boolean.indirectStorage_tc02Oracle_wire_lower_bound`,
  `Cslib.Circuits.Boolean.indirectStorage_tc02Oracle_wire_lower_bound_real`

## References

* [E. I. Nechiporuk, *On a Boolean function*][Nechiporuk1966]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Chapters 6 & 15][Jukna2012]
* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Finset Function BitString Cslib.Circuits Cslib.BranchingPrograms
open Cslib.Circuits.Boolean.WeightedThreshold
open scoped BigOperators

private theorem card_subfunctions_le_of_summary {n : ℕ} {S : Type*} [Fintype S]
    (f : BooleanFunction n) (B : Finset (Fin n)) (summary : BitString n → S)
    (hcongr : ∀ z₁ z₂ : BitString n, summary z₁ = summary z₂ →
      (fun x => f (B.piecewise x z₁)) = (fun x => f (B.piecewise x z₂))) :
    #(subfunctions f B) ≤ Fintype.card S :=
  (Fintype.card_coe _).symm.trans_le <|
    Fintype.card_le_of_injective
      (fun g : subfunctions f B => summary (mem_subfunctions.mp g.property).choose)
      fun g₁ g₂ h => Subtype.ext <|
        (mem_subfunctions.mp g₁.property).choose_spec.symm.trans <|
          (hcongr _ _ h).trans (mem_subfunctions.mp g₂.property).choose_spec

/-! ### Part 1: Indirect Storage Access `ISA_{a,b}` and explicit `B₂` circuit upper bound -/

section IndirectStorage

/-- Total input length `2 ^ b + 2 ^ a * b + a` of `ISA_{a,b}`. -/
abbrev isaInputLen (a b : ℕ) : ℕ := 2 ^ b + 2 ^ a * b + a

/-- Canonical address bit-length `a = ⌊log₂(2 ^ b / b)⌋` for `ISA_{a,b}`. -/
def isaAddrBits (b : ℕ) : ℕ := Nat.log 2 (2 ^ b / b)

/-- Coordinate index of data bit `t : Fin (2 ^ b)` in `ISA_{a,b}`. -/
def isaDataIdx (a b : ℕ) (t : Fin (2 ^ b)) : Fin (isaInputLen a b) :=
  Fin.castAdd a (Fin.castAdd (2 ^ a * b) t)
/-- Coordinate index of bit `k` of pointer block `i` in `ISA_{a,b}`. -/
def isaPtrIdx (a b : ℕ) (i : Fin (2 ^ a)) (k : Fin b) : Fin (isaInputLen a b) :=
  Fin.castAdd a (Fin.natAdd (2 ^ b) (finProdFinEquiv (i, k)))
/-- Coordinate index of selector bit `r : Fin a` in `ISA_{a,b}`. -/
def isaAddrIdx (a b : ℕ) (r : Fin a) : Fin (isaInputLen a b) :=
  Fin.natAdd (2 ^ b + 2 ^ a * b) r
/-- Indirect Storage Access `ISA_{a,b}(y, p^(0), ..., p^(2^a - 1), j) = y_{p^(j)}`. -/
def indirectStorage (a b : ℕ) (x : BitString (isaInputLen a b)) : Bool :=
  let j : Fin (2 ^ a) := BitString.equivFin a fun r => x (isaAddrIdx a b r)
  let p : Fin (2 ^ b) := BitString.equivFin b fun k => x (isaPtrIdx a b j k)
  x (isaDataIdx a b p)
/-- `ISA_{a,b}` evaluates to `false` on the all-zero bit string. -/
theorem indirectStorage_zero (a b : ℕ) : indirectStorage a b (fun _ => false) = false := rfl
/-- The `i`-th `b`-bit pointer block `B_i = {isaPtrIdx a b i k | k : Fin b}`. -/
def isaBlock (a b : ℕ) (i : Fin (2 ^ a)) : Finset (Fin (isaInputLen a b)) :=
  univ.image (isaPtrIdx a b i)

private theorem isaPtrIdx_injective (a b : ℕ) :
    Function.Injective (fun p : Fin (2 ^ a) × Fin b => isaPtrIdx a b p.1 p.2) :=
  ((Fin.castAdd_injective _ _).comp (Fin.natAdd_injective _ _)).comp finProdFinEquiv.injective
/-- Each pointer block `isaBlock a b i` has size `b`. -/
theorem card_isaBlock (a b : ℕ) (i : Fin (2 ^ a)) : #(isaBlock a b i) = b := by
  rw [isaBlock, card_image_of_injective _ fun k₁ k₂ h =>
    congrArg Prod.snd (isaPtrIdx_injective a b (a₁ := (i, k₁)) (a₂ := (i, k₂)) h),
    card_univ, Fintype.card_fin]
/-- The `2 ^ a` pointer blocks of `ISA_{a,b}` are pairwise disjoint. -/
theorem pairwiseDisjoint_isaBlock (a b : ℕ) :
    ((univ : Finset (Fin (2 ^ a))) : Set (Fin (2 ^ a))).PairwiseDisjoint (isaBlock a b) :=
  fun i₁ _ i₂ _ hne => Finset.disjoint_left.mpr fun _ h₁ h₂ =>
    let ⟨k₁, _, h1⟩ := mem_image.mp h₁
    let ⟨k₂, _, h2⟩ := mem_image.mp h₂
    hne (congrArg Prod.fst (isaPtrIdx_injective a b (a₁ := (i₁, k₁)) (a₂ := (i₂, k₂))
      (h1.trans h2.symm)))

/-- Pack `(y, p, j)` into a single `BitString (isaInputLen a b)`. -/
def isaPack (a b : ℕ) (y : BitString (2 ^ b)) (p : Fin (2 ^ a) → BitString b)
    (j : BitString a) : BitString (isaInputLen a b) :=
  Fin.append (Fin.append y (BitString.blocksEquiv.symm p)) j

@[simp] theorem isaPack_data (a b : ℕ) (y : BitString (2 ^ b)) (p : Fin (2 ^ a) → BitString b)
    (j : BitString a) (t : Fin (2 ^ b)) : isaPack a b y p j (isaDataIdx a b t) = y t := by
  simp only [isaPack, isaDataIdx, Fin.append_left]
@[simp] theorem isaPack_ptr (a b : ℕ) (y : BitString (2 ^ b)) (p : Fin (2 ^ a) → BitString b)
    (j : BitString a) (i : Fin (2 ^ a)) (k : Fin b) :
    isaPack a b y p j (isaPtrIdx a b i k) = p i k := by
  simp only [isaPack, isaPtrIdx, Fin.append_left, Fin.append_right]
  exact congrFun (congrFun (BitString.block_blocksEquiv_symm p) i) k
@[simp] theorem isaPack_addr (a b : ℕ) (y : BitString (2 ^ b)) (p : Fin (2 ^ a) → BitString b)
    (j : BitString a) (r : Fin a) : isaPack a b y p j (isaAddrIdx a b r) = j r := by
  simp only [isaPack, isaAddrIdx, Fin.append_right]

/-- On every pointer block `isaBlock a b i`, `ISA_{a,b}` achieves all `2 ^ (2 ^ b)` subfunctions. -/
theorem card_subfunctions_indirectStorage (a b : ℕ) (i : Fin (2 ^ a)) :
    #(subfunctions (indirectStorage a b) (isaBlock a b i)) = 2 ^ (2 ^ b) := by
  classical
  let B := isaBlock a b i
  refine le_antisymm ?_ ?_
  · simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, B, card_isaBlock] using
      card_subfunctions_le_of_summary (indirectStorage a b) B
        (fun z (u : B → Bool) => indirectStorage a b
          (B.piecewise (fun idx => if h : idx ∈ B then u ⟨idx, h⟩ else false) z))
        fun _ _ h => funext fun x => by
          simpa only [show ∀ z, B.piecewise (fun idx => if h : idx ∈ B then x idx else false) z =
            B.piecewise x z from fun z => funext fun idx => by by_cases hi : idx ∈ B <;> simp [hi]]
            using congrFun h fun c => x c.val
  · let mkSub (y : BitString (2 ^ b)) (x : BitString (isaInputLen a b)) :=
      indirectStorage a b (B.piecewise x
        (isaPack a b y (fun _ _ => false) ((BitString.equivFin a).symm i)))
    have hnot (idx : Fin (isaInputLen a b)) (h : idx.val < 2 ^ b ∨ 2 ^ b + 2 ^ a * b ≤ idx.val) :
        idx ∉ B := fun hm => by
      obtain ⟨k, _, hk⟩ := mem_image.mp hm
      have := (finProdFinEquiv (i, k)).isLt
      simp only [isaPtrIdx, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at hk; omega
    have heval y x : mkSub y x = y (BitString.equivFin b fun k => x (isaPtrIdx a b i k)) := by
      simp only [mkSub, indirectStorage, Finset.piecewise,
        fun r => hnot (isaAddrIdx a b r) (Or.inr (Nat.le_add_right _ _)),
        fun t => hnot (isaDataIdx a b t) (Or.inl t.isLt),
        show ∀ k, isaPtrIdx a b i k ∈ B from fun k => mem_image_of_mem _ (mem_univ k),
        ↓reduceIte, isaPack_addr, Equiv.apply_symm_apply, isaPack_data]
    simpa only [card_image_of_injective (f := mkSub) univ (fun y₁ y₂ h => funext fun t => by
        simpa only [heval, isaPack_ptr, Equiv.apply_symm_apply] using congrFun h
          (isaPack a b (fun _ => false) (fun _ => (BitString.equivFin b).symm t) (fun _ => false))),
      card_univ, BitString.card] using
      card_le_card (s := univ.image mkSub) fun _ hg =>
        (mem_image.mp hg).elim fun _ ⟨_, h⟩ => mem_subfunctions.mpr ⟨_, h⟩

/-- Negating a Boolean function preserves its subfunction count on every block. -/
theorem card_subfunctions_not {n : ℕ} (f : BooleanFunction n) (B : Finset (Fin n)) :
    #(subfunctions (fun x => !f x) B) = #(subfunctions f B) := by
  classical
  rw [show subfunctions (fun x => !f x) B = (subfunctions f B).image (fun g x => !g x) by
      ext
      simp [mem_subfunctions],
    card_image_of_injective _ fun _ _ h => funext fun x => Bool.not_inj (congrFun h x)]

/-- `¬ISA_{a,b}` also achieves all `2 ^ (2 ^ b)` subfunctions on every pointer block. -/
theorem card_subfunctions_not_indirectStorage (a b : ℕ) (i : Fin (2 ^ a)) :
    #(subfunctions (fun x => !indirectStorage a b x) (isaBlock a b i)) = 2 ^ (2 ^ b) := by
  rw [card_subfunctions_not, card_subfunctions_indirectStorage]

private theorem card_subfunctions_isa_of_eq_or_not {a b : ℕ} {f : BooleanFunction (isaInputLen a b)}
    (hf : (∀ x, f x = indirectStorage a b x) ∨ (∀ x, f x = !indirectStorage a b x))
    (i : Fin (2 ^ a)) : #(subfunctions f (isaBlock a b i)) = 2 ^ (2 ^ b) := by
  rcases hf with hc | hc <;>
    simp [funext hc, card_subfunctions_indirectStorage, card_subfunctions_not]

/-! #### Explicit `B₂` multiplexer-tree circuit for `ISA_{a,b}` (`size < 6T`, `depth < 4b`) -/

/-- A 3-gate, depth-2 `B₂` 2-to-1 multiplexer: `(s, x₀, x₁) ↦ if s then x₁ else x₀`. -/
def b2Mux : Circuit (fullSignature 2 Bool) 3 1 :=
  let g₀ : Line (fullSignature 2 Bool) 3 0 := ⟨.fn fun v => !v 0 && v 1, ![.input 0, .input 1]⟩
  let g₁ : Line (fullSignature 2 Bool) 3 1 := ⟨.fn fun v => v 0 && v 1, ![.input 0, .input 2]⟩
  let g₂ : Line (fullSignature 2 Bool) 3 2 := ⟨.fn fun v => v 0 || v 1, ![.gate 0, .gate 1]⟩
  ⟨((Program.empty.gate g₀).gate g₁).gate g₂, fun _ => .gate 2⟩

@[simp] theorem b2Mux_size : b2Mux.size = 3 := rfl
theorem b2Mux_depth : b2Mux.depth = 2 := rfl
theorem b2Mux_eval (x : BitString 3) :
    b2Mux.eval fullInterpretation x 0 = if x 0 then x 2 else x 1 := by
  change ((!x 0 && x 1) || (x 0 && x 2)) = if x 0 then x 2 else x 1
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl
/-- Left-half wiring for the recursive `2 ^ (k + 1)`-to-1 multiplexer tree. -/
def b2MuxLeftWire (k : ℕ) : Fin (2 ^ k + k) → Fin (2 ^ (k + 1) + (k + 1)) :=
  Fin.addCases (fun t => Fin.castAdd (k + 1) ⟨t.val, by have := t.isLt; rw [pow_succ]; omega⟩)
    (fun r => Fin.natAdd (2 ^ (k + 1)) r.castSucc)
/-- Right-half wiring for the recursive `2 ^ (k + 1)`-to-1 multiplexer tree. -/
def b2MuxRightWire (k : ℕ) : Fin (2 ^ k + k) → Fin (2 ^ (k + 1) + (k + 1)) :=
  Fin.addCases
    (fun t => Fin.castAdd (k + 1) ⟨t.val + 2 ^ k, by have := t.isLt; rw [pow_succ]; omega⟩)
    (fun r => Fin.natAdd (2 ^ (k + 1)) r.castSucc)
/-- Explicit `B₂` binary tree of `2 ^ k - 1` multiplexers selecting one of `2 ^ k` data bits
according to a `k`-bit selector (LSB first via `BitString.equivFin k`). -/
def b2MuxTree : (k : ℕ) → Circuit (fullSignature 2 Bool) (2 ^ k + k) 1
  | 0 => Circuit.wiring (fullSignature 2 Bool) fun _ => (0 : Fin (2 ^ 0 + 0))
  | k + 1 =>
    b2Mux.comp (Circuit.pi
      ![Circuit.wiring (fullSignature 2 Bool) fun _ => Fin.natAdd (2 ^ (k + 1)) (Fin.last k),
        (b2MuxTree k).comp (Circuit.wiring (fullSignature 2 Bool) (b2MuxLeftWire k)),
        (b2MuxTree k).comp (Circuit.wiring (fullSignature 2 Bool) (b2MuxRightWire k))])
theorem b2MuxTree_size (k : ℕ) : (b2MuxTree k).size = 3 * (2 ^ k - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp [b2MuxTree, Circuit.size_comp, Circuit.size_pi, Circuit.size_wiring,
      Fin.sum_univ_three, ih, pow_succ]
    omega
theorem b2MuxTree_depth_le (k : ℕ) : (b2MuxTree k).depth ≤ 2 * k := by
  induction k with
  | zero => simp [b2MuxTree, Circuit.depth_wiring]
  | succ k ih =>
    refine (Circuit.depth_comp_le b2Mux _).trans <|
      (Nat.add_le_add_left (Circuit.depth_pi_le (D := 2 * k) _ fun j => ?_) _).trans
        (by rw [b2Mux_depth]; omega)
    match j with
    | 0 => simp [Circuit.depth_wiring]
    | 1 | 2 => exact (Circuit.depth_comp_le _ _).trans (by simp [Circuit.depth_wiring, ih])

theorem b2MuxTree_eval (k : ℕ) (x : BitString (2 ^ k + k)) :
    (b2MuxTree k).eval fullInterpretation x 0 =
      x (Fin.castAdd k (BitString.equivFin k (fun r => x (Fin.natAdd (2 ^ k) r)))) := by
  induction k with
  | zero => rw [Fin.eq_zero (BitString.equivFin 0 _)]; rfl
  | succ k ih =>
    simp only [b2MuxTree, Circuit.eval_comp, b2Mux_eval, Circuit.eval_pi, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Circuit.eval_wiring, ih, Function.comp_apply,
      b2MuxLeftWire, b2MuxRightWire, Fin.addCases_left, Fin.addCases_right]
    set s : BitString (k + 1) := fun r => x (Fin.natAdd (2 ^ (k + 1)) r)
    have hval := BitString.val_equivFin_succ s
    cases hs : x (Fin.natAdd (2 ^ (k + 1)) (Fin.last k)) <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact congrArg x (Fin.ext (by simp [s, hval, show s (Fin.last k) = _ from hs]; rfl))

/-- Pointer-selection wire map for bit `k` of all `2 ^ a` pointers plus the `a`-bit address. -/
def isaPtrWire (a b : ℕ) (k : Fin b) : Fin (2 ^ a + a) → Fin (isaInputLen a b) :=
  Fin.addCases (fun i => isaPtrIdx a b i k) (fun r => isaAddrIdx a b r)
/-- Explicit `B₂` circuit for `ISA_{a,b}` of size `3 * b * (2 ^ a - 1) + 3 * (2 ^ b - 1)` and
depth at most `2 * (a + b)`. -/
def isaCircuit (a b : ℕ) : Circuit (fullSignature 2 Bool) (isaInputLen a b) 1 :=
  (b2MuxTree b).comp
    ((Circuit.wiring (fullSignature 2 Bool) (isaDataIdx a b)).append
      (Circuit.pi fun k : Fin b =>
        (b2MuxTree a).comp (Circuit.wiring (fullSignature 2 Bool) (isaPtrWire a b k))))
/-- `isaCircuit a b` computes `indirectStorage a b` over the full binary basis `B₂`. -/
theorem isaCircuit_computes (a b : ℕ) :
    (isaCircuit a b).Computes fullInterpretation (single (indirectStorage a b)) := fun x =>
  funext fun o => by
    rw [Subsingleton.elim o 0]
    simp only [isaCircuit, single, indirectStorage, Circuit.eval_comp, b2MuxTree_eval,
      Circuit.eval_append, Fin.append_left, Fin.append_right, Circuit.eval_wiring, Circuit.eval_pi,
      Function.comp_apply, isaPtrWire, Fin.addCases_left, Fin.addCases_right]
/-- Exact gate count of `isaCircuit a b`. -/
theorem isaCircuit_size (a b : ℕ) :
    (isaCircuit a b).size = 3 * b * (2 ^ a - 1) + 3 * (2 ^ b - 1) := by
  simp only [isaCircuit, Circuit.size_comp, Circuit.size_append, Circuit.size_wiring,
    Circuit.size_pi, b2MuxTree_size, zero_add, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring
/-- Depth upper bound `2 * (a + b)` for `isaCircuit a b`. -/
theorem isaCircuit_depth_le (a b : ℕ) : (isaCircuit a b).depth ≤ 2 * (a + b) :=
  (Circuit.depth_comp_le (b2MuxTree b) _).trans <|
    (Nat.add_le_add (b2MuxTree_depth_le b) ((Circuit.depth_append_le _ _).trans
      (max_le (by simp [Circuit.depth_wiring]) (Circuit.depth_pi_le (D := 2 * a) _ fun _ =>
        (Circuit.depth_comp_le _ _).trans
          (by simp [Circuit.depth_wiring, b2MuxTree_depth_le a]))))).trans
      (by omega)
/-- Parameter inequalities for `b ≥ 3`, `T = 2 ^ b`, `a = isaAddrBits b`, `m = 2 ^ a`. -/
theorem isaParams_bounds {b : ℕ} (hb : 3 ≤ b) :
    1 ≤ isaAddrBits b ∧ isaAddrBits b < b ∧
      2 ^ isaAddrBits b * b ≤ 2 ^ b ∧ 2 ^ b < 2 * (2 ^ isaAddrBits b * b) ∧ b + 1 ≤ 2 ^ b := by
  have h2b : 2 * b ≤ 2 ^ b := by
    induction b, hb using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ]; omega
  have hdiv_ge : 2 ≤ 2 ^ b / b := (Nat.le_div_iff_mul_le (by omega)).mpr h2b
  exact ⟨Nat.le_log_of_pow_le (by decide) (by simpa only [pow_one] using hdiv_ge),
    Nat.log_lt_of_lt_pow (by omega) (Nat.div_lt_self (Nat.two_pow_pos b) (by omega)),
    (Nat.le_div_iff_mul_le (by omega)).mp (Nat.pow_log_le_self 2 (by omega)),
    (Nat.lt_mul_div_succ (2 ^ b) (by omega)).trans_le <|
      (Nat.mul_le_mul_left b
          (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 ^ b / b))).trans_eq <| by
        change b * 2 ^ (isaAddrBits b + 1) = 2 * (2 ^ isaAddrBits b * b)
        rw [pow_succ]
        ring,
    by omega⟩
/-- For `b ≥ 3`, `isaCircuit (isaAddrBits b) b` has fewer than `6 * 2 ^ b` binary `B₂` gates. -/
theorem isaCircuit_size_lt {b : ℕ} (hb : 3 ≤ b) :
    (isaCircuit (isaAddrBits b) b).size < 6 * 2 ^ b := by
  have ⟨_, _, hmb, _, _⟩ := isaParams_bounds hb
  rw [isaCircuit_size]
  zify [Nat.one_le_two_pow (n := isaAddrBits b), Nat.one_le_two_pow (n := b)]
  linarith
/-- For `b ≥ 3`, `isaCircuit (isaAddrBits b) b` has depth strictly less than `4 * b`. -/
theorem isaCircuit_depth_lt {b : ℕ} (hb : 3 ≤ b) :
    (isaCircuit (isaAddrBits b) b).depth < 4 * b := by
  linarith [isaCircuit_depth_le (isaAddrBits b) b, (isaParams_bounds hb).2.1]

end IndirectStorage

/-! ### Part 2: Arbitrary-depth fan-in-`ℓ` internal-oracle formulas -/

section OracleFormulaLB

private def unaryClose {n : ℕ} (S : Finset (BooleanFunction n)) : Finset (BooleanFunction n) :=
  image₂ (fun (u : Bool → Bool) g => u ∘ g) univ S
private theorem subset_unaryClose {n : ℕ} (S : Finset (BooleanFunction n)) : S ⊆ unaryClose S :=
  fun _ hg => mem_image₂_of_mem (mem_univ id) hg
private theorem unaryClose_mono_subset {n : ℕ} {S T : Finset (BooleanFunction n)}
    (h : S ⊆ unaryClose T) : unaryClose S ⊆ unaryClose T := fun _ hg => by
  obtain ⟨u, _, g', hg', rfl⟩ := mem_image₂.mp hg
  obtain ⟨v, _, g'', hg'', rfl⟩ := mem_image₂.mp (h hg')
  exact mem_image₂.mpr ⟨u ∘ v, mem_univ _, g'', hg'', rfl⟩
private theorem card_unaryClose_le_two_of_const {n : ℕ} {S : Finset (BooleanFunction n)}
    (h : ∀ g ∈ S, IsConst g) : #(unaryClose S) ≤ 2 :=
  (card_le_card (t := {fun _ => false, fun _ => true}) fun _ hg => by
    obtain ⟨u, -, g', hg', rfl⟩ := mem_image₂.mp hg
    obtain ⟨c, hc⟩ := isConst_iff_exists_forall_eq.mp (h g' hg')
    rw [show u ∘ g' = fun _ => u c from funext fun x => by simp [hc x]]
    cases u c <;> simp).trans card_le_two

private theorem unaryClose_subfunctions_le_of_fanInAtMost {σ : Signature} {n ℓ : ℕ}
    (I : Interpretation σ Bool) (F : Formula σ n) (hF : F.FanInAtMost ℓ) (Y : Finset (Fin n))
    (h1 : 1 ≤ F.leafSizeIn Y) :
    2 ^ ℓ * #(unaryClose (subfunctions (F.eval I) Y)) ≤ 2 ^ ((ℓ + 2) * F.leafSizeIn Y) := by
  classical
  have h4le (S : Finset (BooleanFunction n)) : #(unaryClose S) ≤ 4 * #S :=
    (card_image₂_le _ _ _).trans_eq (by rw [card_univ]; rfl)
  induction F with
  | input i =>
    have hi : i ∈ Y := by_contra fun hni => by simp [Formula.leafSizeIn_input, hni] at h1
    simpa only [Formula.leafSizeIn_input, hi, ↓reduceIte, mul_one, pow_add] using
      Nat.mul_le_mul_left (2 ^ ℓ) ((h4le _).trans <| (Nat.mul_le_mul_left 4 <| card_le_card
        (t := {fun x => x i}) fun _ hg => let ⟨_, hz⟩ := mem_subfunctions.mp hg
          mem_singleton.mpr (hz ▸ funext fun _ => by simp [hi])).trans (by simp))
  | gate op args ih =>
    obtain ⟨hop, hargs⟩ := hF
    let A := univ.filter fun j : Fin (σ.Arity op) => 1 ≤ (args j).leafSizeIn Y
    have hsum_leaf : (Formula.gate op args).leafSizeIn Y = ∑ j ∈ A, (args j).leafSizeIn Y := by
      rw [Formula.leafSizeIn_gate, ← sum_subset (subset_univ A) fun j _ hj => by
        simp only [A, mem_filter, mem_univ, true_and] at hj; omega]
    have hA_pos : 1 ≤ #A := card_pos.mpr (nonempty_of_ne_empty fun h0 => by
      rw [h0, sum_empty] at hsum_leaf
      omega)
    by_cases hA1 : #A = 1
    · obtain ⟨j₀, hj₀⟩ := card_eq_one.mp hA1
      rw [hsum_leaf, hj₀, sum_singleton] at h1 ⊢
      refine (Nat.mul_le_mul_left (2 ^ ℓ)
        (card_le_card (unaryClose_mono_subset fun _ hg => ?_))).trans (ih j₀ (hargs j₀) h1)
      obtain ⟨z, rfl⟩ := mem_subfunctions.mp hg
      refine mem_image₂.mpr
        ⟨fun b => I op fun j => if j = j₀ then b else (args j).eval I z, mem_univ _,
          _, mem_subfunctions.mpr ⟨z, rfl⟩, funext fun x => congrArg (I op) <| funext fun j => ?_⟩
      by_cases hj : j = j₀
      · simp [hj]
      · simpa only [hj, ↓reduceIte, Finset.piecewise_same] using
          (Formula.eval_piecewise_eq_of_leafSizeIn_eq_zero (Nat.eq_zero_of_not_pos fun hp =>
            hj (mem_singleton.mp (hj₀ ▸ mem_filter.mpr ⟨mem_univ j, hp⟩))) I x z z).symm
    · let fUn j := #(unaryClose (subfunctions ((args j).eval I) Y))
      have hle := card_subfunctions_le_of_summary ((Formula.gate op args).eval I) Y
        (fun z j => (⟨_, mem_subfunctions.mpr ⟨z, rfl⟩⟩ : subfunctions ((args j).eval I) Y))
        fun _ _ h => funext fun x => congrArg (I op) <| funext fun j =>
          congrFun (congrArg Subtype.val (congrFun h j)) x
      simp only [Fintype.card_pi, Fintype.card_coe] at hle
      rw [← prod_mul_prod_compl A, mul_comm] at hle
      calc 2 ^ ℓ * #(unaryClose (subfunctions ((Formula.gate op args).eval I) Y))
          ≤ 2 ^ (ℓ + 2 + #Aᶜ) * ∏ j ∈ A, fUn j :=
            (Nat.mul_le_mul_left _ ((h4le _).trans <| Nat.mul_le_mul_left 4 <| hle.trans <|
              Nat.mul_le_mul
                ((prod_le_prod (g := fun _ => 2) fun j hj =>
                  (card_le_card (subset_unaryClose _)).trans <|
                    card_unaryClose_le_two_of_const fun _ => isConst_of_mem_subfunctions (by
                      simp only [A, mem_compl, mem_filter, mem_univ, true_and] at hj
                      omega)).trans_eq
                  (by simp : ∏ _ ∈ Aᶜ, 2 = 2 ^ #Aᶜ))
                (prod_le_prod fun _ _ => card_le_card (subset_unaryClose _)))).trans_eq <| by
              rw [pow_add, pow_add]
              ring
        _ ≤ ∏ j ∈ A, (2 ^ ℓ * fUn j) :=
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
              (show ℓ + 2 + #Aᶜ ≤ ℓ * #A by
                have : #Aᶜ + #A = σ.Arity op := by simp [card_compl_add_card]
                have := Nat.mul_le_mul_left ℓ (show 2 ≤ #A by omega)
                omega))).trans_eq
              (by rw [prod_mul_distrib, prod_const, ← pow_mul])
        _ ≤ 2 ^ ((ℓ + 2) * (Formula.gate op args).leafSizeIn Y) :=
            (Finset.prod_le_prod fun j hj => ih j (hargs j) (mem_filter.mp hj).2).trans_eq
              (by rw [prod_pow_eq_pow_sum, ← mul_sum, hsum_leaf])

/-- **Oracle-formula Nečiporuk lemma**: for any signature `σ`, interpretation `I`, and formula `F`
of fan-in at most `ℓ`, `#(subfunctions (F.eval I) Y) ≤ 2` if `F.leafSizeIn Y = 0`, and
`2 ^ ℓ * #(subfunctions (F.eval I) Y) ≤ 2 ^ ((ℓ + 2) * F.leafSizeIn Y)` if `1 ≤ F.leafSizeIn Y`. -/
theorem card_subfunctions_le_of_fanInAtMost {σ : Signature} {n ℓ : ℕ}
    (I : Interpretation σ Bool) (F : Formula σ n) (hF : F.FanInAtMost ℓ) (Y : Finset (Fin n)) :
    (F.leafSizeIn Y = 0 → #(subfunctions (F.eval I) Y) ≤ 2) ∧
    (1 ≤ F.leafSizeIn Y →
      2 ^ ℓ * #(subfunctions (F.eval I) Y) ≤ 2 ^ ((ℓ + 2) * F.leafSizeIn Y)) :=
  have hle := card_le_card (subset_unaryClose (subfunctions (F.eval I) Y))
  ⟨fun h0 => hle.trans (card_unaryClose_le_two_of_const fun _ => isConst_of_mem_subfunctions h0),
   fun h1 => (Nat.mul_le_mul_left _ hle).trans
     (unaryClose_subfunctions_le_of_fanInAtMost I F hF Y h1)⟩

/-- **Exact `ℕ` formula leaf-size lower bound for `ISA_{a,b}`** (and `¬ISA_{a,b}`):
`m * (T + ℓ) ≤ (ℓ + 2) * F.leafSize`. -/
theorem indirectStorage_formula_leafSize_lower_bound {σ : Signature} {b ℓ : ℕ} (hb : 3 ≤ b)
    {I : Interpretation σ Bool} {F : Formula σ (isaInputLen (isaAddrBits b) b)}
    (hComp : F.Computes I (indirectStorage (isaAddrBits b) b) ∨
      F.Computes I (fun x => !indirectStorage (isaAddrBits b) b x))
    (hF : F.FanInAtMost ℓ) :
    2 ^ isaAddrBits b * (2 ^ b + ℓ) ≤ (ℓ + 2) * F.leafSize := by
  let a := isaAddrBits b
  have hblk (i : Fin (2 ^ a)) : 2 ^ b + ℓ ≤ (ℓ + 2) * F.leafSizeIn (isaBlock a b i) := by
    have ⟨h0, hpos⟩ := card_subfunctions_le_of_fanInAtMost I F hF (isaBlock a b i)
    rw [card_subfunctions_isa_of_eq_or_not hComp i] at h0 hpos
    rcases Nat.eq_zero_or_pos (F.leafSizeIn (isaBlock a b i)) with he | hp
    · linarith [h0 he, (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide)
        ((by decide : 2 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hb)))]
    · exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        (pow_add 2 _ _ ▸ mul_comm (2 ^ ℓ) _ ▸ hpos hp)
  exact ((show 2 ^ a * (2 ^ b + ℓ) = ∑ _ : Fin (2 ^ a), (2 ^ b + ℓ) by simp).trans_le <|
    (sum_le_sum fun i _ => hblk i).trans_eq (mul_sum _ _ _).symm).trans
    (Nat.mul_le_mul_left _ (F.sum_leafSizeIn_le_leafSize (pairwiseDisjoint_isaBlock a b)))

/-- Real-division form: `F.leafSize ≥ m * (T + ℓ) / (ℓ + 2)`. -/
theorem indirectStorage_formula_leafSize_lower_bound_real {σ : Signature} {b ℓ : ℕ} (hb : 3 ≤ b)
    {I : Interpretation σ Bool} {F : Formula σ (isaInputLen (isaAddrBits b) b)}
    (hComp : F.Computes I (indirectStorage (isaAddrBits b) b) ∨
      F.Computes I (fun x => !indirectStorage (isaAddrBits b) b x))
    (hF : F.FanInAtMost ℓ) :
    ((2 ^ isaAddrBits b : ℕ) * ((2 ^ b : ℕ) + (ℓ : ℝ))) / ((ℓ : ℝ) + 2) ≤ (F.leafSize : ℝ) := by
  have hnat : ((2 ^ isaAddrBits b * (2 ^ b + ℓ) : ℕ) : ℝ) ≤ (((ℓ + 2) * F.leafSize : ℕ) : ℝ) :=
    Nat.cast_le.mpr (indirectStorage_formula_leafSize_lower_bound hb hComp hF)
  rw [div_le_iff₀ (by positivity)]
  push_cast at hnat ⊢
  linarith

/-- Every `OracleFormula n` with `F.maxQueryArity ≤ ℓ` (`ℓ ≥ 2`) satisfies `F.FanInAtMost ℓ`. -/
theorem OracleFormula.fanInAtMost_of_maxQueryArity_le {n ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (F : OracleFormula n) (hArity : F.maxQueryArity ≤ ℓ) : F.FanInAtMost ℓ := by
  induction F with
  | input _ => trivial
  | gate op args ih =>
    simp only [OracleFormula.maxQueryArity_gate, max_le_iff, Finset.sup_le_iff] at hArity
    refine ⟨?_, fun j => ih j (hArity.2 j (mem_univ j))⟩
    cases op with
    | base bop => cases bop <;> simp only [OracleOp.arity] <;> omega
    | query _ => exact hArity.1

/-- Instantiation to `OracleFormula`: max query arity `≤ ℓ` (`ℓ ≥ 2`) forces
`m * (T + ℓ) ≤ (ℓ + 2) * F.leafSize` on `ISA_{a,b}`. -/
theorem indirectStorage_oracleFormula_leafSize_lower_bound {b ℓ : ℕ} (hb : 3 ≤ b) (hℓ : 2 ≤ ℓ)
    {O : Language Bool} {F : OracleFormula (isaInputLen (isaAddrBits b) b)}
    (hComp : F.Computes (oracleInterpretation O) (indirectStorage (isaAddrBits b) b) ∨
      F.Computes (oracleInterpretation O) (fun x => !indirectStorage (isaAddrBits b) b x))
    (hArity : F.maxQueryArity ≤ ℓ) :
    2 ^ isaAddrBits b * (2 ^ b + ℓ) ≤ (ℓ + 2) * F.leafSize :=
  indirectStorage_formula_leafSize_lower_bound hb hComp
    (OracleFormula.fanInAtMost_of_maxQueryArity_le hℓ F hArity)

end OracleFormulaLB

/-! ### Part 3: Local coordinate oracle gates & adaptive oracle branching programs (`ℓ ≥ 1`) -/

section OracleBPLB

/-- An arbitrary Boolean oracle gate depending on at most `ℓ` coordinates of `BitString n`. -/
structure LocalOracleQuery (n ℓ : ℕ) where
  /-- Coordinates read by the oracle gate. -/
  support : Finset (Fin n)
  /-- Fan-in bound `#support ≤ ℓ`. -/
  card_support_le : #support ≤ ℓ
  /-- Semantic Boolean function computed by the gate. -/
  eval : BitString n → Bool
  /-- Dependency restriction to `support`. -/
  dependsOn : DependsOn eval (support : Set (Fin n))

theorem LocalOracleQuery.eval_piecewise_eq_of_disjoint {n ℓ : ℕ} (q : LocalOracleQuery n ℓ)
    {B : Finset (Fin n)} (hdisj : Disjoint q.support B) (x z : BitString n) :
    q.eval (B.piecewise x z) = q.eval z :=
  q.dependsOn fun _ hi => Finset.piecewise_eq_of_notMem B x z (Finset.disjoint_left.mp hdisj hi)

theorem LocalOracleQuery.eval_piecewise_congr {n ℓ : ℕ} (q : LocalOracleQuery n ℓ)
    (B : Finset (Fin n)) {z₁ z₂ : BitString n}
    (hz : ∀ i ∈ q.support \ B, z₁ i = z₂ i) (x : BitString n) :
    q.eval (B.piecewise x z₁) = q.eval (B.piecewise x z₂) :=
  q.dependsOn fun i hi => by
    by_cases hB : i ∈ B
    · rw [Finset.piecewise_eq_of_mem _ _ _ hB, Finset.piecewise_eq_of_mem _ _ _ hB]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hB, Finset.piecewise_eq_of_notMem _ _ _ hB]
      exact hz i (mem_sdiff.mpr ⟨hi, hB⟩)

/-- An arbitrary-depth adaptive deterministic branching program whose internal nodes query arbitrary
Boolean functions of at most `ℓ` coordinates. -/
abbrev OracleBP (n ℓ : ℕ) : Type := BranchingProgram (LocalOracleQuery n ℓ) Bool

namespace OracleBP

/-- Evaluate an oracle branching program on `x : BitString n`. -/
def eval {n ℓ : ℕ} (P : OracleBP n ℓ) (x : BitString n) : Bool :=
  BranchingProgram.eval P (fun q => q.eval x)
/-- Step action at node `v` inside a topological node sequence `N`. -/
def stepAt {n ℓ : ℕ} :
    {k : ℕ} → BranchingProgram.Nodes (LocalOracleQuery n ℓ) Bool k → Fin k →
      BranchingProgram.Step (LocalOracleQuery n ℓ) Bool (Fin k)
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases
      (match step with
        | .sink b => .sink b | .branch q next => .branch q fun a => (next a).castSucc)
      (fun u => match stepAt P u with
        | .sink b => .sink b | .branch q next => .branch q fun a => (next a).castSucc) v
private theorem stepAt_lt {n ℓ : ℕ} :
    ∀ {k : ℕ} (P : BranchingProgram.Nodes (LocalOracleQuery n ℓ) Bool k) (v : Fin k)
      {q : LocalOracleQuery n ℓ} {next : Bool → Fin k},
      stepAt P v = .branch q next → ∀ a, (next a).val < v.val
  | _, .empty, v, _, _, _, _ => v.elim0
  | _, .node P step, v, _, _, hv, a => by
    induction v using Fin.lastCases with
    | last =>
      cases step <;> simp only [stepAt, Fin.lastCases_last] at hv <;> cases hv
      exact (‹Bool → Fin _› a).isLt
    | cast u =>
      simp only [stepAt, Fin.lastCases_castSucc] at hv
      cases hpu : stepAt P u <;> rw [hpu] at hv <;> cases hv
      exact stepAt_lt P u hpu a
private theorem eval_eq_of_stepAt {n ℓ : ℕ} (x : BitString n) :
    ∀ {k : ℕ} (P : BranchingProgram.Nodes (LocalOracleQuery n ℓ) Bool k) (v : Fin k),
      P.eval (fun q => q.eval x) v = match stepAt P v with
        | .sink b => b
        | .branch q next => P.eval (fun q => q.eval x) (next (q.eval x))
  | _, .empty, v => v.elim0
  | _, .node P step, v => by
    induction v using Fin.lastCases with
    | last => cases step <;> simp [stepAt, BranchingProgram.Nodes.eval_node_last_sink,
        BranchingProgram.Nodes.eval_node_last_branch, BranchingProgram.Nodes.eval_node_castSucc]
    | cast u => cases hpu : stepAt P u <;> simp [stepAt, hpu, eval_eq_of_stepAt x P u,
        BranchingProgram.Nodes.eval_node_castSucc]

/-- Internal (non-sink query) nodes of an oracle branching program. -/
def internalNodes {n ℓ : ℕ} (P : OracleBP n ℓ) : Finset (Fin P.size) :=
  univ.filter fun v =>
    (match stepAt P.nodes v with | .sink _ => false | .branch _ _ => true) = true
/-- Number of internal query nodes of `P`. -/
def internalNodeCount {n ℓ : ℕ} (P : OracleBP n ℓ) : ℕ := #(P.internalNodes)
/-- `P.internalNodeCount ≤ P.size`. -/
theorem internalNodeCount_le_size {n ℓ : ℕ} (P : OracleBP n ℓ) : P.internalNodeCount ≤ P.size :=
  (card_le_univ _).trans_eq (Fintype.card_fin P.size)
/-- The internal nodes of `P` whose oracle query intersects variable block `B`. -/
def activeNodesIn {n ℓ : ℕ} (P : OracleBP n ℓ) (B : Finset (Fin n)) : Finset (Fin P.size) :=
  univ.filter fun v =>
    (match stepAt P.nodes v with
      | .sink _ => false | .branch q _ => decide (q.support ∩ B).Nonempty) = true

private theorem double_count_disjoint_inter {n ℓ : ℕ} {α ι : Type*}
    (s : Finset ι) {B : ι → Finset (Fin n)} (hB : (s : Set ι).PairwiseDisjoint B)
    (q : α → LocalOracleQuery n ℓ) (w : α → ℕ) (S : Finset α) :
    ∑ i ∈ s, ∑ a ∈ S.filter (fun a => ((q a).support ∩ B i).Nonempty), w a ≤
      ℓ * ∑ a ∈ S, w a := by
  classical
  calc ∑ i ∈ s, ∑ a ∈ S.filter (fun a => ((q a).support ∩ B i).Nonempty), w a
      = ∑ a ∈ S, #(s.filter fun i => ((q a).support ∩ B i).Nonempty) * w a := by
        simp only [Finset.sum_filter, Finset.card_filter, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by split_ifs <;> simp
    _ ≤ ℓ * ∑ a ∈ S, w a := by
        rw [mul_sum]
        exact sum_le_sum fun a _ => Nat.mul_le_mul_right (w a) <|
          ((Fintype.card_coe _).symm.trans_le <| (Fintype.card_le_of_injective
            (fun i : s.filter (fun i => ((q a).support ∩ B i).Nonempty) =>
              (⟨(mem_filter.mp i.property).2.choose,
                (mem_inter.mp (mem_filter.mp i.property).2.choose_spec).1⟩ : (q a).support))
            fun i₁ i₂ heq => Subtype.ext <| by_contra fun hne =>
              Finset.disjoint_left.mp
                (hB (mem_filter.mp i₁.property).1 (mem_filter.mp i₂.property).1 hne)
                (mem_inter.mp (mem_filter.mp i₁.property).2.choose_spec).2
                ((show (mem_filter.mp i₁.property).2.choose =
                      (mem_filter.mp i₂.property).2.choose from congrArg Subtype.val heq) ▸
                  (mem_inter.mp (mem_filter.mp i₂.property).2.choose_spec).2)).trans_eq
            (Fintype.card_coe _)).trans (q a).card_support_le

/-- Double-counting active oracle nodes across pairwise disjoint variable blocks. -/
theorem sum_card_activeNodesIn_le {n ℓ : ℕ} {ι : Type*} {s : Finset ι}
    {B : ι → Finset (Fin n)} (hB : (s : Set ι).PairwiseDisjoint B) (P : OracleBP n ℓ) :
    ∑ i ∈ s, #(P.activeNodesIn (B i)) ≤ ℓ * P.internalNodeCount := by
  classical
  let nodeQ v : LocalOracleQuery n ℓ :=
    match stepAt P.nodes v with
    | .sink _ => ⟨∅, by simp, fun _ => false, fun _ _ _ => rfl⟩ | .branch q _ => q
  simpa only [internalNodeCount, card_eq_sum_ones] using
    (sum_congr rfl fun i _ => sum_congr (Finset.ext fun v => by
        simp only [activeNodesIn, internalNodes, nodeQ, mem_filter, mem_univ, true_and]
        cases stepAt P.nodes v <;> simp) fun _ _ => rfl).trans_le
    (double_count_disjoint_inter s hB nodeQ (fun _ => 1) P.internalNodes)

private def followOutside {n ℓ : ℕ} (P : OracleBP n ℓ) (B : Finset (Fin n)) (z : BitString n)
    (v : Fin P.size) : Bool ⊕ {u : Fin P.size // u ∈ P.activeNodesIn B} :=
  match h : stepAt P.nodes v with
  | .sink b => .inl b
  | .branch q next =>
    if hq : (q.support ∩ B).Nonempty then
      .inr ⟨v, mem_filter.mpr ⟨mem_univ v, by rw [h]; exact decide_eq_true hq⟩⟩
    else
      have _ : (next (q.eval z)).val < v.val := stepAt_lt P.nodes v h (q.eval z)
      followOutside P B z (next (q.eval z))
termination_by v.val
private theorem eval_eq_of_followOutside {n ℓ : ℕ} (P : OracleBP n ℓ) (B : Finset (Fin n))
    (x z : BitString n) (v : Fin P.size) :
    match followOutside P B z v with
    | .inl b => P.nodes.eval (fun q => q.eval (B.piecewise x z)) v = b
    | .inr u => u.val.val ≤ v.val ∧
        P.nodes.eval (fun q => q.eval (B.piecewise x z)) v =
          P.nodes.eval (fun q => q.eval (B.piecewise x z)) u.val := by
  fun_induction followOutside P B z v with
  | case1 v b hb => simpa only [hb] using eval_eq_of_stepAt (B.piecewise x z) P.nodes v
  | case2 => exact ⟨le_rfl, rfl⟩
  | case3 v q next hb hq hlt ih =>
    have hstep := eval_eq_of_stepAt (B.piecewise x z) P.nodes v
    simp only [hb, q.eval_piecewise_eq_of_disjoint
      (Finset.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hq)) x z] at hstep
    cases hfo : followOutside P B z (next (q.eval z)) with
    | inl _ => simp_all
    | inr _ => simp_all; omega
private def outsideSupport {n ℓ : ℕ} (P : OracleBP n ℓ) (B : Finset (Fin n)) (v : Fin P.size) :
    Finset (Fin n) :=
  match stepAt P.nodes v with | .sink _ => ∅ | .branch q _ => q.support \ B
private theorem card_outsideSupport_le {n ℓ : ℕ} (P : OracleBP n ℓ) (B : Finset (Fin n))
    {v : Fin P.size} (hv : v ∈ P.activeNodesIn B) : #(outsideSupport P B v) ≤ ℓ - 1 := by
  have hv' := (mem_filter.mp hv).2
  cases hs : stepAt P.nodes v with
  | sink _ => simp [hs] at hv'
  | branch q _ =>
    simp only [outsideSupport, hs]
    exact Nat.le_sub_of_add_le <| by
      linarith [card_pos.mpr (of_decide_eq_true (by rwa [hs] at hv')),
        card_sdiff_add_card_inter q.support B, q.card_support_le]

/-- **Oracle branching-program Nečiporuk lemma**: on any block `B` intersected by
`S_B = #(P.activeNodesIn B)` nodes of `P : OracleBP n ℓ`,
`#(subfunctions P.eval B) ≤ 2 ^ ((ℓ - 1) * S_B) * (S_B + 2) ^ (2 * S_B + 1)`. -/
theorem card_subfunctions_le {n ℓ : ℕ} (P : OracleBP n ℓ) (B : Finset (Fin n)) :
    #(subfunctions P.eval B) ≤
      2 ^ ((ℓ - 1) * #(P.activeNodesIn B)) *
        (#(P.activeNodesIn B) + 2) ^ (2 * #(P.activeNodesIn B) + 1) := by
  classical
  let V := {u : Fin P.size // u ∈ P.activeNodesIn B}
  have hle := card_subfunctions_le_of_summary P.eval B
    (fun z => (followOutside P B z P.start,
      fun (v : V) (b : Bool) => match stepAt P.nodes v.val with
        | .sink c => (Sum.inl c : Bool ⊕ V) | .branch _ next => followOutside P B z (next b),
      fun (v : V) (i : outsideSupport P B v.val) => z i.val))
    fun z₁ z₂ hsum => funext fun x => by
      simp only [Prod.mk.injEq] at hsum
      have hfo (w : Fin P.size) (heq : followOutside P B z₁ w = followOutside P B z₂ w)
          (hact : ∀ u : V, u.val.val ≤ w.val →
            P.nodes.eval (fun q => q.eval (B.piecewise x z₁)) u.val =
              P.nodes.eval (fun q => q.eval (B.piecewise x z₂)) u.val) :
          P.nodes.eval (fun q => q.eval (B.piecewise x z₁)) w =
            P.nodes.eval (fun q => q.eval (B.piecewise x z₂)) w := by
        have h1 := eval_eq_of_followOutside P B x z₁ w
        have h2 := eval_eq_of_followOutside P B x z₂ w
        rw [← heq] at h2
        clear heq
        cases hr : followOutside P B z₁ w <;> simp_all
      have hnodes (v : V) : P.nodes.eval (fun q => q.eval (B.piecewise x z₁)) v.val =
          P.nodes.eval (fun q => q.eval (B.piecewise x z₂)) v.val := by
        induction hn : v.val.val using Nat.strong_induction_on generalizing v with
        | ind k ih =>
          cases hstep : stepAt P.nodes v.val with
          | sink _ => exact absurd (mem_filter.mp v.property).2 (by simp [hstep])
          | branch q next =>
            rw [eval_eq_of_stepAt (B.piecewise x z₁), eval_eq_of_stepAt (B.piecewise x z₂)]
            simp only [hstep, q.eval_piecewise_congr B (fun i hi =>
              congrFun (congrFun hsum.2.2 v) ⟨i, by simp only [outsideSupport, hstep]; exact hi⟩) x]
            exact hfo (next (q.eval (B.piecewise x z₂)))
              (by simpa only [hstep] using
                congrFun (congrFun hsum.2.1 v) (q.eval (B.piecewise x z₂)))
              fun u hu => ih u.val.val
                (hn ▸ lt_of_le_of_lt hu (stepAt_lt P.nodes v.val hstep _)) u rfl
      exact hfo P.start hsum.1 fun u _ => hnodes u
  refine hle.trans ?_
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_pi, V]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ <|
    (Finset.prod_le_prod (g := fun _ => 2 ^ (ℓ - 1)) fun v _ =>
      Nat.pow_le_pow_right (by decide) (card_outsideSupport_le P B v.property)).trans_eq
      (by rw [prod_const, card_univ, Fintype.card_coe, ← pow_mul]))).trans_eq ?_
  rw [← pow_mul, pow_succ', Nat.add_comm 2]
  ring

/-- General numeric oracle-BP node lower bound: if `1 ≤ ℓ`, `2 ≤ T`, and
`2 ^ T ≤ #(subfunctions P.eval (B i))` on pairwise disjoint blocks `B i`, then
`#s * T / (ℓ * (ℓ + 6 * Real.logb 2 T)) ≤ P.internalNodeCount`. -/
theorem internalNodeCount_lower_bound_of_pow_le {n ℓ T : ℕ} (hℓ : 1 ≤ ℓ) (hT : 2 ≤ T)
    (P : OracleBP n ℓ) {ι : Type*} {s : Finset ι} {B : ι → Finset (Fin n)}
    (hB : (s : Set ι).PairwiseDisjoint B)
    (hsub : ∀ i ∈ s, 2 ^ T ≤ #(subfunctions P.eval (B i))) :
    ((#s : ℝ) * (T : ℝ)) / ((ℓ : ℝ) * ((ℓ : ℝ) + 6 * Real.logb 2 (T : ℝ))) ≤
      (P.internalNodeCount : ℝ) := by
  have hlogT : (1 : ℝ) ≤ Real.logb 2 (T : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one]
    exact_mod_cast hT
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hblk i (hi : i ∈ s) :
      (T : ℝ) ≤ ((ℓ : ℝ) + 6 * Real.logb 2 (T : ℝ)) * #(P.activeNodesIn (B i)) := by
    set S := #(P.activeNodesIn (B i))
    have hbd := (hsub i hi).trans (P.card_subfunctions_le (B i))
    have hS_pos : 1 ≤ S := by_contra fun h0 => by
      have : 4 ≤ 2 ^ T := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hT)
      simp only [show #(P.activeNodesIn (B i)) = 0 by omega, mul_zero, pow_zero, zero_add,
        pow_one, one_mul] at hbd; omega
    by_cases hST : T ≤ S
    · have : (T : ℝ) ≤ S := by exact_mod_cast hST
      nlinarith
    · have hpow_le : (2 : ℝ) ^ T ≤ (2 : ℝ) ^ ((ℓ - 1) * S) * ((T : ℝ) ^ 2) ^ (3 * S) := by
        exact_mod_cast hbd.trans <| Nat.mul_le_mul_left _ <|
          (Nat.pow_le_pow_left (by nlinarith) _).trans
            (Nat.pow_le_pow_right (by nlinarith) (by omega))
      have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hpow_le
      rw [Real.logb_pow, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
        Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two] at hlog
      push_cast at hlog
      nlinarith [show ((ℓ - 1 : ℕ) : ℝ) ≤ ℓ from by exact_mod_cast Nat.sub_le ℓ 1]
  rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
  have hsum : (#s : ℝ) * T ≤
      (ℓ + 6 * Real.logb 2 T) * ((∑ i ∈ s, #(P.activeNodesIn (B i)) : ℕ) : ℝ) := by
    rw [Nat.cast_sum, mul_sum]
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hblk
  have htot : ((∑ i ∈ s, #(P.activeNodesIn (B i)) : ℕ) : ℝ) ≤ ℓ * P.internalNodeCount := by
    exact_mod_cast P.sum_card_activeNodesIn_le hB
  nlinarith

end OracleBP

/-- **Adaptive oracle-BP node lower bound for `ISA_{a,b}`** (and `¬ISA_{a,b}`), real form:
`m * T / (ℓ * (ℓ + 6 * log₂ T)) ≤ P.internalNodeCount`. -/
theorem indirectStorage_oracleBP_node_lower_bound_real {b ℓ : ℕ} (hb : 3 ≤ b) (hℓ : 1 ≤ ℓ)
    (P : OracleBP (isaInputLen (isaAddrBits b) b) ℓ)
    (hComp : (∀ x, P.eval x = indirectStorage (isaAddrBits b) b x) ∨
      (∀ x, P.eval x = !indirectStorage (isaAddrBits b) b x)) :
    ((2 ^ isaAddrBits b : ℕ) * (2 ^ b : ℕ) : ℝ) /
        ((ℓ : ℝ) * ((ℓ : ℝ) + 6 * Real.logb 2 ((2 ^ b : ℕ) : ℝ))) ≤
      (P.internalNodeCount : ℝ) := by
  let a := isaAddrBits b
  simpa only [card_univ, Fintype.card_fin] using
    P.internalNodeCount_lower_bound_of_pow_le hℓ
      ((by decide : 2 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) hb))
      (pairwiseDisjoint_isaBlock a b)
      fun i _ => (card_subfunctions_isa_of_eq_or_not hComp i).symm.le

/-- **Exact `ℕ` adaptive oracle-BP node lower bound for `ISA_{a,b}`**:
`m * T ≤ ℓ * (ℓ + 6 * b) * P.internalNodeCount`. -/
theorem indirectStorage_oracleBP_node_lower_bound {b ℓ : ℕ} (hb : 3 ≤ b) (hℓ : 1 ≤ ℓ)
    (P : OracleBP (isaInputLen (isaAddrBits b) b) ℓ)
    (hComp : (∀ x, P.eval x = indirectStorage (isaAddrBits b) b x) ∨
      (∀ x, P.eval x = !indirectStorage (isaAddrBits b) b x)) :
    2 ^ isaAddrBits b * 2 ^ b ≤ ℓ * (ℓ + 6 * b) * P.internalNodeCount := by
  have hr := indirectStorage_oracleBP_node_lower_bound_real hb hℓ P hComp
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
    mul_one] at hr
  rw [div_le_iff₀ (by positivity)] at hr
  exact_mod_cast (by push_cast at hr ⊢; linarith :
    ((2 ^ isaAddrBits b * 2 ^ b : ℕ) : ℝ) ≤ ((ℓ * (ℓ + 6 * b) * P.internalNodeCount : ℕ) : ℝ))

end OracleBPLB

/-! ### Part 4: Unbounded-weight depth-2 threshold circuits over coordinate oracle gates -/

section TC02OracleLB

/-- Unbounded-weight depth-2 threshold circuit over fan-in-`≤ ℓ` coordinate oracle gates
(`TC⁰₂ ∘ O_ℓ^coord`), allowing direct skip wires from bottom oracle gates to the top gate. -/
structure DepthTwoThresholdOracleCircuit (n ℓ : ℕ) where
  /-- Number of bottom fan-in-`≤ ℓ` oracle gates. -/
  numOracles : ℕ
  /-- Bottom coordinate oracle gates. -/
  oracles : Fin numOracles → LocalOracleQuery n ℓ
  /-- Number of middle threshold gates. -/
  numMiddle : ℕ
  /-- Middle-layer real weights. -/
  midWeight : Fin numMiddle → Fin numOracles → ℝ
  /-- Middle-layer real thresholds. -/
  midThreshold : Fin numMiddle → ℝ
  /-- Top-gate weights on middle gates. -/
  topMidWeight : Fin numMiddle → ℝ
  /-- Top-gate direct skip weights on bottom oracle gates. -/
  topSkipWeight : Fin numOracles → ℝ
  /-- Top-gate real threshold. -/
  topThreshold : ℝ

namespace DepthTwoThresholdOracleCircuit

/-- Value of middle threshold gate `j` on `x`, via `WeightedThreshold.ltfEval`. -/
noncomputable def evalMiddle {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ)
    (j : Fin C.numMiddle) (x : BitString n) : Bool :=
  ltfEval (C.midWeight j) (C.midThreshold j) (fun a => (C.oracles a).eval x)
/-- Output of `C` on `x`, via `WeightedThreshold.ltfEval`. -/
noncomputable def eval {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ)
    (x : BitString n) : Bool :=
  ltfEval (Sum.elim C.topMidWeight C.topSkipWeight) C.topThreshold
    (Sum.elim (fun j => C.evalMiddle j x) (fun a => (C.oracles a).eval x))
/-- Number of nonzero outgoing wires leaving bottom oracle gate `a`. -/
noncomputable def outWireCount {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ)
    (a : Fin C.numOracles) : ℕ :=
  #{j : Fin C.numMiddle | C.midWeight j a ≠ 0} + if C.topSkipWeight a ≠ 0 then 1 else 0
/-- Total number of wires leaving the bottom oracle layer. -/
noncomputable def bottomWireCount {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ) : ℕ :=
  ∑ a : Fin C.numOracles, C.outWireCount a
/-- Bottom oracle gates intersecting block `B` that carry at least one outgoing wire. -/
noncomputable def activeOraclesIn {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ)
    (B : Finset (Fin n)) : Finset (Fin C.numOracles) :=
  univ.filter fun a => ((C.oracles a).support ∩ B).Nonempty ∧ 1 ≤ C.outWireCount a
/-- Middle threshold gates receiving a nonzero wire from an active oracle gate on `B`. -/
noncomputable def activeMiddleIn {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ)
    (B : Finset (Fin n)) : Finset (Fin C.numMiddle) :=
  univ.filter fun j => ∃ a ∈ C.activeOraclesIn B, C.midWeight j a ≠ 0
/-- Total outgoing wires from bottom oracle gates intersecting `B`. -/
noncomputable def activeBottomWireCount {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ)
    (B : Finset (Fin n)) : ℕ :=
  ∑ a ∈ C.activeOraclesIn B, C.outWireCount a

private theorem card_activeOraclesIn_le {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ)
    (B : Finset (Fin n)) : #(C.activeOraclesIn B) ≤ C.activeBottomWireCount B :=
  (card_eq_sum_ones _).trans_le (sum_le_sum fun _ ha => (mem_filter.mp ha).2.2)
private theorem card_activeMiddleIn_le {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ)
    (B : Finset (Fin n)) : #(C.activeMiddleIn B) ≤ C.activeBottomWireCount B := by
  classical
  exact (card_le_card
    (t := (C.activeOraclesIn B).biUnion fun a => univ.filter fun j => C.midWeight j a ≠ 0)
    fun j hj => (mem_filter.mp hj).2.elim fun a ⟨ha, hne⟩ =>
      mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨mem_univ j, hne⟩⟩).trans
    (card_biUnion_le.trans (sum_le_sum fun _ _ => Nat.le_add_right _ _))

/-- Double-counting active bottom-layer wires across pairwise disjoint blocks. -/
theorem sum_activeBottomWireCount_le {n ℓ : ℕ} {ι : Type*} {s : Finset ι}
    {B : ι → Finset (Fin n)} (hB : (s : Set ι).PairwiseDisjoint B)
    (C : DepthTwoThresholdOracleCircuit n ℓ) :
    ∑ i ∈ s, C.activeBottomWireCount (B i) ≤ ℓ * C.bottomWireCount := by
  classical
  let nonEmpty := univ.filter fun a : Fin C.numOracles => 1 ≤ C.outWireCount a
  exact (sum_congr rfl fun i _ => sum_congr (Finset.ext fun a => by
      simp only [activeOraclesIn, nonEmpty, mem_filter, mem_univ, true_and]
      tauto) fun _ _ => rfl).trans_le <|
    (OracleBP.double_count_disjoint_inter s hB C.oracles C.outWireCount nonEmpty).trans
      (Nat.mul_le_mul_left ℓ (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _))

private noncomputable def encodeThreshold {α : Type*} [Fintype α] (Φ : α → ℝ) (c : ℝ) : Option α :=
  let S := univ.filter fun u => c ≤ Φ u
  if h : S.Nonempty then some (Finset.exists_min_image S Φ h).choose else none
private noncomputable def decodeThreshold {α : Type*} (Φ : α → ℝ) : Option α → α → Bool
  | none, _ => false | some u₀, u => decide (Φ u₀ ≤ Φ u)
private theorem decodeThreshold_encodeThreshold {α : Type*} [Fintype α] (Φ : α → ℝ) (c : ℝ)
    (u : α) : decodeThreshold Φ (encodeThreshold Φ c) u = decide (c ≤ Φ u) := by
  classical
  dsimp only [encodeThreshold]
  split_ifs with h
  · have hsp := (Finset.exists_min_image _ Φ h).choose_spec
    exact decide_eq_decide.mpr ⟨fun hle => (mem_filter.mp hsp.1).2.trans hle,
      fun hc => hsp.2 u (mem_filter.mpr ⟨mem_univ u, hc⟩)⟩
  · exact (decide_eq_false fun hc => h ⟨u, mem_filter.mpr ⟨mem_univ u, hc⟩⟩).symm
private theorem oracle_disjoint_of_notMem_active {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ)
    (B : Finset (Fin n)) {a : Fin C.numOracles} (ha : a ∉ C.activeOraclesIn B)
    (hout : 1 ≤ C.outWireCount a) : Disjoint (C.oracles a).support B :=
  Finset.disjoint_iff_inter_eq_empty.mpr <| by_contra fun hne =>
    ha (mem_filter.mpr ⟨mem_univ a, Finset.ne_empty_iff_nonempty.mp hne, hout⟩)
private theorem midWeight_eval_eq_of_notMem_active {n ℓ : ℕ}
    (C : DepthTwoThresholdOracleCircuit n ℓ) (B : Finset (Fin n)) (j : Fin C.numMiddle)
    {a : Fin C.numOracles} (ha : a ∉ C.activeOraclesIn B) (x z : BitString n) :
    C.midWeight j a * ((C.oracles a).eval (B.piecewise x z)).toNat =
      C.midWeight j a * ((C.oracles a).eval z).toNat :=
  if hw : C.midWeight j a = 0 then by simp [hw]
  else by rw [(C.oracles a).eval_piecewise_eq_of_disjoint (C.oracle_disjoint_of_notMem_active B ha
    ((card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hw⟩⟩).trans_le (Nat.le_add_right _ _)))]
private theorem evalMiddle_eq_of_notMem_active {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ)
    (B : Finset (Fin n)) {j : Fin C.numMiddle} (hj : j ∉ C.activeMiddleIn B)
    (x z : BitString n) : C.evalMiddle j (B.piecewise x z) = C.evalMiddle j z :=
  congrArg (decide <| C.midThreshold j ≤ ·) <| sum_congr rfl fun a _ =>
    if hw : C.midWeight j a = 0 then by simp [hw]
    else C.midWeight_eval_eq_of_notMem_active B j
      (fun ha => hj (mem_filter.mpr ⟨mem_univ j, a, ha, hw⟩)) x z
private theorem topSkip_eq_of_notMem_active {n ℓ : ℕ} (C : DepthTwoThresholdOracleCircuit n ℓ)
    (B : Finset (Fin n)) {a : Fin C.numOracles} (ha : a ∉ C.activeOraclesIn B)
    (x z : BitString n) :
    C.topSkipWeight a * ((C.oracles a).eval (B.piecewise x z)).toNat =
      C.topSkipWeight a * ((C.oracles a).eval z).toNat :=
  if hw : C.topSkipWeight a = 0 then by simp [hw]
  else by rw [(C.oracles a).eval_piecewise_eq_of_disjoint
    (C.oracle_disjoint_of_notMem_active B ha (by simp [outWireCount, hw]))]

/-- **Unbounded-weight `TC⁰₂ ∘ O_ℓ^coord` Nečiporuk lemma**: for `ℓ ≥ 1` and any block `B`,
`#(subfunctions C.eval B) ≤ 2 ^ ((ℓ + #B) * C.activeBottomWireCount B + #B + 1)`. -/
theorem card_subfunctions_le {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (C : DepthTwoThresholdOracleCircuit n ℓ)
    (B : Finset (Fin n)) :
    #(subfunctions C.eval B) ≤ 2 ^ ((ℓ + #B) * C.activeBottomWireCount B + #B + 1) := by
  classical
  let A := C.activeOraclesIn B
  let M := C.activeMiddleIn B
  let pw (u : B → Bool) (z : BitString n) :=
    B.piecewise (fun i => if h : i ∈ B then u ⟨i, h⟩ else false) z
  let midLive j z u : ℝ := ∑ a ∈ A, C.midWeight j a * ((C.oracles a).eval (pw u z)).toNat
  let midThr j z : ℝ := C.midThreshold j - ∑ a ∈ Aᶜ, C.midWeight j a * ((C.oracles a).eval z).toNat
  let topLive z u : ℝ := (∑ j ∈ M, C.topMidWeight j * (C.evalMiddle j (pw u z)).toNat) +
    ∑ a ∈ A, C.topSkipWeight a * ((C.oracles a).eval (pw u z)).toNat
  let topThr z : ℝ := C.topThreshold - (∑ j ∈ Mᶜ, C.topMidWeight j * (C.evalMiddle j z).toNat) -
    ∑ a ∈ Aᶜ, C.topSkipWeight a * ((C.oracles a).eval z).toNat
  have hmid_eq j z u : C.evalMiddle j (pw u z) = decide (midThr j z ≤ midLive j z u) := by
    simp only [evalMiddle, ltfEval, midThr, midLive, decide_eq_decide, sub_le_iff_le_add]
    rw [← sum_add_sum_compl A, sum_congr rfl fun a ha =>
      C.midWeight_eval_eq_of_notMem_active B j (mem_compl.mp ha) _ z]
  have htop_eq z u : C.eval (pw u z) = decide (topThr z ≤ topLive z u) := by
    simp only [eval, ltfEval, topThr, topLive, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      decide_eq_decide]
    rw [← sum_add_sum_compl M (f := fun j => C.topMidWeight j * (C.evalMiddle j (pw u z)).toNat),
      ← sum_add_sum_compl A (f := fun a => C.topSkipWeight a * ((C.oracles a).eval (pw u z)).toNat),
      sum_congr (s₁ := Mᶜ) rfl fun j hj => by
        rw [C.evalMiddle_eq_of_notMem_active B (mem_compl.mp hj)],
      sum_congr (s₁ := Aᶜ) rfl fun a ha => C.topSkip_eq_of_notMem_active B (mem_compl.mp ha) _ z]
    constructor <;> intro _ <;> linarith
  have hle := card_subfunctions_le_of_summary C.eval B
    (fun z => (fun (a : A) (i : {i : Fin n // i ∈ (C.oracles a.val).support \ B}) => z i.val,
      fun (j : M) => encodeThreshold (midLive j.val z) (midThr j.val z),
      encodeThreshold (topLive z) (topThr z)))
    fun z₁ z₂ hsum => by
      simp only [Prod.mk.injEq] at hsum
      have horacle a (ha : a ∈ A) u : (C.oracles a).eval (pw u z₁) = (C.oracles a).eval (pw u z₂) :=
        (C.oracles a).eval_piecewise_congr B
          (fun i hi => congrFun (congrFun hsum.1 ⟨a, ha⟩) ⟨i, hi⟩) _
      have hmidEval j (hj : j ∈ M) u : C.evalMiddle j (pw u z₁) = C.evalMiddle j (pw u z₂) := by
        rw [hmid_eq, hmid_eq, ← decodeThreshold_encodeThreshold, ← decodeThreshold_encodeThreshold,
          congrFun hsum.2.1 ⟨j, hj⟩, show midLive j z₁ = midLive j z₂ from
            funext fun u => sum_congr rfl fun a ha => by rw [horacle a ha u]]
      funext x
      let u : B → Bool := fun c => x c.val
      have hpw z : pw u z = B.piecewise x z :=
        funext fun i => by by_cases hi : i ∈ B <;> simp [pw, u, hi]
      rw [← hpw z₁, ← hpw z₂, htop_eq z₁ u, htop_eq z₂ u,
        ← decodeThreshold_encodeThreshold, ← decodeThreshold_encodeThreshold, hsum.2.2,
        show topLive z₁ = topLive z₂ from funext fun u => congrArg₂ (· + ·)
          (sum_congr rfl fun j hj => by rw [hmidEval j hj u])
          (sum_congr rfl fun a ha => by rw [horacle a ha u])]
  refine (hle.trans (c := 2 ^ ((ℓ - 1) * #A + (#B + 1) * #M + #B + 1)) ?_).trans
    (Nat.pow_le_pow_right (by decide) ?_)
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_pi,
      Fintype.card_bool, Fintype.card_option]
    have hopt : 2 ^ #B + 1 ≤ 2 ^ (#B + 1) := by
      linarith [Nat.one_le_two_pow (n := #B), pow_succ 2 #B]
    refine (Nat.mul_le_mul
      ((prod_le_prod (g := fun _ => 2 ^ (ℓ - 1)) fun a _ => Nat.pow_le_pow_right (by decide) <|
        Nat.le_sub_of_add_le <| by linarith [card_pos.mpr (mem_filter.mp a.property).2.1,
          card_sdiff_add_card_inter (C.oracles a.val).support B,
          (C.oracles a.val).card_support_le]).trans_eq
        (by rw [prod_const, card_univ, Fintype.card_coe, ← pow_mul]))
      (Nat.mul_le_mul (Nat.pow_le_pow_left hopt _) hopt)).trans_eq ?_
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    ring
  · have h1 := Nat.mul_le_mul_left (ℓ - 1) (C.card_activeOraclesIn_le B)
    have h2 := Nat.mul_le_mul_left (#B + 1) (C.card_activeMiddleIn_le B)
    zify [hℓ] at h1 h2 ⊢
    linarith

/-- General logarithmic wire lower bound for `TC⁰₂ ∘ O_ℓ^coord` (`ℓ ≥ 1`) across pairwise disjoint
`b`-bit blocks `B i`. -/
theorem bottomWireCount_lower_bound {n ℓ b : ℕ} (hℓ : 1 ≤ ℓ)
    (C : DepthTwoThresholdOracleCircuit n ℓ)
    {ι : Type*} {s : Finset ι} {B : ι → Finset (Fin n)}
    (hB : (s : Set ι).PairwiseDisjoint B) (hSize : ∀ i ∈ s, #(B i) = b) :
    (∑ i ∈ s, Real.logb 2 #(subfunctions C.eval (B i)) - (#s : ℝ) * ((b : ℝ) + 1)) /
        ((ℓ : ℝ) * ((ℓ : ℝ) + (b : ℝ))) ≤
      (C.bottomWireCount : ℝ) := by
  have h1 : ∑ i ∈ s, Real.logb 2 #(subfunctions C.eval (B i)) ≤
      ((ℓ + b : ℕ) : ℝ) * ((∑ i ∈ s, C.activeBottomWireCount (B i) : ℕ) : ℝ) +
        (#s : ℝ) * ((b : ℝ) + 1) :=
    (sum_le_sum (g := fun i =>
        ((ℓ + b : ℕ) : ℝ) * (C.activeBottomWireCount (B i) : ℝ) + ((b : ℝ) + 1))
      fun i hi => by
        have hlog := Real.logb_le_logb_of_le one_lt_two
          (Nat.cast_pos.mpr (card_pos.mpr ⟨_, mem_subfunctions.mpr ⟨fun _ => false, rfl⟩⟩))
          (by exact_mod_cast hSize i hi ▸ C.card_subfunctions_le hℓ (B i) :
            (#(subfunctions C.eval (B i)) : ℝ) ≤
              (2 : ℝ) ^ ((ℓ + b) * C.activeBottomWireCount (B i) + b + 1))
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
        push_cast at hlog ⊢
        linarith).trans_eq
      (by rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, sum_const, nsmul_eq_mul])
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  rw [div_le_iff₀ (by positivity)]
  have h2 : ∑ i ∈ s, (C.activeBottomWireCount (B i) : ℝ) ≤ ℓ * C.bottomWireCount := by
    rw [← Nat.cast_sum]
    exact_mod_cast C.sum_activeBottomWireCount_le hB
  push_cast at h1 ⊢
  linarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ ℓ + b by positivity)]

end DepthTwoThresholdOracleCircuit

/-- Real-division form: `C.bottomWireCount ≥ m * (T - b - 1) / (ℓ * (ℓ + b))`. -/
theorem indirectStorage_tc02Oracle_wire_lower_bound_real {b ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (C : DepthTwoThresholdOracleCircuit (isaInputLen (isaAddrBits b) b) ℓ)
    (hComp : (∀ x, C.eval x = indirectStorage (isaAddrBits b) b x) ∨
      (∀ x, C.eval x = !indirectStorage (isaAddrBits b) b x)) :
    ((2 ^ isaAddrBits b : ℕ) * (((2 ^ b : ℕ) : ℝ) - (b : ℝ) - 1)) /
        ((ℓ : ℝ) * ((ℓ : ℝ) + (b : ℝ))) ≤
      (C.bottomWireCount : ℝ) := by
  let a := isaAddrBits b
  have hlog := C.bottomWireCount_lower_bound hℓ (pairwiseDisjoint_isaBlock a b)
    fun i _ => card_isaBlock a b i
  simp only [a, card_subfunctions_isa_of_eq_or_not hComp, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul] at hlog
  convert hlog using 2
  push_cast
  ring

/-- **Exact `ℕ` wire lower bound for `TC⁰₂ ∘ O_ℓ^coord` on `ISA_{a,b}`** (and `¬ISA_{a,b}`):
`m * (T - b - 1) ≤ ℓ * (ℓ + b) * C.bottomWireCount`. -/
theorem indirectStorage_tc02Oracle_wire_lower_bound {b ℓ : ℕ} (hb : 3 ≤ b) (hℓ : 1 ≤ ℓ)
    (C : DepthTwoThresholdOracleCircuit (isaInputLen (isaAddrBits b) b) ℓ)
    (hComp : (∀ x, C.eval x = indirectStorage (isaAddrBits b) b x) ∨
      (∀ x, C.eval x = !indirectStorage (isaAddrBits b) b x)) :
    2 ^ isaAddrBits b * (2 ^ b - b - 1) ≤ ℓ * (ℓ + b) * C.bottomWireCount := by
  have hr := indirectStorage_tc02Oracle_wire_lower_bound_real hℓ C hComp
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  rw [div_le_iff₀ (by positivity)] at hr
  exact_mod_cast (show ((2 ^ isaAddrBits b * (2 ^ b - b - 1) : ℕ) : ℝ) ≤
    ((ℓ * (ℓ + b) * C.bottomWireCount : ℕ) : ℝ) by
    rw [Nat.cast_mul, Nat.sub_sub, Nat.cast_sub (isaParams_bounds hb).2.2.2.2]
    push_cast at hr ⊢
    linarith)

end TC02OracleLB

end Cslib.Circuits.Boolean
