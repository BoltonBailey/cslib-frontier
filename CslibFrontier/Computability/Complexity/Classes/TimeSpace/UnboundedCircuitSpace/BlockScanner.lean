/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.TreeReduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.TreeEval.Ary.Packed.Executable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.Recompute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Native `QueryMachine` scanners for unbounded-fan-in `{NOT, AND, OR, XOR}` circuits

This module builds two streaming random-access `QueryMachine` engines following
[SibgatullinWilliams2026] and [Shalunov2025], operating directly on the read-only encoded instance
`w = encUnboundedXorCircuitValue ⟨n, c, x⟩`:

1. **`headerQM` (`HeaderInfo`, `computableInSpace_headerInfo`)**: scans `w` in `O(log |w|)`
   workspace to extract
   `⟨n, c.size, (c.outputs 0).toNat, (Unbounded.encExtCircuit 1 ⟨n, c⟩).length⟩`.
2. **`blockEvalQM` (`BlockEvalParams`, `BlockEvalState`)**: unified single-pass `QueryMachine`
   computing the `b`-bit block transition `evalBlockStep` for any `(j, i)` (`0 ≤ i ≤ j`) and packed
   child assignment `k : ℕ`, accumulating the output bits directly into a `b`-bit binary mask
   `outMask < 2 ^ b`. Every intermediate state uses `O(|enc params| + b + log |w|)` bits, with its
   `query`, `next`, and `halted` components certified in linear `ComputableInSpaceWithOutput`.
3. **Mask-to-chunk extractor (`gridDigit_eq_packBits`, `gridDigit_inSpace`)**: extracts any
   base-`2 ^ m` digit `Cslib.TreeEval.Ary.Packed.gridDigit` from `outMask` in linear
   `ComputableInSpaceWithOutput` and agrees verbatim with `Packed.packBits`.

## Source → Lean mapping

* **Read-only instance header scan**: `HeaderInfo`, `headerInfoOf`, and
  `computableInSpace_headerInfo` parse input arity, gate
  count, output wire, and circuit encoding length in `O(log |w|)` space on `MultiTapeTM`.
* **Streaming single-pass block evaluation**: `BlockEvalParams`, `BlockEvalState`, `blockEvalQM`,
  `blockEvalQM_runs`, and `gridDigit_eq_packBits` implement the local `TreeEval` node
  transition `evalBlockStep` directly from the read-only circuit encoding without unpacking gate
  fan-in lists into workspace.
* **Scope**: streaming `QueryMachine` infrastructure supporting blockwise evaluation of
  unbounded-fan-in `{NOT, AND, OR, XOR}` circuits; no standalone paper theorem is claimed here.

## Main definitions

* `Cslib.Complexity.UnboundedCircuitSpace.HeaderInfo`,
  `Cslib.Complexity.UnboundedCircuitSpace.headerInfoOf`: parsed instance header record.
* `Cslib.Complexity.UnboundedCircuitSpace.BlockEvalParams`,
  `Cslib.Complexity.UnboundedCircuitSpace.BlockEvalState`,
  `Cslib.Complexity.UnboundedCircuitSpace.blockEvalQM`: streaming one-pass block evaluator.

## Main results

* `Cslib.Complexity.UnboundedCircuitSpace.inst_length_bounds`,
  `Cslib.Complexity.UnboundedCircuitSpace.length_encHeaderInfo_le`,
  `Cslib.Complexity.UnboundedCircuitSpace.computableInSpace_headerInfo`: header extraction in
  `O(log |w|)` workspace.
* `Cslib.Complexity.UnboundedCircuitSpace.blockEvalQM_runs`: exactness and `O(b + log |w|)` space
  bound for `blockEvalQM`.
* `Cslib.Complexity.UnboundedCircuitSpace.gridDigit_eq_packBits`,
  `Cslib.Complexity.UnboundedCircuitSpace.gridDigit_inSpace`: agreement of
  `Cslib.TreeEval.Ary.Packed.gridDigit` with `Cslib.TreeEval.Ary.Packed.packBits` and its linear
  `ComputableInSpaceWithOutput` certificate.

## References

* [D. Sibgatullin and R. Williams, *Space-Efficient Simulations Beyond Multitape Turing Machines*,
  ECCC TR26-223, 2026][SibgatullinWilliams2026]
* [Y. Shalunov, *Improved Bounds on the Space Complexity of Circuit Evaluation*,
  arXiv:2504.20950, 2025][Shalunov2025]
-/

public section

namespace Cslib.Complexity.UnboundedCircuitSpace

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString
open Cslib.TreeEval.Ary.Packed
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-! ### 1. Compositional `QueryMachine` run helper and binary decoding laws -/

private structure QMRuns {σ : Type*} (M : QueryMachine σ) (w : List Bool)
    (encS : σ ↪ List Bool) (B : ℕ) (s₁ s₂ : σ) (T : ℕ) : Prop where
  run_eq : M.runFrom w s₁ T = s₂
  not_halted : ∀ i < T, M.halted (M.runFrom w s₁ i) = false
  bound : ∀ i ≤ T, (encS (M.runFrom w s₁ i)).length ≤ B

private theorem QMRuns.refl {σ : Type*} {M : QueryMachine σ} {w : List Bool}
    {encS : σ ↪ List Bool} {B : ℕ} {s : σ} (hb : (encS s).length ≤ B) :
    QMRuns M w encS B s s 0 where
  run_eq := rfl
  not_halted := fun _ h => nomatch h
  bound := fun i hi => by
    obtain rfl : i = 0 := by omega
    exact hb

private theorem QMRuns.step {σ : Type*} {M : QueryMachine σ} {w : List Bool}
    {encS : σ ↪ List Bool} {B : ℕ} {s s' : σ}
    (hnh : M.halted s = false) (hnext : M.next (s, M.read w s) = s')
    (hb₁ : (encS s).length ≤ B) (hb₂ : (encS s').length ≤ B) :
    QMRuns M w encS B s s' 1 where
  run_eq := by
    rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, QueryMachine.step, hnh]
    exact hnext
  not_halted := fun i hi => by
    obtain rfl : i = 0 := by omega
    exact hnh
  bound := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact hb₁
    · obtain rfl : i = 1 := by omega
      rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, QueryMachine.step, hnh, hnext]
      exact hb₂

private theorem QMRuns.trans {σ : Type*} {M : QueryMachine σ} {w : List Bool}
    {encS : σ ↪ List Bool} {B : ℕ} {s₁ s₂ s₃ : σ} {T₁ T₂ : ℕ}
    (h₁ : QMRuns M w encS B s₁ s₂ T₁) (h₂ : QMRuns M w encS B s₂ s₃ T₂) :
    QMRuns M w encS B s₁ s₃ (T₁ + T₂) where
  run_eq := by rw [QueryMachine.runFrom_add, h₁.run_eq, h₂.run_eq]
  not_halted := fun i hi => by
    by_cases hlt : i < T₁
    · exact h₁.not_halted i hlt
    · have hge : T₁ ≤ i := by omega
      have heq : i = T₁ + (i - T₁) := by omega
      rw [heq, QueryMachine.runFrom_add, h₁.run_eq]
      exact h₂.not_halted (i - T₁) (by omega)
  bound := fun i hi => by
    by_cases hle : i ≤ T₁
    · exact h₁.bound i hle
    · have heq : i = T₁ + (i - T₁) := by omega
      rw [heq, QueryMachine.runFrom_add, h₁.run_eq]
      exact h₂.bound (i - T₁) (by omega)

private theorem QMRuns.step_of_end {σ : Type*} {M : QueryMachine σ} {w : List Bool}
    {encS : σ ↪ List Bool} {B : ℕ} {s₀ s : σ} {T : ℕ}
    (h : QMRuns M w encS B s₀ s T) (s' : σ) (hnh : M.halted s = false)
    (hnext : M.next (s, M.read w s) = s') (hb' : (encS s').length ≤ B) :
    QMRuns M w encS B s₀ s' (T + 1) :=
  h.trans (QMRuns.step hnh hnext (by simpa [h.run_eq] using h.bound T le_rfl) hb')

private theorem QMRuns.loop {σ : Type*} {M : QueryMachine σ} {w : List Bool}
    {encS : σ ↪ List Bool} {B : ℕ} (f : ℕ → σ) (n : ℕ)
    (h0 : (encS (f 0)).length ≤ B)
    (hnh : ∀ k < n, M.halted (f k) = false)
    (hnext : ∀ k < n, M.next (f k, M.read w (f k)) = f (k + 1))
    (hb : ∀ k < n, (encS (f (k + 1))).length ≤ B) :
    QMRuns M w encS B (f 0) (f n) n := by
  induction n with
  | zero => exact QMRuns.refl h0
  | succ n ih =>
    exact (ih (fun k hk => hnh k (by omega)) (fun k hk => hnext k (by omega))
      (fun k hk => hb k (by omega))).step_of_end (f (n + 1))
      (hnh n (Nat.lt_succ_self n)) (hnext n (Nat.lt_succ_self n)) (hb n (Nat.lt_succ_self n))

private theorem QMRuns.loop2 {σ : Type*} {M : QueryMachine σ} {w : List Bool}
    {encS : σ ↪ List Bool} {B : ℕ} (f g : ℕ → σ) (n : ℕ)
    (h0 : (encS (f 0)).length ≤ B)
    (hstep : ∀ k < n,
      M.halted (f k) = false ∧ M.next (f k, M.read w (f k)) = g k ∧ (encS (g k)).length ≤ B ∧
      M.halted (g k) = false ∧ M.next (g k, M.read w (g k)) = f (k + 1) ∧
        (encS (f (k + 1))).length ≤ B) :
    QMRuns M w encS B (f 0) (f n) (2 * n) := by
  induction n with
  | zero => exact QMRuns.refl h0
  | succ n ih =>
    have hprev := ih fun k hk => hstep k (by omega)
    obtain ⟨hnh₁, hn₁, hbg, hnh₂, hn₂, hbf'⟩ := hstep n (Nat.lt_succ_self n)
    have h := (hprev.step_of_end (g n) hnh₁ hn₁ hbg).step_of_end (f (n + 1)) hnh₂ hn₂ hbf'
    have htime : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    rwa [htime] at h

/-- Little-endian binary fold accumulating `bits` into `(acc, pow2)`. -/
private def bitsFold (acc pow2 : ℕ) (bits : List Bool) : ℕ × ℕ :=
  bits.foldl (fun p b => (if b then p.1 + p.2 else p.1, 2 * p.2)) (acc, pow2)

private theorem bitsFold_append (acc pow2 : ℕ) (l₁ l₂ : List Bool) :
    bitsFold acc pow2 (l₁ ++ l₂) =
      bitsFold (bitsFold acc pow2 l₁).1 (bitsFold acc pow2 l₁).2 l₂ := by
  simp [bitsFold, List.foldl_append]

private theorem bitsFold_eq_ofBits (bits : List Bool) (acc pow2 : ℕ) :
    bitsFold acc pow2 bits = (acc + pow2 * ofBits bits, pow2 * 2 ^ bits.length) := by
  induction bits generalizing acc pow2 with
  | nil => simp [bitsFold, ofBits]
  | cons b rest ih =>
    simp only [bitsFold, ofBits, List.foldl_cons, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.bit_true, Nat.bit_false] <;>
      refine Prod.ext ?_ ?_ <;> ring

private theorem bitsFold_natBits (v : ℕ) :
    bitsFold 0 1 v.bits = (v, 2 ^ v.bits.length) := by
  rw [bitsFold_eq_ofBits, Nat.zero_add, Nat.one_mul, Nat.one_mul, ofBits_bits]

private theorem bitsFold_take_val_le {v L : ℕ} (hv : v ≤ L) (k : ℕ) :
    (bitsFold 0 1 (v.bits.take k)).1 ≤ L := by
  rw [bitsFold_eq_ofBits, Nat.zero_add, Nat.one_mul]
  exact ((ofBits_take_le v.bits k).trans_eq (ofBits_bits v)).trans hv

private theorem bitsFold_take_pow2 {v k : ℕ} (hk : k ≤ v.bits.length) :
    (bitsFold 0 1 (v.bits.take k)).2 = 2 ^ k := by
  rw [bitsFold_eq_ofBits]
  simp [List.length_take_of_le hk]

private theorem bitsFold_take_succ {v k : ℕ} (hk : k < v.bits.length) :
    let prev := bitsFold 0 1 (v.bits.take k)
    bitsFold 0 1 (v.bits.take (k + 1)) =
      (if v.bits[k] then prev.1 + prev.2 else prev.1, 2 * prev.2) := by
  rw [List.take_succ_eq_append_getElem hk, bitsFold_append]
  rfl

private theorem two_pow_bits_length_le (v : ℕ) : 2 ^ v.bits.length ≤ 2 * v + 1 := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · decide
  · rw [Nat.size_eq_bits_len v]
    exact (two_pow_size_le_two_mul hv).trans (Nat.le_succ _)

private theorem bitsFold_step_bounds {v L d : ℕ} (hv : v ≤ L) (hd : d < v.bits.length) :
    (bitsFold 0 1 (v.bits.take d)).1 ≤ L ∧
    (bitsFold 0 1 (v.bits.take d)).2 ≤ 2 * L + 1 ∧
    (bitsFold 0 1 (v.bits.take (d + 1))).1 ≤ L ∧
    (bitsFold 0 1 (v.bits.take (d + 1))).2 ≤ 2 * L + 1 := by
  have hpow : 2 ^ (d + 1) ≤ 2 * L + 1 :=
    (Nat.pow_le_pow_right (by decide) hd).trans ((two_pow_bits_length_le v).trans (by omega))
  have hp2 : (bitsFold 0 1 (v.bits.take d)).2 = 2 ^ d := bitsFold_take_pow2 hd.le
  have hp2' : (bitsFold 0 1 (v.bits.take (d + 1))).2 = 2 ^ (d + 1) := bitsFold_take_pow2 hd
  refine ⟨bitsFold_take_val_le hv d, ?_, bitsFold_take_val_le hv (d + 1), ?_⟩
  · rw [hp2]
    rw [pow_succ'] at hpow
    omega
  · rw [hp2']
    exact hpow

private theorem encGate_split_pos_end {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    {v : ℕ} (hv : v < c.code.1.length) :
    c.code.1 = c.code.1.take v ++ c.code.1[v] :: c.code.1.drop (v + 1) ∧
    (encList (Circuit.encGate Unbounded.encExtOp) (c.code.1.take v)).length +
      (2 * (Circuit.encGate Unbounded.encExtOp c.code.1[v]).length + 1) ≤
        (encList (Circuit.encGate Unbounded.encExtOp) c.code.1).length := by
  have hsplit : c.code.1 = c.code.1.take v ++ c.code.1[v] :: c.code.1.drop (v + 1) := by
    rw [← List.drop_eq_getElem_cons hv, List.take_append_drop]
  refine ⟨hsplit, ?_⟩
  conv_rhs => rw [hsplit]
  enc_len [encList_append, encList_cons]

/-! ### 2. Bit-level lookup lemmas for `encUnboundedXorCircuitValue` -/

private theorem circ_layout {n : ℕ} (c : Circuit Unbounded.extSignature n 1) :
    Unbounded.encExtCircuit 1 ⟨n, c⟩ =
      delimit (List.replicate n true) ++
        (delimit (encList (Circuit.encGate Unbounded.encExtOp) c.code.1) ++
          delimit (Nat.bits (c.outputs 0).toNat)) := by
  have hout : c.code.2 = [(c.outputs 0).toNat] := by
    simp [Circuit.code]
  rw [Circuit.encCircuit_apply, encProd_apply, encUnary_apply, Circuit.encCode, encProd_apply,
    hout, encList_cons, encList_nil, List.append_nil, encNat_apply]

private theorem inst_layout {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (x : BitString n) :
    encUnboundedXorCircuitValue ⟨n, c, x⟩ =
      delimit (Unbounded.encExtCircuit 1 ⟨n, c⟩) ++ List.ofFn x := by
  rw [encUnboundedXorCircuitValue_apply, encProd_apply, encBits_apply]

private theorem getElem?_inst_circ {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) {p : ℕ} (hp : p < (Unbounded.encExtCircuit 1 ⟨n, c⟩).length) :
    (encUnboundedXorCircuitValue ⟨n, c, x⟩)[2 * p]? = some true ∧
    (encUnboundedXorCircuitValue ⟨n, c, x⟩)[2 * p + 1]? =
      some (Unbounded.encExtCircuit 1 ⟨n, c⟩)[p] := by
  rw [inst_layout]
  exact getElem?_delimit_append _ _ hp

private theorem getElem?_inst_circ_end {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) :
    (encUnboundedXorCircuitValue ⟨n, c, x⟩)[2 * (Unbounded.encExtCircuit 1 ⟨n, c⟩).length]? =
      some false := by
  rw [inst_layout]
  exact getElem?_delimit_append_length _ _

private theorem getElem?_inst_input {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) {idx : ℕ} (hidx : idx < n) :
    (encUnboundedXorCircuitValue ⟨n, c, x⟩)[2 * (Unbounded.encExtCircuit 1 ⟨n, c⟩).length +
      1 + idx]? = some (x ⟨idx, hidx⟩) := by
  rw [inst_layout, getElem?_delimit_append_boundary]
  simp [hidx]

private theorem arity_add_size_le_circLen {n : ℕ} (c : Circuit Unbounded.extSignature n 1) :
    n + c.size ≤ (Unbounded.encExtCircuit 1 ⟨n, c⟩).length := by
  have hg : c.size ≤ (encList (Circuit.encGate Unbounded.encExtOp) c.code.1).length := by
    rw [← Circuit.length_code_fst c]
    exact length_le_length_encList (Circuit.encGate Unbounded.encExtOp) c.code.1
  rw [circ_layout, length_delimit_append, List.length_replicate, length_delimit_append]
  omega

private theorem getElem?_inst_circ_odd {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) {p : ℕ} {b : Bool} (hp : p < (Unbounded.encExtCircuit 1 ⟨n, c⟩).length)
    (h : (Unbounded.encExtCircuit 1 ⟨n, c⟩)[p]? = some b) :
    (encUnboundedXorCircuitValue ⟨n, c, x⟩)[2 * p + 1]? = some b := by
  rw [List.getElem?_eq_getElem hp] at h
  exact (getElem?_inst_circ c x hp).2.trans h

private theorem getElem?_inst_unary {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) {u : ℕ} (hu : u < n) :
    (encUnboundedXorCircuitValue ⟨n, c, x⟩)[4 * u + 1]? = some true := by
  have hlen : 2 * u < (Unbounded.encExtCircuit 1 ⟨n, c⟩).length := by
    rw [circ_layout, length_delimit_append, List.length_replicate]
    omega
  have h := getElem?_inst_circ_odd c x hlen (by
    rw [circ_layout]
    exact (getElem?_delimit_append (List.replicate n true) _ (by simpa using hu)).1)
  rwa [show 2 * (2 * u) + 1 = 4 * u + 1 by ring] at h

private theorem getElem?_inst_unary_end {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) :
    (encUnboundedXorCircuitValue ⟨n, c, x⟩)[4 * n + 1]? = some false := by
  have hlen : 2 * n < (Unbounded.encExtCircuit 1 ⟨n, c⟩).length := by
    rw [circ_layout, length_delimit_append, List.length_replicate]
    omega
  have h := getElem?_inst_circ_odd c x hlen (by
    rw [circ_layout]
    simpa only [List.length_replicate] using
      getElem?_delimit_append_length (List.replicate n true) _)
  rwa [show 2 * (2 * n) + 1 = 4 * n + 1 by ring] at h

private theorem getElem?_inst_gates {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) {q : ℕ}
    (hq : q < (encList (Circuit.encGate Unbounded.encExtOp) c.code.1).length) :
    (encUnboundedXorCircuitValue ⟨n, c, x⟩)[4 * n + 4 * q + 3]? = some true ∧
    (encUnboundedXorCircuitValue ⟨n, c, x⟩)[4 * n + 4 * q + 5]? =
      some (encList (Circuit.encGate Unbounded.encExtOp) c.code.1)[q] := by
  set encG := encList (Circuit.encGate Unbounded.encExtOp) c.code.1
  have hlen1 : 2 * n + 1 + 2 * q < (Unbounded.encExtCircuit 1 ⟨n, c⟩).length := by
    rw [circ_layout, length_delimit_append, List.length_replicate, length_delimit_append]; omega
  have hlen2 : 2 * n + 1 + (2 * q + 1) < (Unbounded.encExtCircuit 1 ⟨n, c⟩).length := by
    rw [circ_layout, length_delimit_append, List.length_replicate, length_delimit_append]; omega
  have ha := (getElem?_inst_circ c x hlen1).2
  have hb := (getElem?_inst_circ c x hlen2).2
  have hpa : 2 * (2 * n + 1 + 2 * q) + 1 = 4 * n + 4 * q + 3 := by ring
  have hpb : 2 * (2 * n + 1 + (2 * q + 1)) + 1 = 4 * n + 4 * q + 5 := by ring
  rw [hpa] at ha; rw [hpb] at hb
  have hg := getElem?_delimit_append encG (delimit (Nat.bits (c.outputs 0).toNat)) hq
  have hc1 : (Unbounded.encExtCircuit 1 ⟨n, c⟩)[2 * n + 1 + 2 * q]? = some true := by
    rw [circ_layout, show 2 * n + 1 + 2 * q = 2 * (List.replicate n true).length + 1 + 2 * q by
      simp, getElem?_delimit_append_boundary]
    exact hg.1
  have hc2 : (Unbounded.encExtCircuit 1 ⟨n, c⟩)[2 * n + 1 + (2 * q + 1)]? = some encG[q] := by
    rw [circ_layout, show 2 * n + 1 + (2 * q + 1) =
        2 * (List.replicate n true).length + 1 + (2 * q + 1) by simp,
      getElem?_delimit_append_boundary]
    exact hg.2
  rw [List.getElem?_eq_getElem hlen1] at hc1
  rw [List.getElem?_eq_getElem hlen2] at hc2
  exact ⟨ha.trans hc1, hb.trans hc2⟩

private theorem two_mul_lt_length_delimit {bs : List Bool} {k : ℕ} (h : k ≤ bs.length) :
    2 * k < (delimit bs).length := by
  simp only [length_delimit]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 h)

private theorem two_mul_add_one_lt_length_delimit {bs : List Bool} {k : ℕ} (h : k < bs.length) :
    2 * k + 1 < (delimit bs).length := by
  simp only [length_delimit]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h Nat.zero_lt_two) 1

private theorem getElem?_inst_gate_frame {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) {gs₁ gs₂ : List (Unbounded.ExtOp × List ℕ)}
    {g₀ : Unbounded.ExtOp × List ℕ} (hsplit : c.code.1 = gs₁ ++ g₀ :: gs₂)
    {off : ℕ} {b : Bool}
    (hoff : off < (delimit (Circuit.encGate Unbounded.encExtOp g₀)).length)
    (hframe : (delimit (Circuit.encGate Unbounded.encExtOp g₀) ++
      encList (Circuit.encGate Unbounded.encExtOp) gs₂)[off]? = some b) :
    (encUnboundedXorCircuitValue ⟨n, c, x⟩)[4 * n +
      4 * ((encList (Circuit.encGate Unbounded.encExtOp) gs₁).length + off) + 5]? =
      some b := by
  set encG := encList (Circuit.encGate Unbounded.encExtOp) c.code.1
  set pos₀ := (encList (Circuit.encGate Unbounded.encExtOp) gs₁).length
  have henc_split : encG = encList (Circuit.encGate Unbounded.encExtOp) gs₁ ++
      (delimit (Circuit.encGate Unbounded.encExtOp g₀) ++
        encList (Circuit.encGate Unbounded.encExtOp) gs₂) := by
    dsimp only [encG]; rw [hsplit, encList_append, encList_cons]
  have hq : pos₀ + off < encG.length := by
    rw [henc_split, List.length_append, List.length_append]; omega
  have hbit : encG[pos₀ + off] = b := by
    have hget : encG[pos₀ + off]? = some b := by
      rw [henc_split, List.getElem?_append_right (Nat.le_add_right _ _)]
      simpa only [pos₀, Nat.add_sub_cancel_left] using hframe
    rw [List.getElem?_eq_getElem hq] at hget
    exact Option.some.inj hget
  have h1 := (getElem?_inst_gates c x hq).2
  rwa [hbit] at h1

/-- Basic component length bounds relative to `encUnboundedXorCircuitValue`. -/
theorem inst_length_bounds {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) :
    (Unbounded.encExtCircuit 1 ⟨n, c⟩).length ≤ (encUnboundedXorCircuitValue ⟨n, c, x⟩).length ∧
    (encList (Circuit.encGate Unbounded.encExtOp) c.code.1).length ≤
      (encUnboundedXorCircuitValue ⟨n, c, x⟩).length ∧
    c.size ≤ (encUnboundedXorCircuitValue ⟨n, c, x⟩).length ∧
    n ≤ (encUnboundedXorCircuitValue ⟨n, c, x⟩).length := by
  have hcirc_le : (Unbounded.encExtCircuit 1 ⟨n, c⟩).length ≤
      (encUnboundedXorCircuitValue ⟨n, c, x⟩).length := by
    rw [inst_layout, length_delimit_append]; omega
  have hencG_le : (encList (Circuit.encGate Unbounded.encExtOp) c.code.1).length ≤
      (Unbounded.encExtCircuit 1 ⟨n, c⟩).length := by
    rw [circ_layout, length_delimit_append, List.length_replicate, length_delimit_append]; omega
  have hg_le : c.size ≤ (Unbounded.encExtCircuit 1 ⟨n, c⟩).length :=
    Circuit.size_le_length_encCircuit (σ := Unbounded.extSignature) (m := 1)
      Unbounded.encExtOp ⟨n, c⟩
  have hn_le : n ≤ (Unbounded.encExtCircuit 1 ⟨n, c⟩).length :=
    Circuit.le_length_encCircuit (σ := Unbounded.extSignature) (m := 1)
      Unbounded.encExtOp ⟨n, c⟩
  exact ⟨hcirc_le, hencG_le.trans hcirc_le, hg_le.trans hcirc_le, hn_le.trans hcirc_le⟩

private theorem getElem?_inst_gates_end {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) :
    (encUnboundedXorCircuitValue ⟨n, c, x⟩)[4 * n +
      4 * (encList (Circuit.encGate Unbounded.encExtOp) c.code.1).length + 3]? = some false := by
  set encG := encList (Circuit.encGate Unbounded.encExtOp) c.code.1
  have hlen : 2 * n + 1 + 2 * encG.length < (Unbounded.encExtCircuit 1 ⟨n, c⟩).length := by
    rw [circ_layout, length_delimit_append, List.length_replicate, length_delimit_append,
      length_delimit]
    dsimp only [encG]; omega
  have ha := (getElem?_inst_circ c x hlen).2
  have hpa : 2 * (2 * n + 1 + 2 * encG.length) + 1 = 4 * n + 4 * encG.length + 3 := by ring
  rw [hpa] at ha
  have hc : (Unbounded.encExtCircuit 1 ⟨n, c⟩)[2 * n + 1 + 2 * encG.length]? = some false := by
    rw [circ_layout, show 2 * n + 1 + 2 * encG.length =
      2 * (List.replicate n true).length + 1 + 2 * encG.length by simp,
      getElem?_delimit_append_boundary]
    exact getElem?_delimit_append_length encG _
  rw [List.getElem?_eq_getElem hlen] at hc
  exact ha.trans hc

private theorem getElem?_inst_outWire {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) {k : ℕ} (hk : k < (delimit (Nat.bits (c.outputs 0).toNat)).length) :
    (encUnboundedXorCircuitValue ⟨n, c, x⟩)[2 * (2 * n + 1 +
      (2 * (encList (Circuit.encGate Unbounded.encExtOp) c.code.1).length + 1) + k) + 1]? =
      some (delimit (Nat.bits (c.outputs 0).toNat))[k] := by
  set encG := encList (Circuit.encGate Unbounded.encExtOp) c.code.1
  have hlen : 2 * n + 1 + (2 * encG.length + 1) + k <
      (Unbounded.encExtCircuit 1 ⟨n, c⟩).length := by
    rw [circ_layout, length_delimit_append, List.length_replicate, length_delimit_append]
    dsimp only [encG]; omega
  have ha := (getElem?_inst_circ c x hlen).2
  have hc : (Unbounded.encExtCircuit 1 ⟨n, c⟩)[2 * n + 1 + (2 * encG.length + 1) + k]? =
      some (delimit (Nat.bits (c.outputs 0).toNat))[k] := by
    rw [circ_layout, show 2 * n + 1 + (2 * encG.length + 1) + k =
      2 * (List.replicate n true).length + 1 + (2 * encG.length + 1 + k) by simp; omega,
      getElem?_delimit_append_boundary, getElem?_delimit_append_boundary,
      List.getElem?_eq_getElem hk]
  rw [List.getElem?_eq_getElem hlen] at hc
  exact ha.trans hc

/-! ### 3. Header scanner `headerQM` in `O(log |w|)` space -/

/-- Circuit header metadata extracted from `encUnboundedXorCircuitValue ⟨n, c, x⟩`:
input arity `numInputs`, gate count `numGates`, output wire number `outWire`, and raw circuit
encoding length `circLen`. -/
structure HeaderInfo where
  /-- Number of circuit inputs `n`. -/
  numInputs : ℕ
  /-- Number of gates `c.size`. -/
  numGates : ℕ
  /-- Output wire index `(c.outputs 0).toNat`. -/
  outWire : ℕ
  /-- Length of `Unbounded.encExtCircuit 1 ⟨n, c⟩`. -/
  circLen : ℕ
  deriving DecidableEq

/-- Canonical binary-field encoding of `HeaderInfo`. -/
enc_structure encHeaderInfo : HeaderInfo where
  numInputs : encNat, numGates : encNat, outWire : encNat, circLen : encNat

/-- Exact `HeaderInfo` of a circuit-value instance. -/
@[expose] def headerInfoOf (x : UnboundedXorCircuitValueInstance) : HeaderInfo :=
  ⟨x.arity, x.circuit.size, (x.circuit.outputs 0).toNat,
    (Unbounded.encExtCircuit 1 ⟨x.arity, x.circuit⟩).length⟩

private structure HeaderState where
  phase : ℕ
  pos : ℕ
  n : ℕ
  g : ℕ
  circLen : ℕ
  outWire : ℕ
  pow2 : ℕ

private enc_structure encHeaderState : HeaderState where
  phase : encNat, pos : encNat, n : encNat, g : encNat,
  circLen : encNat, outWire : encNat, pow2 : encNat

private def headerQM : QueryMachine HeaderState where
  init := ⟨0, 0, 0, 0, 0, 0, 1⟩
  query s :=
    if s.phase = 0 then 2 * s.pos
    else if s.phase = 1 then 4 * s.pos + 1
    else if s.phase = 2 then 4 * s.n + 4 * s.pos + 3
    else if s.phase = 3 then 4 * s.n + 4 * s.pos + 5
    else if s.phase = 4 ∨ s.phase = 5 then 2 * s.pos + 1
    else 0
  next p :=
    let s := p.1
    let b := p.2.getD false
    if s.phase = 0 then
      if b then { s with pos := s.pos + 1 }
      else { s with phase := 1, pos := 0, circLen := s.pos }
    else if s.phase = 1 then
      if b then { s with pos := s.pos + 1 }
      else { s with phase := 2, pos := 0, n := s.pos }
    else if s.phase = 2 then
      if b then { s with phase := 3 }
      else { s with phase := 4, pos := 2 * s.n + 2 * s.pos + 2, outWire := 0, pow2 := 1 }
    else if s.phase = 3 then
      if b then { s with pos := s.pos + 2 }
      else { s with phase := 2, pos := s.pos + 1, g := s.g + 1 }
    else if s.phase = 4 then
      if b then { s with phase := 5, pos := s.pos + 1 }
      else { s with phase := 6 }
    else if s.phase = 5 then
      { s with
        phase := 4,
        pos := s.pos + 1,
        outWire := if b then s.outWire + s.pow2 else s.outWire,
        pow2 := 2 * s.pow2 }
    else s
  emit _ := []
  halted s := decide (s.phase = 6)
  finish s := encHeaderInfo ⟨s.n, s.g, s.outWire, s.circLen⟩

private theorem headerQM_query_inSpace :
    ComputableInSpaceWithOutput headerQM.query encHeaderState encNat
      fun s => (encHeaderState s).length := by
  space [headerQM]

private theorem headerQM_next_inSpace :
    ComputableInSpaceWithOutput headerQM.next
      (QueryMachine.encStateRead encHeaderState) encHeaderState
      fun p => (QueryMachine.encStateRead encHeaderState p).length := by
  space [headerQM]

private theorem headerQM_emit_inSpace :
    ComputableInSpaceWithOutput headerQM.emit (QueryMachine.encStateRead encHeaderState) encBits
      fun p => (QueryMachine.encStateRead encHeaderState p).length :=
  budget_const []

private theorem headerQM_halted_inSpace :
    ComputableInSpaceWithOutput headerQM.halted encHeaderState encBool
      fun s => (encHeaderState s).length := by
  space [headerQM]

private theorem headerQM_finish_inSpace :
    ComputableInSpaceWithOutput headerQM.finish encHeaderState encBits
      fun s => (encHeaderState s).length := by
  have hid := budget_id (BigOLe.refl fun s => (encHeaderState s).length)
  have hinfo := encHeaderInfo_mk_budget (encHeaderState_n_budget hid)
    (encHeaderState_g_budget hid) (encHeaderState_outWire_budget hid)
    (encHeaderState_circLen_budget hid)
  exact hinfo.of_enc_eq fun _ => rfl

private theorem encGate_extOp_layout (g : Unbounded.ExtOp × List ℕ) :
    Circuit.encGate Unbounded.encExtOp g =
      delimit (List.replicate g.1.toNat true) ++ encList encNat g.2 ∧
    2 * g.1.toNat + 1 ≤ (Circuit.encGate Unbounded.encExtOp g).length := by
  have hlay : Circuit.encGate Unbounded.encExtOp g =
      delimit (List.replicate g.1.toNat true) ++ encList encNat g.2 := by
    rw [Circuit.encGate, encProd_apply, Unbounded.encExtOp, Function.Embedding.coeFn_mk,
      encUnary_apply]
  refine ⟨hlay, ?_⟩
  rw [hlay, length_delimit_append, List.length_replicate]
  omega

private theorem length_encNat_le_log2_add {m L k : ℕ} (hm : m < 2 ^ k * (L + 1)) :
    (encNat m).length ≤ Nat.log2 L + 1 + k := by
  rw [length_encNat_eq_size]
  exact Nat.size_le.mpr <| calc m < 2 ^ k * (L + 1) := hm
    _ ≤ 2 ^ k * 2 ^ (Nat.log2 L + 1) := Nat.mul_le_mul_left _ Nat.lt_log2_self
    _ = 2 ^ (Nat.log2 L + 1 + k) := by rw [Nat.mul_comm, ← pow_add]

private theorem length_encList_take_succ {α : Type*} (enc : α ↪ List Bool) {l : List α}
    {k : ℕ} (hk : k < l.length) :
    (encList enc (l.take (k + 1))).length =
      (encList enc (l.take k)).length + (2 * (enc (l[k]'hk)).length + 1) := by
  rw [List.take_succ_eq_append_getElem hk, encList_append, encList_cons, encList_nil,
    List.append_nil, List.length_append, length_delimit]

private theorem headerState_enc_le (L : ℕ) {ph pos n g cl ow p2 : ℕ}
    (hph : ph ≤ 6 := by omega) (hpos : pos ≤ 2 * L + 2 := by omega)
    (hn : n ≤ L := by omega) (hg : g ≤ L := by omega) (hc : cl ≤ L := by omega)
    (ho : ow ≤ L := by omega) (hp2 : p2 ≤ 2 * L + 1 := by omega) :
    (encHeaderState ⟨ph, pos, n, g, cl, ow, p2⟩).length ≤ 32 * (Nat.log2 L + 1) + 48 := by
  have hsz {m : ℕ} (hm : m ≤ 2 * L + 2) : (encNat m).length ≤ Nat.log2 L + 4 :=
    length_encNat_le_log2_add (k := 3) (by omega)
  have h1 := hsz hpos
  have h2 := hsz (by omega : n ≤ 2 * L + 2)
  have h3 := hsz (by omega : g ≤ 2 * L + 2)
  have h4 := hsz (by omega : cl ≤ 2 * L + 2)
  have h5 := hsz (by omega : ow ≤ 2 * L + 2)
  have h6 := hsz (by omega : p2 ≤ 2 * L + 2)
  have h0 : (encNat ph).length ≤ 3 := by
    rw [length_encNat_eq_size]
    exact Nat.size_le.mpr (by omega)
  enc_len [encHeaderState_apply]

/-- Phases 0 and 1 of `headerQM`: measure `circLen` and unary input arity `n`. -/
private theorem headerQM_scan_circ_and_n {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (inp : BitString n) :
    let w := encUnboundedXorCircuitValue ⟨n, c, inp⟩
    let B := 32 * (Nat.log2 w.length + 1) + 48
    let circLen := (Unbounded.encExtCircuit 1 ⟨n, c⟩).length
    ∃ T, QMRuns headerQM w encHeaderState B headerQM.init ⟨2, 0, n, 0, circLen, 0, 1⟩ T := by
  intro w B circLen
  obtain ⟨hcirc_le, -, -, hn_le⟩ := inst_length_bounds c inp
  change circLen ≤ w.length at hcirc_le
  change n ≤ w.length at hn_le
  have hph0 : QMRuns headerQM w encHeaderState B
      ⟨0, 0, 0, 0, 0, 0, 1⟩ ⟨0, circLen, 0, 0, 0, 0, 1⟩ circLen :=
    QMRuns.loop (fun k => HeaderState.mk 0 k 0 0 0 0 1) circLen
      (headerState_enc_le w.length)
      (fun _ _ => rfl)
      (fun k hk => by
        rw [show headerQM.read w ⟨0, k, 0, 0, 0, 0, 1⟩ = some true from
          (getElem?_inst_circ c inp hk).1]
        rfl)
      (fun k hk => headerState_enc_le w.length)
  have hph0_end := hph0.step_of_end ⟨1, 0, 0, 0, circLen, 0, 1⟩ rfl
    (by
      rw [show headerQM.read w ⟨0, circLen, 0, 0, 0, 0, 1⟩ = some false from
        getElem?_inst_circ_end c inp]
      rfl)
    (headerState_enc_le w.length)
  have hph1 : QMRuns headerQM w encHeaderState B
      ⟨1, 0, 0, 0, circLen, 0, 1⟩ ⟨1, n, 0, 0, circLen, 0, 1⟩ n :=
    QMRuns.loop (fun k => HeaderState.mk 1 k 0 0 circLen 0 1) n
      (headerState_enc_le w.length)
      (fun _ _ => rfl)
      (fun k hk => by
        rw [show headerQM.read w ⟨1, k, 0, 0, circLen, 0, 1⟩ = some true from
          getElem?_inst_unary c inp hk]
        rfl)
      (fun k hk => headerState_enc_le w.length)
  have hph1_end := hph1.step_of_end ⟨2, 0, n, 0, circLen, 0, 1⟩ rfl
    (by
      rw [show headerQM.read w ⟨1, n, 0, 0, circLen, 0, 1⟩ = some false from
        getElem?_inst_unary_end c inp]
      rfl)
    (headerState_enc_le w.length)
  exact ⟨_, hph0_end.trans hph1_end⟩

/-- Phases 2 and 3 of `headerQM`: count all `c.size` gates in `encList encGate c.code.1` and
advance to the output-wire offset. -/
private theorem headerQM_count_gates {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (inp : BitString n) :
    let w := encUnboundedXorCircuitValue ⟨n, c, inp⟩
    let B := 32 * (Nat.log2 w.length + 1) + 48
    let circLen := (Unbounded.encExtCircuit 1 ⟨n, c⟩).length
    let encGLen := (encList (Circuit.encGate Unbounded.encExtOp) c.code.1).length
    ∃ T, QMRuns headerQM w encHeaderState B
      ⟨2, 0, n, 0, circLen, 0, 1⟩
      ⟨4, 2 * n + 2 * encGLen + 2, n, c.size, circLen, 0, 1⟩ T := by
  intro w B circLen encGLen
  obtain ⟨hcirc_le, hencG_le, hg_le, hn_le⟩ :
      circLen ≤ w.length ∧ encGLen ≤ w.length ∧ c.size ≤ w.length ∧ n ≤ w.length :=
    inst_length_bounds c inp
  have hbase_le : 2 * n + 2 * encGLen + 2 ≤ circLen := by
    dsimp only [circLen, encGLen]
    rw [circ_layout, length_delimit_append, List.length_replicate, length_delimit_append]
    omega
  have hph23 : ∀ k ≤ c.code.1.length,
      ∃ T, QMRuns headerQM w encHeaderState B
        ⟨2, 0, n, 0, circLen, 0, 1⟩
        ⟨2, (encList (Circuit.encGate Unbounded.encExtOp) (c.code.1.take k)).length,
          n, k, circLen, 0, 1⟩ T := by
    intro k hk
    induction k with
    | zero => exact ⟨0, QMRuns.refl (headerState_enc_le w.length)⟩
    | succ k ih =>
      obtain ⟨T₁, h₁⟩ := ih (by omega)
      obtain ⟨hsplit, hpos_end⟩ := encGate_split_pos_end c hk
      set g₀ := c.code.1[k]'hk
      set pos₀ := (encList (Circuit.encGate Unbounded.encExtOp) (c.code.1.take k)).length
      set gLen := (Circuit.encGate Unbounded.encExtOp g₀).length
      have hk_le_size : k + 1 ≤ c.size := by
        rw [← Circuit.length_code_fst c]
        exact hk
      have hstep2 := h₁.step_of_end ⟨3, pos₀, n, k, circLen, 0, 1⟩ rfl
        (by
          have hpos_lt : pos₀ < (encList (Circuit.encGate Unbounded.encExtOp) c.code.1).length := by
            dsimp only [encGLen] at hpos_end
            omega
          rw [show headerQM.read w ⟨2, pos₀, n, k, circLen, 0, 1⟩ = some true from
            (getElem?_inst_gates c inp hpos_lt).1]
          rfl)
        (headerState_enc_le w.length)
      have hloop3 : QMRuns headerQM w encHeaderState B
          ⟨3, pos₀, n, k, circLen, 0, 1⟩ ⟨3, pos₀ + 2 * gLen, n, k, circLen, 0, 1⟩ gLen :=
        QMRuns.loop (fun j => HeaderState.mk 3 (pos₀ + 2 * j) n k circLen 0 1) gLen
          (headerState_enc_le w.length)
          (fun _ _ => rfl)
          (fun j hj => by
            rw [show headerQM.read w ⟨3, pos₀ + 2 * j, n, k, circLen, 0, 1⟩ = some true from
              getElem?_inst_gate_frame c inp hsplit (two_mul_lt_length_delimit hj.le)
                (getElem?_delimit_append _ _ hj).1]
            change HeaderState.mk 3 (pos₀ + 2 * j + 2) n k circLen 0 1 = _
            congr 1)
          (fun j hj => headerState_enc_le w.length)
      have hstep3 := (hstep2.trans hloop3).step_of_end
        ⟨2, pos₀ + (2 * gLen + 1), n, k + 1, circLen, 0, 1⟩ rfl
        (by
          rw [show headerQM.read w ⟨3, pos₀ + 2 * gLen, n, k, circLen, 0, 1⟩ = some false from
            getElem?_inst_gate_frame c inp hsplit (by dsimp only [gLen]; enc_len)
              (getElem?_delimit_append_length _ _)]
          change HeaderState.mk 2 (pos₀ + 2 * gLen + 1) n (k + 1) circLen 0 1 = _
          congr 1)
        (headerState_enc_le w.length)
      rw [length_encList_take_succ (Circuit.encGate Unbounded.encExtOp) hk]
      exact ⟨_, hstep3⟩
  obtain ⟨Tg, hTg⟩ := hph23 c.code.1.length le_rfl
  rw [List.take_length, Circuit.length_code_fst] at hTg
  refine ⟨_, hTg.step_of_end ⟨4, 2 * n + 2 * encGLen + 2, n, c.size, circLen, 0, 1⟩ rfl
    (by
      rw [show headerQM.read w ⟨2, encGLen, n, c.size, circLen, 0, 1⟩ = some false from
        getElem?_inst_gates_end c inp]
      rfl)
    (headerState_enc_le w.length)⟩

/-- Phases 4 and 5 of `headerQM`: decode `outWire = (c.outputs 0).toNat` bit-by-bit and halt. -/
private theorem headerQM_decode_outWire {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (inp : BitString n) :
    let w := encUnboundedXorCircuitValue ⟨n, c, inp⟩
    let B := 32 * (Nat.log2 w.length + 1) + 48
    let circLen := (Unbounded.encExtCircuit 1 ⟨n, c⟩).length
    let encGLen := (encList (Circuit.encGate Unbounded.encExtOp) c.code.1).length
    let outW := (c.outputs 0).toNat
    ∃ T, QMRuns headerQM w encHeaderState B
      ⟨4, 2 * n + 2 * encGLen + 2, n, c.size, circLen, 0, 1⟩
      ⟨6, 2 * n + 2 * encGLen + 2 + 2 * (Nat.bits outW).length,
        n, c.size, circLen, outW, 2 ^ (Nat.bits outW).length⟩ T := by
  intro w B circLen encGLen outW
  obtain ⟨hcirc_le, _, hg_le, hn_le⟩ :
      circLen ≤ w.length ∧ encGLen ≤ w.length ∧ c.size ≤ w.length ∧ n ≤ w.length :=
    inst_length_bounds c inp
  have hout_le : outW ≤ w.length := by
    have hlt : outW < n + c.size := (c.outputs 0).toNat_lt
    have hsum : n + c.size ≤ circLen := arity_add_size_le_circLen c
    omega
  set outBase := 2 * n + 2 * encGLen + 2
  have houtBase_le : outBase + 2 * (Nat.bits outW).length ≤ circLen := by
    dsimp only [outBase, circLen, encGLen, outW]
    enc_len [circ_layout, length_delimit_append, List.length_replicate]
  have hread_ow {off : ℕ} {b : Bool} (hoff : off < (delimit (Nat.bits outW)).length)
      (hb : (delimit (Nat.bits outW))[off]? = some b) :
      w[2 * (outBase + off) + 1]? = some b := by
    have h1 := getElem?_inst_outWire c inp hoff
    rw [show 2 * n + 1 + (2 * encGLen + 1) + off = outBase + off by
      dsimp only [outBase]; omega] at h1
    rw [List.getElem?_eq_getElem hoff] at hb
    exact h1.trans hb
  have hph45 : QMRuns headerQM w encHeaderState B
      ⟨4, outBase, n, c.size, circLen, 0, 1⟩
      ⟨4, outBase + 2 * (Nat.bits outW).length, n, c.size, circLen,
        (bitsFold 0 1 ((Nat.bits outW).take (Nat.bits outW).length)).1,
        (bitsFold 0 1 ((Nat.bits outW).take (Nat.bits outW).length)).2⟩
      (2 * (Nat.bits outW).length) :=
    QMRuns.loop2
      (fun k => HeaderState.mk 4 (outBase + 2 * k) n c.size circLen
        (bitsFold 0 1 ((Nat.bits outW).take k)).1 (bitsFold 0 1 ((Nat.bits outW).take k)).2)
      (fun k => HeaderState.mk 5 (outBase + 2 * k + 1) n c.size circLen
        (bitsFold 0 1 ((Nat.bits outW).take k)).1 (bitsFold 0 1 ((Nat.bits outW).take k)).2)
      (Nat.bits outW).length
      (headerState_enc_le w.length (ho := by simp [bitsFold]) (hp2 := by simp [bitsFold]))
      fun k hk => by
        obtain ⟨hv₀, hp₀, hv₁, hp₁⟩ := bitsFold_step_bounds hout_le hk
        have hnext_res := bitsFold_take_succ hk
        have hf := getElem?_delimit_append (Nat.bits outW) [] hk
        simp only [List.append_nil] at hf
        refine ⟨rfl, ?_, headerState_enc_le w.length, rfl, ?_, headerState_enc_le w.length⟩
        · rw [show headerQM.read w ⟨4, outBase + 2 * k, n, c.size, circLen,
            (bitsFold 0 1 ((Nat.bits outW).take k)).1, (bitsFold 0 1 ((Nat.bits outW).take k)).2⟩ =
            some true from hread_ow (by enc_len) hf.1]
          rfl
        · rw [show headerQM.read w ⟨5, outBase + 2 * k + 1, n, c.size, circLen,
            (bitsFold 0 1 ((Nat.bits outW).take k)).1, (bitsFold 0 1 ((Nat.bits outW).take k)).2⟩ =
            some (Nat.bits outW)[k] from hread_ow (by enc_len) hf.2, hnext_res]
          change HeaderState.mk 4 (outBase + 2 * k + 1 + 1) n c.size circLen _ _ = _
          congr 1
  rw [List.take_length, bitsFold_natBits] at hph45
  have hp2_le : 2 ^ (Nat.bits outW).length ≤ 2 * w.length + 1 :=
    (two_pow_bits_length_le outW).trans (by omega)
  refine ⟨_, hph45.step_of_end
    ⟨6, outBase + 2 * (Nat.bits outW).length, n, c.size, circLen, outW,
      2 ^ (Nat.bits outW).length⟩ rfl
    (by
      rw [show headerQM.read w ⟨4, outBase + 2 * (Nat.bits outW).length, n, c.size, circLen,
        outW, 2 ^ (Nat.bits outW).length⟩ = some false from
        hread_ow (by enc_len)
          (by simpa only [List.append_nil] using getElem?_delimit_append_length (Nat.bits outW) [])]
      rfl)
    (headerState_enc_le w.length)⟩

private theorem headerQM_runs (x : UnboundedXorCircuitValueInstance) :
    ∃ T, QMRuns headerQM (encUnboundedXorCircuitValue x) encHeaderState
      (32 * (Nat.log2 (encUnboundedXorCircuitValue x).length + 1) + 48)
      headerQM.init
      ⟨6, 2 * x.arity + 2 * (encList (Circuit.encGate Unbounded.encExtOp) x.circuit.code.1).length +
        2 + 2 * (Nat.bits (x.circuit.outputs 0).toNat).length,
        x.arity, x.circuit.size, (Unbounded.encExtCircuit 1 ⟨x.arity, x.circuit⟩).length,
        (x.circuit.outputs 0).toNat, 2 ^ (Nat.bits (x.circuit.outputs 0).toNat).length⟩ T := by
  rcases x with ⟨n, c, inp⟩
  obtain ⟨T₁, h₁⟩ := headerQM_scan_circ_and_n c inp
  obtain ⟨T₂, h₂⟩ := headerQM_count_gates c inp
  obtain ⟨T₃, h₃⟩ := headerQM_decode_outWire c inp
  exact ⟨_, (h₁.trans h₂).trans h₃⟩

/-- **Logspace header extraction**: `headerInfoOf` is computable in deterministic logarithmic space
directly from `encUnboundedXorCircuitValue`. -/
private theorem computableInLogSpace_headerInfo :
    ComputableInLogSpace headerInfoOf encUnboundedXorCircuitValue encHeaderInfo := by
  classical
  choose time hrun using headerQM_runs
  refine headerQM.computableInLogSpace headerQM_query_inSpace headerQM_next_inSpace
    headerQM_emit_inSpace headerQM_halted_inSpace headerQM_finish_inSpace time
    (fun x => by
      change headerQM.halted (headerQM.runFrom _ headerQM.init (time x)) = true
      rw [(hrun x).run_eq]; rfl)
    (fun x => by
      rw [QueryMachine.output_eq_finish_of_emit_nil _ _ (fun _ => rfl)]
      change encHeaderInfo (headerInfoOf x) =
        headerQM.finish (headerQM.runFrom _ headerQM.init (time x))
      rw [(hrun x).run_eq]; rfl)
    ⟨80, fun x t ht => by
      have hb : (encHeaderState (headerQM.run (encUnboundedXorCircuitValue x) t)).length ≤
          32 * (Nat.log2 (encUnboundedXorCircuitValue x).length + 1) + 48 := (hrun x).bound t ht
      have h1 : 1 ≤ Nat.log2 (encUnboundedXorCircuitValue x).length + 1 := Nat.succ_pos _
      omega⟩

/-- Header metadata has logarithmic encoded length in the circuit-value instance length. -/
theorem length_encHeaderInfo_le (x : UnboundedXorCircuitValueInstance) :
    (encHeaderInfo (headerInfoOf x)).length ≤
      16 * (Nat.log2 (encUnboundedXorCircuitValue x).length + 1) + 24 := by
  rcases x with ⟨n, c, inp⟩
  set L := (encUnboundedXorCircuitValue ⟨n, c, inp⟩).length
  obtain ⟨hcirc_le, -, hg_le, hn_le⟩ := inst_length_bounds c inp
  have hout_le : (c.outputs 0).toNat ≤ L := by
    have hlt := (c.outputs 0).toNat_lt
    have hsum := arity_add_size_le_circLen c
    omega
  have hsz : ∀ m ≤ L, (encNat m).length ≤ Nat.log2 L + 2 := fun m hm =>
    (length_encNat_le_log2 hm).trans (Nat.le_succ _)
  have h1 := hsz n hn_le
  have h2 := hsz c.size hg_le
  have h3 := hsz (c.outputs 0).toNat hout_le
  have h4 := hsz (Unbounded.encExtCircuit 1 ⟨n, c⟩).length hcirc_le
  enc_len [encHeaderInfo_apply, headerInfoOf]

/-- Charged logarithmic-space certificate for `headerInfoOf`. -/
theorem computableInSpace_headerInfo :
    ComputableInSpaceWithOutput headerInfoOf encUnboundedXorCircuitValue encHeaderInfo
      fun x => Nat.log2 (encUnboundedXorCircuitValue x).length :=
  computableInLogSpace_headerInfo.inSpace_of_length_log ⟨40, fun x => by
    have h := length_encHeaderInfo_le x
    have h1 : 1 ≤ Nat.log2 (encUnboundedXorCircuitValue x).length + 1 := Nat.succ_pos _
    omega⟩

/-! ### 4. Unified single-pass block evaluator `blockEvalQM` -/

/-- Runtime parameters for evaluating one block transition `(j, i)` with packed child inputs `k`. -/
structure BlockEvalParams where
  /-- Circuit input arity `n`. -/
  n : ℕ
  /-- Circuit gate count `g`. -/
  g : ℕ
  /-- Encoded circuit length `circLen`. -/
  circLen : ℕ
  /-- Block width `b ≥ 1`. -/
  b : ℕ
  /-- Chunk width `m`. -/
  m : ℕ
  /-- Chunk count `r`. -/
  r : ℕ
  /-- Target block index `j`. -/
  j : ℕ
  /-- Current recursion coordinate `i ≤ j`. -/
  i : ℕ
  /-- Packed child-input assignment `k < 2 ^ (2 * r * m)` (unused when `i = 0`). -/
  k : ℕ
  deriving DecidableEq

/-- Canonical binary encoding of `BlockEvalParams`. -/
enc_structure encBlockEvalParams : BlockEvalParams where
  n : encNat, g : encNat, circLen : encNat, b : encNat, m : encNat,
  r : encNat, j : encNat, i : encNat, k : encNat

/-- Register state of the unified block-evaluation `QueryMachine`. -/
structure BlockEvalState where
  /-- Fixed block-transition parameters. -/
  params : BlockEvalParams
  /-- Current control phase (`0..7`, halted at `7`). -/
  phase : ℕ
  /-- Byte/bit offset of the current gate inside `encGates`. -/
  gPos : ℕ
  /-- Index of the current gate (`0..g`). -/
  gateIdx : ℕ
  /-- Local bit offset inside the current `encGate`. -/
  loc : ℕ
  /-- Unary `ExtOp.toNat` accumulator for the current gate. -/
  opNum : ℕ
  /-- Decoded wire number accumulator. -/
  wireAcc : ℕ
  /-- Current bit weight `2 ^ bitIdx` while decoding `wireAcc`. -/
  pow2 : ℕ
  /-- Streaming Boolean accumulator for the current gate. -/
  cur : Bool
  /-- Bitmask holding the `outLen` already computed gate outputs of block `j`. -/
  outMask : ℕ
  /-- Current bit weight `2 ^ outLen` for appending to `outMask`. -/
  outPow2 : ℕ
  /-- Number of bits accumulated into `outMask` (`0..b`). -/
  outLen : ℕ

/-- Canonical binary encoding of `BlockEvalState`. -/
enc_structure encBlockEvalState : BlockEvalState where
  params : encBlockEvalParams, phase : encNat, gPos : encNat, gateIdx : encNat,
  loc : encNat, opNum : encNat, wireAcc : encNat, pow2 : encNat,
  cur : encBool, outMask : encNat, outPow2 : encNat, outLen : encNat

/-- Initial `BlockEvalState` for parameters `p`. -/
@[expose] def blockEvalInit (p : BlockEvalParams) : BlockEvalState :=
  ⟨p, 0, 0, 0, 0, 0, 0, 1, false, 0, 1, 0⟩

/-- One step of applying a decoded wire `w` to `cur` during phase 4 (non-input cases). -/
private def applyDecodedWire (s : BlockEvalState) : BlockEvalState :=
  let p := s.params
  let k := opKindOfNat s.opNum
  let loc' := s.loc + 1
  if p.i = 0 ∧ s.wireAcc < p.n then
    { s with phase := 6, loc := loc' }
  else if 0 < p.i ∧ p.n + (p.i - 1) * p.b ≤ s.wireAcc ∧ s.wireAcc < p.n + p.i * p.b then
    let bit := p.k.testBit (p.r * p.m + (s.wireAcc - (p.n + (p.i - 1) * p.b)))
    { s with phase := 3, loc := loc', cur := opStep k s.cur bit }
  else if p.i = p.j ∧ p.n + p.j * p.b ≤ s.wireAcc ∧ s.wireAcc < p.n + p.j * p.b + s.outLen then
    let bit := s.outMask.testBit (s.wireAcc - (p.n + p.j * p.b))
    { s with phase := 3, loc := loc', cur := opStep k s.cur bit }
  else
    { s with phase := 3, loc := loc' }

/-- Unified single-pass `QueryMachine` evaluating block transition `(j, i)` into `outMask`. -/
def blockEvalQM : QueryMachine BlockEvalState where
  init := blockEvalInit ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  query s :=
    let p := s.params
    if s.phase = 1 then 4 * p.n + 4 * s.gPos + 5
    else if s.phase = 2 then 4 * p.n + 4 * (s.gPos + 4 * s.opNum + 1) + 5
    else if s.phase = 3 then 4 * p.n + 4 * (s.gPos + 2 * s.loc) + 5
    else if s.phase = 4 ∨ s.phase = 5 then 4 * p.n + 4 * (s.gPos + 2 * s.loc + 1) + 5
    else if s.phase = 6 then 2 * p.circLen + 1 + s.wireAcc
    else 0
  next q :=
    let s := q.1
    let p := s.params
    let b := q.2.getD false
    if s.phase = 0 then
      if p.b ≤ s.outLen then
        { s with phase := 7 }
      else if p.g ≤ s.gateIdx then
        { s with outPow2 := 2 * s.outPow2, outLen := s.outLen + 1 }
      else if s.gateIdx < p.j * p.b then
        { s with phase := 1 }
      else
        { s with phase := 2, opNum := 0, loc := 0 }
    else if s.phase = 1 then
      if b then { s with gPos := s.gPos + 2 }
      else { s with phase := 0, gPos := s.gPos + 1, gateIdx := s.gateIdx + 1 }
    else if s.phase = 2 then
      if b then { s with opNum := s.opNum + 1 }
      else
        let initCur :=
          if p.i = 0 then opInit (opKindOfNat s.opNum)
          else p.k.testBit s.outLen
        { s with phase := 3, loc := 2 * s.opNum + 1, cur := initCur }
    else if s.phase = 3 then
      if b then { s with phase := 4, wireAcc := 0, pow2 := 1 }
      else
        let mask' := if s.cur then s.outMask + s.outPow2 else s.outMask
        { s with
          phase := 0,
          gPos := s.gPos + 2 * s.loc + 1,
          gateIdx := s.gateIdx + 1,
          opNum := 0,
          loc := 0,
          wireAcc := 0,
          pow2 := 1,
          cur := false,
          outMask := mask',
          outPow2 := 2 * s.outPow2,
          outLen := s.outLen + 1 }
    else if s.phase = 4 then
      if b then { s with phase := 5, loc := s.loc + 1 }
      else applyDecodedWire s
    else if s.phase = 5 then
      { s with
        phase := 4,
        loc := s.loc + 1,
        wireAcc := if b then s.wireAcc + s.pow2 else s.wireAcc,
        pow2 := 2 * s.pow2 }
    else if s.phase = 6 then
      { s with phase := 3, cur := opStep (opKindOfNat s.opNum) s.cur b }
    else s
  emit _ := []
  halted s := decide (s.phase = 7)
  finish _ := []

/-- Native linear-space certificate for `blockEvalInit`. -/
theorem blockEvalInit_inSpace :
    ComputableInSpaceWithOutput blockEvalInit encBlockEvalParams encBlockEvalState
      fun p => (encBlockEvalParams p).length := by
  space [blockEvalInit]

theorem blockEvalQM_query_inSpace :
    ComputableInSpaceWithOutput blockEvalQM.query encBlockEvalState encNat
      fun s => (encBlockEvalState s).length := by
  space [blockEvalQM]

private theorem applyDecodedWire_inSpace :
    ComputableInSpaceWithOutput applyDecodedWire encBlockEvalState encBlockEvalState
      fun s => (encBlockEvalState s).length := by
  space [applyDecodedWire, opKindOfNat, opStep]

attribute [local fun_prop] applyDecodedWire_inSpace

theorem blockEvalQM_next_inSpace :
    ComputableInSpaceWithOutput blockEvalQM.next (QueryMachine.encStateRead encBlockEvalState)
      encBlockEvalState
      fun p => (QueryMachine.encStateRead encBlockEvalState p).length := by
  space [blockEvalQM, opKindOfNat, opInit, opStep]

theorem blockEvalQM_halted_inSpace :
    ComputableInSpaceWithOutput blockEvalQM.halted encBlockEvalState encBool
      fun s => (encBlockEvalState s).length := by
  space [blockEvalQM]

/-- Explicit physical state-encoding bound for `blockEvalQM`. -/
@[expose] def blockEvalSpaceBound (paramsLen b L : ℕ) : ℕ :=
  2 * paramsLen + 8 * b + 36 * (Nat.log2 L + 1) + 96

private theorem blockEvalState_enc_le (L : ℕ) {p : BlockEvalParams}
    {ph gPos gateIdx loc opNum wireAcc pow2 : ℕ} {cur : Bool}
    {outMask outPow2 outLen : ℕ}
    (hph : ph ≤ 7 := by omega) (hgPos : gPos ≤ L := by omega)
    (hgi : gateIdx ≤ L := by omega) (hloc : loc ≤ L := by omega)
    (hop : opNum ≤ L := by omega) (hwa : wireAcc ≤ L := by omega)
    (hp2 : pow2 ≤ 2 * L + 1 := by omega)
    (hmask : outMask < 2 ^ p.b := by first | exact Nat.two_pow_pos _ | assumption | omega)
    (hop2 : outPow2 ≤ 2 ^ p.b := by first | exact Nat.one_le_two_pow | assumption | omega)
    (holen : outLen ≤ p.b := by omega) :
    (encBlockEvalState ⟨p, ph, gPos, gateIdx, loc, opNum, wireAcc, pow2, cur,
      outMask, outPow2, outLen⟩).length ≤
      blockEvalSpaceBound (encBlockEvalParams p).length p.b L := by
  have hszL {m : ℕ} (hm : m ≤ 2 * L + 1) : (encNat m).length ≤ Nat.log2 L + 3 :=
    length_encNat_le_log2_add (k := 2) (by omega)
  have h0 : (encNat ph).length ≤ 3 := by
    rw [length_encNat_eq_size]
    exact Nat.size_le.mpr (by omega)
  have h1 := hszL (by omega : gPos ≤ 2 * L + 1)
  have h2 := hszL (by omega : gateIdx ≤ 2 * L + 1)
  have h3 := hszL (by omega : loc ≤ 2 * L + 1)
  have h4 := hszL (by omega : opNum ≤ 2 * L + 1)
  have h5 := hszL (by omega : wireAcc ≤ 2 * L + 1)
  have h6 := hszL hp2
  have h7 : (encNat outMask).length ≤ p.b := by
    rw [length_encNat_eq_size]; exact Nat.size_le.mpr hmask
  have h8 : (encNat outPow2).length ≤ p.b + 1 := by
    rw [length_encNat_eq_size]
    exact Nat.size_le.mpr (hop2.trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)))
  have h9 : (encNat outLen).length ≤ p.b := by
    rw [length_encNat_eq_size]
    exact Nat.size_le.mpr (holen.trans_lt Nat.lt_two_pow_self)
  dsimp only [blockEvalSpaceBound]
  enc_len [encBlockEvalState_apply]

/-- Skip the first `m ≤ min (p.j * p.b) c.size` gates in `blockEvalQM`. -/
private theorem blockEvalQM_skip_gates {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) (p : BlockEvalParams) (hn : p.n = n) (hg : p.g = c.size)
    (m : ℕ) (hm : m ≤ min (p.j * p.b) c.size) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    ∃ T, QMRuns blockEvalQM w encBlockEvalState
      (blockEvalSpaceBound (encBlockEvalParams p).length p.b w.length)
      (blockEvalInit p)
      ⟨p, 0, (encList (Circuit.encGate Unbounded.encExtOp) (c.code.1.take m)).length,
        m, 0, 0, 0, 1, false, 0, 1, 0⟩ T := by
  intro w
  set B := blockEvalSpaceBound (encBlockEvalParams p).length p.b w.length
  set encG := encList (Circuit.encGate Unbounded.encExtOp) c.code.1
  obtain ⟨_, hencG_le, hg_le, _⟩ :
      (Unbounded.encExtCircuit 1 ⟨n, c⟩).length ≤ w.length ∧
        encG.length ≤ w.length ∧ c.size ≤ w.length ∧ n ≤ w.length := inst_length_bounds c x
  have hcsize_eq : c.code.1.length = c.size := Circuit.length_code_fst c
  induction m with
  | zero => exact ⟨0, QMRuns.refl (blockEvalState_enc_le w.length)⟩
  | succ m ih =>
    obtain ⟨T₁, h₁⟩ := ih (by omega)
    have hm_lt_jb : m < p.j * p.b := by omega
    have hm_lt_g : m < c.code.1.length := by omega
    have hb_pos : 0 < p.b := by
      by_contra h0
      have : p.b = 0 := by omega
      rw [this, Nat.mul_zero] at hm_lt_jb
      omega
    obtain ⟨hsplit, hpos_end⟩ := encGate_split_pos_end c hm_lt_g
    set g₀ := c.code.1[m]'hm_lt_g
    set pos₀ := (encList (Circuit.encGate Unbounded.encExtOp) (c.code.1.take m)).length
    set gLen := (Circuit.encGate Unbounded.encExtOp g₀).length
    change pos₀ + (2 * gLen + 1) ≤ encG.length at hpos_end
    have h0to1 := h₁.step_of_end ⟨p, 1, pos₀, m, 0, 0, 0, 1, false, 0, 1, 0⟩ rfl
      (by
        have hnotb : ¬ (p.b ≤ 0) := by omega
        have hnotg : ¬ (p.g ≤ m) := by omega
        simp [blockEvalQM, hnotb, hnotg, hm_lt_jb])
      (blockEvalState_enc_le w.length)
    have hread1 {off : ℕ} {b : Bool}
        (hoff : off < (delimit (Circuit.encGate Unbounded.encExtOp g₀)).length)
        (hb : (delimit (Circuit.encGate Unbounded.encExtOp g₀) ++
          encList (Circuit.encGate Unbounded.encExtOp) (c.code.1.drop (m + 1)))[off]? = some b) :
        blockEvalQM.read w ⟨p, 1, pos₀ + off, m, 0, 0, 0, 1, false, 0, 1, 0⟩ = some b := by
      change w[4 * p.n + 4 * (pos₀ + off) + 5]? = some b
      rw [hn]
      exact getElem?_inst_gate_frame c x hsplit hoff hb
    have hloop1 : QMRuns blockEvalQM w encBlockEvalState B
        ⟨p, 1, pos₀, m, 0, 0, 0, 1, false, 0, 1, 0⟩
        ⟨p, 1, pos₀ + 2 * gLen, m, 0, 0, 0, 1, false, 0, 1, 0⟩ gLen :=
      QMRuns.loop (fun k => BlockEvalState.mk p 1 (pos₀ + 2 * k) m 0 0 0 1 false 0 1 0) gLen
        (blockEvalState_enc_le w.length)
        (fun _ _ => rfl)
        (fun k hk => by
          rw [hread1 (two_mul_lt_length_delimit hk.le) (getElem?_delimit_append _ _ hk).1]
          change BlockEvalState.mk p 1 (pos₀ + 2 * k + 2) m 0 0 0 1 false 0 1 0 = _
          congr 1)
        (fun k hk => blockEvalState_enc_le w.length)
    have h1to0 := (h0to1.trans hloop1).step_of_end
      ⟨p, 0, pos₀ + (2 * gLen + 1), m + 1, 0, 0, 0, 1, false, 0, 1, 0⟩ rfl
      (by
        rw [hread1 (two_mul_lt_length_delimit le_rfl) (getElem?_delimit_append_length _ _)]
        change BlockEvalState.mk p 0 (pos₀ + 2 * gLen + 1) (m + 1) 0 0 0 1 false 0 1 0 = _
        congr 1)
      (blockEvalState_enc_le w.length)
    rw [length_encList_take_succ (Circuit.encGate Unbounded.encExtOp) hm_lt_g]
    exact ⟨_, h1to0⟩

private theorem activeGate_bounds {n len b mask v : ℕ}
    (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (hlen : len + 1 ≤ b) (hv_lt : v < c.code.1.length) (hmask_lt : mask < 2 ^ len)
    {w : List Bool} (hw : w = encUnboundedXorCircuitValue ⟨n, c, x⟩ := by rfl)
    {g₀ : Unbounded.ExtOp × List ℕ} (hg₀ : g₀ = c.code.1[v] := by rfl)
    {pos₀ : ℕ}
    (hpos₀ : pos₀ = (encList (Circuit.encGate Unbounded.encExtOp) (c.code.1.take v)).length :=
      by rfl)
    {gLen : ℕ} (hgLen : gLen = (Circuit.encGate Unbounded.encExtOp g₀).length := by rfl) :
    (Unbounded.encExtCircuit 1 ⟨n, c⟩).length ≤ w.length ∧
    (encList (Circuit.encGate Unbounded.encExtOp) c.code.1).length ≤ w.length ∧
    c.size ≤ w.length ∧
    2 ^ len ≤ 2 ^ b ∧ mask < 2 ^ b ∧
    c.code.1 = c.code.1.take v ++ g₀ :: c.code.1.drop (v + 1) ∧
    pos₀ + (2 * gLen + 1) ≤ (encList (Circuit.encGate Unbounded.encExtOp) c.code.1).length ∧
    Circuit.encGate Unbounded.encExtOp g₀ =
      delimit (List.replicate g₀.1.toNat true) ++ encList encNat g₀.2 ∧
    2 * g₀.1.toNat + 1 ≤ gLen := by
  subst hw hg₀ hpos₀ hgLen
  obtain ⟨hcirc_le, hencG_le, hg_le, _⟩ := inst_length_bounds c x
  have hpow_le : 2 ^ len ≤ 2 ^ b := Nat.pow_le_pow_right Nat.one_lt_two.le (by omega)
  obtain ⟨hsplit, hpos_end⟩ := encGate_split_pos_end c hv_lt
  obtain ⟨hlay, hop_len⟩ := encGate_extOp_layout c.code.1[v]
  exact ⟨hcirc_le, hencG_le, hg_le, hpow_le, lt_of_lt_of_le hmask_lt hpow_le,
    hsplit, hpos_end, hlay, hop_len⟩

private theorem getElem?_inst_gate_bit {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) {gs₁ gs₂ : List (Unbounded.ExtOp × List ℕ)}
    {g₀ : Unbounded.ExtOp × List ℕ} (hsplit : c.code.1 = gs₁ ++ g₀ :: gs₂)
    {idx : ℕ} {b : Bool} (hidx : idx < (Circuit.encGate Unbounded.encExtOp g₀).length)
    (hbit : (Circuit.encGate Unbounded.encExtOp g₀)[idx] = b) :
    (encUnboundedXorCircuitValue ⟨n, c, x⟩)[4 * n +
      4 * ((encList (Circuit.encGate Unbounded.encExtOp) gs₁).length + (2 * idx + 1)) + 5]? =
      some b := by
  have hf := (getElem?_delimit_append (Circuit.encGate Unbounded.encExtOp g₀)
    (encList (Circuit.encGate Unbounded.encExtOp) gs₂) hidx).2
  rw [hbit] at hf
  exact getElem?_inst_gate_frame c x hsplit (two_mul_add_one_lt_length_delimit hidx) hf

/-- Phases 0→2→3 of `blockEvalQM`: read unary opcode `g₀.1.toNat` and initialize `cur`. -/
private theorem blockEvalQM_read_op {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) (p : BlockEvalParams) (hn : p.n = n) (hg : p.g = c.size)
    {len mask : ℕ} (hlen : len + 1 ≤ p.b) (hlt_g : p.j * p.b + len < c.size)
    (hmask_lt : mask < 2 ^ len) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    let v := p.j * p.b + len
    let g₀ := c.code.1[v]'(by rw [Circuit.length_code_fst]; exact hlt_g)
    let pos₀ := (encList (Circuit.encGate Unbounded.encExtOp) (c.code.1.take v)).length
    let initCur := if p.i = 0 then opInit (opKindOfNat g₀.1.toNat) else p.k.testBit len
    ∃ T, QMRuns blockEvalQM w encBlockEvalState
      (blockEvalSpaceBound (encBlockEvalParams p).length p.b w.length)
      ⟨p, 0, pos₀, v, 0, 0, 0, 1, false, mask, 2 ^ len, len⟩
      ⟨p, 3, pos₀, v, 2 * g₀.1.toNat + 1, g₀.1.toNat, 0, 1, initCur, mask, 2 ^ len, len⟩ T := by
  intro w v g₀ pos₀ initCur
  set B := blockEvalSpaceBound (encBlockEvalParams p).length p.b w.length
  have hv_lt : v < c.code.1.length := (Circuit.length_code_fst c).symm ▸ hlt_g
  set gLen := (Circuit.encGate Unbounded.encExtOp g₀).length
  obtain ⟨_, hencG_le, hg_le, hpow_le, hmask_lt_b, hsplit, hpos_end, hgate_layout, hop_len⟩ :=
    activeGate_bounds c x hlen hv_lt hmask_lt (w := w) (g₀ := g₀) (pos₀ := pos₀) (gLen := gLen)
  have h0to2 : QMRuns blockEvalQM w encBlockEvalState B
      ⟨p, 0, pos₀, v, 0, 0, 0, 1, false, mask, 2 ^ len, len⟩
      ⟨p, 2, pos₀, v, 0, 0, 0, 1, false, mask, 2 ^ len, len⟩ 1 := by
    refine QMRuns.step rfl ?_ (blockEvalState_enc_le w.length) (blockEvalState_enc_le w.length)
    have h1 : ¬ (p.b ≤ len) := by omega
    have h2 : ¬ (p.g ≤ v) := by omega
    have h3 : ¬ (v < p.j * p.b) := by omega
    simp [blockEvalQM, h1, h2, h3]
  have hread_op {u : ℕ} {b : Bool} (hloc : 2 * u < gLen)
      (hget : (Circuit.encGate Unbounded.encExtOp g₀)[2 * u]? = some b) :
      blockEvalQM.read w ⟨p, 2, pos₀, v, 0, u, 0, 1, false, mask, 2 ^ len, len⟩ = some b := by
    have hbit : (Circuit.encGate Unbounded.encExtOp g₀)[2 * u] = b := by
      rw [List.getElem?_eq_getElem hloc] at hget
      exact Option.some.inj hget
    change w[4 * p.n + 4 * (pos₀ + 4 * u + 1) + 5]? = some b
    rw [hn, show pos₀ + 4 * u + 1 = pos₀ + (2 * (2 * u) + 1) by ring]
    exact getElem?_inst_gate_bit c x hsplit hloc hbit
  have hph2 : QMRuns blockEvalQM w encBlockEvalState B
      ⟨p, 2, pos₀, v, 0, 0, 0, 1, false, mask, 2 ^ len, len⟩
      ⟨p, 2, pos₀, v, 0, g₀.1.toNat, 0, 1, false, mask, 2 ^ len, len⟩ g₀.1.toNat :=
    QMRuns.loop (fun u => BlockEvalState.mk p 2 pos₀ v 0 u 0 1 false mask (2 ^ len) len)
      g₀.1.toNat
      (blockEvalState_enc_le w.length)
      (fun _ _ => rfl)
      (fun u hu => by
        rw [hread_op (by omega) (by
          rw [hgate_layout]
          exact (getElem?_delimit_append (List.replicate g₀.1.toNat true) _ (by simpa using hu)).1)]
        rfl)
      (fun u hu => blockEvalState_enc_le w.length)
  refine ⟨_, (h0to2.trans hph2).step_of_end
    ⟨p, 3, pos₀, v, 2 * g₀.1.toNat + 1, g₀.1.toNat, 0, 1, initCur, mask, 2 ^ len, len⟩ rfl
    (by
      rw [hread_op (by omega) (by
        rw [hgate_layout]
        simpa only [List.length_replicate] using
          getElem?_delimit_append_length (List.replicate g₀.1.toNat true) (encList encNat g₀.2))]
      rfl)
    (blockEvalState_enc_le w.length)⟩

/-- Phases 4→5 of `blockEvalQM`: decode little-endian wire `wire` at offset `locA` inside gate `g₀`.
-/
private theorem blockEvalQM_decode_wire {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) (p : BlockEvalParams) (hn : p.n = n)
    {len mask v locA wire : ℕ} {curA : Bool} (hlen : len + 1 ≤ p.b) (hv_lt : v < c.code.1.length)
    (hmask_lt : mask < 2 ^ len)
    {ws₁ ws₂ : List ℕ} (hws : c.code.1[v].2 = ws₁ ++ wire :: ws₂)
    (hlocA : locA = 2 * c.code.1[v].1.toNat + 1 + (encList encNat ws₁).length)
    (hwire_le : wire ≤ (encUnboundedXorCircuitValue ⟨n, c, x⟩).length) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    let g₀ := c.code.1[v]
    let pos₀ := (encList (Circuit.encGate Unbounded.encExtOp) (c.code.1.take v)).length
    QMRuns blockEvalQM w encBlockEvalState
      (blockEvalSpaceBound (encBlockEvalParams p).length p.b w.length)
      ⟨p, 4, pos₀, v, locA, g₀.1.toNat, 0, 1, curA, mask, 2 ^ len, len⟩
      ⟨p, 4, pos₀, v, locA + 2 * (Nat.bits wire).length, g₀.1.toNat, wire,
        2 ^ (Nat.bits wire).length, curA, mask, 2 ^ len, len⟩ (2 * (Nat.bits wire).length) := by
  intro w g₀ pos₀
  set B := blockEvalSpaceBound (encBlockEvalParams p).length p.b w.length
  change wire ≤ w.length at hwire_le
  change locA = 2 * g₀.1.toNat + 1 + (encList encNat ws₁).length at hlocA
  have hcsize_eq : c.code.1.length = c.size := Circuit.length_code_fst c
  set gLen := (Circuit.encGate Unbounded.encExtOp g₀).length
  obtain ⟨_, hencG_le, hg_le, hpow_le, hmask_lt_b, hsplit, hpos_end, hgate_layout, _⟩ :=
    activeGate_bounds c x hlen hv_lt hmask_lt (w := w) (g₀ := g₀) (pos₀ := pos₀) (gLen := gLen)
  have hgate_ws : Circuit.encGate Unbounded.encExtOp g₀ =
      (delimit (List.replicate g₀.1.toNat true) ++ encList encNat ws₁) ++
        (delimit (Nat.bits wire) ++ encList encNat ws₂) := by
    rw [hgate_layout, show g₀.2 = ws₁ ++ wire :: ws₂ from hws, encList_append, encList_cons,
      encNat_apply]
    simp only [List.append_assoc]
  have hpreLen :
      (delimit (List.replicate g₀.1.toNat true) ++ encList encNat ws₁).length = locA := by
    rw [List.length_append, length_delimit, List.length_replicate, hlocA]
  have hlocA_end : locA + (2 * (Nat.bits wire).length + 1) ≤ gLen := by
    dsimp only [gLen]
    enc_len [hgate_ws, hpreLen]
  have hread_bit {ph off wa p2 : ℕ} (hph : ph = 4 ∨ ph = 5) {b : Bool} (hoff : locA + off < gLen)
      (hget : (delimit (Nat.bits wire) ++ encList encNat ws₂)[off]? = some b) :
      blockEvalQM.read w
        ⟨p, ph, pos₀, v, locA + off, g₀.1.toNat, wa, p2, curA, mask, 2 ^ len, len⟩ =
        some b := by
    have hbit : (Circuit.encGate Unbounded.encExtOp g₀)[locA + off] = b := by
      have hg : (Circuit.encGate Unbounded.encExtOp g₀)[locA + off]? = some b := by
        rw [hgate_ws, List.getElem?_append_right (by omega), hpreLen, Nat.add_sub_cancel_left]
        exact hget
      rw [List.getElem?_eq_getElem hoff] at hg
      exact Option.some.inj hg
    have hq : blockEvalQM.query ⟨p, ph, pos₀, v, locA + off, g₀.1.toNat, wa, p2, curA, mask,
        2 ^ len, len⟩ = 4 * p.n + 4 * (pos₀ + 2 * (locA + off) + 1) + 5 := by
      rcases hph with rfl | rfl <;> rfl
    change w[blockEvalQM.query _]? = some b
    rw [hq, hn, Nat.add_assoc pos₀]
    exact getElem?_inst_gate_bit c x hsplit hoff hbit
  have hloop : QMRuns blockEvalQM w encBlockEvalState B
      ⟨p, 4, pos₀, v, locA, g₀.1.toNat, 0, 1, curA, mask, 2 ^ len, len⟩
      ⟨p, 4, pos₀, v, locA + 2 * (Nat.bits wire).length, g₀.1.toNat,
        (bitsFold 0 1 ((Nat.bits wire).take (Nat.bits wire).length)).1,
        (bitsFold 0 1 ((Nat.bits wire).take (Nat.bits wire).length)).2,
        curA, mask, 2 ^ len, len⟩ (2 * (Nat.bits wire).length) :=
    QMRuns.loop2
      (fun d => BlockEvalState.mk p 4 pos₀ v (locA + 2 * d) g₀.1.toNat
        (bitsFold 0 1 ((Nat.bits wire).take d)).1 (bitsFold 0 1 ((Nat.bits wire).take d)).2
        curA mask (2 ^ len) len)
      (fun d => BlockEvalState.mk p 5 pos₀ v (locA + (2 * d + 1)) g₀.1.toNat
        (bitsFold 0 1 ((Nat.bits wire).take d)).1 (bitsFold 0 1 ((Nat.bits wire).take d)).2
        curA mask (2 ^ len) len)
      (Nat.bits wire).length
      (blockEvalState_enc_le w.length (hwa := by simp [bitsFold]) (hp2 := by simp [bitsFold]))
      fun d hd => by
        obtain ⟨hv₀, hp₀, hv₁, hp₁⟩ := bitsFold_step_bounds hwire_le hd
        have hnext_res := bitsFold_take_succ hd
        have hf := getElem?_delimit_append (Nat.bits wire) (encList encNat ws₂) hd
        refine ⟨rfl, ?_, blockEvalState_enc_le w.length, rfl, ?_, blockEvalState_enc_le w.length⟩
        · rw [hread_bit (Or.inl rfl) (by omega) hf.1]
          change BlockEvalState.mk p 5 pos₀ v (locA + 2 * d + 1) _ _ _ _ _ _ _ = _
          congr 1
        · rw [hread_bit (Or.inr rfl) (by omega) hf.2, hnext_res]
          change BlockEvalState.mk p 4 pos₀ v (locA + (2 * d + 1) + 1) g₀.1.toNat _ _
            curA mask (2 ^ len) len = _
          congr 1
  rwa [List.take_length, bitsFold_natBits] at hloop

/-- Apply a decoded wire `wire` at the delimiter `false` (Phase 4, plus Phase 6 if input wire). -/
private theorem blockEvalQM_apply_wire {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) (p : BlockEvalParams) (hn : p.n = n)
    (hcirc : p.circLen = (Unbounded.encExtCircuit 1 ⟨n, c⟩).length)
    {len mask v locEnd wire : ℕ} {curA : Bool} (hlen : len + 1 ≤ p.b) (hv_lt : v < c.code.1.length)
    (hmask_lt : mask < 2 ^ len)
    (hmask_tb : ∀ u, mask.testBit u =
      (decide (u < len) &&
        (evalBlockPrefix n c.code.1 (List.ofFn x) p.b p.j p.i
          (fun t => p.k.testBit t) (fun t => p.k.testBit (p.r * p.m + t)) len).getD u false))
    (hloc_le : locEnd + 1 ≤ (Circuit.encGate Unbounded.encExtOp c.code.1[v]).length)
    (hwire_le : wire ≤ (encUnboundedXorCircuitValue ⟨n, c, x⟩).length)
    (hr4 : blockEvalQM.read (encUnboundedXorCircuitValue ⟨n, c, x⟩)
      ⟨p, 4, (encList (Circuit.encGate Unbounded.encExtOp) (c.code.1.take v)).length, v,
        locEnd, c.code.1[v].1.toNat, wire, 2 ^ (Nat.bits wire).length, curA, mask, 2 ^ len, len⟩ =
      some false) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    let g₀ := c.code.1[v]
    let pos₀ := (encList (Circuit.encGate Unbounded.encExtOp) (c.code.1.take v)).length
    let kOp := opKindOfNat g₀.1.toNat
    let nextCur :=
      if p.i = 0 ∧ wire < n then opStep kOp curA ((List.ofFn x).getD wire false)
      else if 0 < p.i ∧ n + (p.i - 1) * p.b ≤ wire ∧ wire < n + p.i * p.b then
        opStep kOp curA (p.k.testBit (p.r * p.m + (wire - (n + (p.i - 1) * p.b))))
      else if p.i = p.j ∧ n + p.j * p.b ≤ wire ∧ wire < n + p.j * p.b + len then
        opStep kOp curA ((evalBlockPrefix n c.code.1 (List.ofFn x) p.b p.j p.i
          (fun t => p.k.testBit t) (fun t => p.k.testBit (p.r * p.m + t)) len).getD
            (wire - (n + p.j * p.b)) false)
      else curA
    ∃ T, QMRuns blockEvalQM w encBlockEvalState
      (blockEvalSpaceBound (encBlockEvalParams p).length p.b w.length)
      ⟨p, 4, pos₀, v, locEnd, g₀.1.toNat, wire, 2 ^ (Nat.bits wire).length, curA,
        mask, 2 ^ len, len⟩
      ⟨p, 3, pos₀, v, locEnd + 1, g₀.1.toNat, wire, 2 ^ (Nat.bits wire).length, nextCur,
        mask, 2 ^ len, len⟩ T := by
  intro w g₀ pos₀ kOp nextCur
  set B := blockEvalSpaceBound (encBlockEvalParams p).length p.b w.length
  change wire ≤ w.length at hwire_le
  change locEnd + 1 ≤ (Circuit.encGate Unbounded.encExtOp g₀).length at hloc_le
  have hcsize_eq : c.code.1.length = c.size := Circuit.length_code_fst c
  obtain ⟨_, hencG_le, hg_le, hpow_le, hmask_lt_b, _, hpos_end, _, hop_len⟩ :=
    activeGate_bounds c x hlen hv_lt hmask_lt (w := w) (g₀ := g₀) (pos₀ := pos₀)
  have hp2_w_le : 2 ^ (Nat.bits wire).length ≤ 2 * w.length + 1 :=
    (two_pow_bits_length_le wire).trans (by omega)
  by_cases h1 : p.i = 0 ∧ wire < n
  · have hst4 : QMRuns blockEvalQM w encBlockEvalState B
        ⟨p, 4, pos₀, v, locEnd, g₀.1.toNat, wire, 2 ^ (Nat.bits wire).length, curA,
          mask, 2 ^ len, len⟩
        ⟨p, 6, pos₀, v, locEnd + 1, g₀.1.toNat, wire, 2 ^ (Nat.bits wire).length, curA,
          mask, 2 ^ len, len⟩ 1 := by
      refine QMRuns.step rfl ?_ (blockEvalState_enc_le w.length) (blockEvalState_enc_le w.length)
      rw [hr4]
      change applyDecodedWire ⟨p, 4, pos₀, v, locEnd, g₀.1.toNat, wire,
        2 ^ (Nat.bits wire).length, curA, mask, 2 ^ len, len⟩ = _
      dsimp only [applyDecodedWire]
      rw [hn]
      split_ifs
      rfl
    refine ⟨_, hst4.step_of_end
      ⟨p, 3, pos₀, v, locEnd + 1, g₀.1.toNat, wire, 2 ^ (Nat.bits wire).length, nextCur,
        mask, 2 ^ len, len⟩ rfl
      (by
        have hr6 : blockEvalQM.read w ⟨p, 6, pos₀, v, locEnd + 1, g₀.1.toNat, wire,
            2 ^ (Nat.bits wire).length, curA, mask, 2 ^ len, len⟩ = some (x ⟨wire, h1.2⟩) := by
          change w[2 * p.circLen + 1 + wire]? = some (x ⟨wire, h1.2⟩)
          rw [hcirc]
          exact getElem?_inst_input c x h1.2
        rw [hr6]
        change BlockEvalState.mk p 3 pos₀ v (locEnd + 1) g₀.1.toNat wire
          (2 ^ (Nat.bits wire).length) (opStep kOp curA (x ⟨wire, h1.2⟩))
          mask (2 ^ len) len = _
        dsimp only [nextCur]
        split_ifs
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left h1.2,
          Option.getD_some])
      (blockEvalState_enc_le w.length)⟩
  · refine ⟨1, QMRuns.step rfl ?_ (blockEvalState_enc_le w.length)
      (blockEvalState_enc_le w.length)⟩
    rw [hr4]
    change applyDecodedWire ⟨p, 4, pos₀, v, locEnd, g₀.1.toNat, wire,
      2 ^ (Nat.bits wire).length, curA, mask, 2 ^ len, len⟩ = _
    dsimp only [applyDecodedWire, nextCur, kOp]
    rw [hn]
    split_ifs with h2' h3'
    · rfl
    · have hu_lt : wire - (n + p.j * p.b) < len := by omega
      have htb := hmask_tb (wire - (n + p.j * p.b))
      simp only [hu_lt, decide_true, Bool.true_and] at htb
      rw [htb]
    · rfl

/-- Phases 3–6 of `blockEvalQM`: fold over the first `a` fan-in wires of active gate `g₀`. -/
private theorem blockEvalQM_wire_loop {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) (p : BlockEvalParams) (hn : p.n = n)
    (hcirc : p.circLen = (Unbounded.encExtCircuit 1 ⟨n, c⟩).length)
    {len mask : ℕ} (hlen : len + 1 ≤ p.b) (hlt_g : p.j * p.b + len < c.size)
    (hmask_lt : mask < 2 ^ len)
    (hmask_tb : ∀ u, mask.testBit u =
      (decide (u < len) &&
        (evalBlockPrefix n c.code.1 (List.ofFn x) p.b p.j p.i
          (fun t => p.k.testBit t) (fun t => p.k.testBit (p.r * p.m + t)) len).getD u false))
    (a : ℕ)
    (ha : a ≤ (c.code.1[p.j * p.b + len]'(by rw [Circuit.length_code_fst]; exact hlt_g)).2.length) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    let v := p.j * p.b + len
    let g₀ := c.code.1[v]'(by rw [Circuit.length_code_fst]; exact hlt_g)
    let pos₀ := (encList (Circuit.encGate Unbounded.encExtOp) (c.code.1.take v)).length
    let kOp := opKindOfNat g₀.1.toNat
    let initCur := if p.i = 0 then opInit kOp else p.k.testBit len
    let pref := evalBlockPrefix n c.code.1 (List.ofFn x) p.b p.j p.i
      (fun t => p.k.testBit t) (fun t => p.k.testBit (p.r * p.m + t)) len
    let stepWire : Bool → ℕ → Bool := fun cur wire =>
      if p.i = 0 ∧ wire < n then opStep kOp cur ((List.ofFn x).getD wire false)
      else if 0 < p.i ∧ n + (p.i - 1) * p.b ≤ wire ∧ wire < n + p.i * p.b then
        opStep kOp cur (p.k.testBit (p.r * p.m + (wire - (n + (p.i - 1) * p.b))))
      else if p.i = p.j ∧ n + p.j * p.b ≤ wire ∧ wire < n + p.j * p.b + len then
        opStep kOp cur (pref.getD (wire - (n + p.j * p.b)) false)
      else cur
    ∃ T wa p2, wa ≤ w.length ∧ p2 ≤ 2 * w.length + 1 ∧
      QMRuns blockEvalQM w encBlockEvalState
        (blockEvalSpaceBound (encBlockEvalParams p).length p.b w.length)
        ⟨p, 3, pos₀, v, 2 * g₀.1.toNat + 1, g₀.1.toNat, 0, 1, initCur, mask, 2 ^ len, len⟩
        ⟨p, 3, pos₀, v, 2 * g₀.1.toNat + 1 + (encList encNat (g₀.2.take a)).length, g₀.1.toNat,
          wa, p2, (g₀.2.take a).foldl stepWire initCur, mask, 2 ^ len, len⟩ T := by
  intro w v g₀ pos₀ kOp initCur pref stepWire
  have hwf : Program.IsCodeFrom Unbounded.extSignature n 0 c.code.1 :=
    Program.isSome_ofCode_iff.mp (by rw [Circuit.code, Program.ofCode_code]; rfl)
  have hv_lt : v < c.code.1.length := (Circuit.length_code_fst c).symm ▸ hlt_g
  set gLen := (Circuit.encGate Unbounded.encExtOp g₀).length
  obtain ⟨hcirc_le, hencG_le, hg_le, hpow_le, hmask_lt_b, hsplit, hpos_end, hgate_layout,
    hop_len⟩ := activeGate_bounds c x hlen hv_lt hmask_lt (w := w) (g₀ := g₀) (pos₀ := pos₀)
      (gLen := gLen)
  have hsum_le : n + c.size ≤ w.length := (arity_add_size_le_circLen c).trans hcirc_le
  induction a with
  | zero =>
    exact ⟨0, 0, 1, by omega, by omega, QMRuns.refl (blockEvalState_enc_le w.length)⟩
  | succ a iha =>
    obtain ⟨Ta, wa₀, p2₀, hwa₀, hp2₀, hrunA⟩ := iha (by omega)
    set ws₁ := g₀.2.take a
    set wire := g₀.2[a]'ha
    set ws₂ := g₀.2.drop (a + 1)
    set locA := 2 * g₀.1.toNat + 1 + (encList encNat ws₁).length
    set curA := ws₁.foldl stepWire initCur
    have hws_split : g₀.2 = ws₁ ++ wire :: ws₂ :=
      (List.drop_eq_getElem_cons ha ▸ List.take_append_drop a g₀.2).symm
    have hgate_ws : Circuit.encGate Unbounded.encExtOp g₀ =
        (delimit (List.replicate g₀.1.toNat true) ++ encList encNat ws₁) ++
          (delimit (Nat.bits wire) ++ encList encNat ws₂) := by
      rw [hgate_layout, hws_split, encList_append, encList_cons, encNat_apply]
      simp only [List.append_assoc]
    have hlocA_end : locA + (2 * (Nat.bits wire).length + 1) ≤ gLen := by
      rw [show gLen = _ from congrArg List.length hgate_ws, List.length_append, List.length_append,
        List.length_append, length_delimit, List.length_replicate, length_delimit]
      dsimp only [locA]
      omega
    have hwire_lt_L : wire ≤ w.length :=
      ((hwf.getElem v hv_lt).2 wire (List.getElem_mem ha)).le.trans (by omega)
    have h3to4 := hrunA.step_of_end
      ⟨p, 4, pos₀, v, locA, g₀.1.toNat, 0, 1, curA, mask, 2 ^ len, len⟩ rfl
      (by
        have hr : blockEvalQM.read w ⟨p, 3, pos₀, v, locA, g₀.1.toNat, wa₀, p2₀, curA,
            mask, 2 ^ len, len⟩ = some true := by
          change w[4 * p.n + 4 * (pos₀ + 2 * locA) + 5]? = some true
          rw [hn]
          exact getElem?_inst_gate_frame c x hsplit
            (two_mul_lt_length_delimit (by omega : locA ≤ gLen))
            (getElem?_delimit_append _ _ (by omega : locA < gLen)).1
        rw [hr]
        rfl)
      (blockEvalState_enc_le w.length)
    have hdec := blockEvalQM_decode_wire c x p hn (curA := curA) hlen hv_lt hmask_lt hws_split rfl
      hwire_lt_L
    have hr4 : blockEvalQM.read w ⟨p, 4, pos₀, v, locA + 2 * (Nat.bits wire).length,
        g₀.1.toNat, wire, 2 ^ (Nat.bits wire).length, curA, mask, 2 ^ len, len⟩ = some false := by
      have hloc_end : locA + 2 * (Nat.bits wire).length < gLen := by omega
      have hpreLen : (delimit (List.replicate g₀.1.toNat true) ++ encList encNat ws₁).length =
          locA := by rw [List.length_append, length_delimit, List.length_replicate]
      have hg1 : (Circuit.encGate Unbounded.encExtOp g₀)[locA + 2 * (Nat.bits wire).length]? =
          some false := by
        rw [hgate_ws, List.getElem?_append_right (by omega), hpreLen, Nat.add_sub_cancel_left]
        exact getElem?_delimit_append_length _ _
      change w[4 * p.n + 4 * (pos₀ + 2 * (locA + 2 * (Nat.bits wire).length) + 1) + 5]? =
        some false
      rw [hn, Nat.add_assoc pos₀]
      exact getElem?_inst_gate_bit c x hsplit hloc_end
        (Option.some.inj ((List.getElem?_eq_getElem hloc_end).symm.trans hg1))
    obtain ⟨Td, hTd⟩ := blockEvalQM_apply_wire c x p hn hcirc hlen hv_lt hmask_lt hmask_tb
      (by omega) hwire_lt_L hr4
    have hlocA_next : 2 * g₀.1.toNat + 1 + (encList encNat (g₀.2.take (a + 1))).length =
        locA + 2 * (Nat.bits wire).length + 1 := by
      rw [length_encList_take_succ encNat ha, encNat_apply]
      dsimp only [locA, ws₁, wire, g₀, v]
      omega
    rw [hlocA_next, List.take_succ_eq_append_getElem ha, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    exact ⟨_, wire, 2 ^ (Nat.bits wire).length, hwire_lt_L,
      (two_pow_bits_length_le wire).trans (by omega), (h3to4.trans hdec).trans hTd⟩

/-- Process one active gate `v = p.j * p.b + len < c.size` (with `len < p.b`) in `blockEvalQM`. -/
private theorem blockEvalQM_eval_one_gate {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) (p : BlockEvalParams) (hn : p.n = n) (hg : p.g = c.size)
    (hcirc : p.circLen = (Unbounded.encExtCircuit 1 ⟨n, c⟩).length)
    (len mask : ℕ) (hlen : len + 1 ≤ p.b) (hlt_g : p.j * p.b + len < c.size)
    (hmask_lt : mask < 2 ^ len)
    (hmask_tb : ∀ u, mask.testBit u =
      (decide (u < len) &&
        (evalBlockPrefix n c.code.1 (List.ofFn x) p.b p.j p.i
          (fun t => p.k.testBit t) (fun t => p.k.testBit (p.r * p.m + t)) len).getD u false)) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    let v := p.j * p.b + len
    let outBit := evalBlockGate n c.code.1 (List.ofFn x) p.b p.j p.i
      (fun t => p.k.testBit t) (fun t => p.k.testBit (p.r * p.m + t))
      (evalBlockPrefix n c.code.1 (List.ofFn x) p.b p.j p.i
        (fun t => p.k.testBit t) (fun t => p.k.testBit (p.r * p.m + t)) len) len
    let mask' := if outBit then mask + 2 ^ len else mask
    ∃ T, QMRuns blockEvalQM w encBlockEvalState
      (blockEvalSpaceBound (encBlockEvalParams p).length p.b w.length)
      ⟨p, 0, (encList (Circuit.encGate Unbounded.encExtOp) (c.code.1.take v)).length,
        v, 0, 0, 0, 1, false, mask, 2 ^ len, len⟩
      ⟨p, 0, (encList (Circuit.encGate Unbounded.encExtOp) (c.code.1.take (v + 1))).length,
        v + 1, 0, 0, 0, 1, false, mask', 2 ^ (len + 1), len + 1⟩ T := by
  intro w v outBit mask'
  have hcsize_eq : c.code.1.length = c.size := Circuit.length_code_fst c
  have hv_lt : v < c.code.1.length := by omega
  have hpow_succ_le : 2 ^ (len + 1) ≤ 2 ^ p.b := Nat.pow_le_pow_right Nat.one_lt_two.le hlen
  set g₀ := c.code.1[v]'hv_lt
  set pos₀ := (encList (Circuit.encGate Unbounded.encExtOp) (c.code.1.take v)).length
  set gLen := (Circuit.encGate Unbounded.encExtOp g₀).length
  obtain ⟨_, hencG_le, hg_le, _, _, hsplit, hpos_end, _, _⟩ :=
    activeGate_bounds c x hlen hv_lt hmask_lt (w := w) (g₀ := g₀) (pos₀ := pos₀) (gLen := gLen)
  obtain ⟨Top, hrunOp⟩ := blockEvalQM_read_op c x p hn hg hlen hlt_g hmask_lt
  obtain ⟨Tw, waF, p2F, _, _, hrunW⟩ :=
    blockEvalQM_wire_loop c x p hn hcirc hlen hlt_g hmask_lt hmask_tb g₀.2.length le_rfl
  have hloc_final :
      2 * g₀.1.toNat + 1 + (encList encNat (g₀.2.take g₀.2.length)).length = gLen := by
    rw [List.take_length]
    dsimp only [gLen]
    rw [Circuit.encGate, encProd_apply, Unbounded.encExtOp]
    simp [encUnary_apply]
  dsimp only [g₀] at hloc_final
  have hcur_final :
      (g₀.2.take g₀.2.length).foldl
        (fun cur wire =>
          if p.i = 0 ∧ wire < n then
            opStep (opKindOfNat g₀.1.toNat) cur ((List.ofFn x).getD wire false)
          else if 0 < p.i ∧ n + (p.i - 1) * p.b ≤ wire ∧ wire < n + p.i * p.b then
            opStep (opKindOfNat g₀.1.toNat) cur
              (p.k.testBit (p.r * p.m + (wire - (n + (p.i - 1) * p.b))))
          else if p.i = p.j ∧ n + p.j * p.b ≤ wire ∧ wire < n + p.j * p.b + len then
            opStep (opKindOfNat g₀.1.toNat) cur
              ((evalBlockPrefix n c.code.1 (List.ofFn x) p.b p.j p.i
                (fun t => p.k.testBit t) (fun t => p.k.testBit (p.r * p.m + t)) len).getD
                  (wire - (n + p.j * p.b)) false)
          else cur)
        (if p.i = 0 then opInit (opKindOfNat g₀.1.toNat) else p.k.testBit len) = outBit := by
    rw [List.take_length]
    dsimp only [outBit, evalBlockGate, g₀]
    rw [dite_eq_left hv_lt]
  dsimp only [g₀] at hcur_final
  rw [hloc_final, hcur_final] at hrunW
  have hmask'_lt_b : mask' < 2 ^ p.b :=
    lt_of_lt_of_le (by dsimp only [mask']; rw [pow_succ']; split_ifs <;> omega) hpow_succ_le
  have h3to0 := (hrunOp.trans hrunW).step_of_end
    ⟨p, 0, pos₀ + 2 * gLen + 1, v + 1, 0, 0, 0, 1, false, mask',
      2 ^ (len + 1), len + 1⟩ rfl
    (by
      have hr3 : blockEvalQM.read w ⟨p, 3, pos₀, v, gLen, g₀.1.toNat, waF, p2F, outBit,
          mask, 2 ^ len, len⟩ = some false := by
        change w[4 * p.n + 4 * (pos₀ + 2 * gLen) + 5]? = some false
        rw [hn]
        exact getElem?_inst_gate_frame c x hsplit (by dsimp only [gLen]; enc_len)
          (getElem?_delimit_append_length _ _)
      rw [hr3]
      change BlockEvalState.mk p 0 (pos₀ + 2 * gLen + 1) (v + 1) 0 0 0 1 false mask'
        (2 * 2 ^ len) (len + 1) = _
      congr 1
      ring)
    (blockEvalState_enc_le w.length)
  have hpos_next : (encList (Circuit.encGate Unbounded.encExtOp) (c.code.1.take (v + 1))).length =
      pos₀ + 2 * gLen + 1 := by
    rw [length_encList_take_succ (Circuit.encGate Unbounded.encExtOp) hv_lt]
    dsimp only [pos₀, gLen, g₀]
    omega
  rw [hpos_next]
  exact ⟨_, h3to0⟩

private theorem testBit_add_two_pow_of_lt {prev len j : ℕ} (hlt : prev < 2 ^ len) :
    (prev + 2 ^ len).testBit j = (prev.testBit j || decide (j = len)) := by
  rw [← Nat.mul_one (2 ^ len), ← Nat.or_shiftLeft_eq_add_mul hlt, Nat.testBit_or,
    Nat.one_shiftLeft]
  simp only [Nat.testBit_two_pow, eq_comm]

/-- Appending bit `b` at position `len` of a `len`-bit mask updates `testBit` to match
`(pref ++ [b]).getD u false`. -/
private theorem testBit_append_mask {mask len : ℕ} {pref : List Bool} {b : Bool}
    (hmask_lt : mask < 2 ^ len) (hlen_pref : pref.length = len)
    (hmask_tb : ∀ u, mask.testBit u = (decide (u < len) && pref.getD u false)) (u : ℕ) :
    (if b then mask + 2 ^ len else mask).testBit u =
      (decide (u < len + 1) && (pref ++ [b]).getD u false) := by
  have hget : ∀ u, (pref ++ [b]).getD u false =
      if u < len then pref.getD u false else if u = len then b else false := fun u => by
    by_cases hu : u < len
    · simp only [hu, ↓reduceIte]
      exact List.getD_append _ _ _ _ (hlen_pref ▸ hu)
    · by_cases heq : u = len
      · subst heq
        simp only [lt_irrefl, ↓reduceIte, List.getD_append_right _ _ _ _ hlen_pref.le, hlen_pref,
          Nat.sub_self, List.getD_cons_zero]
      · simp only [hu, heq, ↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hlen_pref]; omega),
          Option.getD_none]
  rw [hget u]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hmask_tb u]
    by_cases hu : u < len
    · have hu1 : u < len + 1 := by omega
      simp [hu, hu1]
    · by_cases heq : u = len <;> simp [hu, heq]
  | true =>
    simp only [↓reduceIte, testBit_add_two_pow_of_lt hmask_lt, hmask_tb u]
    by_cases hu : u < len
    · have hu1 : u < len + 1 := by omega
      have hne : u ≠ len := by omega
      simp [hu, hu1, hne]
    · by_cases heq : u = len <;> simp [hu, heq]

/-- Exact simulation and space theorem for `blockEvalQM`: on
`w = encUnboundedXorCircuitValue ⟨n, c, x⟩`, starting from `blockEvalInit p` with matching circuit
metadata, `blockEvalQM` halts in finite steps with `outMask < 2 ^ p.b` matching `evalBlockStep`
bit-for-bit, while every intermediate state stays within `blockEvalSpaceBound`. -/
theorem blockEvalQM_runs {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (x : BitString n)
    (p : BlockEvalParams) (hn : p.n = n) (hg : p.g = c.size)
    (hcirc : p.circLen = (Unbounded.encExtCircuit 1 ⟨n, c⟩).length) :
    let w := encUnboundedXorCircuitValue ⟨n, c, x⟩
    ∃ T st,
      blockEvalQM.runFrom w (blockEvalInit p) T = st ∧
      (∀ i < T, blockEvalQM.halted (blockEvalQM.runFrom w (blockEvalInit p) i) = false) ∧
      (∀ i ≤ T, (encBlockEvalState (blockEvalQM.runFrom w (blockEvalInit p) i)).length ≤
        blockEvalSpaceBound (encBlockEvalParams p).length p.b w.length) ∧
      blockEvalQM.halted st = true ∧
      st.params = p ∧
      st.outMask < 2 ^ p.b ∧
      ∀ t : Fin p.b, st.outMask.testBit t.val =
        evalBlockStep n c.code.1 (List.ofFn x) p.b p.j p.i
          (fun u => p.k.testBit u) (fun u => p.k.testBit (p.r * p.m + u)) t := by
  intro w
  set B := blockEvalSpaceBound (encBlockEvalParams p).length p.b w.length
  obtain ⟨_, hencG_le, hg_le, _⟩ := inst_length_bounds c x
  change _ ≤ w.length at hencG_le
  change _ ≤ w.length at hg_le
  have hcsize_eq : c.code.1.length = c.size := Circuit.length_code_fst c
  let accFn : ℕ → Bool := fun u => p.k.testBit u
  let vFn : ℕ → Bool := fun u => p.k.testBit (p.r * p.m + u)
  let pref (len : ℕ) : List Bool :=
    evalBlockPrefix n c.code.1 (List.ofFn x) p.b p.j p.i accFn vFn len
  have hproc : ∀ len ≤ p.b,
      ∃ T mask,
        QMRuns blockEvalQM w encBlockEvalState B (blockEvalInit p)
          ⟨p, 0,
            (encList (Circuit.encGate Unbounded.encExtOp)
              (c.code.1.take (min (p.j * p.b + len) c.size))).length,
            min (p.j * p.b + len) c.size,
            0, 0, 0, 1, false, mask, 2 ^ len, len⟩ T ∧
        mask < 2 ^ len ∧
        ∀ u, mask.testBit u = (decide (u < len) && (pref len).getD u false) := by
    intro len hlen
    induction len with
    | zero =>
      obtain ⟨T₀, hT₀⟩ := blockEvalQM_skip_gates c x p hn hg (min (p.j * p.b) c.size) le_rfl
      refine ⟨T₀, 0, ?_, by decide, fun u => by simp⟩
      simpa only [Nat.add_zero, pow_zero] using hT₀
    | succ len ih =>
      obtain ⟨T₁, mask, hrun₁, hmask_lt, hmask_tb⟩ := ih (by omega)
      have hpow_le : 2 ^ len ≤ 2 ^ p.b := Nat.pow_le_pow_right Nat.one_lt_two.le (by omega)
      have hpow_succ_le : 2 ^ (len + 1) ≤ 2 ^ p.b := Nat.pow_le_pow_right Nat.one_lt_two.le hlen
      have hmask_lt_b : mask < 2 ^ p.b := lt_of_lt_of_le hmask_lt hpow_le
      have hpref_next : pref (len + 1) =
          pref len ++
            [evalBlockGate n c.code.1 (List.ofFn x) p.b p.j p.i accFn vFn (pref len) len] :=
        evalBlockPrefix_succ ..
      by_cases hlt_g : p.j * p.b + len < c.size
      · rw [Nat.min_eq_left (by omega)] at hrun₁
        rw [Nat.min_eq_left (by omega)]
        obtain ⟨T₂, hrun₂⟩ := blockEvalQM_eval_one_gate c x p hn hg hcirc len mask hlen hlt_g
          hmask_lt hmask_tb
        set outBit := evalBlockGate n c.code.1 (List.ofFn x) p.b p.j p.i accFn vFn (pref len) len
        refine ⟨T₁ + T₂, if outBit then mask + 2 ^ len else mask, hrun₁.trans hrun₂,
          by rw [pow_succ']; split_ifs <;> omega, fun u => ?_⟩
        rw [hpref_next]
        exact testBit_append_mask hmask_lt (length_evalBlockPrefix ..) hmask_tb u
      · rw [Nat.min_eq_right (by omega)] at hrun₁
        rw [Nat.min_eq_right (by omega)]
        have htk_eq : c.code.1.take c.size = c.code.1 := by rw [← hcsize_eq, List.take_length]
        have hpad := hrun₁.step_of_end
          ⟨p, 0,
            (encList (Circuit.encGate Unbounded.encExtOp) (c.code.1.take c.size)).length,
            c.size, 0, 0, 0, 1, false, mask, 2 ^ (len + 1), len + 1⟩ rfl
          (by
            have hnotb : ¬ (p.b ≤ len) := by omega
            have hge_g : p.g ≤ c.size := by omega
            simp only [blockEvalQM, hnotb, hge_g, ↓reduceIte]
            congr 1
            ring)
          (blockEvalState_enc_le w.length (hgPos := by rw [htk_eq]; exact hencG_le))
        have hout_false :
            evalBlockGate n c.code.1 (List.ofFn x) p.b p.j p.i accFn vFn (pref len) len =
              false := by
          simp only [evalBlockGate,
            show ¬ (p.j * p.b + len < c.code.1.length) by omega, ↓reduceDIte]
        refine ⟨T₁ + 1, mask, hpad,
          hmask_lt.trans (Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self _)), fun u => ?_⟩
        rw [hpref_next, hout_false]
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          testBit_append_mask (b := false) hmask_lt (length_evalBlockPrefix ..) hmask_tb u
  obtain ⟨Tb, mask, hrunB, hmask_lt, hmask_tb⟩ := hproc p.b le_rfl
  set posF := (encList (Circuit.encGate Unbounded.encExtOp)
    (c.code.1.take (min (p.j * p.b + p.b) c.size))).length
  have hposF_le : posF ≤ w.length :=
    (length_encList_take_le (Circuit.encGate Unbounded.encExtOp) c.code.1 _).trans hencG_le
  have hfull := hrunB.step_of_end
    ⟨p, 7, posF, min (p.j * p.b + p.b) c.size, 0, 0, 0, 1, false, mask, 2 ^ p.b, p.b⟩ rfl
    (by simp [blockEvalQM])
    (blockEvalState_enc_le w.length (hop2 := le_rfl))
  refine ⟨Tb + 1, _, hfull.run_eq, hfull.not_halted, hfull.bound, rfl, rfl, hmask_lt, fun t => ?_⟩
  simpa only [evalBlockStep, evalBlockStepList, t.isLt, decide_true, Bool.true_and] using
    hmask_tb t.val

/-! ### 5. Base-`2 ^ m` chunk extraction from a `b`-bit mask in linear space -/

private theorem iterate_div_pair (s x n : ℕ) :
    (fun q : ℕ × ℕ => (q.1, q.2 / q.1))^[n] (s, x) = (s, x / s ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, Nat.div_div_eq_div_mul]

/-- When `mask < 2 ^ b` represents `v : Fin b → Bool` via `testBit`, `gridDigit (2 ^ m) mask c`
equals `(Packed.packBits hb v c).val`. -/
theorem gridDigit_eq_packBits {b r m : ℕ} (hb : b ≤ r * m)
    {mask : ℕ} {v : Fin b → Bool} (hmask : mask < 2 ^ b)
    (htb : ∀ t : Fin b, mask.testBit t.val = v t) (c : Fin r) :
    gridDigit (2 ^ m) mask c.val = (packBits hb v c).val := by
  rw [gridDigit]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < m
  · have hpk : (packBits hb v c).val.testBit j =
        (BitString.equivFin m).symm (packBits hb v c) ⟨j, hj⟩ := by
      rw [BitString.equivFin_symm_apply]
    rw [hpk, packBits, pack, Equiv.symm_apply_apply, block_apply, zeroExtend,
      decide_eq_true hj, Bool.true_and]
    have hidx : (finProdFinEquiv (c, ⟨j, hj⟩) : Fin (r * m)).val = m * c.val + j := by
      simp only [finProdFinEquiv, Equiv.coe_fn_mk]; ring
    rw [hidx]
    by_cases hlt : m * c.val + j < b
    · simp only [hlt, ↓reduceDIte]
      have hcomm : m * c.val + j = j + m * c.val := by omega
      rw [← hcomm]
      exact htb ⟨m * c.val + j, hlt⟩
    · simp only [hlt, ↓reduceDIte]
      have hge : 2 ^ b ≤ 2 ^ (j + m * c.val) := Nat.pow_le_pow_right Nat.one_lt_two.le (by omega)
      exact Nat.testBit_lt_two_pow (hmask.trans_le hge)
  · have hge : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right Nat.one_lt_two.le (by omega)
    simp [hj, Nat.testBit_lt_two_pow ((packBits hb v c).isLt.trans_le hge)]

/-- Native linear-space certificate for `Cslib.TreeEval.Ary.Packed.gridDigit`. -/
theorem gridDigit_inSpace :
    ComputableInSpaceWithOutput (fun q : (ℕ × ℕ) × ℕ => gridDigit q.1.1 q.1.2 q.2)
      (encProd (encProd encNat encNat) encNat) encNat
      fun q => (encProd (encProd encNat encNat) encNat q).length := by
  let encIn := encProd (encProd encNat encNat) encNat
  have hstep : ComputableInSpaceWithOutput (fun q : ℕ × ℕ => (q.1, q.2 / q.1))
      (encProd encNat encNat) (encProd encNat encNat)
      fun q => (encProd encNat encNat q).length := by
    space
  have hstate (q : (ℕ × ℕ) × ℕ) (i : ℕ) (_hi : i ≤ q.2) :
      (encProd encNat encNat ((fun p : ℕ × ℕ => (p.1, p.2 / p.1))^[i] q.1)).length ≤
        (encIn q).length := by
    rcases q with ⟨⟨s, x⟩, ch⟩
    rw [iterate_div_pair]
    have hdiv := length_encNat_mono (Nat.div_le_self x (s ^ i))
    dsimp only [encIn]
    enc_len
  have hiter := budget_iterate (snd (encProd encNat encNat) encNat)
    (fst (encProd encNat encNat) encNat) hstep hstate (.of_le fun _ => le_rfl)
  exact (budget_natMod (snd' hiter) (fst' (fst (encProd encNat encNat) encNat))).of_enc_eq
    fun q => by rw [iterate_div_pair, gridDigit]

end Cslib.Complexity.UnboundedCircuitSpace

