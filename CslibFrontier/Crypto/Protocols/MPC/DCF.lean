/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.DPF
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.List.Binary

import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.BitString.ZModPow2
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Tree-based distributed comparison and interval functions

A two-party *distributed comparison function* (DCF) splits a comparison function on `d`-bit inputs
(ordered most-significant-bit first via `Cslib.BitString.binaryValue`) over an arbitrary abelian
group `G` into two short keys `(k₀, k₁)` whose evaluations sum to the target function at every
input `x`. This module builds the single-tree DCF construction over `Cslib.Crypto.Protocols.MPC`'s
existing `DPFCW`, `DPFNode`, `dpfStepOut`, `dpfCWFromOut`, `dpfLeafShare`, `dpfCWOut`, and
`encodeDPFCW` primitives, following the per-level value-correction recurrence of
[BoyleGilboaIshai2016] and [BoyleChandranGilboaGuptaIshaiKumarRathee2021], together with the
derived two-key *distributed interval function* (DIF) for closed intervals `[a, b]` and fixed-width
flat wire encodings over `ZMod (2 ^ m)`.

Both parties traverse the binary tree along `x : Fin d → Bool`, parsing each seed's
`(2 * lam + 2 * m + 2)`-bit expansion as
`s_L (lam) ‖ v_L (m) ‖ t_L (1) ‖ s_R (lam) ‖ v_R (m) ‖ t_R (1)`. Parameterizing the leaf payload
independently (`genCompFn α β_lt β_eq`) gives both strict `<` (`β_eq = 0`) and non-strict `≤`
(`β_eq = β`) comparisons, so `intervalFn a b β x = compLeFn b β x - compFn a β x` (when `a ≤ b`)
avoids endpoint overflow even at `b = fun _ => true`.

Single-key computational privacy (at fixed depth `d` and output width `m`, asymptotic in `lam`) is
proved in `CslibFrontier.Crypto.Protocols.MPC.DCF.Privacy`.

## Scope

This module is an intermediate building block (not a source-registered formalization; no primary
source PDF was inspected locally, so no internal figure or theorem locators are asserted):
- Correctness (`dcfEval_add_eq_genCompFn`, `dcfEval_add_eq_compFn`, `dcfEval_add_eq_compLeFn`,
  `difEval_add_eq_intervalFn`) holds for every `[AddCommGroup G]`, every function
  `prg : List Bool → List Bool`, and every converter pair `(conv, convLeaf)`.
- Fixed-width encodings (`encDCFKey`, `encDIFKey`) specialize to `G = ZMod (2 ^ m)` using
  `Cslib.BitString.lowBits` and `Cslib.Crypto.Protocols.MPC.encodeDPFCW`.
- Asymptotic `Gen`/`Eval` efficiency certificates are not proved here (`#5293`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.DCF.compFn`, `.compLeFn`, `.intervalFn`, `.genCompFn`: MSB-first
  comparison and closed-interval target functions using `Cslib.BitString.binaryValue`.
* `Cslib.Crypto.Protocols.MPC.DCF.signed`: conditional group negation `(-1)^b · v`.
* `Cslib.Crypto.Protocols.MPC.DCF.DCFCW`, `.DCFKey`, `.dcfExpDPF`, `.dcfExpVal`, `.dcfLevelCW`,
  `.dcfNextAcc`, `.dcfStepOut`, `.dcfGenCWs`, `.dcfGenAux`, `.dcfGen`, `.dcfLeGen`, `.dcfEval`:
  tree-DCF construction reusing `DPFCW`, `DPFNode`, `dpfStepOut`, `dpfCWFromOut`, `dpfLeafShare`,
  and `dpfCWOut`.
* `Cslib.Crypto.Protocols.MPC.DCF.wordToZModPow2`, `.encodeDCFCW`, `.decodeDCFCW`,
  `.encodeDCFKey`, `.decodeDCFKey`, `.encDCFKey`: fixed-width wire encoding for `ZMod (2 ^ m)`.
* `Cslib.Crypto.Protocols.MPC.DCF.dcfGenAuxZMod`, `.dcfGenZMod`: `ZMod (2 ^ m)` DCF key
  generators.
* `Cslib.Crypto.Protocols.MPC.DCF.DIFKey`, `.difGen`, `.difGenZMod`, `.difEval`, `.encodeDIFKey`,
  `.encDIFKey`: two-key distributed interval function for `[a, b]`.

## Main results

* `Cslib.Crypto.Protocols.MPC.DCF.intervalFn_eq_compLeFn_sub_compFn`, `.intervalFn_of_gt`:
  overflow-free closed-interval decomposition and empty-interval vanishing.
* `Cslib.Crypto.Protocols.MPC.DCF.dcfEval_add_eq_genCompFn`, `.dcfEval_add_eq_compFn`,
  `.dcfEval_add_eq_compLeFn`: exact additive DCF correctness over any `[AddCommGroup G]`.
* `Cslib.Crypto.Protocols.MPC.DCF.length_encodeDCFKey`, `.decodeDCFKey_encodeDCFKey`: exact DCF
  wire length `(d + 1) * lam + (d + 1) * m + 2 * d + 1` and left-inverse decoding.
* `Cslib.Crypto.Protocols.MPC.DCF.uniformList_map_wordToZModPow2`: uniformity preservation for
  `ZMod (2 ^ m)` word decoding.
* `Cslib.Crypto.Protocols.MPC.DCF.difEval_add_eq_intervalFn`, `.length_encodeDIFKey`: exact DIF
  correctness (including `b = fun _ => true` and `a > b`) and wire length
  `2 * ((d + 1) * lam + (d + 1) * m + 2 * d + 1)`.

## References

* [E. Boyle, N. Gilboa, and Y. Ishai, *Function Secret Sharing: Improvements and
  Extensions*][BoyleGilboaIshai2016], CCS 2016.
* [E. Boyle, N. Chandran, N. Gilboa, D. Gupta, Y. Ishai, N. Kumar, and M. Rathee, *Function Secret
  Sharing for Mixed-Mode and Fixed-Point Secure
  Computation*][BoyleChandranGilboaGuptaIshaiKumarRathee2021], EUROCRYPT 2021.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.DCF

open Cslib Cslib.BitString Cslib.Crypto.Protocols.MPC Cslib.Probability

/-! ### Comparison and closed-interval target functions -/

/-- Strict MSB-first comparison function `f^<_{α,β}(x)`: `β` if `x < α` and `0` otherwise. -/
@[expose] def compFn {d : ℕ} {G : Type*} [Zero G] (α : BitString d) (β : G) (x : BitString d) :
    G :=
  if binaryValue (List.ofFn x) < binaryValue (List.ofFn α) then β else 0

/-- Non-strict MSB-first comparison function `f^≤_{α,β}(x)`: `β` if `x ≤ α` and `0` otherwise. -/
@[expose] def compLeFn {d : ℕ} {G : Type*} [Zero G] (α : BitString d) (β : G) (x : BitString d) :
    G :=
  if binaryValue (List.ofFn x) ≤ binaryValue (List.ofFn α) then β else 0

/-- Closed-interval function `f_{[a,b],β}(x)`: `β` if `a ≤ x ≤ b` (MSB-first) and `0` otherwise. -/
@[expose] def intervalFn {d : ℕ} {G : Type*} [Zero G] (a b : BitString d) (β : G)
    (x : BitString d) : G :=
  if binaryValue (List.ofFn a) ≤ binaryValue (List.ofFn x) ∧
      binaryValue (List.ofFn x) ≤ binaryValue (List.ofFn b) then β else 0

/-- Generalized comparison function: `β_lt` if `x < α`, `β_eq` if `x = α`, and `0` if `x > α`. -/
@[expose] def genCompFn {d : ℕ} {G : Type*} [Zero G] (α : BitString d) (β_lt β_eq : G)
    (x : BitString d) : G :=
  if binaryValue (List.ofFn x) < binaryValue (List.ofFn α) then β_lt
  else if x = α then β_eq else 0

/-- Setting `β_eq = 0` recovers the strict comparison function `compFn`. -/
theorem genCompFn_zero_eq_compFn {d : ℕ} {G : Type*} [Zero G] (α : BitString d) (β : G)
    (x : BitString d) : genCompFn α β 0 x = compFn α β x := by
  simp [genCompFn, compFn]

/-- Setting `β_eq = β` recovers the non-strict comparison function `compLeFn`. -/
theorem genCompFn_self_eq_compLeFn {d : ℕ} {G : Type*} [Zero G] (α : BitString d) (β : G)
    (x : BitString d) : genCompFn α β β x = compLeFn α β x := by
  have heq : binaryValue (List.ofFn x) = binaryValue (List.ofFn α) ↔ x = α :=
    ⟨fun h => List.ofFn_injective (binaryValue_injective_of_length_eq (by simp) h), (· ▸ rfl)⟩
  simp only [genCompFn, compLeFn, ← heq]
  split_ifs <;> first | rfl | omega

/-- When `a ≤ b` (MSB-first), the closed interval `[a, b]` decomposes without overflow as
`f^≤_b - f^<_a`. -/
theorem intervalFn_eq_compLeFn_sub_compFn {d : ℕ} {G : Type*} [AddCommGroup G]
    {a b : BitString d} (hab : binaryValue (List.ofFn a) ≤ binaryValue (List.ofFn b))
    (β : G) (x : BitString d) :
    intervalFn a b β x = compLeFn b β x - compFn a β x := by
  simp only [intervalFn, compLeFn, compFn]
  split_ifs <;> first | omega | simp

/-- When `a > b` (MSB-first), the closed interval `[a, b]` is empty. -/
theorem intervalFn_of_gt {d : ℕ} {G : Type*} [Zero G]
    {a b : BitString d} (hab : binaryValue (List.ofFn b) < binaryValue (List.ofFn a))
    (β : G) (x : BitString d) :
    intervalFn a b β x = 0 := by
  simp only [intervalFn]
  split_ifs <;> first | rfl | omega

private theorem binaryValue_ofFn_succ {d : ℕ} (x : BitString (d + 1)) :
    binaryValue (List.ofFn x) = (x 0).toNat * 2 ^ d + binaryValue (List.ofFn (Fin.tail x)) := by
  simp [List.ofFn_succ, binaryValue_cons, show (fun i => x i.succ) = Fin.tail x from rfl]

private theorem genCompFn_cons {d : ℕ} {G : Type*} [Zero G] (α x : BitString (d + 1))
    (β_lt β_eq : G) (h : x 0 = α 0) :
    genCompFn α β_lt β_eq x = genCompFn (Fin.tail α) β_lt β_eq (Fin.tail x) := by
  have heq : x = α ↔ Fin.tail x = Fin.tail α :=
    ⟨(· ▸ rfl), fun ht => by rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail α, h, ht]⟩
  simp only [genCompFn, binaryValue_ofFn_succ, h, Nat.add_lt_add_iff_left, heq]

private theorem genCompFn_off_path {d : ℕ} {G : Type*} [Zero G] (α x : BitString (d + 1))
    (β_lt β_eq : G) (h : x 0 = !α 0) :
    genCompFn α β_lt β_eq x = if α 0 then β_lt else 0 := by
  have hx : binaryValue (List.ofFn (Fin.tail x)) < 2 ^ d := by
    simpa using binaryValue_lt_two_pow (List.ofFn (Fin.tail x))
  have hα : binaryValue (List.ofFn (Fin.tail α)) < 2 ^ d := by
    simpa using binaryValue_lt_two_pow (List.ofFn (Fin.tail α))
  have hne : x ≠ α := fun heq => by cases h0 : α 0 <;> simp_all
  simp only [genCompFn, binaryValue_ofFn_succ, h, hne, ↓reduceIte]
  cases α 0 <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true,
    zero_mul, one_mul, zero_add, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;>
    first | rfl | omega

/-! ### Conditional negation and DPF-reusing DCF structures -/

/-- Conditional group negation `(-1)^b · v`: `v` if `b = false`, `-v` if `b = true`. -/
@[expose] def signed {G : Type*} [AddCommGroup G] (b : Bool) (v : G) : G :=
  if b then -v else v

/-- Applying `signed b` twice is the identity. -/
@[simp] theorem signed_involutive {G : Type*} [AddCommGroup G] (b : Bool) (v : G) :
    signed b (signed b v) = v := by
  cases b <;> simp [signed]

/-- One per-level DCF correction word, extending `DPFCW lam` with an output group correction
`valCW : G`. -/
@[ext]
structure DCFCW (lam : ℕ) (G : Type*) where
  /-- Underlying DPF seed and control-bit correction word `(seedCW, ctrlL, ctrlR)`. -/
  dpf : DPFCW lam
  /-- Per-level additive group value correction `vCW`. -/
  valCW : G
  deriving DecidableEq

/-- A tree-DCF key with `lam`-bit seeds for `d`-bit inputs and output group `G`. The initial
control bit `ctrl` doubles as the party index `b ∈ {false, true}`. -/
@[ext]
structure DCFKey (lam d : ℕ) (G : Type*) where
  /-- Initial root seed `s^{(0)}`. -/
  initSeed : BitString lam
  /-- Initial control bit `t^{(0)}`, which also acts as the party index `b`. -/
  ctrl : Bool
  /-- Per-level correction words `cw₀, …, cw_{d-1}`. -/
  cws : Fin d → DCFCW lam G
  /-- Final leaf output correction word. -/
  cwOut : G
  deriving DecidableEq

/-- Parse the DPF seed-and-control components `((s_L, t_L), (s_R, t_R))` of a DCF expansion
`s_L (lam) ‖ v_L (m) ‖ t_L (1) ‖ s_R (lam) ‖ v_R (m) ‖ t_R (1)`. -/
@[expose] def dcfExpDPF (lam m : ℕ) (w : List Bool) :
    (BitString lam × Bool) × (BitString lam × Bool) :=
  ((ofList lam w, w.getD (lam + m) false),
    (ofList lam (w.drop (lam + m + 1)), w.getD (2 * lam + 2 * m + 1) false))

/-- Parse the `m`-bit value slice `v_L` (`false`) or `v_R` (`true`) of a DCF expansion. -/
@[expose] def dcfExpVal (lam m : ℕ) (w : List Bool) (bit : Bool) : BitString m :=
  ofList m (w.drop (if bit then 2 * lam + m + 1 else lam))

/-- Per-level DCF correction word computed from path bit `a`, payload `β_lt`, party-1 control bit
`t₁`, expansions `w₀, w₁`, and running accumulator `vAcc`, reusing `dpfCWFromOut`. -/
@[expose] def dcfLevelCW {G : Type*} [AddCommGroup G] (lam m : ℕ) (conv : BitString m → G)
    (a : Bool) (β_lt : G) (t₁ : Bool) (w₀ w₁ : List Bool) (vAcc : G) : DCFCW lam G where
  dpf := dpfCWFromOut ⟨fun _ => dcfExpDPF lam m w₀⟩ 0 (dcfExpDPF lam m w₁) a
  valCW := signed t₁ (conv (dcfExpVal lam m w₁ (!a)) - conv (dcfExpVal lam m w₀ (!a)) - vAcc +
    if a then β_lt else 0)

/-- Updated on-path accumulator `V_α'` after applying `valCW` at a level with path bit `a`. -/
@[expose] def dcfNextAcc {G : Type*} [AddCommGroup G] (lam m : ℕ) (conv : BitString m → G)
    (a : Bool) (t₁ : Bool) (w₀ w₁ : List Bool) (vAcc valCW : G) : G :=
  vAcc + (conv (dcfExpVal lam m w₀ a) - conv (dcfExpVal lam m w₁ a)) + signed t₁ valCW

/-- Advance one DCF level from expansion `w` and control bit `ctrl` along `dir`, reusing
`dpfStepOut`. -/
@[expose] def dcfStepOut {G : Type*} (lam m : ℕ) (w : List Bool) (ctrl : Bool)
    (cw : DCFCW lam G) (dir : Bool) : DPFNode lam :=
  dpfStepOut (dcfExpDPF lam m w) ctrl cw.dpf dir

private theorem dpfStepOut_onPath {lam : ℕ}
    (out₀ out₁ : (BitString lam × Bool) × (BitString lam × Bool))
    {t₀ t₁ : Bool} (ht : (t₀ ^^ t₁) = true) (keep : Bool) :
    ((dpfStepOut out₀ t₀ (dpfCWFromOut ⟨fun _ => out₀⟩ 0 out₁ keep) keep).ctrl ^^
      (dpfStepOut out₁ t₁ (dpfCWFromOut ⟨fun _ => out₀⟩ 0 out₁ keep) keep).ctrl) = true := by
  rcases out₀ with ⟨⟨s₀L, t₀L⟩, ⟨s₀R, t₀R⟩⟩
  rcases out₁ with ⟨⟨s₁L, t₁L⟩, ⟨s₁R, t₁R⟩⟩
  cases keep <;> cases t₀ <;> cases t₁ <;> cases t₀L <;> cases t₁L <;> cases t₀R <;>
    cases t₁R <;> simp_all [dpfStepOut, dpfCWFromOut]

private theorem dpfStepOut_offPath {lam : ℕ}
    (out₀ out₁ : (BitString lam × Bool) × (BitString lam × Bool))
    {t₀ t₁ : Bool} (ht : (t₀ ^^ t₁) = true) (keep : Bool) :
    dpfStepOut out₀ t₀ (dpfCWFromOut ⟨fun _ => out₀⟩ 0 out₁ keep) (!keep) =
      dpfStepOut out₁ t₁ (dpfCWFromOut ⟨fun _ => out₀⟩ 0 out₁ keep) (!keep) := by
  rcases out₀ with ⟨⟨s₀L, t₀L⟩, ⟨s₀R, t₀R⟩⟩
  rcases out₁ with ⟨⟨s₁L, t₁L⟩, ⟨s₁R, t₁R⟩⟩
  cases keep <;> cases t₀ <;> cases t₁ <;>
    simp_all only [dpfStepOut, dpfCWFromOut, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Bool.xor_self, DPFNode.mk.injEq] <;>
    refine ⟨?_, by cases t₀L <;> cases t₁L <;> cases t₀R <;> cases t₁R <;> simp⟩
  all_goals first
    | exact (show ∀ a b : BitString lam, a + (a + b) = b from fun a b => by
        rw [← add_assoc, BitString.add_self, zero_add]) _ _
    | exact (show ∀ a b : BitString lam, a = b + (a + b) from fun a b => by
        rw [add_left_comm, BitString.add_self, add_zero]) _ _

/-- On-path control bits remain complementary after one DCF step. -/
theorem dcfStepOut_ctrl_on_path {G : Type*} [AddCommGroup G] (lam m : ℕ) (conv : BitString m → G)
    (a : Bool) (β_lt : G) (w₀ w₁ : List Bool) (vAcc : G) {t₀ t₁ : Bool}
    (ht : (t₀ ^^ t₁) = true) :
    let cw := dcfLevelCW lam m conv a β_lt t₁ w₀ w₁ vAcc
    ((dcfStepOut lam m w₀ t₀ cw a).ctrl ^^ (dcfStepOut lam m w₁ t₁ cw a).ctrl) = true :=
  dpfStepOut_onPath (dcfExpDPF lam m w₀) (dcfExpDPF lam m w₁) ht a

/-- Generate the `d` level correction words and final leaf correction word along `α`, reusing
`dpfCWOut` at the leaf (`d = 0`). -/
def dcfGenCWs {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (lam m : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G) (β_lt β_eq : G) :
    (d : ℕ) → BitString d → DPFNode lam → DPFNode lam → G → (Fin d → DCFCW lam G) × G
  | 0, _, st₀, st₁, vAcc => (Fin.elim0, dpfCWOut convLeaf st₀ st₁ (β_eq - vAcc))
  | d + 1, α, st₀, st₁, vAcc =>
    let w₀ := prg (List.ofFn st₀.seed)
    let w₁ := prg (List.ofFn st₁.seed)
    let cw := dcfLevelCW lam m conv (α 0) β_lt st₁.ctrl w₀ w₁ vAcc
    let vAcc' := dcfNextAcc lam m conv (α 0) st₁.ctrl w₀ w₁ vAcc cw.valCW
    let (cws, cwOut) := dcfGenCWs prg lam m conv convLeaf β_lt β_eq d (Fin.tail α)
      (dcfStepOut lam m w₀ st₀.ctrl cw (α 0)) (dcfStepOut lam m w₁ st₁.ctrl cw (α 0)) vAcc'
    (Fin.cons cw cws, cwOut)

/-- Base-case equation for `dcfGenCWs`. -/
theorem dcfGenCWs_zero {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (lam m : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G) (β_lt β_eq : G)
    (α : BitString 0) (st₀ st₁ : DPFNode lam) (vAcc : G) :
    dcfGenCWs prg lam m conv convLeaf β_lt β_eq 0 α st₀ st₁ vAcc =
      (Fin.elim0, dpfCWOut convLeaf st₀ st₁ (β_eq - vAcc)) := by
  rfl

/-- Inductive-step equation for `dcfGenCWs`. -/
theorem dcfGenCWs_succ {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (lam m : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G) (β_lt β_eq : G)
    (d : ℕ) (α : BitString (d + 1)) (st₀ st₁ : DPFNode lam) (vAcc : G) :
    let w₀ := prg (List.ofFn st₀.seed)
    let w₁ := prg (List.ofFn st₁.seed)
    let cw := dcfLevelCW lam m conv (α 0) β_lt st₁.ctrl w₀ w₁ vAcc
    let vAcc' := dcfNextAcc lam m conv (α 0) st₁.ctrl w₀ w₁ vAcc cw.valCW
    let rest := dcfGenCWs prg lam m conv convLeaf β_lt β_eq d (Fin.tail α)
      (dcfStepOut lam m w₀ st₀.ctrl cw (α 0)) (dcfStepOut lam m w₁ st₁.ctrl cw (α 0)) vAcc'
    dcfGenCWs prg lam m conv convLeaf β_lt β_eq (d + 1) α st₀ st₁ vAcc =
      (Fin.cons cw rest.1, rest.2) := by
  rfl

private def dcfGenCWsLoop {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (lam m d : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G) (β_lt β_eq : G)
    (α : BitString d) :
    (rem off : ℕ) → off + rem = d → DPFNode lam → DPFNode lam → G →
      Array (DCFCW lam G) → Array (DCFCW lam G) × G
  | 0, _, _, st₀, st₁, vAcc, acc => (acc, dpfCWOut convLeaf st₀ st₁ (β_eq - vAcc))
  | rem + 1, off, h, st₀, st₁, vAcc, acc =>
    let a := α ⟨off, by omega⟩
    let w₀ := prg (List.ofFn st₀.seed)
    let w₁ := prg (List.ofFn st₁.seed)
    let cw := dcfLevelCW lam m conv a β_lt st₁.ctrl w₀ w₁ vAcc
    let vAcc' := dcfNextAcc lam m conv a st₁.ctrl w₀ w₁ vAcc cw.valCW
    dcfGenCWsLoop prg lam m d conv convLeaf β_lt β_eq α rem (off + 1) (by omega)
      (dcfStepOut lam m w₀ st₀.ctrl cw a) (dcfStepOut lam m w₁ st₁.ctrl cw a) vAcc'
      (acc.push cw)

private theorem dcfGenCWsLoop_spec {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (lam m d : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G) (β_lt β_eq : G)
    (α : BitString d) :
    ∀ (rem off : ℕ) (h : off + rem = d) (st₀ st₁ : DPFNode lam) (vAcc : G)
        (acc : Array (DCFCW lam G)),
      let res := dcfGenCWsLoop prg lam m d conv convLeaf β_lt β_eq α rem off h st₀ st₁ vAcc acc
      let spec := dcfGenCWs prg lam m conv convLeaf β_lt β_eq rem
        (fun j : Fin rem => α ⟨off + j.val, by omega⟩) st₀ st₁ vAcc
      res.1.size = acc.size + rem ∧
        res.2 = spec.2 ∧
        (∀ k < acc.size, res.1[k]? = acc[k]?) ∧
        (∀ j : Fin rem, res.1[acc.size + j.val]? = some (spec.1 j))
  | 0, _, _, _, _, _, acc => ⟨Nat.add_zero _, rfl, fun _ _ => rfl, fun j => j.elim0⟩
  | rem + 1, off, h, st₀, st₁, vAcc, acc => by
    dsimp only [dcfGenCWsLoop]
    set a := α ⟨off, by omega⟩
    set w₀ := prg (List.ofFn st₀.seed)
    set w₁ := prg (List.ofFn st₁.seed)
    set cw := dcfLevelCW lam m conv a β_lt st₁.ctrl w₀ w₁ vAcc
    set vAcc' := dcfNextAcc lam m conv a st₁.ctrl w₀ w₁ vAcc cw.valCW
    have htail : (fun j : Fin rem => α ⟨off + 1 + j.val, by omega⟩) =
        Fin.tail (fun j : Fin (rem + 1) => α ⟨off + j.val, by omega⟩) :=
      funext fun j => congrArg α (Fin.ext (by dsimp [Fin.tail]; omega))
    obtain ⟨hsz, hout, hpre, hsuf⟩ :=
      dcfGenCWsLoop_spec prg lam m d conv convLeaf β_lt β_eq α rem (off + 1) (by omega)
        (dcfStepOut lam m w₀ st₀.ctrl cw a) (dcfStepOut lam m w₁ st₁.ctrl cw a) vAcc'
        (acc.push cw)
    refine ⟨by rw [hsz, Array.size_push]; omega, ?_, fun k hk => ?_, ?_⟩
    · simpa only [dcfGenCWs, Fin.val_zero, Nat.add_zero, htail] using hout
    · have hkp : k < (acc.push cw).size := by rw [Array.size_push]; omega
      rw [hpre k hkp]
      simp [Array.getElem?_push, Nat.ne_of_lt hk]
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · dsimp only [Fin.val_zero, Nat.add_zero]
        rw [hpre acc.size (by simp)]
        simp [dcfGenCWs, a, w₀, w₁, cw]
      · have hidx : acc.size + j'.succ.val = (acc.push cw).size + j'.val := by
          simp [Array.size_push]; omega
        rw [hidx, hsuf j']
        simp [dcfGenCWs, htail, a, w₀, w₁, cw, vAcc']

/-- Materialized `Vector`-backed compiler implementation of `dcfGenCWs`, building all `d`
correction words in `O(d)` steps with `O(1)` lookup per level. -/
def dcfGenCWsImpl {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (lam m : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G) (β_lt β_eq : G)
    (d : ℕ) (α : BitString d) (st₀ st₁ : DPFNode lam) (vAcc : G) :
    (Fin d → DCFCW lam G) × G :=
  let res := dcfGenCWsLoop prg lam m d conv convLeaf β_lt β_eq α d 0 (Nat.zero_add d)
    st₀ st₁ vAcc (Array.emptyWithCapacity d)
  let vec : Vector (DCFCW lam G) d :=
    ⟨res.1, by
      rw [(dcfGenCWsLoop_spec prg lam m d conv convLeaf β_lt β_eq α d 0
        (Nat.zero_add d) st₀ st₁ vAcc (Array.emptyWithCapacity d)).1]
      simp⟩
  (vec.get, res.2)

/-- Compiled code replaces `dcfGenCWs` with `dcfGenCWsImpl`, avoiding exponential `Fin.cons`
closure traversal. -/
@[csimp] theorem dcfGenCWs_eq_dcfGenCWsImpl : @dcfGenCWs = @dcfGenCWsImpl := by
  funext G _ prg lam m conv convLeaf β_lt β_eq d α st₀ st₁ vAcc
  set emp : Array (DCFCW lam G) := Array.emptyWithCapacity d
  obtain ⟨hsz, hout, _, hsuf⟩ := dcfGenCWsLoop_spec prg lam m d conv convLeaf β_lt β_eq α d 0
    (Nat.zero_add d) st₀ st₁ vAcc emp
  have hα : (fun j : Fin d => α ⟨0 + j.val, by omega⟩) = α :=
    funext fun j => congrArg α (Fin.ext (Nat.zero_add j.val))
  rw [hα] at hout hsuf
  refine Prod.ext (funext fun i => ?_) hout.symm
  have hget := hsuf i
  have hemp : emp.size = 0 := rfl
  have hi : i.val <
      (dcfGenCWsLoop prg lam m d conv convLeaf β_lt β_eq α d 0 (Nat.zero_add d)
        st₀ st₁ vAcc emp).1.size := by
    rw [hsz, hemp, Nat.zero_add]; exact i.isLt
  rw [hemp, Nat.zero_add, Array.getElem?_eq_getElem hi] at hget
  exact (Option.some.inj hget).symm

/-- Generalized tree-DCF key generator for `genCompFn α β_lt β_eq` over any `[AddCommGroup G]`. -/
noncomputable def dcfGenAux {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (lam m d : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G) (α : BitString d)
    (β_lt β_eq : G) : ProbComp (DCFKey lam d G × DCFKey lam d G) := do
  let s₀ ← ProbComp.uniform (BitString lam)
  let s₁ ← ProbComp.uniform (BitString lam)
  let (cws, cwOut) := dcfGenCWs prg lam m conv convLeaf β_lt β_eq d α ⟨s₀, false⟩ ⟨s₁, true⟩ 0
  pure (⟨s₀, false, cws, cwOut⟩, ⟨s₁, true, cws, cwOut⟩)

/-- PMF evaluation law for `dcfGenAux`. -/
theorem eval_dcfGenAux {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (lam m d : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G) (α : BitString d)
    (β_lt β_eq : G) :
    ProbComp.eval (dcfGenAux prg lam m d conv convLeaf α β_lt β_eq) =
      (PMF.uniformOfFintype (BitString lam)).bind fun s₀ =>
        (PMF.uniformOfFintype (BitString lam)).map fun s₁ =>
          let (cws, cwOut) :=
            dcfGenCWs prg lam m conv convLeaf β_lt β_eq d α ⟨s₀, false⟩ ⟨s₁, true⟩ 0
          (⟨s₀, false, cws, cwOut⟩, ⟨s₁, true, cws, cwOut⟩) := by
  simp only [dcfGenAux, pmf_norm, ProbComp.eval_uniform]
  rfl

/-- Strict comparison (`<`) tree-DCF key generator (`β_eq = 0`). -/
@[expose] noncomputable def dcfGen {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (lam m d : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G) (α : BitString d)
    (β : G) : ProbComp (DCFKey lam d G × DCFKey lam d G) :=
  dcfGenAux prg lam m d conv convLeaf α β 0

/-- Non-strict comparison (`≤`) tree-DCF key generator (`β_eq = β`). -/
@[expose] noncomputable def dcfLeGen {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (lam m d : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G) (α : BitString d)
    (β : G) : ProbComp (DCFKey lam d G × DCFKey lam d G) :=
  dcfGenAux prg lam m d conv convLeaf α β β

private def dcfEvalPath {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (lam m : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G) (party : Bool) :
    (d : ℕ) → (Fin d → DCFCW lam G) → G → BitString d → DPFNode lam → G
  | 0, _, cwOut, _, st => dpfLeafShare convLeaf party st cwOut
  | d + 1, cws, cwOut, x, st =>
    let w := prg (List.ofFn st.seed)
    let contrib := signed party (conv (dcfExpVal lam m w (x 0)) +
      if st.ctrl then (cws 0).valCW else 0)
    contrib + dcfEvalPath prg lam m conv convLeaf party d (Fin.tail cws) cwOut (Fin.tail x)
      (dcfStepOut lam m w st.ctrl (cws 0) (x 0))

/-- Evaluate a DCF key `k` at input `x` using `k.ctrl` as the party index. -/
def dcfEval {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    {lam m d : ℕ} (conv : BitString m → G) (convLeaf : BitString lam → G)
    (k : DCFKey lam d G) (x : BitString d) : G :=
  dcfEvalPath prg lam m conv convLeaf k.ctrl d k.cws k.cwOut x ⟨k.initSeed, k.ctrl⟩

private def dcfEvalLoop {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (lam m d : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G) (party : Bool)
    (cws : Fin d → DCFCW lam G) (cwOut : G) (x : BitString d) :
    (rem off : ℕ) → off + rem = d → DPFNode lam → G → G
  | 0, _, _, st, acc => acc + dpfLeafShare convLeaf party st cwOut
  | rem + 1, off, h, st, acc =>
    let idx : Fin d := ⟨off, by omega⟩
    let dir := x idx
    let cw := cws idx
    let w := prg (List.ofFn st.seed)
    let contrib := signed party (conv (dcfExpVal lam m w dir) +
      if st.ctrl then cw.valCW else 0)
    dcfEvalLoop prg lam m d conv convLeaf party cws cwOut x rem (off + 1) (by omega)
      (dcfStepOut lam m w st.ctrl cw dir) (acc + contrib)

private theorem dcfEvalLoop_eq {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (lam m d : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G) (party : Bool)
    (cws : Fin d → DCFCW lam G) (cwOut : G) (x : BitString d) :
    ∀ (rem off : ℕ) (h : off + rem = d) (st : DPFNode lam) (acc : G),
      dcfEvalLoop prg lam m d conv convLeaf party cws cwOut x rem off h st acc =
        acc + dcfEvalPath prg lam m conv convLeaf party rem
          (fun j : Fin rem => cws ⟨off + j.val, by omega⟩) cwOut
          (fun j : Fin rem => x ⟨off + j.val, by omega⟩) st
  | 0, _, _, _, _ => rfl
  | rem + 1, off, h, st, acc => by
    simp only [dcfEvalLoop, dcfEvalPath, Fin.val_zero, Nat.add_zero]
    rw [dcfEvalLoop_eq prg lam m d conv convLeaf party cws cwOut x rem (off + 1) (by omega),
      add_assoc]
    congr 2
    refine congrArg₂ (fun f g => dcfEvalPath prg lam m conv convLeaf party rem f cwOut g _)
      (funext fun j => congrArg cws (Fin.ext (by dsimp [Fin.tail]; omega)))
      (funext fun j => congrArg x (Fin.ext (by dsimp [Fin.tail]; omega)))

/-- Tail-recursive direct-indexing compiler implementation of `dcfEval`. -/
def dcfEvalImpl {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    {lam m d : ℕ} (conv : BitString m → G) (convLeaf : BitString lam → G)
    (k : DCFKey lam d G) (x : BitString d) : G :=
  dcfEvalLoop prg lam m d conv convLeaf k.ctrl k.cws k.cwOut x d 0 (Nat.zero_add d)
    ⟨k.initSeed, k.ctrl⟩ 0

/-- Compiled code replaces `dcfEval` with `dcfEvalImpl`, indexing `k.cws` and `x` directly in
`O(d)` steps without `Fin.tail` closure chains. -/
@[csimp] theorem dcfEval_eq_dcfEvalImpl : @dcfEval = @dcfEvalImpl := by
  funext G _ prg lam m d conv convLeaf k x
  have hcws : (fun j : Fin d => k.cws ⟨0 + j.val, by omega⟩) = k.cws :=
    funext fun j => congrArg k.cws (Fin.ext (Nat.zero_add j.val))
  have hx : (fun j : Fin d => x ⟨0 + j.val, by omega⟩) = x :=
    funext fun j => congrArg x (Fin.ext (Nat.zero_add j.val))
  have heq := dcfEvalLoop_eq prg lam m d conv convLeaf k.ctrl k.cws k.cwOut x d 0
    (Nat.zero_add d) ⟨k.initSeed, k.ctrl⟩ 0
  rw [hcws, hx, zero_add] at heq
  exact heq.symm

private theorem dcfEvalPath_add_same {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (lam m : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G) :
    ∀ (d : ℕ) (cws : Fin d → DCFCW lam G) (cwOut : G) (x : BitString d) (st : DPFNode lam),
      dcfEvalPath prg lam m conv convLeaf false d cws cwOut x st +
        dcfEvalPath prg lam m conv convLeaf true d cws cwOut x st = 0
  | 0, _, cwOut, _, st => by simp [dcfEvalPath, dpfLeafShare]
  | d + 1, cws, cwOut, x, st => by
    simp only [dcfEvalPath, signed, Bool.false_eq_true, ↓reduceIte]
    rw [add_add_add_comm, add_neg_cancel, zero_add]
    exact dcfEvalPath_add_same prg lam m conv convLeaf d _ _ _ _

private theorem share_diff_add_signed {G : Type} [AddCommGroup G] {t₀ t₁ : Bool}
    (ht : (t₀ ^^ t₁) = true) (a b c : G) :
    (a + if t₀ then c else 0) + -(b + if t₁ then c else 0) = a - b + signed t₁ c := by
  cases t₀ <;> cases t₁ <;> simp_all [signed] <;> abel

private theorem dcfEvalPath_add_eq_genCompFn {G : Type} [AddCommGroup G]
    (prg : List Bool → List Bool) (lam m : ℕ) (conv : BitString m → G)
    (convLeaf : BitString lam → G) (β_lt β_eq : G) :
    ∀ (d : ℕ) (α x : BitString d) (st₀ st₁ : DPFNode lam) (vAcc : G),
      (st₀.ctrl ^^ st₁.ctrl) = true →
      let gen := dcfGenCWs prg lam m conv convLeaf β_lt β_eq d α st₀ st₁ vAcc
      vAcc + (dcfEvalPath prg lam m conv convLeaf false d gen.1 gen.2 x st₀ +
        dcfEvalPath prg lam m conv convLeaf true d gen.1 gen.2 x st₁) =
        genCompFn α β_lt β_eq x
  | 0, α, x, st₀, st₁, vAcc, ht => by
    obtain rfl : x = α := funext fun i => i.elim0
    simp only [dcfEvalPath, dcfGenCWs, dpfLeafShare, dpfCWOut, genCompFn, lt_self_iff_false,
      ↓reduceIte, Bool.false_eq_true, share_diff_add_signed ht]
    cases st₁.ctrl <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> abel
  | d + 1, α, x, st₀, st₁, vAcc, ht => by
    simp only [dcfGenCWs, dcfEvalPath, Fin.cons_zero, Fin.tail_cons, signed, Bool.false_eq_true,
      ↓reduceIte]
    set w₀ := prg (List.ofFn st₀.seed)
    set w₁ := prg (List.ofFn st₁.seed)
    set cw := dcfLevelCW lam m conv (α 0) β_lt st₁.ctrl w₀ w₁ vAcc
    by_cases hx : x 0 = α 0
    · set vAcc' := dcfNextAcc lam m conv (α 0) st₁.ctrl w₀ w₁ vAcc cw.valCW
      rw [genCompFn_cons α x β_lt β_eq hx, hx,
        ← dcfEvalPath_add_eq_genCompFn prg lam m conv convLeaf β_lt β_eq d
          (Fin.tail α) (Fin.tail x) _ _ vAcc'
          (dcfStepOut_ctrl_on_path lam m conv (α 0) β_lt w₀ w₁ vAcc ht),
        add_add_add_comm, share_diff_add_signed ht, ← add_assoc vAcc, ← add_assoc vAcc]
      rfl
    · have hxa : x 0 = !α 0 := Bool.eq_not_iff.mpr hx
      rw [genCompFn_off_path α x β_lt β_eq hxa, hxa,
        show dcfStepOut lam m w₀ st₀.ctrl cw (!α 0) = dcfStepOut lam m w₁ st₁.ctrl cw (!α 0) from
          dpfStepOut_offPath (dcfExpDPF lam m w₀) (dcfExpDPF lam m w₁) ht (α 0),
        add_add_add_comm, share_diff_add_signed ht, dcfEvalPath_add_same]
      simp only [cw, dcfLevelCW, signed_involutive]
      abel

/-- Exact additive DCF correctness for generalized payloads `genCompFn α β_lt β_eq` over any
`[AddCommGroup G]`, generator `prg`, and converters `(conv, convLeaf)`. -/
theorem dcfEval_add_eq_genCompFn {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (lam m d : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G) (α : BitString d)
    (β_lt β_eq : G) {k₀ k₁ : DCFKey lam d G}
    (hk : (k₀, k₁) ∈ (ProbComp.eval (dcfGenAux prg lam m d conv convLeaf α β_lt β_eq)).support)
    (x : BitString d) :
    dcfEval prg conv convLeaf k₀ x + dcfEval prg conv convLeaf k₁ x =
      genCompFn α β_lt β_eq x := by
  supp_cases hk [dcfGenAux]
  simpa only [dcfEval, zero_add] using
    dcfEvalPath_add_eq_genCompFn prg lam m conv convLeaf β_lt β_eq d α x
      ⟨_, false⟩ ⟨_, true⟩ 0 rfl

/-- Exact additive DCF correctness for strict comparison `compFn α β` (`<`). -/
theorem dcfEval_add_eq_compFn {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (lam m d : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G) (α : BitString d)
    (β : G) {k₀ k₁ : DCFKey lam d G}
    (hk : (k₀, k₁) ∈ (ProbComp.eval (dcfGen prg lam m d conv convLeaf α β)).support)
    (x : BitString d) :
    dcfEval prg conv convLeaf k₀ x + dcfEval prg conv convLeaf k₁ x = compFn α β x := by
  rw [dcfEval_add_eq_genCompFn prg lam m d conv convLeaf α β 0 hk x, genCompFn_zero_eq_compFn]

/-- Exact additive DCF correctness for non-strict comparison `compLeFn α β` (`≤`). -/
theorem dcfEval_add_eq_compLeFn {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (lam m d : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G) (α : BitString d)
    (β : G) {k₀ k₁ : DCFKey lam d G}
    (hk : (k₀, k₁) ∈ (ProbComp.eval (dcfLeGen prg lam m d conv convLeaf α β)).support)
    (x : BitString d) :
    dcfEval prg conv convLeaf k₀ x + dcfEval prg conv convLeaf k₁ x = compLeFn α β x := by
  rw [dcfEval_add_eq_genCompFn prg lam m d conv convLeaf α β β hk x, genCompFn_self_eq_compLeFn]

/-! ### Fixed-width `ZMod (2 ^ m)` wire encoding -/

/-- Little-endian decoding of the first `m` bits of `w` (padded with `false`) into `ZMod (2 ^ m)`,
reusing `BitString.equivFin` and `BitString.ofList`. -/
@[expose] def wordToZModPow2 (m : ℕ) (w : List Bool) : ZMod (2 ^ m) :=
  ((BitString.equivFin m (ofList m w)).val : ZMod (2 ^ m))

/-- Reading `lowBits m x.val` with `wordToZModPow2 m` recovers `x`. -/
@[simp] theorem wordToZModPow2_lowBits (m : ℕ) (x : ZMod (2 ^ m)) :
    wordToZModPow2 m (lowBits m x.val) = x := by
  have hlt : x.val < 2 ^ m := ZMod.val_lt x
  simp only [wordToZModPow2, lowBits_eq_ofFn_equivFin_symm m ⟨x.val, hlt⟩, ofList_ofFn,
    Equiv.apply_symm_apply, ZMod.natCast_zmod_val]

/-- Re-encoding `wordToZModPow2 m w` with `lowBits m` returns the first `m` padded bits of `w`. -/
theorem lowBits_wordToZModPow2 (m : ℕ) (w : List Bool) :
    lowBits m (wordToZModPow2 m w).val = List.ofFn (ofList m w) := by
  have hlt : (equivFin m (ofList m w)).val < 2 ^ m := (equivFin m _).isLt
  rw [wordToZModPow2, ZMod.val_natCast_of_lt hlt,
    lowBits_eq_ofFn_equivFin_symm m (equivFin m (ofList m w)), Equiv.symm_apply_apply]

/-- `wordToZModPow2 m` ignores trailing bits past index `m`. -/
theorem wordToZModPow2_append (m : ℕ) {l : List Bool} (hl : m ≤ l.length) (r : List Bool) :
    wordToZModPow2 m (l ++ r) = wordToZModPow2 m l := by
  simp only [wordToZModPow2, ofList_append_of_le hl r]

/-- Decoding a uniform `lam`-bit word with `m ≤ lam` yields a uniform `ZMod (2 ^ m)` element. -/
theorem uniformList_map_wordToZModPow2 {lam m : ℕ} (h : m ≤ lam) :
    (uniformList lam).map (wordToZModPow2 m) = PMF.uniformOfFintype (ZMod (2 ^ m)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [uniformList_add m r, PMF.map_bind,
    PMF.bind_congr_on_support _ _ (fun u => PMF.pure (wordToZModPow2 m u)) fun u hu => by
      simpa only [pmf_norm, wordToZModPow2_append m (length_of_mem_support_uniformList hu).ge,
        Function.const_def] using PMF.map_const (uniformList r) (wordToZModPow2 m u)]
  change (uniformList m).map (wordToZModPow2 m) = _
  rw [uniformList, PMF.map_comp]
  relabel_uniform (equivZModPow2 m) with s
  simp [wordToZModPow2, ofList_ofFn, equivZModPow2]

/-- Flat `(lam + m + 2)`-bit wire encoding `encodeDPFCW cw.dpf ‖ lowBits m cw.valCW.val` of a
`ZMod (2 ^ m)` DCF correction word. -/
@[expose] def encodeDCFCW {lam : ℕ} (m : ℕ) (cw : DCFCW lam (ZMod (2 ^ m))) : List Bool :=
  encodeDPFCW cw.dpf ++ lowBits m cw.valCW.val

/-- Exact wire length of `encodeDCFCW`. -/
@[simp] theorem length_encodeDCFCW {lam : ℕ} (m : ℕ) (cw : DCFCW lam (ZMod (2 ^ m))) :
    (encodeDCFCW m cw).length = lam + m + 2 := by
  simp only [encodeDCFCW, encodeDPFCW, List.length_append, List.length_ofFn, List.length_cons,
    List.length_nil, length_lowBits]
  omega

/-- Decode a single `ZMod (2 ^ m)` DCF correction word from a flat bit list. -/
@[expose] def decodeDCFCW (lam m : ℕ) (w : List Bool) : DCFCW lam (ZMod (2 ^ m)) where
  dpf :=
    { seedCW := ofList lam w
      ctrlL := w.getD lam false
      ctrlR := w.getD (lam + 1) false }
  valCW := wordToZModPow2 m (w.drop (lam + 2))

/-- `decodeDCFCW` recovers `cw` from `encodeDCFCW m cw ++ rest`. -/
theorem decodeDCFCW_encodeDCFCW_append {lam m : ℕ} (cw : DCFCW lam (ZMod (2 ^ m)))
    (rest : List Bool) :
    decodeDCFCW lam m (encodeDCFCW m cw ++ rest) = cw := by
  rcases cw with ⟨⟨s, tL, tR⟩, v⟩
  simp only [decodeDCFCW, encodeDCFCW, encodeDPFCW, List.append_assoc, List.cons_append,
    List.nil_append, DCFCW.mk.injEq, DPFCW.mk.injEq, ofList_ofFn_append, true_and]
  refine ⟨⟨by simp [List.getD_eq_getElem?_getD], by simp [List.getD_eq_getElem?_getD]⟩, ?_⟩
  simp [List.drop_append, List.drop_eq_nil_of_le (show (List.ofFn s).length ≤ lam + 2 by simp),
    wordToZModPow2_append m (length_lowBits m v.val).ge]

/-- Flat wire encoding `seed ‖ ctrl ‖ cw₀ ‖ ⋯ ‖ cw_{d-1} ‖ cwOut` of a `ZMod (2 ^ m)` DCF key. -/
@[expose] def encodeDCFKey {lam d : ℕ} (m : ℕ) (k : DCFKey lam d (ZMod (2 ^ m))) : List Bool :=
  List.ofFn k.initSeed ++ k.ctrl ::
    ((List.ofFn fun i => encodeDCFCW m (k.cws i)).flatten ++ lowBits m k.cwOut.val)

private theorem length_flatten_encodeDCFCW {lam d : ℕ} (m : ℕ)
    (cws : Fin d → DCFCW lam (ZMod (2 ^ m))) :
    (List.ofFn fun i => encodeDCFCW m (cws i)).flatten.length = d * (lam + m + 2) := by
  rw [List.length_flatten, List.map_ofFn]
  simp [Function.comp_def]

/-- Exact bit length `(d + 1) * lam + (d + 1) * m + 2 * d + 1` of an encoded `ZMod (2 ^ m)` DCF
key. -/
@[simp] theorem length_encodeDCFKey {lam d : ℕ} (m : ℕ) (k : DCFKey lam d (ZMod (2 ^ m))) :
    (encodeDCFKey m k).length = (d + 1) * lam + (d + 1) * m + 2 * d + 1 := by
  simp only [encodeDCFKey, List.length_append, List.length_ofFn, List.length_cons,
    length_flatten_encodeDCFCW, length_lowBits]
  ring

private def decodeDCFCWs (lam m : ℕ) :
    (d : ℕ) → List Bool → Fin d → DCFCW lam (ZMod (2 ^ m))
  | 0, _ => Fin.elim0
  | d + 1, w => Fin.cons (decodeDCFCW lam m w) (decodeDCFCWs lam m d (w.drop (lam + m + 2)))

private theorem decodeDCFCWs_flatten_append {lam m : ℕ} :
    ∀ {d : ℕ} (cws : Fin d → DCFCW lam (ZMod (2 ^ m))) (rest : List Bool),
      decodeDCFCWs lam m d ((List.ofFn fun i => encodeDCFCW m (cws i)).flatten ++ rest) = cws
  | 0, _, _ => funext fun i => i.elim0
  | d + 1, cws, rest => by
    simp only [List.ofFn_succ, List.flatten_cons, List.append_assoc, decodeDCFCWs,
      decodeDCFCW_encodeDCFCW_append, List.drop_left' (length_encodeDCFCW m (cws 0))]
    rw [show (fun i => encodeDCFCW m (cws i.succ)) = fun i => encodeDCFCW m (Fin.tail cws i) from
      rfl, decodeDCFCWs_flatten_append (Fin.tail cws) rest, Fin.cons_self_tail]

/-- Parse a `ZMod (2 ^ m)` DCF key with `lam`-bit seeds from its flat wire encoding. -/
def decodeDCFKey (lam d m : ℕ) (w : List Bool) : DCFKey lam d (ZMod (2 ^ m)) where
  initSeed := ofList lam w
  ctrl := w.getD lam false
  cws := decodeDCFCWs lam m d (w.drop (lam + 1))
  cwOut := wordToZModPow2 m (w.drop (lam + 1 + d * (lam + m + 2)))

private def decodeDCFCWsLoop (lam m : ℕ) :
    ℕ → List Bool → Array (DCFCW lam (ZMod (2 ^ m))) →
      Array (DCFCW lam (ZMod (2 ^ m))) × List Bool
  | 0, w, acc => (acc, w)
  | d + 1, w, acc =>
    decodeDCFCWsLoop lam m d (w.drop (lam + m + 2)) (acc.push (decodeDCFCW lam m w))

private theorem decodeDCFCWsLoop_spec (lam m : ℕ) :
    ∀ (d : ℕ) (w : List Bool) (acc : Array (DCFCW lam (ZMod (2 ^ m)))),
      let res := decodeDCFCWsLoop lam m d w acc
      res.1.size = acc.size + d ∧
        res.2 = w.drop (d * (lam + m + 2)) ∧
        (∀ k < acc.size, res.1[k]? = acc[k]?) ∧
        (∀ j : Fin d, res.1[acc.size + j.val]? = some (decodeDCFCWs lam m d w j))
  | 0, _, _ => ⟨Nat.add_zero _, by simp [decodeDCFCWsLoop], fun _ _ => rfl, fun j => j.elim0⟩
  | d + 1, w, acc => by
    dsimp only [decodeDCFCWsLoop]
    set cw := decodeDCFCW lam m w
    obtain ⟨hsz, hrest, hpre, hsuf⟩ :=
      decodeDCFCWsLoop_spec lam m d (w.drop (lam + m + 2)) (acc.push cw)
    refine ⟨by rw [hsz, Array.size_push]; omega, ?_, fun k hk => ?_, ?_⟩
    · rw [hrest, List.drop_drop, show lam + m + 2 + d * (lam + m + 2) =
        (d + 1) * (lam + m + 2) by ring]
    · have hkp : k < (acc.push cw).size := by rw [Array.size_push]; omega
      rw [hpre k hkp]
      simp [Array.getElem?_push, Nat.ne_of_lt hk]
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · dsimp only [Fin.val_zero, Nat.add_zero]
        rw [hpre acc.size (by simp)]
        simp [decodeDCFCWs, cw]
      · have hidx : acc.size + j'.succ.val = (acc.push cw).size + j'.val := by
          simp [Array.size_push]; omega
        rw [hidx, hsuf j']
        simp [decodeDCFCWs]

/-- Materialized `Vector`-backed compiler implementation of `decodeDCFKey`, parsing all `d`
correction words in a single `O(d)` pass with `O(1)` lookup per level. -/
def decodeDCFKeyImpl (lam d m : ℕ) (w : List Bool) : DCFKey lam d (ZMod (2 ^ m)) :=
  let wCWs := w.drop (lam + 1)
  let res := decodeDCFCWsLoop lam m d wCWs (Array.emptyWithCapacity d)
  let vec : Vector (DCFCW lam (ZMod (2 ^ m))) d :=
    ⟨res.1, by
      rw [(decodeDCFCWsLoop_spec lam m d wCWs (Array.emptyWithCapacity d)).1]
      simp⟩
  { initSeed := ofList lam w
    ctrl := w.getD lam false
    cws := vec.get
    cwOut := wordToZModPow2 m res.2 }

/-- Compiled code replaces `decodeDCFKey` with `decodeDCFKeyImpl`, avoiding exponential `Fin.cons`
closure traversal on decoded correction words. -/
@[csimp] theorem decodeDCFKey_eq_decodeDCFKeyImpl : @decodeDCFKey = @decodeDCFKeyImpl := by
  funext lam d m w
  set emp : Array (DCFCW lam (ZMod (2 ^ m))) := Array.emptyWithCapacity d
  obtain ⟨hsz, hrest, _, hsuf⟩ := decodeDCFCWsLoop_spec lam m d (w.drop (lam + 1)) emp
  refine DCFKey.ext rfl rfl (funext fun i => ?_) ?_
  · have hget := hsuf i
    have hemp : emp.size = 0 := rfl
    have hi : i.val < (decodeDCFCWsLoop lam m d (w.drop (lam + 1)) emp).1.size := by
      rw [hsz, hemp, Nat.zero_add]; exact i.isLt
    rw [hemp, Nat.zero_add, Array.getElem?_eq_getElem hi] at hget
    exact (Option.some.inj hget).symm
  · dsimp only [decodeDCFKey, decodeDCFKeyImpl]
    rw [hrest, List.drop_drop]

/-- `decodeDCFKey` is a left inverse to `encodeDCFKey`. -/
@[simp] theorem decodeDCFKey_encodeDCFKey {lam d m : ℕ} (k : DCFKey lam d (ZMod (2 ^ m))) :
    decodeDCFKey lam d m (encodeDCFKey m k) = k := by
  rcases k with ⟨seed, ctrl, cws, cwOut⟩
  have hdrop1 : (encodeDCFKey m ⟨seed, ctrl, cws, cwOut⟩).drop (lam + 1) =
      (List.ofFn fun i => encodeDCFCW m (cws i)).flatten ++ lowBits m cwOut.val := by
    simp [encodeDCFKey, List.drop_append,
      List.drop_eq_nil_of_le (show (List.ofFn seed).length ≤ lam + 1 by simp)]
  refine DCFKey.ext (ofList_ofFn_append seed _) (by simp [decodeDCFKey, encodeDCFKey,
    List.getD_eq_getElem?_getD]) ?_ ?_
  · simp [decodeDCFKey, hdrop1, decodeDCFCWs_flatten_append]
  · dsimp only [decodeDCFKey]
    rw [← List.drop_drop, hdrop1,
      List.drop_left' (length_flatten_encodeDCFCW m cws), wordToZModPow2_lowBits]

/-- Injective flat wire encoding of `ZMod (2 ^ m)` DCF keys. -/
@[expose] def encDCFKey (lam d m : ℕ) : DCFKey lam d (ZMod (2 ^ m)) ↪ List Bool :=
  ⟨encodeDCFKey m, Function.LeftInverse.injective (decodeDCFKey_encodeDCFKey (lam := lam))⟩

/-- Generalized `ZMod (2 ^ m)` DCF generator using `wordToZModPow2 m ∘ List.ofFn` for both
converters. -/
noncomputable def dcfGenAuxZMod (prg : List Bool → List Bool) (lam m d : ℕ) (α : BitString d)
    (β_lt β_eq : ZMod (2 ^ m)) :
    ProbComp (DCFKey lam d (ZMod (2 ^ m)) × DCFKey lam d (ZMod (2 ^ m))) :=
  dcfGenAux prg lam m d (fun s => wordToZModPow2 m (List.ofFn s))
    (fun s => wordToZModPow2 m (List.ofFn s)) α β_lt β_eq

/-- Unfolding lemma for `dcfGenAuxZMod`. -/
theorem dcfGenAuxZMod_eq (prg : List Bool → List Bool) (lam m d : ℕ) (α : BitString d)
    (β_lt β_eq : ZMod (2 ^ m)) :
    dcfGenAuxZMod prg lam m d α β_lt β_eq =
      dcfGenAux prg lam m d (fun s => wordToZModPow2 m (List.ofFn s))
        (fun s => wordToZModPow2 m (List.ofFn s)) α β_lt β_eq := by
  rfl

/-- Strict `<` `ZMod (2 ^ m)` DCF generator. -/
noncomputable def dcfGenZMod (prg : List Bool → List Bool) (lam m d : ℕ) (α : BitString d)
    (β : ZMod (2 ^ m)) :
    ProbComp (DCFKey lam d (ZMod (2 ^ m)) × DCFKey lam d (ZMod (2 ^ m))) :=
  dcfGenAuxZMod prg lam m d α β 0

/-- Unfolding lemma relating `dcfGenZMod` to `dcfGen`. -/
theorem dcfGenZMod_eq (prg : List Bool → List Bool) (lam m d : ℕ) (α : BitString d)
    (β : ZMod (2 ^ m)) :
    dcfGenZMod prg lam m d α β =
      dcfGen prg lam m d (fun s => wordToZModPow2 m (List.ofFn s))
        (fun s => wordToZModPow2 m (List.ofFn s)) α β := by
  rfl

/-- Unfolding lemma relating `dcfGenZMod` to `dcfGenAuxZMod`. -/
theorem dcfGenZMod_eq_aux (prg : List Bool → List Bool) (lam m d : ℕ) (α : BitString d)
    (β : ZMod (2 ^ m)) :
    dcfGenZMod prg lam m d α β = dcfGenAuxZMod prg lam m d α β 0 := by
  rfl

/-! ### Two-key distributed interval function (DIF) -/

/-- A two-party distributed interval function (DIF) key, pairing one `≤` DCF key (`hi`) and one
`<` DCF key (`lo`) with common seed length `lam`. -/
@[ext]
structure DIFKey (lam d : ℕ) (G : Type*) where
  /-- Upper-bound (`≤ b`) DCF key. -/
  hi : DCFKey lam d G
  /-- Lower-bound (`< a`) DCF key. -/
  lo : DCFKey lam d G
  deriving DecidableEq

/-- Generate two-party DIF keys for the closed interval `[a, b]` with payload `β`.
When `a > b` (MSB-first), both component keys share payload `0`. -/
noncomputable def difGen {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (lam m d : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G)
    (a b : BitString d) (β : G) : ProbComp (DIFKey lam d G × DIFKey lam d G) := do
  let β' : G := if binaryValue (List.ofFn a) ≤ binaryValue (List.ofFn b) then β else 0
  let (hi₀, hi₁) ← dcfLeGen prg lam m d conv convLeaf b β'
  let (lo₀, lo₁) ← dcfGen prg lam m d conv convLeaf a β'
  pure (⟨hi₀, lo₀⟩, ⟨hi₁, lo₁⟩)

/-- Evaluate a DIF key `k` at input `x` as `Eval(k.hi, x) - Eval(k.lo, x)`. -/
@[expose] def difEval {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    {lam m d : ℕ} (conv : BitString m → G) (convLeaf : BitString lam → G)
    (k : DIFKey lam d G) (x : BitString d) : G :=
  dcfEval prg conv convLeaf k.hi x - dcfEval prg conv convLeaf k.lo x

/-- Exact additive DIF correctness for all `a, b : BitString d` (including `b = fun _ => true`
without overflow and empty intervals `a > b`). -/
theorem difEval_add_eq_intervalFn {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (lam m d : ℕ) (conv : BitString m → G) (convLeaf : BitString lam → G)
    (a b : BitString d) (β : G) {k₀ k₁ : DIFKey lam d G}
    (hk : (k₀, k₁) ∈ (ProbComp.eval (difGen prg lam m d conv convLeaf a b β)).support)
    (x : BitString d) :
    difEval prg conv convLeaf k₀ x + difEval prg conv convLeaf k₁ x = intervalFn a b β x := by
  supp_cases hk [difGen] with ⟨⟨hi₀, hi₁⟩, hhi, ⟨lo₀, lo₁⟩, hlo, rfl, rfl⟩
  set β' : G := if binaryValue (List.ofFn a) ≤ binaryValue (List.ofFn b) then β else 0
  have hsum : difEval prg conv convLeaf ⟨hi₀, lo₀⟩ x + difEval prg conv convLeaf ⟨hi₁, lo₁⟩ x =
      compLeFn b β' x - compFn a β' x := by
    simp only [difEval, ← dcfEval_add_eq_compLeFn prg lam m d conv convLeaf b β' hhi x,
      ← dcfEval_add_eq_compFn prg lam m d conv convLeaf a β' hlo x]
    abel
  by_cases hab : binaryValue (List.ofFn a) ≤ binaryValue (List.ofFn b)
  · simp [hsum, β', hab, intervalFn_eq_compLeFn_sub_compFn hab]
  · simp [hsum, β', hab, compLeFn, compFn, intervalFn_of_gt (Nat.lt_of_not_ge hab)]

/-- Flat wire encoding `encodeDCFKey m k.hi ‖ encodeDCFKey m k.lo` of a `ZMod (2 ^ m)` DIF key. -/
@[expose] def encodeDIFKey {lam d : ℕ} (m : ℕ) (k : DIFKey lam d (ZMod (2 ^ m))) : List Bool :=
  encodeDCFKey m k.hi ++ encodeDCFKey m k.lo

/-- Exact wire length `2 * ((d + 1) * lam + (d + 1) * m + 2 * d + 1)` of an encoded DIF key. -/
@[simp] theorem length_encodeDIFKey {lam d : ℕ} (m : ℕ) (k : DIFKey lam d (ZMod (2 ^ m))) :
    (encodeDIFKey m k).length = 2 * ((d + 1) * lam + (d + 1) * m + 2 * d + 1) := by
  simp only [encodeDIFKey, List.length_append, length_encodeDCFKey]
  ring

private theorem encodeDIFKey_injective (lam d m : ℕ) :
    Function.Injective (encodeDIFKey (lam := lam) (d := d) m) := fun k₁ k₂ h => by
  obtain ⟨hHi, hLo⟩ := List.append_inj h (by simp)
  exact DIFKey.ext ((encDCFKey lam d m).injective hHi) ((encDCFKey lam d m).injective hLo)

/-- Injective flat wire encoding of `ZMod (2 ^ m)` DIF keys. -/
def encDIFKey (lam d m : ℕ) : DIFKey lam d (ZMod (2 ^ m)) ↪ List Bool :=
  ⟨encodeDIFKey m, encodeDIFKey_injective lam d m⟩

/-- Application law for `encDIFKey`. -/
@[simp] theorem encDIFKey_apply (lam d m : ℕ) (k : DIFKey lam d (ZMod (2 ^ m))) :
    encDIFKey lam d m k = encodeDIFKey m k := by
  rfl

/-- `ZMod (2 ^ m)` DIF key generator using `wordToZModPow2 m ∘ List.ofFn`. -/
noncomputable def difGenZMod (prg : List Bool → List Bool) (lam m d : ℕ)
    (a b : BitString d) (β : ZMod (2 ^ m)) :
    ProbComp (DIFKey lam d (ZMod (2 ^ m)) × DIFKey lam d (ZMod (2 ^ m))) :=
  difGen prg lam m d (fun s => wordToZModPow2 m (List.ofFn s))
    (fun s => wordToZModPow2 m (List.ofFn s)) a b β

/-- Unfolding lemma relating `difGenZMod` to `difGen`. -/
theorem difGenZMod_eq (prg : List Bool → List Bool) (lam m d : ℕ)
    (a b : BitString d) (β : ZMod (2 ^ m)) :
    difGenZMod prg lam m d a b β =
      difGen prg lam m d (fun s => wordToZModPow2 m (List.ofFn s))
        (fun s => wordToZModPow2 m (List.ofFn s)) a b β := by
  rfl

/-- Party `party`'s encoded DIF key is the concatenation of two independent encoded DCF keys. -/
theorem map_eval_difGenZMod (prg : List Bool → List Bool) (lam m d : ℕ)
    (a b : BitString d) (β : ZMod (2 ^ m)) (party : Bool) :
    let β' : ZMod (2 ^ m) := if binaryValue (List.ofFn a) ≤ binaryValue (List.ofFn b) then β else 0
    (ProbComp.eval (difGenZMod prg lam m d a b β)).map
        (fun p => encDIFKey lam d m (if party then p.2 else p.1)) =
      ((ProbComp.eval (dcfGenAuxZMod prg lam m d b β' β')).map
          (fun p => encDCFKey lam d m (if party then p.2 else p.1))).bind fun wHi =>
        ((ProbComp.eval (dcfGenAuxZMod prg lam m d a β' 0)).map
            (fun p => encDCFKey lam d m (if party then p.2 else p.1))).map fun wLo =>
          wHi ++ wLo := by
  intro β'
  simp only [difGenZMod, difGen, dcfLeGen, dcfGen, dcfGenAuxZMod, pmf_norm, encDIFKey, encDCFKey,
    Function.Embedding.coeFn_mk, encodeDIFKey]
  cases party <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl

end Cslib.Crypto.Protocols.MPC.DCF
