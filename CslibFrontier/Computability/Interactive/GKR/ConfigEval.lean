/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.GKR.ConfigMachine
public import CslibFrontier.Computability.Interactive.GKR.MatrixPower
public import CslibFrontier.Computability.Interactive.GKR.Uniform
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListProd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# Polynomial-time evaluation of the factored configuration-matrix extension

For a fixed deterministic `k`-work-tape Turing machine `tm`, the bit-local configuration transition
matrix of `Cslib.Interactive.GKR.ConfigMachine` has `m = configBits k State |w| S = O(S + log|w|)`
configuration bits (`windowBits S`, `stateBits State`, `inputPosBits |w|`). Its multilinear
extension `M̃₀(u, v)` over `ZMod q` factors via
`ConfigEncoding.eval_multilinearExtension_bitStepFin`
as a sum over local views `L : Ctrl × Heads` of products over all `m` bit positions.

For fixed `k` and `State`, the number of local views is polynomial in `|w|` and `S`
(`O(|w| · S ^ (k + 1))`), and each view's factor is a product of `m = O(S + log|w|)` modular field
operations in `ZMod q`. This module defines the modular sum-of-products evaluator
`evalConfigMLEMod tm`, proves that it agrees with the multilinear extension of
`MatrixPower.table (stepMatrix (ZMod q) (bitStepFin (localNext tm w)))` over `ZMod q`
(`natCast_evalConfigMLEMod`), and certifies that it is computable in deterministic polynomial time
(`computableInPolyTime_evalConfigMLEMod`) — specifically `poly(|w|, S, log q)` on canonical field
vectors (`exists_computableInO_evalConfigMLEMod`).

## Main definitions

* `Cslib.Interactive.GKR.ConfigEval.ConfigMLEQuery`,
  `Cslib.Interactive.GKR.ConfigEval.encConfigMLEQuery`: query record and bit encoding with raw
  input word, unary space bound, binary modulus, and binary coordinate lists.
* `Cslib.Interactive.GKR.ConfigEval.eqFactorMod`,
  `Cslib.Interactive.GKR.ConfigEval.fieldLitProdMod`,
  `Cslib.Interactive.GKR.ConfigEval.fieldPairProdMod`,
  `Cslib.Interactive.GKR.ConfigEval.tapeCellsFactorMod`,
  `Cslib.Interactive.GKR.ConfigEval.viewFactorMod`: computable modular factor evaluators.
* `Cslib.Interactive.GKR.ConfigEval.evalConfigMLEMod`: modular evaluator of the factored
  configuration-matrix extension `M̃₀(u, v)`.

## Main results

* `Cslib.Interactive.GKR.ConfigEval.evalConfigMLEMod_zero_modulus`: sentinel `0` at modulus `0`.
* `Cslib.Interactive.GKR.ConfigEval.evalConfigMLEMod_lt`: canonical residue bound `< q.modulus`.
* `Cslib.Interactive.GKR.ConfigEval.natCast_evalConfigMLEMod`: agreement in `ZMod q.modulus` with
  the multilinear extension of the `MatrixPower.table` of `stepMatrix`.
* `Cslib.Interactive.GKR.ConfigEval.computableInPolyTime_evalConfigMLEMod`: native
  `ComputableInPolyTime` certificate for `evalConfigMLEMod tm`.
* `Cslib.Interactive.GKR.ConfigEval.exists_computableInO_evalConfigMLEMod`: native
  `ComputableInOWithOutput`
  certificate with an explicit `poly(|w|, S, log q)` bound on canonical coordinate vectors.

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015]
-/

public section

open MvPolynomial Cslib.BitString Cslib.Interactive.GKR ConfigEncoding ConfigMachine
open Turing Turing.MultiTapeTM Turing.MultiTapeNTM.ConfigurationGraph
open scoped Fin.NatCast Fin.CommRing

namespace Cslib.Interactive.GKR.ConfigEval

/-! ### Query structure and encoding -/

/-- Evaluation query for the multilinear extension `M̃₀(u, v)` of a space-bounded machine's
bit-local configuration transition matrix over `ZMod modulus`. -/
structure ConfigMLEQuery where
  /-- Read-only input word `w`. -/
  input : List Bool
  /-- Work-space bound `S` (encoded in unary). -/
  space : ℕ
  /-- Ring modulus `q` (encoded in binary). -/
  modulus : ℕ
  /-- Row evaluation point `u ∈ (ZMod q)^m` as binary natural representatives. -/
  u : List ℕ
  /-- Column evaluation point `v ∈ (ZMod q)^m` as binary natural representatives. -/
  v : List ℕ

/-- Tuple encoding of `ConfigMLEQuery`: raw input bits, unary space bound, binary modulus, and
framed binary coordinate lists. -/
enc_structure encConfigMLEQuery : ConfigMLEQuery where
  input : encBits,
  space : encUnary,
  modulus : encNat,
  u : encNatList,
  v : encNatList

/-! ### Computable modular factor evaluators -/

/-- Modular representative of the bit-equality factor `u * v + (1 - u) * (1 - v)` in `ZMod q`. -/
@[expose]
def eqFactorMod (q a b : ℕ) : ℕ :=
  (a % q * (b % q) + subModNat q 1 a * subModNat q 1 b) % q

/-- `eqFactorMod` represents `a * b + (1 - a) * (1 - b)` in `ZMod q`. -/
theorem natCast_eqFactorMod {q : ℕ} [NeZero q] (a b : ℕ) :
    ((eqFactorMod q a b : ℕ) : ZMod q) =
      (a : ZMod q) * (b : ZMod q) + (1 - (a : ZMod q)) * (1 - (b : ZMod q)) := by
  simp only [eqFactorMod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, natCast_subModNat,
    Nat.cast_one]

/-- Modular product of literal factors for a `w`-bit unsigned field `val` starting at offset `off`
in coordinate list `xs`. -/
@[expose]
def fieldLitProdMod (q w off val : ℕ) (xs : List ℕ) : ℕ :=
  ((List.range w).map fun e => litFactorNat q (val.testBit e) (xs.getD (off + e) 0)).prod % q

/-- `fieldLitProdMod` represents the product of indicator literal factors for `x : Fin (2 ^ w)`. -/
theorem natCast_fieldLitProdMod {q : ℕ} [NeZero q] (w off : ℕ) (x : Fin (2 ^ w)) (xs : List ℕ) :
    ((fieldLitProdMod q w off x.val xs : ℕ) : ZMod q) =
      ∏ e : Fin w, if (equivFin w).symm x e then
        ((xs.getD (off + e.val) 0 : ℕ) : ZMod q)
      else 1 - ((xs.getD (off + e.val) 0 : ℕ) : ZMod q) := by
  rw [fieldLitProdMod, ZMod.natCast_mod, ← List.prod_toFinset _ List.nodup_range,
    List.toFinset_range, Nat.cast_prod, Finset.prod_range]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp [natCast_litFactorNat, WireLit.litFactor, equivFin_symm_apply]

/-- Modular product of row and column literal factors for a `w`-bit field rewritten from `val` to
`val'` at offset `off`. -/
@[expose]
def fieldPairProdMod (q w off val val' : ℕ) (u v : List ℕ) : ℕ :=
  (fieldLitProdMod q w off val u * fieldLitProdMod q w off val' v) % q

/-- `fieldPairProdMod` represents the combined row/column literal factor product on a `w`-bit
field. -/
theorem natCast_fieldPairProdMod {q : ℕ} [NeZero q] (w off : ℕ) (x x' : Fin (2 ^ w))
    (u v : List ℕ) :
    ((fieldPairProdMod q w off x.val x'.val u v : ℕ) : ZMod q) =
      ∏ e : Fin w,
        (if (equivFin w).symm x e then ((u.getD (off + e.val) 0 : ℕ) : ZMod q)
          else 1 - ((u.getD (off + e.val) 0 : ℕ) : ZMod q)) *
        (if (equivFin w).symm x' e then ((v.getD (off + e.val) 0 : ℕ) : ZMod q)
          else 1 - ((v.getD (off + e.val) 0 : ℕ) : ZMod q)) := by
  rw [fieldPairProdMod, ZMod.natCast_mod, Nat.cast_mul, natCast_fieldLitProdMod,
    natCast_fieldLitProdMod, Finset.prod_mul_distrib]

/-- Modular product of the `W` two-bit cell factors of one work tape starting at bit offset `base`,
rewriting cell `p` from `h` to `h'` and keeping all other cells equal. -/
@[expose]
def tapeCellsFactorMod (q W base p h h' : ℕ) (u v : List ℕ) : ℕ :=
  ((List.range W).map fun c =>
    let off := base + c * 2
    if c = p then fieldPairProdMod q 2 off h h' u v
    else (eqFactorMod q (u.getD off 0) (v.getD off 0) *
      eqFactorMod q (u.getD (off + 1) 0) (v.getD (off + 1) 0)) % q).prod % q

/-- `tapeCellsFactorMod` represents the product of `LocalRule.factor` across all `2 ^ b` two-bit
cells of one work tape. -/
theorem natCast_tapeCellsFactorMod {q b : ℕ} [NeZero q] (base : ℕ) (p : Fin (2 ^ b))
    (h h' : Fin (2 ^ 2)) (u v : List ℕ) :
    ((tapeCellsFactorMod q (2 ^ b) base p.val h.val h'.val u v : ℕ) : ZMod q) =
      ∏ c : Fin (2 ^ b), ∏ e : Fin 2,
        if c = p then
          (if (equivFin 2).symm h e then ((u.getD (base + c.val * 2 + e.val) 0 : ℕ) : ZMod q)
            else 1 - ((u.getD (base + c.val * 2 + e.val) 0 : ℕ) : ZMod q)) *
          (if (equivFin 2).symm h' e then ((v.getD (base + c.val * 2 + e.val) 0 : ℕ) : ZMod q)
            else 1 - ((v.getD (base + c.val * 2 + e.val) 0 : ℕ) : ZMod q))
        else
          ((u.getD (base + c.val * 2 + e.val) 0 : ℕ) : ZMod q) *
              ((v.getD (base + c.val * 2 + e.val) 0 : ℕ) : ZMod q) +
            (1 - ((u.getD (base + c.val * 2 + e.val) 0 : ℕ) : ZMod q)) *
              (1 - ((v.getD (base + c.val * 2 + e.val) 0 : ℕ) : ZMod q)) := by
  rw [tapeCellsFactorMod, ZMod.natCast_mod, ← List.prod_toFinset _ List.nodup_range,
    List.toFinset_range, Nat.cast_prod, Finset.prod_range]
  refine Finset.prod_congr rfl fun c _ => ?_
  by_cases hc : c = p
  · simp only [hc, ↓reduceIte]
    exact natCast_fieldPairProdMod 2 (base + p.val * 2) h h' u v
  · have hcv : c.val ≠ p.val := fun heq => hc (Fin.ext heq)
    simp only [hcv, hc, ↓reduceIte, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Nat.add_zero,
      ZMod.natCast_mod, Nat.cast_mul, natCast_eqFactorMod]

/-- Modular evaluation of `∏ j : Slot k b bq bin, (rule f).factor L u v j` from the numeric fields
of a view `L` and its image `L'`. -/
@[expose]
def viewFactorMod {k : ℕ} (b bq bin W q : ℕ) (u v : List ℕ)
    (mode state out pos cnt : ℕ) (ptrs hs : Fin k → ℕ)
    (mode' state' out' pos' cnt' : ℕ) (ptrs' hs' : Fin k → ℕ) : ℕ :=
  let fMode := fieldPairProdMod q 2 0 mode mode' u v
  let fState := fieldPairProdMod q bq 2 state state' u v
  let fOut := fieldPairProdMod q 2 (2 + bq) out out' u v
  let fPos := fieldPairProdMod q bin (2 + bq + 2) pos pos' u v
  let fCnt := fieldPairProdMod q b (2 + bq + 2 + bin) cnt cnt' u v
  let ptrBase := 2 + bq + 2 + bin + b
  let fPtr := ((List.finRange k).map fun t =>
    fieldPairProdMod q b (ptrBase + t.val * b) (ptrs t) (ptrs' t) u v).prod % q
  let cellBase := ptrBase + k * b
  let fCell := ((List.finRange k).map fun t =>
    tapeCellsFactorMod q W (cellBase + t.val * W * 2) (ptrs t) (hs t) (hs' t) u v).prod % q
  ((((((fMode * fState % q) * fOut % q) * fPos % q) * fCnt % q) * fPtr % q) * fCell) % q

/-- `viewFactorMod` agrees in `ZMod q` with `∏ j : Slot, (rule f).factor L u v j` at the
list-decoded coordinates `vecOfList q (slotCount k b bq bin) u` and `v`. -/
theorem natCast_viewFactorMod {k b bq bin q : ℕ} [NeZero q]
    (f : Ctrl k b bq bin × Heads k → Ctrl k b bq bin × Heads k)
    (L : Ctrl k b bq bin × Heads k) (u v : List ℕ) :
    ((viewFactorMod b bq bin (2 ^ b) q u v
        L.1.mode.val L.1.state.val L.1.out.val L.1.pos.val L.1.cnt.val
        (fun t => (L.1.ptr t).val) (fun t => (L.2 t).val)
        (f L).1.mode.val (f L).1.state.val (f L).1.out.val (f L).1.pos.val (f L).1.cnt.val
        (fun t => ((f L).1.ptr t).val) (fun t => ((f L).2 t).val) : ℕ) : ZMod q) =
      ∏ j : Slot k b bq bin,
        (rule f).factor L
          (vecOfList q (slotCount k b bq bin) u ∘ slotEquiv k b bq bin)
          (vecOfList q (slotCount k b bq bin) v ∘ slotEquiv k b bq bin) j := by
  rw [prod_slot, viewFactorMod]
  simp only [ZMod.natCast_mod, Nat.cast_mul, natCast_fieldPairProdMod,
    ← List.prod_toFinset _ (List.nodup_finRange k), List.toFinset_finRange, Nat.cast_prod,
    natCast_tapeCellsFactorMod]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_) ?_) ?_) ?_
  iterate 5
    exact Finset.prod_congr rfl fun e _ => by
      simp only [LocalRule.factor, rule, IsLocal, encode, ofView, vecOfList, Function.comp_apply,
        Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte, slotEquiv_mode_val,
        slotEquiv_state_val, slotEquiv_out_val, slotEquiv_pos_val, slotEquiv_cnt_val, Nat.zero_add]
      rfl
  · refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun e _ => ?_
    simp only [LocalRule.factor, rule, IsLocal, encode, ofView, vecOfList, Function.comp_apply,
      Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte, slotEquiv_ptr_val, Nat.add_assoc]
  · refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun c _ =>
      Finset.prod_congr rfl fun e _ => ?_
    have hoff : 2 + bq + 2 + bin + b + k * b + t.val * 2 ^ b * 2 + c.val * 2 + e.val =
        2 + bq + 2 + bin + b + k * b + ((t.val * 2 ^ b + c.val) * 2 + e.val) := by
      rw [Nat.add_mul]
      omega
    simp only [LocalRule.factor, rule, IsLocal, encode, ofView, vecOfList, Function.comp_apply,
      Finset.mem_filter, Finset.mem_univ, true_and, slotEquiv_cell_val, hoff]

/-! ### Machine-specific modular MLE evaluator -/

/-- The fixed (input- and space-independent) components of a local view: mode, state code, output
tag, and the `k` head-cell values. -/
private structure FixedView (k : ℕ) (State : Type) [Fintype State] where
  mode : Fin (2 ^ 2)
  state : Fin (2 ^ stateBits State)
  out : Fin (2 ^ 2)
  heads : Heads k

private def FixedView.equivProd {k : ℕ} {State : Type} [Fintype State] :
    FixedView k State ≃ Fin (2 ^ 2) × Fin (2 ^ stateBits State) × Fin (2 ^ 2) × Heads k where
  toFun fv := (fv.mode, fv.state, fv.out, fv.heads)
  invFun := fun (mode, state, out, heads) => ⟨mode, state, out, heads⟩
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun (_, _, _, _) => rfl

private instance {k : ℕ} {State : Type} [Fintype State] : DecidableEq (FixedView k State) :=
  FixedView.equivProd.decidableEq

private instance {k : ℕ} {State : Type} [Fintype State] : Fintype (FixedView k State) :=
  Fintype.ofEquiv _ FixedView.equivProd.symm

private def ptrAt {k : ℕ} (W ptrCode : ℕ) (t : Fin k) : ℕ :=
  (ptrCode / W ^ t.val) % W

private def ptrMoveNat (W p : ℕ) : SignType → ℕ
  | .neg => (p + (W - 1)) % W
  | .zero => p
  | .pos => (p + 1) % W

private theorem finNatCast_val {n m : ℕ} [NeZero m] (h : n < m) : ((n : Fin m) : ℕ) = n := by
  rw [Fin.val_natCast]
  exact Nat.mod_eq_of_lt h

private theorem finOne_val {m : ℕ} [NeZero m] (h : 1 < m) : (1 : Fin m).val = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt h

private theorem ptrAt_eq {k W : ℕ} (ptrCode : Fin (W ^ k)) :
    ptrAt W ptrCode.val = fun t => (finFunctionFinEquiv.symm ptrCode t).val :=
  funext fun t => (finFunctionFinEquiv_symm_apply_val ptrCode t).symm

private theorem two_le_windowBits (S : ℕ) : 2 ≤ 2 ^ windowBits S := by
  have := le_two_pow_windowBits S
  omega

private theorem ptrMoveNat_eq {b : ℕ} (hb : 2 ≤ 2 ^ b) (p : Fin (2 ^ b)) (d : SignType) :
    ptrMoveNat (2 ^ b) p.val d = (p + ptrMove d : Fin (2 ^ b)).val := by
  have h1 : (1 : Fin (2 ^ b)).val = 1 := finOne_val (by omega)
  cases d with
  | zero => simp [ptrMoveNat, ptrMove]
  | one => simp [ptrMoveNat, ptrMove, Fin.val_add]
  | neg_one =>
    have h10 : (1 : Fin (2 ^ b)) ≠ 0 := fun h => by
      have := congrArg Fin.val h; rw [h1, Fin.val_zero] at this; omega
    have hneg : (-1 : Fin (2 ^ b)).val = 2 ^ b - 1 := by
      simp only [Fin.val_neg, h10, ↓reduceIte, h1]
    simp [ptrMoveNat, ptrMove, Fin.val_add, hneg]

private noncomputable def evalActionMod {k : ℕ} {State : Type} [Fintype State]
    (q : ConfigMLEQuery) (b bq bin W : ℕ) (fv : FixedView k State) (pos cnt ptrCode : ℕ)
    (a : Action k Bool State) : ℕ :=
  viewFactorMod b bq bin W q.modulus q.u q.v
    fv.mode.val fv.state.val fv.out.val pos cnt (ptrAt W ptrCode) (fun t => (fv.heads t).val)
    0 (stateCode a.state) (outputStep fv.out.val a.output)
    (inputMove q.input.length pos a.inputTape) cnt
    (fun t => ptrMoveNat W (ptrAt W ptrCode t) (a.workTapes t).2)
    (fun t => (a.workTapes t).1.elim (fv.heads t).val symbolCode)

open Classical in
private noncomputable def fixedViewTermMod {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (q : ConfigMLEQuery) (b bq bin W : ℕ)
    (fv : FixedView k State) (pos cnt ptrCode : ℕ) : ℕ :=
  let ptrs := ptrAt (k := k) W ptrCode
  let hs := fun t => (fv.heads t).val
  let self := viewFactorMod b bq bin W q.modulus q.u q.v
    fv.mode.val fv.state.val fv.out.val pos cnt ptrs hs
    fv.mode.val fv.state.val fv.out.val pos cnt ptrs hs
  if fv.mode.val = 0 then
    if fv.state.val = stateCode (none : Option State) then
      if fv.out.val = 1 then
        viewFactorMod b bq bin W q.modulus q.u q.v
          fv.mode.val fv.state.val fv.out.val pos cnt ptrs hs
          1 fv.state.val fv.out.val pos cnt ptrs hs
      else self
    else if hq : ∃ qs : State × (Fin k → Option Bool),
        stateCode (some qs.1) = fv.state.val ∧ ∀ t, symbolCode (qs.2 t) = (fv.heads t).val then
      if pos = 0 ∨ q.input.length < pos then
        evalActionMod q b bq bin W fv pos cnt ptrCode (tm.tr hq.choose.1 none hq.choose.2)
      else if q.input.getD (pos - 1) false then
        evalActionMod q b bq bin W fv pos cnt ptrCode (tm.tr hq.choose.1 (some true) hq.choose.2)
      else
        evalActionMod q b bq bin W fv pos cnt ptrCode (tm.tr hq.choose.1 (some false) hq.choose.2)
    else self
  else if fv.mode.val = 1 then
    if cnt + 1 = W then
      viewFactorMod b bq bin W q.modulus q.u q.v
        fv.mode.val fv.state.val fv.out.val pos cnt ptrs hs
        2 0 0 0 0 (fun _ => 0) (fun _ => 0)
    else
      viewFactorMod b bq bin W q.modulus q.u q.v
        fv.mode.val fv.state.val fv.out.val pos cnt ptrs hs
        fv.mode.val fv.state.val fv.out.val pos (cnt + 1) (fun t => (ptrs t + 1) % W) (fun _ => 0)
  else self

private noncomputable def fixedViewSumMod {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (q : ConfigMLEQuery) (b bq bin W P : ℕ)
    (fv : FixedView k State) : ℕ :=
  ((List.range P).map fun pos =>
    ((List.range W).map fun cnt =>
      ((List.range (W ^ k)).map fun ptrCode =>
        fixedViewTermMod tm q b bq bin W fv pos cnt ptrCode).sum % q.modulus).sum %
      q.modulus).sum % q.modulus

/-- Evaluate the factored multilinear extension `M̃₀(u, v)` of the bit-local configuration
transition matrix of `tm` on query `q` modulo `q.modulus`, returning `0` when `q.modulus = 0`. -/
noncomputable def evalConfigMLEMod {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (q : ConfigMLEQuery) : ℕ :=
  if q.modulus = 0 then 0
  else
    let b := windowBits q.space
    let bq := stateBits State
    let bin := inputPosBits q.input.length
    let W := 2 ^ b
    let P := 2 ^ bin
    ((Finset.univ : Finset (FixedView k State)).toList.map fun fv =>
      fixedViewSumMod tm q b bq bin W P fv).sum % q.modulus

/-- For zero modulus, `evalConfigMLEMod` returns the sentinel `0`. -/
@[simp]
theorem evalConfigMLEMod_zero_modulus {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (q : ConfigMLEQuery) (h0 : q.modulus = 0) :
    evalConfigMLEMod tm q = 0 := by
  simp [evalConfigMLEMod, h0]

/-- For positive modulus, `evalConfigMLEMod` returns the canonical residue below `q.modulus`. -/
theorem evalConfigMLEMod_lt {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (q : ConfigMLEQuery) (hp : 0 < q.modulus) :
    evalConfigMLEMod tm q < q.modulus := by
  simp only [evalConfigMLEMod, hp.ne', ↓reduceIte]
  exact Nat.mod_lt _ hp

/-! ### Algebraic correctness over `ZMod q` -/

private theorem inputAt_eq_branch (w : List Bool) (pos : ℕ) :
    inputAt w pos =
      if pos = 0 ∨ w.length < pos then none
      else if w.getD (pos - 1) false then some true else some false := by
  by_cases h0 : pos = 0
  · simp [inputAt, h0]
  · by_cases hlt : w.length < pos
    · have hge : w.length ≤ pos - 1 := by omega
      simp [inputAt, h0, hlt, List.getElem?_eq_none hge]
    · have hpos : pos - 1 < w.length := by omega
      simp only [inputAt, h0, hlt, or_self, ↓reduceIte, List.getElem?_eq_getElem hpos,
        List.getD_eq_getElem _ _ hpos]
      cases w[pos - 1] <;> rfl

private theorem inputMove_lt_two_pow {n p bin : ℕ} (hp : p < 2 ^ bin) (hin : n + 2 ≤ 2 ^ bin)
    (d : SignType) : inputMove n p d < 2 ^ bin := by
  cases d <;> simp only [inputMove] <;> omega

private theorem evalActionMod_eq {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (q : ConfigMLEQuery)
    (fv : FixedView k State) (hm0 : fv.mode.val = 0)
    (pos : Fin (2 ^ inputPosBits q.input.length))
    (cnt : Fin (2 ^ windowBits q.space))
    (ptrCode : Fin ((2 ^ windowBits q.space) ^ k))
    (st : State) (s : Fin k → Option Bool) :
    let ptr : Fin k → Fin (2 ^ windowBits q.space) := finFunctionFinEquiv.symm ptrCode
    let c : Ctrl k (windowBits q.space) (stateBits State) (inputPosBits q.input.length) :=
      ⟨fv.mode, fv.state, fv.out, pos, cnt, ptr⟩
    let L' := runStep tm q.input st s c fv.heads
    evalActionMod q (windowBits q.space) (stateBits State) (inputPosBits q.input.length)
        (2 ^ windowBits q.space) fv pos.val cnt.val ptrCode.val
        (tm.tr st (inputAt q.input pos.val) s) =
      viewFactorMod (windowBits q.space) (stateBits State) (inputPosBits q.input.length)
        (2 ^ windowBits q.space) q.modulus q.u q.v
        c.mode.val c.state.val c.out.val c.pos.val c.cnt.val
        (fun t => (c.ptr t).val) (fun t => (fv.heads t).val)
        L'.1.mode.val L'.1.state.val L'.1.out.val L'.1.pos.val L'.1.cnt.val
        (fun t => (L'.1.ptr t).val) (fun t => (L'.2 t).val) := by
  intro ptr c L'
  have hb2 := two_le_windowBits q.space
  dsimp only [evalActionMod, L', runStep, c, ptr]
  set ha := tm.tr st (inputAt q.input pos.val) s
  have hst := finNatCast_val ((stateCode_lt ha.state).trans_le (card_le_two_pow_stateBits State))
  have hout := finNatCast_val (outputStep_lt (by decide) fv.out.isLt ha.output)
  have hpos := finNatCast_val
    (inputMove_lt_two_pow pos.isLt (le_two_pow_inputPosBits _) ha.inputTape)
  have hwr (t : Fin k) :
      ((((ha.workTapes t).1.elim (fv.heads t).val symbolCode : ℕ) : Fin (2 ^ 2))).val =
        (ha.workTapes t).1.elim (fv.heads t).val symbolCode := by
    refine finNatCast_val ?_
    rcases (ha.workTapes t).1 with _ | sym
    · exact (fv.heads t).isLt
    · exact (symbolCode_lt sym).trans (by decide)
  simp only [hm0, ptrAt_eq, hst, hout, hpos, hwr, ptrMoveNat_eq hb2]

private theorem fixedViewTermMod_eq_viewFactorMod {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (q : ConfigMLEQuery)
    (fv : FixedView k State)
    (pos : Fin (2 ^ inputPosBits q.input.length))
    (cnt : Fin (2 ^ windowBits q.space))
    (ptrCode : Fin ((2 ^ windowBits q.space) ^ k)) :
    let L : Ctrl k (windowBits q.space) (stateBits State) (inputPosBits q.input.length) × Heads k :=
      (⟨fv.mode, fv.state, fv.out, pos, cnt, finFunctionFinEquiv.symm ptrCode⟩, fv.heads)
    let L' := localNext tm q.input L
    fixedViewTermMod tm q (windowBits q.space) (stateBits State) (inputPosBits q.input.length)
        (2 ^ windowBits q.space) fv pos.val cnt.val ptrCode.val =
      viewFactorMod (windowBits q.space) (stateBits State) (inputPosBits q.input.length)
        (2 ^ windowBits q.space) q.modulus q.u q.v
        L.1.mode.val L.1.state.val L.1.out.val L.1.pos.val L.1.cnt.val
        (fun t => (L.1.ptr t).val) (fun t => (L.2 t).val)
        L'.1.mode.val L'.1.state.val L'.1.out.val L'.1.pos.val L'.1.cnt.val
        (fun t => (L'.1.ptr t).val) (fun t => (L'.2 t).val) := by
  intro L L'
  have hb2 := two_le_windowBits q.space
  have h1 : (1 : Fin (2 ^ windowBits q.space)).val = 1 := finOne_val (by omega)
  have hm1_val : ((1 : Fin (2 ^ 2)) : ℕ) = 1 := rfl
  have hm2_val : ((2 : Fin (2 ^ 2)) : ℕ) = 2 := rfl
  unfold fixedViewTermMod
  dsimp only [L', localNext, L]
  by_cases hm0 : fv.mode.val = 0
  · simp only [hm0, ↓reduceIte]
    by_cases hst : fv.state.val = stateCode (none : Option State)
    · by_cases ho1 : fv.out.val = 1 <;>
        simp only [hst, ho1, ↓reduceIte, ptrAt_eq, hm1_val, hm0]
    · by_cases hvalid : ∃ qs : State × (Fin k → Option Bool),
          stateCode (some qs.1) = fv.state.val ∧ ∀ t, symbolCode (qs.2 t) = (fv.heads t).val
      · simp only [hst, ↓reduceIte, hvalid, ↓reduceDIte]
        have hstep := evalActionMod_eq tm q fv hm0 pos cnt ptrCode hvalid.choose.1 hvalid.choose.2
        rw [inputAt_eq_branch q.input pos.val] at hstep
        simp only [hm0] at hstep
        split_ifs at hstep ⊢ <;> exact hstep
      · simp only [hst, ↓reduceIte, hvalid, ↓reduceDIte, ptrAt_eq, hm0]
  · by_cases hm1 : fv.mode.val = 1
    · simp only [hm1, one_ne_zero, ↓reduceIte]
      by_cases hlast : cnt.val + 1 = 2 ^ windowBits q.space
      · simp only [hlast, ↓reduceIte, ptrAt_eq, acceptCtrl, hm2_val, Fin.val_zero]
      · have hcnt : (cnt + 1).val = cnt.val + 1 := by
          rw [Fin.val_add, h1]; exact Nat.mod_eq_of_lt (by omega)
        have hptr1 (t : Fin k) :
            ((finFunctionFinEquiv.symm ptrCode t + 1 : Fin (2 ^ windowBits q.space))).val =
            ((finFunctionFinEquiv.symm ptrCode t).val + 1) % 2 ^ windowBits q.space := by
          rw [Fin.val_add, h1]
        simp only [hlast, ↓reduceIte, ptrAt_eq, hcnt, hptr1, Fin.val_zero, hm1]
    · simp only [hm0, hm1, ↓reduceIte, ptrAt_eq]

/-- **Algebraic correctness over `ZMod q`**: for every nonzero modulus, `evalConfigMLEMod tm q`
reduces in `ZMod q.modulus` to the multilinear extension of `MatrixPower.table` of the bit-local
transition matrix of `tm` at `(vecOfList q.modulus m q.u, vecOfList q.modulus m q.v)`. -/
theorem natCast_evalConfigMLEMod {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (q : ConfigMLEQuery) [NeZero q.modulus] :
    ((evalConfigMLEMod tm q : ℕ) : ZMod q.modulus) =
      eval (Fin.append (vecOfList q.modulus (configBits k State q.input.length q.space) q.u)
          (vecOfList q.modulus (configBits k State q.input.length q.space) q.v))
        (multilinearExtension (MatrixPower.table
          (stepMatrix (ZMod q.modulus)
            (bitStepFin (k := k) (b := windowBits q.space) (bq := stateBits State)
              (bin := inputPosBits q.input.length) (localNext tm q.input))))) := by
  let b := windowBits q.space
  let bq := stateBits State
  let bin := inputPosBits q.input.length
  let e : Ctrl k b bq bin × Heads k ≃
      FixedView k State × Fin (2 ^ bin) × Fin (2 ^ b) × Fin ((2 ^ b) ^ k) :=
    { toFun L := (⟨L.1.mode, L.1.state, L.1.out, L.2⟩, L.1.pos, L.1.cnt,
        finFunctionFinEquiv L.1.ptr)
      invFun := fun (fv, pos, cnt, ptrCode) =>
        (⟨fv.mode, fv.state, fv.out, pos, cnt, finFunctionFinEquiv.symm ptrCode⟩, fv.heads)
      left_inv := fun (⟨_, _, _, _, _, _⟩, _) => by simp
      right_inv := fun (⟨_, _, _, _⟩, _, _, _) => by simp }
  change _ = eval (Fin.append (vecOfList q.modulus (slotCount k b bq bin) q.u)
      (vecOfList q.modulus (slotCount k b bq bin) q.v))
    (multilinearExtension fun x : Fin (slotCount k b bq bin + slotCount k b bq bin) → Bool =>
      stepMatrix (ZMod q.modulus) (bitStepFin (localNext tm q.input))
        (x ∘ Fin.castAdd (slotCount k b bq bin)) (x ∘ Fin.natAdd (slotCount k b bq bin)))
  rw [eval_multilinearExtension_bitStepFin, ← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [evalConfigMLEMod, NeZero.ne q.modulus, ↓reduceIte, ZMod.natCast_mod]
  rw [← List.sum_toFinset (f := fun fv => fixedViewSumMod tm q b bq bin (2 ^ b) (2 ^ bin) fv)
    (Finset.nodup_toList _), Finset.toList_toFinset, Nat.cast_sum]
  refine Finset.sum_congr rfl fun fv _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [fixedViewSumMod, ZMod.natCast_mod, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range, Nat.cast_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun pos _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun cnt _ => ?_
  refine Finset.sum_congr rfl fun ptrCode _ => ?_
  rw [fixedViewTermMod_eq_viewFactorMod tm q fv pos cnt ptrCode]
  exact natCast_viewFactorMod (localNext tm q.input) (e.symm (fv, pos, cnt, ptrCode)) q.u q.v

/-! ### Native polynomial-time certificates -/

section PolyTime

open ComputableInPolyTime

/-- Modular bit-equality factor evaluation is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_eqFactorMod {α : Type} {enc : α ↪ List Bool} {q a b : α → ℕ}
    (hq : ComputableInPolyTime q enc encNat) (ha : ComputableInPolyTime a enc encNat)
    (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x => eqFactorMod (q x) (a x) (b x)) enc encNat :=
  binary_mod'
    (binary_add' (binary_mul' (binary_mod' ha hq) (binary_mod' hb hq))
      (binary_mul' (computableInPolyTime_subModNat hq (const 1) ha)
        (computableInPolyTime_subModNat hq (const 1) hb)))
    hq

/-- Modular field-literal product evaluation is polynomial-time with unary width, offset, and
field value. -/
@[fun_prop]
theorem computableInPolyTime_fieldLitProdMod {α : Type} {enc : α ↪ List Bool}
    {q w off val : α → ℕ} {xs : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat) (hw : ComputableInPolyTime w enc encUnary)
    (hoff : ComputableInPolyTime off enc encUnary) (hval : ComputableInPolyTime val enc encUnary)
    (hxs : ComputableInPolyTime xs enc encNatList) :
    ComputableInPolyTime (fun x => fieldLitProdMod (q x) (w x) (off x) (val x) (xs x))
      enc encNat :=
  binary_mod'
    (binary_prod.comp
      (mapWithInput (unary_range' hw)
        (computableInPolyTime_litFactorNat (hq.comp (fst' id'))
          (binary_testBit (unary_to_binary.comp (hval.comp (fst' id'))) (snd' id'))
          (listGetDWithInput (hxs.comp (fst' id'))
            (unary_add' (hoff.comp (fst' id')) (snd' id')) 0))))
    hq

/-- Modular paired literal product evaluation is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_fieldPairProdMod {α : Type} {enc : α ↪ List Bool}
    {q w off val val' : α → ℕ} {u v : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat) (hw : ComputableInPolyTime w enc encUnary)
    (hoff : ComputableInPolyTime off enc encUnary) (hval : ComputableInPolyTime val enc encUnary)
    (hval' : ComputableInPolyTime val' enc encUnary)
    (hu : ComputableInPolyTime u enc encNatList) (hv : ComputableInPolyTime v enc encNatList) :
    ComputableInPolyTime
      (fun x => fieldPairProdMod (q x) (w x) (off x) (val x) (val' x) (u x) (v x))
      enc encNat :=
  binary_mod'
    (binary_mul'
      (computableInPolyTime_fieldLitProdMod hq hw hoff hval hu)
      (computableInPolyTime_fieldLitProdMod hq hw hoff hval' hv))
    hq

/-- Modular evaluation of one tape's window cell factors is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_tapeCellsFactorMod {α : Type} {enc : α ↪ List Bool}
    {q W base p h h' : α → ℕ} {u v : α → List ℕ}
    (hq : ComputableInPolyTime q enc encNat) (hW : ComputableInPolyTime W enc encUnary)
    (hbase : ComputableInPolyTime base enc encUnary) (hp : ComputableInPolyTime p enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (hh' : ComputableInPolyTime h' enc encUnary)
    (hu : ComputableInPolyTime u enc encNatList) (hv : ComputableInPolyTime v enc encNatList) :
    ComputableInPolyTime
      (fun x => tapeCellsFactorMod (q x) (W x) (base x) (p x) (h x) (h' x) (u x) (v x))
      enc encNat := by
  have hf := fst enc encUnary
  have hs := snd enc encUnary
  have hoff := unary_add' (hbase.comp hf) (unary_mul' hs (const 2))
  have hq' := hq.comp hf
  have hu' := hu.comp hf
  have hv' := hv.comp hf
  exact binary_mod' (binary_prod.comp (mapWithInput (unary_range' hW)
    (ite_decide (decide_eq' hs (hp.comp hf))
      (computableInPolyTime_fieldPairProdMod hq' (const 2) hoff (hh.comp hf) (hh'.comp hf) hu' hv')
      (binary_mod' (binary_mul'
        (computableInPolyTime_eqFactorMod hq' (listGetDWithInput hu' hoff 0)
          (listGetDWithInput hv' hoff 0))
        (computableInPolyTime_eqFactorMod hq' (listGetDWithInput hu' (unary_add' hoff (const 1)) 0)
          (listGetDWithInput hv' (unary_add' hoff (const 1)) 0))) hq')))) hq

/-- Modular evaluation of a full local view factor product is polynomial-time. -/
theorem computableInPolyTime_viewFactorMod {α : Type} {enc : α ↪ List Bool} {k : ℕ}
    {b bq bin W q : α → ℕ} {u v : α → List ℕ}
    {mode state out pos cnt mode' state' out' pos' cnt' : α → ℕ}
    {ptrs hs ptrs' hs' : α → Fin k → ℕ}
    (hb : ComputableInPolyTime b enc encUnary) (hbq : ComputableInPolyTime bq enc encUnary)
    (hbin : ComputableInPolyTime bin enc encUnary) (hW : ComputableInPolyTime W enc encUnary)
    (hq : ComputableInPolyTime q enc encNat) (hu : ComputableInPolyTime u enc encNatList)
    (hv : ComputableInPolyTime v enc encNatList)
    (hmode : ComputableInPolyTime mode enc encUnary)
    (hstate : ComputableInPolyTime state enc encUnary)
    (hout : ComputableInPolyTime out enc encUnary)
    (hpos : ComputableInPolyTime pos enc encUnary)
    (hcnt : ComputableInPolyTime cnt enc encUnary)
    (hptrs : ∀ t, ComputableInPolyTime (fun x => ptrs x t) enc encUnary)
    (hhs : ∀ t, ComputableInPolyTime (fun x => hs x t) enc encUnary)
    (hmode' : ComputableInPolyTime mode' enc encUnary)
    (hstate' : ComputableInPolyTime state' enc encUnary)
    (hout' : ComputableInPolyTime out' enc encUnary)
    (hpos' : ComputableInPolyTime pos' enc encUnary)
    (hcnt' : ComputableInPolyTime cnt' enc encUnary)
    (hptrs' : ∀ t, ComputableInPolyTime (fun x => ptrs' x t) enc encUnary)
    (hhs' : ∀ t, ComputableInPolyTime (fun x => hs' x t) enc encUnary) :
    ComputableInPolyTime (fun x =>
      viewFactorMod (b x) (bq x) (bin x) (W x) (q x) (u x) (v x)
        (mode x) (state x) (out x) (pos x) (cnt x) (ptrs x) (hs x)
        (mode' x) (state' x) (out' x) (pos' x) (cnt' x) (ptrs' x) (hs' x)) enc encNat := by
  have hoffOut := unary_add' (const 2) hbq
  have hoffPos := unary_add' hoffOut (const 2)
  have hoffCnt := unary_add' hoffPos hbin
  have hptrBase := unary_add' hoffCnt hb
  have hcellBase := unary_add' hptrBase (unary_mul' (const k) hb)
  have h1 := computableInPolyTime_fieldPairProdMod hq (const 2) (const 0) hmode hmode' hu hv
  have h2 := computableInPolyTime_fieldPairProdMod hq hbq (const 2) hstate hstate' hu hv
  have h3 := computableInPolyTime_fieldPairProdMod hq (const 2) hoffOut hout hout' hu hv
  have h4 := computableInPolyTime_fieldPairProdMod hq hbin hoffPos hpos hpos' hu hv
  have h5 := computableInPolyTime_fieldPairProdMod hq hb hoffCnt hcnt hcnt' hu hv
  have hPtr := binary_mod' (binary_prod.comp (mapConst (List.finRange k) fun t _ =>
    computableInPolyTime_fieldPairProdMod hq hb
      (unary_add' hptrBase (unary_mul' (const t.val) hb)) (hptrs t) (hptrs' t) hu hv)) hq
  have hCell := binary_mod' (binary_prod.comp (mapConst (List.finRange k) fun t _ =>
    computableInPolyTime_tapeCellsFactorMod hq hW
      (unary_add' hcellBase (unary_mul' (unary_mul' (const t.val) hW) (const 2)))
      (hptrs t) (hhs t) (hhs' t) hu hv)) hq
  exact binary_mod' (binary_mul' (binary_mod' (binary_mul' (binary_mod' (binary_mul'
    (binary_mod' (binary_mul' (binary_mod' (binary_mul' (binary_mod' (binary_mul'
      h1 h2) hq) h3) hq) h4) hq) h5) hq) hPtr) hq) hCell) hq

private theorem computableInPolyTime_ptrAt {α : Type} {enc : α ↪ List Bool} {k : ℕ}
    {W ptrCode : α → ℕ} (hW : ComputableInPolyTime W enc encUnary)
    (hptr : ComputableInPolyTime ptrCode enc encUnary) (t : Fin k) :
    ComputableInPolyTime (fun x => ptrAt (k := k) (W x) (ptrCode x) t) enc encUnary :=
  unary_mod' (unary_div' hptr ((unary_pow t.val).comp hW)) hW

private theorem computableInPolyTime_ptrMoveNat {α : Type} {enc : α ↪ List Bool}
    {W p : α → ℕ} (hW : ComputableInPolyTime W enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary) (d : SignType) :
    ComputableInPolyTime (fun x => ptrMoveNat (W x) (p x) d) enc encUnary := by
  cases d with
  | neg_one => exact unary_mod' (unary_add' hp (unary_sub' hW (const 1))) hW
  | zero => exact hp
  | one => exact unary_mod' (unary_add' hp (const 1)) hW

private theorem computableInPolyTime_inputMove {α : Type} {enc : α ↪ List Bool}
    {n p : α → ℕ} (hn : ComputableInPolyTime n enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary) (d : SignType) :
    ComputableInPolyTime (fun x => inputMove (n x) (p x) d) enc encUnary := by
  cases d with
  | neg_one => exact unary_sub' hp (const 1)
  | zero => exact hp
  | one => exact unary_min.comp ((unary_add' hp (const 1)).prod (unary_add' hn (const 1)))

private theorem computableInPolyTime_evalActionMod {α : Type} {enc : α ↪ List Bool}
    {k : ℕ} {State : Type} [Fintype State]
    {q : α → ConfigMLEQuery} {b bq bin W pos cnt ptrCode : α → ℕ}
    (hq : ComputableInPolyTime q enc encConfigMLEQuery)
    (hb : ComputableInPolyTime b enc encUnary) (hbq : ComputableInPolyTime bq enc encUnary)
    (hbin : ComputableInPolyTime bin enc encUnary) (hW : ComputableInPolyTime W enc encUnary)
    (hpos : ComputableInPolyTime pos enc encUnary) (hcnt : ComputableInPolyTime cnt enc encUnary)
    (hptr : ComputableInPolyTime ptrCode enc encUnary)
    (fv : FixedView k State) (a : Action k Bool State) :
    ComputableInPolyTime
      (fun x => evalActionMod (q x) (b x) (bq x) (bin x) (W x) fv (pos x) (cnt x) (ptrCode x) a)
      enc encNat := by
  have hmod := encConfigMLEQuery_modulus_polyTime hq
  have hu := encConfigMLEQuery_u_polyTime hq
  have hv := encConfigMLEQuery_v_polyTime hq
  have hlen := length_bits_comp (encConfigMLEQuery_input_polyTime hq)
  exact computableInPolyTime_viewFactorMod hb hbq hbin hW hmod hu hv
    (const _) (const _) (const _) hpos hcnt
    (fun t => computableInPolyTime_ptrAt hW hptr t) (fun _ => const _)
    (const 0) (const _) (const _) (computableInPolyTime_inputMove hlen hpos a.inputTape) hcnt
    (fun t => computableInPolyTime_ptrMoveNat hW (computableInPolyTime_ptrAt hW hptr t)
      (a.workTapes t).2)
    (fun _ => const _)

private theorem computableInPolyTime_fixedViewTermMod {α : Type} {enc : α ↪ List Bool}
    {k : ℕ} {State : Type} [Fintype State] (tm : MultiTapeTM k Bool State)
    {q : α → ConfigMLEQuery} {b bq bin W pos cnt ptrCode : α → ℕ}
    (hq : ComputableInPolyTime q enc encConfigMLEQuery)
    (hb : ComputableInPolyTime b enc encUnary) (hbq : ComputableInPolyTime bq enc encUnary)
    (hbin : ComputableInPolyTime bin enc encUnary) (hW : ComputableInPolyTime W enc encUnary)
    (hpos : ComputableInPolyTime pos enc encUnary) (hcnt : ComputableInPolyTime cnt enc encUnary)
    (hptr : ComputableInPolyTime ptrCode enc encUnary)
    (fv : FixedView k State) :
    ComputableInPolyTime
      (fun x => fixedViewTermMod tm (q x) (b x) (bq x) (bin x) (W x) fv (pos x) (cnt x)
        (ptrCode x))
      enc encNat := by
  have hptrs (t : Fin k) := computableInPolyTime_ptrAt hW hptr t
  have hview {m' st' o' p' c' : α → ℕ} {pt' h' : α → Fin k → ℕ}
      (hm' : ComputableInPolyTime m' enc encUnary) (hst' : ComputableInPolyTime st' enc encUnary)
      (ho' : ComputableInPolyTime o' enc encUnary) (hp' : ComputableInPolyTime p' enc encUnary)
      (hc' : ComputableInPolyTime c' enc encUnary)
      (hpt' : ∀ t, ComputableInPolyTime (fun x => pt' x t) enc encUnary)
      (hh' : ∀ t, ComputableInPolyTime (fun x => h' x t) enc encUnary) :=
    computableInPolyTime_viewFactorMod hb hbq hbin hW (encConfigMLEQuery_modulus_polyTime hq)
      (encConfigMLEQuery_u_polyTime hq) (encConfigMLEQuery_v_polyTime hq)
      (const fv.mode.val) (const fv.state.val) (const fv.out.val) hpos hcnt hptrs
      (fun t => const (fv.heads t).val) hm' hst' ho' hp' hc' hpt' hh'
  have hsame := hview (const fv.mode.val) (const fv.state.val) (const fv.out.val) hpos hcnt hptrs
    (fun t => const (fv.heads t).val)
  unfold fixedViewTermMod
  dsimp only
  split_ifs with hm0 hst ho1 hvalid hm1
  · exact hview (const 1) (const fv.state.val) (const fv.out.val) hpos hcnt hptrs
      (fun t => const (fv.heads t).val)
  · exact hsame
  · have hact (a : Action k Bool State) :=
      computableInPolyTime_evalActionMod hq hb hbq hbin hW hpos hcnt hptr fv a
    have hinp := encConfigMLEQuery_input_polyTime hq
    exact ite_decide ((bool_or' (decide_eq' hpos (const 0)) (binary_lt'
        (unary_to_binary.comp (length_bits_comp hinp)) (unary_to_binary.comp hpos))).of_enc_eq
        fun _ => congrArg encBool (by simp only [Bool.decide_or, Function.comp_apply]))
      (hact _) (ite_decide ((bitsGetDWithInput hinp (unary_sub' hpos (const 1)) false).of_enc_eq
        fun x => by cases (q x).input.getD (pos x - 1) false <;> rfl) (hact _) (hact _))
  · exact hsame
  · exact ite_decide (decide_eq' (unary_add' hcnt (const 1)) hW)
      (hview (const 2) (const 0) (const 0) (const 0) (const 0)
        (fun _ => const 0) (fun _ => const 0))
      (hview (const fv.mode.val) (const fv.state.val) (const fv.out.val) hpos
        (unary_add' hcnt (const 1)) (fun t => unary_mod' (unary_add' (hptrs t) (const 1)) hW)
        (fun _ => const 0))
  · exact hsame

private theorem computableInPolyTime_fixedViewSumMod {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) {b bq bin W P : ConfigMLEQuery → ℕ}
    (hb : ComputableInPolyTime b encConfigMLEQuery encUnary)
    (hbq : ComputableInPolyTime bq encConfigMLEQuery encUnary)
    (hbin : ComputableInPolyTime bin encConfigMLEQuery encUnary)
    (hW : ComputableInPolyTime W encConfigMLEQuery encUnary)
    (hP : ComputableInPolyTime P encConfigMLEQuery encUnary) (fv : FixedView k State) :
    ComputableInPolyTime
      (fun q => fixedViewSumMod tm q (b q) (bq q) (bin q) (W q) (P q) fv)
      encConfigMLEQuery encNat := by
  have hq0 := fst encConfigMLEQuery encUnary
  have hq1 := hq0.comp (fst (encProd encConfigMLEQuery encUnary) encUnary)
  have h1 := fst (encProd (encProd encConfigMLEQuery encUnary) encUnary) encUnary
  have hq2 := hq1.comp h1
  have hterm := computableInPolyTime_fixedViewTermMod tm hq2
    (hb.comp hq2) (hbq.comp hq2) (hbin.comp hq2) (hW.comp hq2)
    ((snd encConfigMLEQuery encUnary).comp ((fst _ _).comp h1))
    ((snd (encProd encConfigMLEQuery encUnary) encUnary).comp h1) (snd _ _) fv
  have hmod := encConfigMLEQuery_modulus_polyTime id'
  exact binary_mod' (binary_sum.comp (mapWithInput (unary_range' hP)
    (binary_mod' (binary_sum.comp (mapWithInput (unary_range' (hW.comp hq0))
      (binary_mod' (binary_sum.comp (mapWithInput (unary_range' ((unary_pow k).comp (hW.comp hq1)))
        hterm)) (hmod.comp hq1)))) (hmod.comp hq0)))) hmod

/-- **Native polynomial-time evaluation certificate**: for every fixed deterministic multi-tape
machine `tm`, `evalConfigMLEMod tm` is computable in deterministic polynomial time on
`encConfigMLEQuery`. -/
theorem computableInPolyTime_evalConfigMLEMod {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) :
    ComputableInPolyTime (evalConfigMLEMod tm) encConfigMLEQuery encNat := by
  have hsp := encConfigMLEQuery_space_polyTime id'
  have hlen := length_bits_comp (encConfigMLEQuery_input_polyTime id')
  have hmod := encConfigMLEQuery_modulus_polyTime id'
  have hb := binary_size.comp
    (unary_to_binary.comp (unary_add' (unary_mul' (const 8) hsp) (const 5)))
  have hbin := binary_size.comp (unary_to_binary.comp (unary_add' hlen (const 1)))
  have hpow {e bd : ConfigMLEQuery → ℕ}
      (he : ComputableInPolyTime e encConfigMLEQuery encUnary)
      (hbd : ComputableInPolyTime bd encConfigMLEQuery encUnary) (hle : ∀ q, 2 ^ e q ≤ bd q) :=
    (binary_min_unary' hbd (binary_two_pow.comp he)).of_enc_eq fun q =>
      congrArg encUnary (Nat.min_eq_right (hle q)).symm
  have hW := hpow hb (unary_add' (unary_mul' (const 16) hsp) (const 10))
    fun q => two_pow_windowBits_le q.space
  have hP := hpow hbin (unary_mul' (const 2) (unary_add' hlen (const 1)))
    fun q => two_pow_inputPosBits_le q.input.length
  exact ite_decide (decide_eq' hmod (const 0)) (const 0)
    (binary_mod' (binary_sum.comp (mapConst (Finset.univ : Finset (FixedView k State)).toList
      fun fv _ => computableInPolyTime_fixedViewSumMod tm hb (const _) hbin hW hP fv)) hmod)

private theorem length_encConfigMLEQuery_le (k : ℕ) (State : Type) [Fintype State] :
    ∃ C : ℕ, ∀ q : ConfigMLEQuery,
      q.u.length ≤ configBits k State q.input.length q.space →
      q.v.length ≤ configBits k State q.input.length q.space →
      (∀ x ∈ q.u, x ≤ q.modulus) → (∀ x ∈ q.v, x ≤ q.modulus) →
      (encConfigMLEQuery q).length + 1 ≤
        C * (q.input.length + q.space + Nat.log2 q.modulus + 2) ^ 2 := by
  let M := 78 * k + stateBits State + 32
  refine ⟨16 * M + 32, fun q hu_len hv_len hu_lt hv_lt => ?_⟩
  set B := q.input.length + q.space + Nat.log2 q.modulus + 2 with hB
  have hm : configBits k State q.input.length q.space ≤ M * B := by
    have := configBits_le k State q.input.length q.space
    have := (Nat.log2_le_self (q.input.length + 2)).trans (by omega : q.input.length + 2 ≤ B)
    have := Nat.mul_le_mul_left (48 * k + 16) (show q.space ≤ B by omega)
    have := Nat.mul_le_mul_left (stateBits State + 30 * k + 15) (show 1 ≤ B by omega)
    have hM : M = (48 * k + 16) + 1 + (stateBits State + 30 * k + 15) := by
      dsimp only [M]
      omega
    rw [hM, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  have hvec (xs : List ℕ) (hlen : xs.length ≤ configBits k State q.input.length q.space)
      (hlt : ∀ x ∈ xs, x ≤ q.modulus) : (encNatList xs).length ≤ 3 * (M * B ^ 2) :=
    ((length_encList_le encNat xs fun x hx => length_encNat_le_log2 (hlt x hx)).trans
      (Nat.mul_le_mul (hlen.trans hm) (by omega : 2 * (Nat.log2 q.modulus + 1) + 1 ≤ 3 * B))
    ).trans_eq (by rw [mul_assoc, mul_left_comm B 3 B, mul_left_comm M 3, ← sq])
  have := hvec q.u hu_len hu_lt
  have := hvec q.v hv_len hv_lt
  have := length_encNat_le_log2 (le_refl q.modulus)
  have := Nat.le_self_pow two_ne_zero B
  simp only [encConfigMLEQuery_apply, length_encProd, encBits_apply, encUnary_apply,
    List.length_replicate]
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-- **Polynomial-time `poly(|w|, S, log q)` evaluation certificate (`ComputableInOWithOutput`)**:
for every fixed deterministic multi-tape machine `tm`, there is a single multi-tape machine
computing `evalConfigMLEMod tm` in time and space `O(((encConfigMLEQuery q).length + 1) ^ d)`,
which is `O((|w| + S + log₂ q + 2) ^ (2 * d))` on every canonical query whose coordinate lists have
length at most `configBits k State |w| S` and entries at most `q.modulus`. -/
theorem exists_computableInO_evalConfigMLEMod {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) :
    ∃ d c, ComputableInOWithOutput (evalConfigMLEMod tm) encConfigMLEQuery encNat
      (fun q => ((encConfigMLEQuery q).length + 1) ^ d)
      (fun q => ((encConfigMLEQuery q).length + 1) ^ d) ∧
    ∀ q, q.u.length ≤ configBits k State q.input.length q.space →
      q.v.length ≤ configBits k State q.input.length q.space →
      (∀ x ∈ q.u, x ≤ q.modulus) → (∀ x ∈ q.v, x ≤ q.modulus) →
      ((encConfigMLEQuery q).length + 1) ^ d ≤
        c * (q.input.length + q.space + Nat.log2 q.modulus + 2) ^ (2 * d) := by
  obtain ⟨d, _, hdeg⟩ := (computableInPolyTime_evalConfigMLEMod tm).exists_degree
  obtain ⟨C, hC⟩ := length_encConfigMLEQuery_le k State
  refine ⟨d, C ^ d, hdeg.inO, fun q hu_len hv_len hu_lt hv_lt => ?_⟩
  calc ((encConfigMLEQuery q).length + 1) ^ d
      ≤ (C * (q.input.length + q.space + Nat.log2 q.modulus + 2) ^ 2) ^ d :=
        Nat.pow_le_pow_left (hC q hu_len hv_len hu_lt hv_lt) d
    _ = C ^ d * (q.input.length + q.space + Nat.log2 q.modulus + 2) ^ (2 * d) := by
        rw [Nat.mul_pow, ← pow_mul]

end PolyTime

end Cslib.Interactive.GKR.ConfigEval
