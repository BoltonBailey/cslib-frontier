/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification.Amplification
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification.GroupWord
import CslibFrontier.Computability.Circuit.Boolean.ACC0.Simulation
import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.TCSubsetNC
import CslibFrontier.Computability.Circuit.Boolean.Threshold.SelfReducibilityAmplification.Internal.CircuitHelpers
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.IntervalCases

/-!
# Strong downward self-reducibility of word problems, parity compression, and `S₅` separations

Establishes strong downward self-reducibility of every finite-group identity word language
(`stronglyDownwardSelfReducible_groupWordLanguage`) via an `O(√n)`-query pure self-reduction, and
instantiates it at two explicit finite groups:

1. **`Multiplicative (ZMod 2)` (`encZModTwo`, `parity`)**: establishes strong downward
   self-reducibility of `parity` (`stronglyDownwardSelfReducible_parity`, via complement closure)
   and compresses `parity`'s threshold-circuit wire count unconditionally from `O(n ^ 2)` to
   `O(n ^ (1 + ε))` for every `ε > 0` (`Threshold.exists_parity_totalFanIn_rpow_le`)
   [AllenderKoucky2010, Theorem 16, p. 18].
2. **`Equiv.Perm (Fin 5)` (`encPermFive`, `s5WordLanguage`)**: shows `s5WordLanguage ∈ NC 1 \ AC0`
   via Barrington's theorem [Barrington1989] (`s5WordLanguage_mem_NC_one`,
   `NC_one_subset_constDepth_of_s5WordLanguage_mem`, `s5WordLanguage_notMem_AC0`), proves
   `StronglyDownwardSelfReducible s5WordLanguage id`, and derives Allender–Koucký's separation
   bridges for `TC0 ⊂ NC 1`, `TC0Wires ⊂ NC 1`, and `ACC0 ⊂ NC 1`
   [AllenderKoucky2010, Corollary 17(1), p. 18].

## Main definitions

* `Cslib.Circuits.Boolean.encZModTwo`, `Cslib.Circuits.Boolean.encPermFive`,
  `Cslib.Circuits.Boolean.s5WordLanguage`: 1-bit `ℤ / 2ℤ` encoding, 15-bit `S₅` encoding, and the
  `S₅` identity word language.

## Main results

* `Cslib.Circuits.Boolean.stronglyDownwardSelfReducible_groupWordLanguage`: finite-group word
  problems are strongly downward self-reducible (after
  [AllenderKoucky2010, Proposition 7, ECCC TR08-038 Revision 2, p. 11]).
* `Cslib.Circuits.Boolean.stronglyDownwardSelfReducible_parity`,
  `Cslib.Circuits.Boolean.parity_mem_TC0Wires`,
  `Cslib.Circuits.Boolean.Threshold.exists_parity_totalFanIn_rpow_le`: unconditional strong downward
  self-reducibility and `O(n ^ (1 + ε))` threshold wire bound for `parity` [AllenderKoucky2010].
* `Cslib.Circuits.Boolean.s5WordLanguage_mem_NC_one`,
  `Cslib.Circuits.Boolean.s5WordLanguage_notMem_AC0`,
  `Cslib.Circuits.Boolean.stronglyDownwardSelfReducible_s5WordLanguage`,
  `Cslib.Circuits.Boolean.NC_one_subset_constDepth_of_s5WordLanguage_mem`,
  `Cslib.Circuits.Boolean.TC0_ssubset_NC_one_of_s5WordLanguage_size_lower_bound`,
  `Cslib.Circuits.Boolean.TC0Wires_ssubset_NC_one_of_s5WordLanguage_totalFanIn_lower_bound`,
  `Cslib.Circuits.Boolean.ACC0_ssubset_NC_one_of_s5WordLanguage_totalFanIn_lower_bound`:
  Allender–Koucký separation bridges [AllenderKoucky2010, Corollary 17(1), p. 18].

## References

* [E. Allender, M. Koucký, *Amplifying Lower Bounds by Means of Self-Reducibility*]
  [AllenderKoucky2010]
* [D. A. M. Barrington, *Bounded-width polynomial-size branching programs recognize exactly those
  languages in NC¹*][Barrington1989]
-/

public section

namespace Cslib.Circuits.Boolean

open Filter Finset Cslib.BranchingPrograms SelfReducibilityAmplification.Internal

/-- Membership of a block-aligned `(m * k)`-bit input (`0 < k`) in `groupWordLanguage enc` when
each `k`-bit block decodes to `f i`. -/
private theorem slice_groupWordLanguage_mul_eq_true_iff {G : Type*} [Group G] {k m : ℕ} (hk : 0 < k)
    (enc : G ↪ BitString k) (w : BitString (m * k)) (f : Fin m → G)
    (hf : ∀ i : Fin m,
      decodeGroupBlock enc (fun j : Fin k =>
        w ⟨i.val * k + j.val,
          Nat.mul_comm k i.val ▸ Nat.mul_add_lt_mul_of_lt_of_lt i.isLt j.isLt⟩) = f i) :
    (groupWordLanguage enc).slice (m * k) w = true ↔ (List.ofFn f).prod = 1 := by
  rw [slice_groupWordLanguage_eq_true_iff]
  suffices h : (List.ofFn fun i : Fin ((m * k) / k) => decodeGroupBlock enc fun j : Fin k =>
      w ⟨i.val * k + j.val, blockIdx_lt i.isLt j⟩) = List.ofFn f by
    rw [h]
  refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn, Nat.mul_div_cancel _ hk])
    fun i h₁ h₂ => ?_
  rw [List.getElem_ofFn, List.getElem_ofFn]
  exact hf ⟨i, by simpa only [List.length_ofFn] using h₂⟩

/-! ### One-step `O(√n)` self-reduction circuit for finite-group word languages -/

section GroupSqrtStep

variable {G : Type*} [Group G] {k : ℕ} (hk : 1 ≤ k) (enc : G ↪ BitString k)
  {cG : ℕ} (eG : Fin cG ≃ G) (n B : ℕ)

/-- Wire index of constant `false` or `true` in `groupSqrtWithConsts n`. -/
private def groupSqrtConstWire (n : ℕ) (b : Bool) : Fin (n + (1 + 1)) :=
  if b then Fin.natAdd n (Fin.natAdd 1 0) else Fin.natAdd n (Fin.castAdd 1 0)

/-- Appends constant `false` and `true` wires to the `n` inputs. -/
private def groupSqrtWithConsts (n : ℕ) : Circuit oracleSignature n (n + (1 + 1)) :=
  (Circuit.wiring oracleSignature id).append
    ((Circuit.oneGate (σ := oracleSignature) (.base (.const false)) Fin.elim0).append
      (Circuit.oneGate (σ := oracleSignature) (.base (.const true)) Fin.elim0))

/-- Input wiring for the oracle query testing whether block `r` multiplies to `eG idx`. -/
private def groupSqrtBlockQueryArgs (r : Fin B) (idx : Fin cG) (p : Fin ((B + 1) * k)) :
    Fin (n + (1 + 1)) :=
  if p.val / k = 0 then
    groupSqrtConstWire n (enc (eG idx)⁻¹ ⟨p.val % k, Nat.mod_lt p.val hk⟩)
  else
    let pos := r.val * B + (p.val / k - 1)
    if hpos : pos < n / k then
      Fin.castAdd (1 + 1) ⟨pos * k + p.val % k, blockIdx_lt hpos ⟨p.val % k, Nat.mod_lt p.val hk⟩⟩
    else
      groupSqrtConstWire n (enc 1 ⟨p.val % k, Nat.mod_lt p.val hk⟩)

/-- Parallel layer of `B * cG` oracle gates testing `blockProd x r = eG idx`. -/
private def groupSqrtAllInd : Circuit oracleSignature (n + (1 + 1)) (B * cG) :=
  Circuit.pi fun p : Fin (B * cG) =>
    let rc := finProdFinEquiv.symm p
    Circuit.oneGate (σ := oracleSignature) (.query ((B + 1) * k))
      (groupSqrtBlockQueryArgs hk enc eG n B rc.1 rc.2)

/-- Reconstruct bit `t` of the unique group element whose indicator is `true`, via a balanced
De Morgan disjunction mapped into `oracleSignature`. -/
private def groupSqrtDecodeBit (t : Fin k) : Circuit oracleSignature cG 1 :=
  (Formula.orList (((List.finRange cG).filter fun idx => enc (eG idx) t).map
    Formula.input)).toCircuit.mapOp toOracle

/-- Parallel layer decoding the `B * cG` block indicators into `B` `k`-bit block encodings. -/
private def groupSqrtAllCodes : Circuit oracleSignature (B * cG) (B * k) :=
  Circuit.pi fun p : Fin (B * k) =>
    let r : Fin B := ⟨p.val / k, Nat.div_lt_of_lt_mul (by linarith [p.isLt, mul_comm B k])⟩
    let t : Fin k := ⟨p.val % k, Nat.mod_lt p.val hk⟩
    (groupSqrtDecodeBit enc eG t).comp
      (Circuit.wiring oracleSignature fun idx : Fin cG => finProdFinEquiv (r, idx))

/-- One-step `O(√n)` pure oracle self-reduction circuit for `groupWordLanguage enc`. -/
private def groupSqrtStep : Circuit oracleSignature n 1 :=
  (((Circuit.oneGate (σ := oracleSignature) (.query (B * k)) id).comp
    (groupSqrtAllCodes hk enc eG B)).comp
    (groupSqrtAllInd hk enc eG n B)).comp
    (groupSqrtWithConsts n)

private noncomputable def groupSqrtElemAt (x : BitString n) (pos : ℕ) : G :=
  if hpos : pos < n / k then
    decodeGroupBlock enc fun j : Fin k => x ⟨pos * k + j.val, blockIdx_lt hpos j⟩
  else 1

private noncomputable def groupSqrtBlockProd (x : BitString n) (r : Fin B) : G :=
  (List.ofFn fun col : Fin B => groupSqrtElemAt enc n x (r.val * B + col.val)).prod

private theorem eval_groupSqrtWithConsts_in {A : Language Bool} (x : BitString n) (i : Fin n) :
    (groupSqrtWithConsts n).eval (oracleInterpretation A) x (Fin.castAdd (1 + 1) i) = x i := by
  dsimp only [groupSqrtWithConsts]
  rw [Circuit.eval_append, Fin.append_left, Circuit.eval_wiring]
  rfl

private theorem eval_groupSqrtWithConsts_const {A : Language Bool} (x : BitString n) (b : Bool) :
    (groupSqrtWithConsts n).eval (oracleInterpretation A) x (groupSqrtConstWire n b) = b := by
  dsimp only [groupSqrtWithConsts, groupSqrtConstWire]
  cases b <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Circuit.eval_append, Fin.append_right,
      Fin.append_left, Circuit.eval_oneGate, oracleInterpretation_base, interpretation]

private theorem eval_groupSqrtAllInd [DecidableEq G] (x : BitString n) (r : Fin B)
    (idx : Fin cG) :
    (groupSqrtAllInd hk enc eG n B).eval (oracleInterpretation (groupWordLanguage enc))
      ((groupSqrtWithConsts n).eval (oracleInterpretation (groupWordLanguage enc)) x)
      (finProdFinEquiv (r, idx)) =
      decide (groupSqrtBlockProd enc n B x r = eG idx) := by
  let A := groupWordLanguage enc
  let wc := (groupSqrtWithConsts n).eval (oracleInterpretation A) x
  have hev : (groupSqrtAllInd hk enc eG n B).eval (oracleInterpretation A) wc
      (finProdFinEquiv (r, idx)) = A.slice ((B + 1) * k)
        (fun p => wc (groupSqrtBlockQueryArgs hk enc eG n B r idx p)) := by
    rw [groupSqrtAllInd, Circuit.eval_pi]
    dsimp only
    rw [Equiv.symm_apply_apply]
    rfl
  rw [hev, Bool.eq_iff_iff, decide_eq_true_iff,
    slice_groupWordLanguage_mul_eq_true_iff hk enc _
      (Fin.cons (eG idx)⁻¹ fun col : Fin B => groupSqrtElemAt enc n x (r.val * B + col.val))]
  · rw [List.ofFn_succ, Fin.cons_zero, List.prod_cons, inv_mul_eq_one, eq_comm]
    rfl
  · intro i
    refine Fin.cases ?_ (fun col => ?_) i
    · rw [Fin.cons_zero]
      have henc : (fun j : Fin k => wc (groupSqrtBlockQueryArgs hk enc eG n B r idx
          ⟨0 * k + j.val,
            Nat.mul_comm k 0 ▸ Nat.mul_add_lt_mul_of_lt_of_lt (Nat.succ_pos B) j.isLt⟩)) =
          enc (eG idx)⁻¹ :=
        funext fun j => by
          dsimp only [wc, groupSqrtBlockQueryArgs]
          rw [ite_eq_left (block_div hk 0 j), eval_groupSqrtWithConsts_const]
          exact congrArg (enc (eG idx)⁻¹) (Fin.ext (block_mod 0 j))
      exact (congrArg (decodeGroupBlock enc) henc).trans (decodeGroupBlock_enc enc _)
    · rw [Fin.cons_succ]
      have hne : ∀ j : Fin k, ((col.val + 1) * k + j.val) / k ≠ 0 := fun j => by
        rw [block_div hk]
        omega
      have hsub : ∀ j : Fin k, ((col.val + 1) * k + j.val) / k - 1 = col.val := fun j => by
        rw [block_div hk]
        omega
      dsimp only [groupSqrtElemAt]
      by_cases hpos : r.val * B + col.val < n / k
      · rw [dite_eq_left hpos]
        congr 1
        funext j
        change wc (groupSqrtBlockQueryArgs hk enc eG n B r idx
          ⟨(col.val + 1) * k + j.val,
            Nat.mul_comm k _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt col.succ.isLt j.isLt⟩) = _
        dsimp only [wc, groupSqrtBlockQueryArgs]
        rw [ite_eq_right (hne j), dite_eq_left (by rwa [hsub j]), eval_groupSqrtWithConsts_in]
        exact congrArg x (Fin.ext (by simp only [hsub j, block_mod]))
      · rw [dite_eq_right hpos]
        have henc : (fun j : Fin k => wc (groupSqrtBlockQueryArgs hk enc eG n B r idx
            ⟨(col.val + 1) * k + j.val,
              Nat.mul_comm k _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt col.succ.isLt j.isLt⟩)) =
            enc 1 := funext fun j => by
          dsimp only [wc, groupSqrtBlockQueryArgs]
          rw [ite_eq_right (hne j), dite_eq_right (by rwa [hsub j]), eval_groupSqrtWithConsts_const]
          exact congrArg (enc 1) (Fin.ext (block_mod (col.val + 1) j))
        exact (congrArg (decodeGroupBlock enc) henc).trans (decodeGroupBlock_enc enc 1)

private theorem eval_groupSqrtAllCodes (x : BitString n) (r : Fin B) (j : Fin k) :
    (groupSqrtAllCodes hk enc eG B).eval (oracleInterpretation (groupWordLanguage enc))
      ((groupSqrtAllInd hk enc eG n B).eval (oracleInterpretation (groupWordLanguage enc))
        ((groupSqrtWithConsts n).eval (oracleInterpretation (groupWordLanguage enc)) x))
      ⟨r.val * k + j.val, Nat.mul_comm k r.val ▸ Nat.mul_add_lt_mul_of_lt_of_lt r.isLt j.isLt⟩ =
      enc (groupSqrtBlockProd enc n B x r) j := by
  classical
  have hr_eq : (⟨(r.val * k + j.val) / k, Nat.div_lt_of_lt_mul
      (Nat.mul_comm B k ▸ Nat.mul_comm k r.val ▸
        Nat.mul_add_lt_mul_of_lt_of_lt r.isLt j.isLt)⟩ : Fin B) = r :=
    Fin.ext (block_div hk r.val j)
  have hj_eq : (⟨(r.val * k + j.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = j :=
    Fin.ext (block_mod r.val j)
  rw [groupSqrtAllCodes, Circuit.eval_pi]
  dsimp only
  rw [hr_eq, hj_eq, Circuit.eval_comp, Circuit.eval_wiring]
  dsimp only [groupSqrtDecodeBit]
  rw [Circuit.eval_mapOp (I := interpretation) (J := oracleInterpretation _),
    Formula.eval_toCircuit, Formula.eval_orList, List.any_map, Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨idx, hmem, hval⟩
    have hcell := eval_groupSqrtAllInd hk enc eG n B x r idx
    have heq : groupSqrtBlockProd enc n B x r = eG idx :=
      decide_eq_true_iff.1 (hcell.symm.trans hval)
    exact heq ▸ (List.mem_filter.1 hmem).2
  · intro hbit
    refine ⟨eG.symm (groupSqrtBlockProd enc n B x r),
      List.mem_filter.2 ⟨List.mem_finRange _, by simpa only [Equiv.apply_symm_apply] using hbit⟩,
      ?_⟩
    change (groupSqrtAllInd hk enc eG n B).eval _ _ (finProdFinEquiv (r, _)) = true
    rw [eval_groupSqrtAllInd, decide_eq_true_iff, Equiv.apply_symm_apply]

private theorem eval_groupSqrtStep (hsq : n / k ≤ B * B) :
    (groupSqrtStep hk enc eG n B).Computes (oracleInterpretation (groupWordLanguage enc))
      (single ((groupWordLanguage enc).slice n)) := by
  intro x
  funext o
  rw [Subsingleton.elim o 0]
  let A := groupWordLanguage enc
  let y : BitString (B * k) :=
    (groupSqrtAllCodes hk enc eG B).eval (oracleInterpretation A)
      ((groupSqrtAllInd hk enc eG n B).eval (oracleInterpretation A)
        ((groupSqrtWithConsts n).eval (oracleInterpretation A) x))
  have hev : (groupSqrtStep hk enc eG n B).eval (oracleInterpretation A) x 0 =
      A.slice (B * k) y := by
    dsimp only [groupSqrtStep, y]
    rw [Circuit.eval_comp, Circuit.eval_comp, Circuit.eval_comp]
    rfl
  rw [hev, single_apply, Bool.eq_iff_iff,
    slice_groupWordLanguage_mul_eq_true_iff hk enc y (fun r => groupSqrtBlockProd enc n B x r)
      fun r => by
        have henc : (fun j : Fin k => y ⟨r.val * k + j.val,
            Nat.mul_comm k r.val ▸ Nat.mul_add_lt_mul_of_lt_of_lt r.isLt j.isLt⟩) =
            enc (groupSqrtBlockProd enc n B x r) :=
          funext fun j => eval_groupSqrtAllCodes hk enc eG n B x r j
        rw [henc, decodeGroupBlock_enc]]
  rw [slice_groupWordLanguage_eq_true_iff]
  simp only [groupSqrtBlockProd]
  rw [prod_ofFn_prod_ofFn (groupSqrtElemAt enc n x)]
  simp only [groupSqrtElemAt]
  rw [prod_ofFn_pad_ones (f := fun i hi => decodeGroupBlock enc fun j : Fin k =>
    x ⟨i * k + j.val, blockIdx_lt hi j⟩) hsq]

omit [Group G] in
private theorem bounds_groupSqrtDecodeBit (t : Fin k) :
    (groupSqrtDecodeBit enc eG t).depth ≤ cG + 1 ∧
    (groupSqrtDecodeBit enc eG t).size ≤ cG + 1 ∧
    (groupSqrtDecodeBit enc eG t).totalFanIn ≤ 2 * (cG + 1) := by
  set L : List (Fin cG) := (List.finRange cG).filter fun idx => enc (eG idx) t
  have hL : L.length ≤ cG := (List.length_filter_le _ _).trans_eq List.length_finRange
  have hd : (Formula.orList (L.map Formula.input)).depth ≤ cG + 1 := by
    have h1 := Formula.depthWith_orList_le (cost := 1) (d := 1)
      (l := L.map (Formula.input (σ := signature)))
      (fun F hF => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hF
        exact Nat.zero_le 1)
      (fun _ => le_rfl)
    rw [Formula.depthWith_one, List.length_map, Pi.one_apply, one_mul] at h1
    have hclog : Nat.clog 2 L.length ≤ L.length :=
      (Nat.clog_le_iff_le_pow one_lt_two).2 Nat.lt_two_pow_self.le
    omega
  have hsz : (Formula.orList (L.map Formula.input)).size ≤ cG + 1 := by
    cases hL_eq : L with
    | nil => simp only [List.map_nil, Formula.orList_nil, Formula.size_const, Nat.le_add_left]
    | cons a tl =>
      have h1 := Formula.size_orList_add_one
        (l := (a :: tl).map (Formula.input (σ := signature))) (by simp)
      have hsum : (((a :: tl).map (Formula.input (σ := signature))).map Formula.size).sum = 0 := by
        simp [List.map_map, Function.comp_def]
      rw [hsum, List.length_map, zero_add] at h1
      rw [hL_eq] at hL
      omega
  refine ⟨?_, ?_, ?_⟩
  · rw [groupSqrtDecodeBit, Circuit.depth_mapOp]
    exact (Formula.depth_toCircuit_le _).trans hd
  · rw [groupSqrtDecodeBit, Circuit.size_mapOp, Formula.size_toCircuit]
    exact hsz
  · rw [groupSqrtDecodeBit, Circuit.totalFanIn_mapOp, Circuit.totalFanIn]
    change (Formula.orList (L.map Formula.input)).toCircuit.program.cost signature.Arity ≤
      2 * (cG + 1)
    exact ((Formula.orList (L.map Formula.input)).toCircuit.program.cost_le_mul
      Boolean.arity_le_two).trans (by
      rw [Formula.size_toCircuit]
      omega)

private theorem depth_groupSqrtStep_le :
    (groupSqrtStep hk enc eG n B).depth ≤ cG + 5 := by
  have hcodes : ∀ j : Fin k, (groupSqrtDecodeBit enc eG j).depth ≤ cG + 1 :=
    fun j => (bounds_groupSqrtDecodeBit enc eG j).1
  circuit_bound [groupSqrtStep, groupSqrtWithConsts, groupSqrtAllInd, groupSqrtAllCodes]

private theorem adaptivity_groupSqrtStep_le :
    (groupSqrtStep hk enc eG n B).depthWith OracleOp.queryWeight ≤ 2 := by
  have hdec : ∀ t : Fin k,
      (groupSqrtDecodeBit enc eG t).depthWith OracleOp.queryWeight = 0 :=
    fun t => depthWith_mapOp_toOracle _
  circuit_bound [groupSqrtStep, groupSqrtWithConsts, groupSqrtAllInd, groupSqrtAllCodes,
    OracleOp.queryWeight_base, OracleOp.queryWeight_query]

private theorem size_and_totalFanIn_groupSqrtStep_le :
    (groupSqrtStep hk enc eG n B).size ≤ 3 + B * cG + B * k * (cG + 1) ∧
    (groupSqrtStep hk enc eG n B).totalFanIn ≤
      B * cG * ((B + 1) * k) + B * k * (2 * (cG + 1)) + B * k := by
  have hind_sz : (groupSqrtAllInd hk enc eG n B).size = B * cG := by
    simp only [groupSqrtAllInd, Circuit.size_pi, Circuit.size_oneGate, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  have hcodes_sz : (groupSqrtAllCodes hk enc eG B).size ≤ B * k * (cG + 1) := by
    rw [groupSqrtAllCodes, Circuit.size_pi]
    refine (sum_le_card_nsmul _ _ (cG + 1) fun _ _ => ?_).trans_eq
      (by rw [card_univ, Fintype.card_fin, smul_eq_mul])
    simp only [Circuit.size_comp, Circuit.size_wiring, zero_add]
    exact (bounds_groupSqrtDecodeBit enc eG _).2.1
  have hind_w : (groupSqrtAllInd hk enc eG n B).totalFanIn = B * cG * ((B + 1) * k) := by
    simp only [groupSqrtAllInd, Circuit.totalFanIn_pi, Circuit.totalFanIn_oneGate, sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul]
  have hcodes_w : (groupSqrtAllCodes hk enc eG B).totalFanIn ≤ B * k * (2 * (cG + 1)) := by
    rw [groupSqrtAllCodes, Circuit.totalFanIn_pi]
    refine (sum_le_card_nsmul _ _ (2 * (cG + 1)) fun _ _ => ?_).trans_eq
      (by rw [card_univ, Fintype.card_fin, smul_eq_mul])
    simp only [Circuit.totalFanIn_comp, Circuit.totalFanIn_wiring, zero_add]
    exact (bounds_groupSqrtDecodeBit enc eG _).2.2
  constructor
  · simp only [groupSqrtStep, Circuit.size_comp, Circuit.size_oneGate, hind_sz]
    change 2 + (B * cG + ((groupSqrtAllCodes hk enc eG B).size + 1)) ≤ _
    omega
  · simp only [groupSqrtStep, Circuit.totalFanIn_comp, Circuit.totalFanIn_oneGate, hind_w]
    have hw0 : (groupSqrtWithConsts n).totalFanIn = 0 := by
      simp only [groupSqrtWithConsts, Circuit.totalFanIn_append, Circuit.totalFanIn_wiring,
        Circuit.totalFanIn_oneGate]
      rfl
    rw [hw0]
    change 0 + (B * cG * ((B + 1) * k) + ((groupSqrtAllCodes hk enc eG B).totalFanIn + B * k)) ≤ _
    omega

private theorem queryArityAtMost_groupSqrtStep {ℓ : ℕ} (hB1 : (B + 1) * k ≤ ℓ) :
    (groupSqrtStep hk enc eG n B).QueryArityAtMost ℓ := by
  refine (((Circuit.queryArityAtMost_oneGate _ _ _).2
    ((Nat.mul_le_mul_right k (Nat.le_succ B)).trans hB1)).comp ?_).comp ?_ |>.comp ?_
  · exact Circuit.QueryArityAtMost.pi _ fun _ =>
      (Circuit.queryArityAtMost_mapOp_toOracle _).comp (Circuit.queryArityAtMost_wiring _ _)
  · exact Circuit.QueryArityAtMost.pi _ fun _ => (Circuit.queryArityAtMost_oneGate _ _ _).2 hB1
  · exact Circuit.QueryArityAtMost.append (Circuit.queryArityAtMost_wiring _ _)
      (Circuit.QueryArityAtMost.append
        ((Circuit.queryArityAtMost_oneGate _ _ _).2 (Nat.zero_le _))
        ((Circuit.queryArityAtMost_oneGate _ _ _).2 (Nat.zero_le _)))

end GroupSqrtStep

/-- **Strong downward self-reducibility of finite-group word languages** (after
[AllenderKoucky2010, Proposition 7, ECCC TR08-038 Revision 2, p. 11]): for every group `G` and
injective `k`-bit block encoding `enc : G ↪ BitString k`, `groupWordLanguage enc` is strongly
downward self-reducible (using `groupWordLanguage enc` itself as oracle) with linear gate and wire
count and depth `O(1 / ε)`. -/
theorem stronglyDownwardSelfReducible_groupWordLanguage {G : Type*} [Group G] {k : ℕ}
    (enc : G ↪ BitString k) :
    StronglyDownwardSelfReducible (groupWordLanguage enc) id := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine StronglyDownwardSelfReducible.of_sqrt_step (a₀ := 0) (c₀ := 1) (d₀ := 1) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine ⟨Circuit.oneGate (σ := oracleSignature) (.base (.const true)) Fin.elim0,
      fun x => funext fun o => ?_, (Circuit.depth_oneGate _ _).le,
      by simp only [Circuit.depthWith_oneGate, OracleOp.queryWeight_base, zero_le],
      by simp only [Circuit.size_oneGate, one_mul, hn], Nat.zero_le _,
      (Circuit.queryArityAtMost_oneGate _ _ _).2 (Nat.zero_le _)⟩
    rw [Subsingleton.elim o 0, Circuit.eval_oneGate, oracleInterpretation_base, interpretation,
      single_apply, eq_comm, slice_groupWordLanguage_eq_true_iff]
    simp only [Nat.div_zero, List.ofFn_zero, List.prod_nil]
  have : DecidableEq G := fun a b => decidable_of_iff (enc a = enc b) (enc.apply_eq_iff_eq ..)
  have : Fintype G := Fintype.ofInjective enc enc.injective
  let eG : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  let cG := Fintype.card G
  refine StronglyDownwardSelfReducible.of_sqrt_step
    (a₀ := 3 * k) (c₀ := (6 * cG + 4) * k) (d₀ := cG + 5) ?_
  filter_upwards [eventually_ge_atTop (4 * k)] with n hn
  let m := n / k
  have hmk_le_n : m * k ≤ n := Nat.mul_comm k m ▸ Nat.mul_div_le n k
  have hm_ge4 : 4 ≤ m := (Nat.le_div_iff_mul_le hk).2 (by linarith)
  let s := Nat.sqrt (m - 1)
  let B := s + 1
  have hs1 : 1 ≤ s := Nat.sqrt_pos.2 (by omega)
  have hsq : s * s ≤ m - 1 := Nat.sqrt_le (m - 1)
  have hm_le_sq : m ≤ B * B := by
    have : m - 1 < B * B := Nat.lt_succ_sqrt (m - 1)
    omega
  have hBB_le : B * (B + 1) ≤ 4 * m := by
    change (s + 1) * (s + 2) ≤ 4 * m
    nlinarith [Nat.sub_add_cancel (show 1 ≤ m by omega)]
  have hB_le_m : B ≤ m := by nlinarith
  have hBkn : B * k ≤ n := (Nat.mul_le_mul_right k hB_le_m).trans hmk_le_n
  have hBn : B ≤ n := hB_le_m.trans (Nat.div_le_self n k)
  have hBBkn : B * (B + 1) * k ≤ 4 * n := by nlinarith [Nat.mul_le_mul_right k hBB_le]
  have hB1_le : (B + 1) * k ≤ 3 * k * Nat.sqrt n := by
    have hsqrt_ge2 : 2 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by linarith)
    have hsqrt_m : s ≤ Nat.sqrt n :=
      Nat.sqrt_le_sqrt ((Nat.sub_le m 1).trans (Nat.div_le_self n k))
    have : (B + 1) * k ≤ (3 * Nat.sqrt n) * k := Nat.mul_le_mul_right k (by
      dsimp only [B]
      omega)
    linarith
  obtain ⟨hsz, hw⟩ := size_and_totalFanIn_groupSqrtStep_le hk enc eG n B
  have hk_n : n ≤ k * n := Nat.le_mul_of_pos_left n hk
  refine ⟨groupSqrtStep hk enc eG n B, eval_groupSqrtStep hk enc eG n B hm_le_sq,
    depth_groupSqrtStep_le hk enc eG n B, adaptivity_groupSqrtStep_le hk enc eG n B, ?_, ?_,
    queryArityAtMost_groupSqrtStep hk enc eG n B hB1_le⟩
  · nlinarith [Nat.mul_le_mul_left cG hBn, Nat.mul_le_mul_left (cG + 1) hBkn]
  · nlinarith [Nat.mul_le_mul_left cG hBBkn, Nat.mul_le_mul_left (2 * (cG + 1)) hBkn]

/-! ### Unconditional witness 1: `parity` and near-linear threshold wires -/

/-- Gate-level oracle negation: keep base gates unchanged and negate each oracle query output. -/
private def complOracleImpl : ∀ op : OracleOp, Circuit oracleSignature op.arity 1
  | .base op => Circuit.oneGate (σ := oracleSignature) (.base op) id
  | .query q =>
    (Circuit.oneGate (σ := oracleSignature) (.base .not) id).comp
      (Circuit.oneGate (σ := oracleSignature) (.query q) id)

/-- Negate every oracle gate and the single output wire of an oracle circuit. -/
private def complOracleCircuit {n : ℕ} (C : Circuit oracleSignature n 1) :
    Circuit oracleSignature n 1 :=
  (Circuit.oneGate (σ := oracleSignature) (.base .not) id).comp (C.simulate complOracleImpl)

private theorem complOracleCircuit_spec {A : Language Bool} {n ℓ : ℕ}
    (C : Circuit oracleSignature n 1)
    (hCc : C.Computes (oracleInterpretation A) (single (A.slice n)))
    (hCq : C.QueryArityAtMost ℓ) :
    (complOracleCircuit C).Computes (oracleInterpretation Aᶜ) (single (Aᶜ.slice n)) ∧
    (complOracleCircuit C).depth ≤ 2 * C.depth + 1 ∧
    (complOracleCircuit C).size ≤ 2 * C.size + 1 ∧
    (complOracleCircuit C).totalFanIn ≤ C.size + C.totalFanIn + 1 ∧
    (complOracleCircuit C).QueryArityAtMost ℓ := by
  refine ⟨fun x => funext fun o => ?_, ?_, ?_, ?_, ?_⟩
  · rw [Subsingleton.elim o 0, complOracleCircuit, Circuit.eval_comp, Circuit.eval_oneGate]
    have he := C.eval_simulate (I := oracleInterpretation A) (J := oracleInterpretation Aᶜ)
      complOracleImpl fun
        | .base _ => fun _ => funext fun o' => Subsingleton.elim o' 0 ▸ rfl
        | .query q => fun y => funext fun o' => by
            rw [Subsingleton.elim o' 0]
            simp only [complOracleImpl, Circuit.eval_comp, Circuit.eval_oneGate,
              oracleInterpretation_base, oracleInterpretation_query, interpretation, id_eq,
              Language.slice_compl, Bool.not_not, single_apply]
    simp only [oracleInterpretation_base, interpretation, id_eq, congrFun he x, hCc x,
      single_apply, Language.slice_compl]
  · have hsim_d : (C.simulate complOracleImpl).depth ≤ 2 * C.depth :=
      (C.depth_simulate_le complOracleImpl).trans (C.depthWith_le_mul_depth fun i => by
        cases (C.program.lines i).op <;> circuit_bound [complOracleImpl])
    circuit_bound [complOracleCircuit]
  · dsimp only [complOracleCircuit]
    rw [Circuit.size_comp, Circuit.size_oneGate, Circuit.size_simulate]
    have hle : C.program.cost (fun op => (complOracleImpl op).size) ≤ 2 * C.size :=
      C.program.cost_le_mul fun op => by
        cases op <;> simp only [complOracleImpl, circuit_simps] <;> decide
    omega
  · simp only [complOracleCircuit, Circuit.totalFanIn_comp, Circuit.totalFanIn_oneGate,
      Circuit.totalFanIn_simulate]
    have hlin : C.program.cost (fun op => (complOracleImpl op).totalFanIn) ≤
        C.size + C.totalFanIn := by
      simpa only [one_mul] using
        cost_linear_le C (fun op => (complOracleImpl op).totalFanIn) 1 1 fun
          | .base _ => by
              simp only [complOracleImpl, Circuit.totalFanIn_oneGate]
              omega
          | .query q => by
              simp only [complOracleImpl, Circuit.totalFanIn_comp, Circuit.totalFanIn_oneGate]
              change q + 1 ≤ 1 + 1 * q
              omega
    change C.program.cost (fun op => (complOracleImpl op).totalFanIn) + 1 ≤
      C.size + C.totalFanIn + 1
    omega
  · refine Circuit.QueryArityAtMost.comp
      ((Circuit.queryArityAtMost_oneGate _ _ _).2 (Nat.zero_le _))
      (queryArityAtMost_simulate C complOracleImpl fun i => ?_)
    have hi := Program.queryArityAtMost_iff.1 hCq i
    generalize (C.program.lines i).op = op at hi
    cases op with
    | base _ => exact (Circuit.queryArityAtMost_oneGate _ _ _).2 (Nat.zero_le _)
    | query q =>
      exact Program.QueryArityAtMost.append ((Circuit.queryArityAtMost_oneGate _ _ _).2 hi)
        ((Circuit.queryArityAtMost_oneGate _ _ _).2 (Nat.zero_le _))

/-- Complement preserves `StronglyDownwardSelfReducible`: negate the single output wire at the top
and negate each oracle query's output wire. -/
private theorem StronglyDownwardSelfReducible.compl {A : Language Bool} {s : ℕ → ℕ}
    (hs : ∀ᶠ n in atTop, 1 ≤ s n) (h : StronglyDownwardSelfReducible A s) :
    StronglyDownwardSelfReducible Aᶜ s := by
  obtain ⟨ε₀, a, hε₀, hred⟩ := h
  refine ⟨ε₀, 2 * a + 3, hε₀, fun ε hε hε_le => ?_⟩
  obtain ⟨c, hc⟩ := hred ε hε hε_le
  refine ⟨2 * c + 2, ?_⟩
  filter_upwards [hc, hs, eventually_ge_atTop 2] with n ⟨hmn, C, hCc, hCd, hCsz, hCw, hCq⟩ hsn hn2
  have hε_lt1 : ε < 1 := by
    by_contra hge1
    have hr : (n : ℝ) ≤ (n : ℝ) ^ ε := by
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
        (not_lt.1 hge1)
    have : n ≤ ⌊(n : ℝ) ^ ε⌋₊ := Nat.le_floor hr
    omega
  have hceil : (2 * ⌈(a : ℝ) / ε⌉₊ + 1 : ℝ) ≤ ((2 * a + 3 : ℕ) : ℝ) / ε := by
    have hc1 : (⌈(a : ℝ) / ε⌉₊ : ℝ) ≤ (a : ℝ) / ε + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h1e : (1 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε).2 (by linarith)
    calc (2 * ⌈(a : ℝ) / ε⌉₊ + 1 : ℝ) ≤ 2 * ((a : ℝ) / ε + 1) + 1 := by cast_linarith
      _ = (2 * a : ℝ) / ε + 3 * 1 := by ring
      _ ≤ (2 * a : ℝ) / ε + 3 * (1 / ε) := by linarith
      _ = ((2 * a + 3 : ℕ) : ℝ) / ε := by
          push_cast
          ring
  obtain ⟨hDc, hDd, hDsz, hDw, hDq⟩ := complOracleCircuit_spec C hCc hCq
  exact ⟨hmn, complOracleCircuit C, hDc,
    (hDd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hCd) 1)).trans
      (by exact_mod_cast hceil.trans (Nat.le_ceil _)),
    by nlinarith, by nlinarith, hDq⟩

/-- Canonical `1`-bit encoding of `Multiplicative (ZMod 2)` mapping `0 ↦ false`, `1 ↦ true`. -/
def encZModTwo : Multiplicative (ZMod 2) ↪ BitString 1 :=
  ⟨fun g _ => decide (Multiplicative.toAdd g = 1), fun g₁ g₂ h => by
    have h0 : decide (Multiplicative.toAdd g₁ = 1) = decide (Multiplicative.toAdd g₂ = 1) :=
      congrFun h 0
    apply Multiplicative.toAdd.injective
    generalize Multiplicative.toAdd g₁ = a at h0
    generalize Multiplicative.toAdd g₂ = b at h0
    revert a b
    decide⟩

/-- On `n`-bit inputs, `groupWordLanguage encZModTwo` is the negation of `parity n`. -/
theorem slice_groupWordLanguage_encZModTwo (n : ℕ) (x : BitString n) :
    (groupWordLanguage encZModTwo).slice n x = !parity n x := by
  have htoAdd_prod : ∀ L : List (Multiplicative (ZMod 2)),
      Multiplicative.toAdd L.prod = (L.map Multiplicative.toAdd).sum := fun L => by
    induction L with
    | nil => rfl
    | cons a L ih => rw [List.prod_cons, List.map_cons, List.sum_cons, toAdd_mul, ih]
  have hdec : ∀ b : Bool, Multiplicative.toAdd (decodeGroupBlock encZModTwo fun _ => b) =
      (b.toNat : ZMod 2) := fun b => by
    cases b
    · have h0 := congrArg Multiplicative.toAdd (decodeGroupBlock_enc encZModTwo (.ofAdd 0))
      have he0 : encZModTwo (.ofAdd 0) = fun _ => false :=
        funext fun _ => decide_eq_false (by decide)
      rwa [he0, toAdd_ofAdd] at h0
    · have h1 := congrArg Multiplicative.toAdd (decodeGroupBlock_enc encZModTwo (.ofAdd 1))
      have he1 : encZModTwo (.ofAdd 1) = fun _ => true := funext fun _ => decide_eq_true rfl
      rwa [he1, toAdd_ofAdd] at h1
  rw [Bool.eq_iff_iff, slice_groupWordLanguage_eq_true_iff, Bool.not_eq_true',
    parity_eq_decide_weight, decide_eq_false_iff_not, ← Multiplicative.toAdd.apply_eq_iff_eq,
    toAdd_one, htoAdd_prod, List.map_ofFn, List.sum_ofFn, BitString.weight_eq_sum_toNat]
  have hsum : (∑ i : Fin (n / 1), (Multiplicative.toAdd ∘ fun i : Fin (n / 1) =>
      decodeGroupBlock encZModTwo fun j : Fin 1 =>
        x ⟨i.val * 1 + j.val, by omega⟩) i) = ((∑ i : Fin n, (x i).toNat : ℕ) : ZMod 2) := by
    rw [Nat.cast_sum]
    refine Fintype.sum_equiv (finCongr (Nat.div_one n)) _ _ fun i => ?_
    dsimp only [Function.comp_apply]
    have hfn : (fun j : Fin 1 => x ⟨i.val * 1 + j.val, by omega⟩) =
        fun _ => x (finCongr (Nat.div_one n) i) := funext fun j => by
      rw [Subsingleton.elim j 0]
      exact congrArg x (Fin.ext (by simp))
    rw [hfn, hdec]
  rw [hsum, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  omega

/-- **Strong downward self-reducibility of `parity`** [AllenderKoucky2010]: instantiated from
`Multiplicative (ZMod 2)` with 1-bit block encoding, whose identity word language is the complement
of `Language.ofSlices parity`. -/
theorem stronglyDownwardSelfReducible_parity :
    StronglyDownwardSelfReducible (Language.ofSlices parity) id := by
  have hcompl : (groupWordLanguage encZModTwo)ᶜ = Language.ofSlices parity := by
    ext w
    let x : BitString w.length := fun i => w[i.val]'i.isLt
    have hox : List.ofFn x = w := List.ofFn_getElem
    have hlhs : (w ∈ (groupWordLanguage encZModTwo)ᶜ) ↔
        (groupWordLanguage encZModTwo).slice w.length x = false := by
      rw [← Bool.not_eq_true, Language.slice_eq_true_iff, hox]
      rfl
    have hrhs : (w ∈ Language.ofSlices parity) ↔ parity w.length x = true := by
      have h1 := Language.slice_eq_true_iff (L := Language.ofSlices parity) (x := x)
      rw [Language.slice_ofSlices, hox] at h1
      exact h1.symm
    rw [hlhs, hrhs, slice_groupWordLanguage_encZModTwo]
    cases parity w.length x <;> decide
  rw [← hcompl]
  exact (stronglyDownwardSelfReducible_groupWordLanguage encZModTwo).compl (eventually_ge_atTop 1)

/-- **Parity is in `TC0Wires`**: `Threshold.parityCircuit n` has depth `3`, `O(n)` gates, and
`O(n ^ 2)` wires. -/
theorem parity_mem_TC0Wires : Language.ofSlices parity ∈ TC0Wires :=
  ACC0_subset_TC0Wires parity_mem_ACC0

/-- **Unconditional wire compression for parity in `TC⁰`** (instantiating
[AllenderKoucky2010, Theorem 16, p. 18]): for every `ε > 0`, there exist constants `d` and `c` such
that for every `n ≥ 1`, `parity n` is computed by a depth-`d` threshold circuit with at most
`c * n ^ (1 + ε)` gates and at most `c * n ^ (1 + ε)` wires, compressing the `Θ(n ^ 2)` wire count
of `Threshold.parityCircuit` to `O(n ^ (1 + ε))`. -/
theorem Threshold.exists_parity_totalFanIn_rpow_le {ε : ℝ} (hε : 0 < ε) :
    ∃ d c : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (parity n)) ∧ D.depth ≤ d ∧
      (D.size : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) ∧
      (D.totalFanIn : ℝ) ≤ c * (n : ℝ) ^ (1 + ε) := by
  obtain ⟨d₀, c₀, hev⟩ := Threshold.exists_totalFanIn_le_of_downwardSelfReducible
    (Threshold.DownwardSelfReducible.of_stronglyDownwardSelfReducible
      stronglyDownwardSelfReducible_parity)
    parity_mem_TC0Wires hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  let B : ℕ := (Finset.range N).sup fun k =>
    max (Threshold.parityCircuit k).size (Threshold.parityCircuit k).totalFanIn
  refine ⟨max d₀ 3, max c₀ B, fun n hn1 => ?_⟩
  by_cases hn : N ≤ n
  · obtain ⟨D, hDc, hDd, hDsz, hDw⟩ := hN n hn
    rw [Language.slice_ofSlices] at hDc
    have hcle : (c₀ : ℝ) * (n : ℝ) ^ (1 + ε) ≤ (max c₀ B : ℕ) * (n : ℝ) ^ (1 + ε) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_max_left c₀ B)) (by positivity)
    exact ⟨D, hDc, hDd.trans (le_max_left d₀ 3), hDsz.trans hcle, hDw.trans hcle⟩
  · have hB : max (Threshold.parityCircuit n).size (Threshold.parityCircuit n).totalFanIn ≤
        max c₀ B :=
      (le_sup (f := fun k =>
        max (Threshold.parityCircuit k).size (Threshold.parityCircuit k).totalFanIn)
        (mem_range.2 (not_le.1 hn))).trans (le_max_right c₀ B)
    have h1r : (1 : ℝ) ≤ (n : ℝ) ^ (1 + ε) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by linarith)
    have hbound : ∀ m : ℕ, m ≤ max c₀ B → (m : ℝ) ≤ (max c₀ B : ℕ) * (n : ℝ) ^ (1 + ε) :=
      fun m hm => ((Nat.cast_le.2 hm).trans (le_mul_of_one_le_right (by positivity) h1r))
    exact ⟨Threshold.parityCircuit n, Threshold.computes_parityCircuit,
      Threshold.depth_parityCircuit_le.trans (le_max_right d₀ 3),
      hbound _ ((le_max_left _ _).trans hB), hbound _ ((le_max_right _ _).trans hB)⟩

/-! ### Unconditional witness 2: `s5WordLanguage` and class-separation bridges -/

/-- Explicit fixed-width binary encoding of permutations `σ : Equiv.Perm (Fin 5)` into `15` bits:
five 3-bit blocks giving the binary digits `(σ i).val.testBit j` for `i : Fin 5`, `j : Fin 3`. -/
@[expose] def encPermFive : Equiv.Perm (Fin 5) ↪ BitString 15 where
  toFun σ idx := (σ ⟨idx.val / 3, by omega⟩).val.testBit (idx.val % 3)
  inj' σ₁ σ₂ h := by
    ext i
    have hbit : ∀ j : Fin 3, (σ₁ i).val.testBit j.val = (σ₂ i).val.testBit j.val := fun j => by
      have hp := congrFun h ⟨i.val * 3 + j.val, by omega⟩
      simpa only [block_div (by decide : 0 < 3), block_mod] using hp
    have hb0 := hbit ⟨0, by decide⟩
    have hb1 := hbit ⟨1, by decide⟩
    have hb2 := hbit ⟨2, by decide⟩
    revert hb0 hb1 hb2
    have h1 := (σ₁ i).isLt
    have h2 := (σ₂ i).isLt
    generalize (σ₁ i).val = a at h1
    generalize (σ₂ i).val = b at h2
    interval_cases a <;> interval_cases b <;> decide

/-- **The `S₅` identity word language** (after
[AllenderKoucky2010, Section 2.2, ECCC TR08-038 Revision 2, p. 7; Proposition 7, p. 11]): `15`-bit
block-encoded sequences of permutations in `Equiv.Perm (Fin 5)` whose product is the identity
permutation. -/
@[expose] noncomputable def s5WordLanguage : Language Bool :=
  groupWordLanguage encPermFive

/-- **`s5WordLanguage ∈ NC¹`**
[Barrington1989; AllenderKoucky2010, Section 2.2, ECCC TR08-038 Revision 2, p. 7]. -/
theorem s5WordLanguage_mem_NC_one : s5WordLanguage ∈ NC 1 :=
  groupWordLanguage_mem_NC_one encPermFive

/-- **`s5WordLanguage` is strongly downward self-reducible** with linear gate and wire count and
depth `O(1 / ε)` (after [AllenderKoucky2010, Proposition 7, ECCC TR08-038 Revision 2, p. 11]). -/
theorem stronglyDownwardSelfReducible_s5WordLanguage :
    StronglyDownwardSelfReducible s5WordLanguage id :=
  stronglyDownwardSelfReducible_groupWordLanguage encPermFive

/-- A single-variable Boolean function `h : Bool → Bool` applied to input wire `v : Fin n`,
realized over any basis extending `Unbounded.signature` in depth `≤ 1` and size `≤ 1`. -/
private def projBitCircuit {τ : Signature} (φ : Unbounded.signature.Hom τ) {n : ℕ}
    (v : Fin n) (t e : Bool) : Circuit τ n 1 :=
  match t, e with
  | false, false => Unbounded.constCircuit φ false
  | true, true => Unbounded.constCircuit φ true
  | true, false => Circuit.wiring τ fun _ => v
  | false, true => Unbounded.notCircuit φ (Circuit.wiring τ fun _ => v)

private theorem eval_projBitCircuit {τ : Signature} {I : Interpretation τ Bool}
    (φ : Unbounded.signature.Hom τ) [φ.Preserves Unbounded.interpretation I] {n : ℕ}
    (v : Fin n) (t e : Bool) (x : BitString n) :
    (projBitCircuit φ v t e).eval I x 0 = if x v then t else e := by
  cases t <;> cases e <;> dsimp only [projBitCircuit]
  · simp only [Unbounded.eval_constCircuit, ite_self]
  · rw [Unbounded.eval_notCircuit, Circuit.eval_wiring]
    simp only [Function.comp_apply]
    cases x v <;> rfl
  · rw [Circuit.eval_wiring]
    simp only [Function.comp_apply]
    cases x v <;> rfl
  · simp only [Unbounded.eval_constCircuit, ite_self]

/-- Depth-`1`, linear-size projection reducing a width-`5` permutation program `P` that `σ`-computes
`f` (with `σ ≠ 1`) to a `(P.toList.length + 1) * 15`-bit slice of `s5WordLanguage`. -/
private theorem exists_barrington_projection {τ : Signature} {I : Interpretation τ Bool}
    (φ : Unbounded.signature.Hom τ) [φ.Preserves Unbounded.interpretation I] {n : ℕ}
    {σ : Equiv.Perm (Fin 5)} (hσ : σ ≠ 1) {f : BooleanFunction n}
    (P : MonoidProgram (Fin n) Bool (Equiv.Perm (Fin 5))) (hP : P.Computes σ f) :
    ∃ red : Circuit τ n ((P.toList.length + 1) * 15),
      (∀ x, s5WordLanguage.slice ((P.toList.length + 1) * 15) (red.eval I x) = f x) ∧
      red.depth ≤ 1 ∧ red.size ≤ (P.toList.length + 1) * 15 := by
  let ℓ := P.toList.length
  let M := (ℓ + 1) * 15
  let redBit (idx : Fin M) : Circuit τ n 1 :=
    let blk := idx.val / 15
    let bit : Fin 15 := ⟨idx.val % 15, Nat.mod_lt idx.val (by decide)⟩
    if h0 : blk = 0 then Unbounded.constCircuit φ (encPermFive σ⁻¹ bit)
    else
      let inst := P.toList[blk - 1]'(by
        have : blk < ℓ + 1 := Nat.div_lt_of_lt_mul (Nat.mul_comm (ℓ + 1) 15 ▸ idx.isLt)
        omega)
      projBitCircuit φ inst.var (encPermFive (inst.select true) bit)
        (encPermFive (inst.select false) bit)
  let red : Circuit τ n M := Circuit.pi redBit
  refine ⟨red, fun x => ?_, ?_, ?_⟩
  · rw [Bool.eq_iff_iff, s5WordLanguage,
      slice_groupWordLanguage_mul_eq_true_iff (by decide : 0 < 15) encPermFive (red.eval I x)
        (Fin.cons σ⁻¹ fun j : Fin ℓ => P.toList[j.val].eval x)]
    · simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.prod_cons]
      rw [List.ofFn_getElem_eq_map P.toList (·.eval x), ← MonoidProgram.eval_eq_prod, hP x]
      have hσ_inv : σ⁻¹ ≠ 1 := inv_ne_one.2 hσ
      cases f x <;> simp [hσ_inv]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Fin.cons_zero]
        refine (congrArg (decodeGroupBlock encPermFive) (funext fun t => by
          simp only [red, Circuit.eval_pi, redBit, Fin.val_zero, block_div (by decide : 0 < 15),
            block_mod, ↓reduceDIte, Unbounded.eval_constCircuit])).trans
          (decodeGroupBlock_enc encPermFive _)
      · rw [Fin.cons_succ]
        refine (congrArg (decodeGroupBlock encPermFive) (funext fun t => by
          simp only [red, Circuit.eval_pi, redBit, Fin.val_succ, block_div (by decide : 0 < 15),
            block_mod, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, eval_projBitCircuit,
            Instruction.eval]
          cases x P.toList[j.val].var <;> rfl)).trans (decodeGroupBlock_enc encPermFive _)
  · have hproj : ∀ v a b, (projBitCircuit (n := n) φ v a b).depth ≤ 1 := fun v a b => by
      cases a <;> cases b <;>
        circuit_bound [projBitCircuit, Unbounded.depth_constCircuit_le,
          Unbounded.depth_notCircuit_le]
    circuit_bound [red, redBit, Unbounded.depth_constCircuit_le]
  · rw [Circuit.size_pi]
    refine (sum_le_card_nsmul _ _ 1 fun idx _ => ?_).trans_eq
      (by rw [card_univ, Fintype.card_fin, smul_eq_mul, mul_one])
    dsimp only [redBit]
    split_ifs
    · exact (Unbounded.size_constCircuit _).le
    · dsimp only [projBitCircuit]
      split <;> simp only [Unbounded.size_constCircuit, Circuit.size_wiring,
        Unbounded.size_notCircuit, le_rfl, zero_le_one]

/-- **Barrington `NC⁰`-projection hardness of `s5WordLanguage` (gate form)**: if `s5WordLanguage`
belongs to `ConstDepth I` for any basis extending `Unbounded.interpretation`, then
`NC 1 ⊆ ConstDepth I`. -/
theorem NC_one_subset_constDepth_of_s5WordLanguage_mem {τ : Signature}
    {I : Interpretation τ Bool} (φ : Unbounded.signature.Hom τ)
    [φ.Preserves Unbounded.interpretation I] (hS5 : s5WordLanguage ∈ ConstDepth I) :
    NC 1 ⊆ ConstDepth I := by
  obtain ⟨dS, pS, hpS, hCS⟩ := ConstDepth.mem_iff.1 hS5
  choose CS hCS_c hCS_d hCS_sz using hCS
  let σ : Equiv.Perm (Fin 5) := ([0, 1, 2, 3, 4] : List (Fin 5)).formPerm
  have hσ : Equiv.Perm.IsFiveCycle σ := Equiv.Perm.isFiveCycle_formPerm (by decide) rfl
  obtain ⟨aP, kP, hkP⟩ := polynomiallyBounded_iff_le.1 hpS
  intro L hL
  obtain ⟨sB, hsB, hB⟩ := exists_monoidProgram_computes_of_mem_NC_one hL
  refine ConstDepth.mem_iff.2 ⟨dS + 1,
    fun n => 15 * (sB n + 1) + aP * (15 * (sB n + 1) + 1) ^ kP + 1, by fun_prop, fun n => ?_⟩
  rcases n with _ | n
  · refine ⟨Unbounded.constCircuit φ (L.slice 0 Fin.elim0), fun x => funext fun o => ?_,
      (Unbounded.depth_constCircuit_le _).trans (by omega),
      (Unbounded.size_constCircuit _).le.trans (by
        beta_reduce
        omega)⟩
    rw [Subsingleton.elim o 0, Unbounded.eval_constCircuit, single_apply,
      Subsingleton.elim x Fin.elim0]
  · have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
    obtain ⟨P, hPlen, hPcomp⟩ := hB (n + 1) σ hσ
    obtain ⟨red, hred_eval, hred_d, hred_sz⟩ :=
      exists_barrington_projection (I := I) φ hσ.ne_one P hPcomp
    let M := (P.toList.length + 1) * 15
    have hM_le : M ≤ 15 * (sB (n + 1) + 1) := by
      dsimp only [M]
      linarith
    have hpM : pS M ≤ aP * (15 * (sB (n + 1) + 1) + 1) ^ kP :=
      (hkP M).trans (Nat.mul_le_mul_left aP (Nat.pow_le_pow_left (by omega) kP))
    refine ⟨(CS M).comp red, fun x => funext fun o => ?_,
      (Circuit.depth_comp_le _ _).trans (by linarith [hCS_d M]), ?_⟩
    · rw [Subsingleton.elim o 0, Circuit.eval_comp, congrFun (hCS_c M _) 0, single_apply,
        single_apply, hred_eval]
    · rw [Circuit.size_comp]
      have := (hCS_sz M).trans hpM
      beta_reduce
      linarith

/-- **Unconditional non-membership `s5WordLanguage ∉ AC⁰`**: `parity ∈ NC 1 \ AC0` reduces to
`s5WordLanguage` via Barrington's theorem. -/
theorem s5WordLanguage_notMem_AC0 : s5WordLanguage ∉ AC0 :=
  fun h => parity_notMem_AC0
    (NC_one_subset_constDepth_of_s5WordLanguage_mem (Signature.Hom.id _) h
      (ACC0_subset_NC_one parity_mem_ACC0))

/-- **Allender–Koucký separation bridge for gate-bounded `TC⁰` vs. `NC¹`**
[AllenderKoucky2010, Section 4, Corollary 17(1), p. 18]: if there is a single constant `ε > 0`
(independent of `d`) such that for every depth `d` and constant `c`, infinitely many input lengths
`n` require more than `c * n ^ (1 + ε)` gates in depth-`d` threshold circuits computing
`s5WordLanguage`, then `TC0 ⊂ NC 1`.

Note that `TC0` in `CslibFrontier/Computability/Circuit/Boolean/TC0.lean` bounds only gate count
(`ConstDepth`) and permits unbounded gate fan-in and wire multiplicity (`LT⁰`), whereas `TC0Wires`
enforces polynomial wire count (`Circuit.totalFanIn`, matching Allender–Koucký's wire-count measure
for `TC⁰`); both inclusions in `NC 1` are established via `TC0_subset_NC_one`. See
`TC0Wires_ssubset_NC_one_of_s5WordLanguage_totalFanIn_lower_bound` for the wire-bounded variant
`TC0Wires ⊂ NC 1`. -/
theorem TC0_ssubset_NC_one_of_s5WordLanguage_size_lower_bound {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ d c : ℕ, ∃ᶠ n in atTop, ∀ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (s5WordLanguage.slice n)) → D.depth ≤ d →
        (c : ℝ) * (n : ℝ) ^ (1 + ε) < D.size) :
    TC0 ⊂ NC 1 :=
  (Set.ssubset_iff_of_subset TC0_subset_NC_one).2 ⟨s5WordLanguage, s5WordLanguage_mem_NC_one,
    notMem_TC0_of_size_lower_bound stronglyDownwardSelfReducible_s5WordLanguage hε hlb⟩

/-- **Allender–Koucký separation bridge for wire-bounded `TC⁰` vs. `NC¹`**
[AllenderKoucky2010, Section 4, Corollary 17(1), p. 18]: if there is a single constant `ε > 0`
(independent of `d`) such that for every depth `d` and constant `c`, infinitely many input lengths
`n` require more than `c * n ^ (1 + ε)` wires in depth-`d` threshold circuits computing
`s5WordLanguage`, then `TC0Wires ⊂ NC 1`. -/
theorem TC0Wires_ssubset_NC_one_of_s5WordLanguage_totalFanIn_lower_bound {ε : ℝ} (hε : 0 < ε)
    (hlb : ∀ d c : ℕ, ∃ᶠ n in atTop, ∀ D : Circuit Threshold.signature n 1,
      D.Computes Threshold.interpretation (single (s5WordLanguage.slice n)) → D.depth ≤ d →
        (c : ℝ) * (n : ℝ) ^ (1 + ε) < D.totalFanIn) :
    TC0Wires ⊂ NC 1 :=
  (Set.ssubset_iff_of_subset TC0Wires_subset_NC_one).2 ⟨s5WordLanguage, s5WordLanguage_mem_NC_one,
    notMem_TC0Wires_of_totalFanIn_lower_bound stronglyDownwardSelfReducible_s5WordLanguage hε hlb⟩

/-- **Allender–Koucký separation bridge for `ACC⁰` vs. `NC¹`**
[AllenderKoucky2010, Section 4, Corollary 17(1), p. 18]: if for every modulus `q ≥ 2` there is a
constant `ε > 0` (independent of `d` and `c`) such that for every depth `d` and constant `c`,
infinitely many input lengths `n` require more than `c * n ^ (1 + ε)` wires in depth-`d` `AC⁰[q]`
circuits computing `s5WordLanguage`, then `ACC0 ⊂ NC 1`. -/
theorem ACC0_ssubset_NC_one_of_s5WordLanguage_totalFanIn_lower_bound
    (hlb : ∀ q ≥ 2, ∃ ε : ℝ, 0 < ε ∧ ∀ d c : ℕ, ∃ᶠ n in atTop,
      ∀ D : Circuit Unbounded.extSignature n 1,
        D.Computes (Unbounded.extInterpretation (modGate q)) (single (s5WordLanguage.slice n)) →
          D.depth ≤ d → (c : ℝ) * (n : ℝ) ^ (1 + ε) < D.totalFanIn) :
    ACC0 ⊂ NC 1 :=
  (Set.ssubset_iff_of_subset ACC0_subset_NC_one).2 ⟨s5WordLanguage, s5WordLanguage_mem_NC_one,
    notMem_ACC0_of_totalFanIn_lower_bound stronglyDownwardSelfReducible_s5WordLanguage hlb⟩

end Cslib.Circuits.Boolean
