/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.Evaluate
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.Compile.Spec
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.Compile.Collapse
import CslibFrontier.Computability.Circuit.Encoding.DepthPolyTime
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-!
# Algorithmic compilation of ACC⁰ circuits into `SYM ∘ AND` circuits

Formalizes the algorithmic clause of Williams's translation from constant-depth `ACC⁰` circuits to
quasi-polynomial `SYM ∘ AND` circuits ([Williams2014], Lemma 4.1): given an encoded `ACC⁰[m]`
circuit `C` of depth at most `d`, a native multi-tape Turing machine computes an encoding of
`ACC0ToSymAnd.compile` (and `C.toSymAnd m`) together with its symmetric output gate parameters
`SymOutParam`, as well as the seed-averaged multi-output sum compiler `compileMultiSumFixed`.

## Main definitions

* `Cslib.Circuits.Boolean.SymAnd.compileSymAndFixed`: executable `SYM ∘ AND` compiler for a fixed
  tower depth `d` and modulus `m`.
* `Cslib.Circuits.Boolean.SymAnd.compileToSymAnd`: executable compiler matching `Circuit.toSymAnd`
  for all circuits of depth at most `d`.
* `Cslib.Circuits.Boolean.SymAnd.compileMultiSumFixed`: executable seed-averaged Beigel–Tarui
  multi-output sum compiler.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.compileSymAndFixed_eq_compile`,
  `Cslib.Circuits.Boolean.SymAnd.eval_compileSymAndFixed`,
  `Cslib.Circuits.Boolean.SymAnd.compileSymAndFixed_bounds`,
  `Cslib.Circuits.Boolean.SymAnd.compileToSymAnd_eq_toSymAnd`,
  `Cslib.Circuits.Boolean.SymAnd.computableInO_compileSymAndFixed`,
  `Cslib.Circuits.Boolean.SymAnd.computableInO_compileToSymAnd`,
  `Cslib.Circuits.Boolean.SymAnd.decodeCount_compileMultiSumFixed`,
  `Cslib.Circuits.Boolean.SymAnd.compileMultiSumFixed_bounds`,
  `Cslib.Circuits.Boolean.SymAnd.computableInO_compileMultiSumFixed`.

## References

* [R. Beigel, J. Tarui, *On ACC*][BeigelTarui1994]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open Finset BitString Turing.MultiTapeTM
open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.ACC0ToSymAnd
open Cslib.Circuits.Boolean.SymAnd.ACC0Compile
open scoped Cslib.Circuits.Boolean.SymAnd.ACC0Compile

/-! ### 1. Shared single/multi-output helpers -/

private theorem collapseRun_gates_congr {T : Type*} [Fintype T] [DecidableEq T]
    (Ls : List (ModPolyLayer T)) (B : ℕ) {A₁ A₂ : SymAnd T} (h : A₁.gates = A₂.gates) :
    (SymAnd.collapseRun A₁ Ls B).gates = (SymAnd.collapseRun A₂ Ls B).gates := by
  induction Ls generalizing B A₁ A₂ with
  | nil => exact h
  | cons L rest ih =>
    refine ih (5 * B ^ 5) ?_
    have hfan : A₁.fanIn = A₂.fanIn := by simp only [SymAnd.fanIn, h]
    have hamp : SymAnd.amplifiedCount A₁ L (B + 1) = SymAnd.amplifiedCount A₂ L (B + 1) :=
      funext fun _ => by simp only [SymAnd.amplifiedCount, h]
    simp only [SymAnd.collapseStep, SymAnd.ofLowDegree, hfan, hamp]

private theorem toSymAnd_cast {n : ℕ} (inst : SymAndInstance) (out : ℕ → Bool) (hn : inst.n = n) :
    (hn ▸ inst.toSymAnd out : SymAnd (Fin n)) =
      { out := out, gates := inst.gates.map (gateSet n) } := by
  rcases inst with ⟨n', gates'⟩
  dsimp only at hn ⊢
  subst hn
  rfl

private theorem count_toSymAnd_cast {n : ℕ} (inst : SymAndInstance) (out : ℕ → Bool)
    (hn : inst.n = n) (C : SymAnd (Fin n))
    (hg : (inst.gates.map (gateSet n) : Multiset (Finset (Fin n))) = C.gates)
    (x : Fin n → Bool) :
    (inst.toSymAnd out).count (hn.symm ▸ x) = C.count x := by
  rcases inst with ⟨n', gates'⟩
  dsimp only at hn hg ⊢
  subst hn
  rw [SymAndInstance.toSymAnd, SymAnd.count, SymAnd.count, hg]

private theorem baseBound_ge (m ℓ : ℕ) : 3 * ℓ + 6 ≤ baseBound m ℓ := by
  have hm : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
  rw [baseBound_eq]
  omega

private theorem four_le_budgetExpOf (d m ℓ : ℕ) : 4 ≤ budgetExpOf d m ℓ :=
  (Nat.le_trans (by omega : 4 ≤ 3 * ℓ + 6) (baseBound_ge m ℓ)).trans
    ((Nat.le_add_right _ 2).trans (baseBound_add_two_le_budgetExpOf d m ℓ))

private theorem computableInO_compileFixed_core {α β : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {compileWithBudgetFn : α × ℕ → β} {budgetFn Lfn : α → ℕ} {K A : ℕ}
    (hbud : ComputableInPolyTime budgetFn encIn encNat)
    (hcomp : ComputableInPolyTime compileWithBudgetFn (encProd encIn encUnary) encOut)
    (hbud_ge : ∀ c, 4 ≤ budgetFn c)
    (hbud_le : ∀ c, budgetFn c ≤ A * (Lfn c) ^ (K + 1)) :
    ∃ C, ComputableInOWithOutput (fun c => compileWithBudgetFn (c, 2 ^ budgetFn c)) encIn encOut
      (fun c => ((encIn c).length + 1) ^ C * 2 ^ (C * (Lfn c) ^ (K + 1)))
      (fun c => ((encIn c).length + 1) ^ C * 2 ^ (C * (Lfn c) ^ (K + 1))) := by
  obtain ⟨db, _, hbudDeg⟩ := hbud.exists_degree
  obtain ⟨dc, _, hcompDeg⟩ := hcomp.exists_degree
  have hfull :
    ComputableInOWithOutput (fun c => compileWithBudgetFn (c, 2 ^ budgetFn c)) encIn encOut _ _ :=
    (hcompDeg.inO.comp ((ComputableInOWithOutput.id' (encMid := encIn)).prod
      (computableInO_pow2_unary.comp hbudDeg.inO))).of_enc_eq fun _ => rfl
  let C := max db 1 + (dc + 4) * A + dc
  have hdom (c : α) (pad : ℕ)
      (hpad : pad ≤ (budgetFn c + 1) * (2 ^ budgetFn c + (budgetFn c + 1) ^ 2)) :
      (encIn c).length + (((encIn c).length + 1) ^ db + pad) +
        ((encProd encIn encUnary (c, 2 ^ budgetFn c)).length + 1) ^ dc ≤
      (4 ^ dc + 3) * (((encIn c).length + 1) ^ C * 2 ^ (C * (Lfn c) ^ (K + 1)) + 1) := by
    set E := (encIn c).length + 1
    set b := budgetFn c
    set target := E ^ C * 2 ^ (C * (Lfn c) ^ (K + 1))
    have h2kb (k : ℕ) (hk : k ≤ dc + 4) : 2 ^ (k * b) ≤ 2 ^ (C * (Lfn c) ^ (K + 1)) :=
      Nat.pow_le_pow_right (by decide) <| (Nat.mul_le_mul_left k (hbud_le c)).trans <|
        (Nat.mul_assoc k A _).symm ▸ Nat.mul_le_mul_right _
          ((Nat.mul_le_mul_right A hk).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
    have hE_pow (k : ℕ) (hk : k ≤ C) : E ^ k ≤ target :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) hk).trans
        (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
    have hpair_len : (encProd encIn encUnary (c, 2 ^ b)).length + 1 ≤ 4 * (E * 2 ^ b) := by
      have h1 := Nat.le_mul_of_pos_right E (Nat.two_pow_pos b)
      have h2 := Nat.le_mul_of_pos_left (2 ^ b) (show 0 < (encIn c).length + 1 from Nat.succ_pos _)
      simp only [length_encProd, encUnary_apply, List.length_replicate, E] at h1 h2 ⊢
      omega
    have hpair_pow : ((encProd encIn encUnary (c, 2 ^ b)).length + 1) ^ dc ≤ 4 ^ dc * target :=
      (Nat.pow_le_pow_left hpair_len dc).trans <|
        (by rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, mul_comm b dc] :
          (4 * (E * 2 ^ b)) ^ dc = 4 ^ dc * (E ^ dc * 2 ^ (dc * b))) ▸
          Nat.mul_le_mul_left _ (Nat.mul_le_mul
            (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left dc _))
            (h2kb dc (Nat.le_add_right dc 4)))
    have hb_pow : (b + 1) * (2 ^ b + (b + 1) ^ 2) ≤ target := by
      have hb4 : 4 ≤ b := hbud_ge c
      have hb2 : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
      have h1 : (b + 1) * (2 ^ b + (b + 1) ^ 2) ≤ 2 ^ b * (2 * (2 ^ b) ^ 2) :=
        Nat.mul_le_mul hb2 ((Nat.add_le_add_left (Nat.pow_le_pow_left hb2 2) _).trans
          ((Nat.add_le_add_right (Nat.le_self_pow two_ne_zero _) _).trans_eq (two_mul _).symm))
      have h2 : 2 ^ b * (2 * (2 ^ b) ^ 2) = 2 ^ (3 * b + 1) := by
        rw [← pow_mul, Nat.mul_comm b 2, Nat.mul_left_comm, ← pow_add, ← pow_succ',
          show 3 * b + 1 = b + 2 * b + 1 by omega]
      exact (h1.trans_eq h2).trans
        ((Nat.pow_le_pow_right (by decide) (by omega : 3 * b + 1 ≤ 4 * b)).trans
          ((h2kb 4 (Nat.le_add_left 4 dc)).trans
            (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (Nat.succ_pos _)))))
    have hE_t : (encIn c).length ≤ target :=
      (Nat.le_succ _).trans ((pow_one E).symm.le.trans (hE_pow 1 ((le_max_right db 1).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))))
    have hEdb : E ^ db ≤ target :=
      hE_pow db ((le_max_left db 1).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    have hpad_t : pad ≤ target := hpad.trans hb_pow
    have hadd : (4 ^ dc + 3) * target = 4 ^ dc * target + 3 * target := Nat.add_mul _ _ _
    exact (by omega : _ ≤ (4 ^ dc + 3) * target).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  exact ⟨C, hfull.mono (4 ^ dc + 3) (fun c => hdom c _ le_rfl) fun c => hdom c _ <|
    (Nat.add_le_add_left ((Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _)) _).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩

/-! ### 2. Single-output compiler (`compileSymAndFixed`, `compileToSymAnd`) -/

private def sigArity (c : Σ n, Circuit Unbounded.extSignature n 1) : ℕ := c.1
private def sigGates (c : Σ n, Circuit Unbounded.extSignature n 1) :
    List (Unbounded.ExtOp × List ℕ) := c.2.code.1
private def sigOuts (c : Σ n, Circuit Unbounded.extSignature n 1) : List ℕ := c.2.code.2

private def compileWithBudget (d m : ℕ)
    (p : (Σ n, Circuit Unbounded.extSignature n 1) × ℕ) : SymAndInstance × SymOutParam :=
  let ℓ := Nat.log 2 (sigArity p.1 + (sigGates p.1).length) + 1
  let res := compileCircuit d m (sigArity p.1) (sigGates p.1) (sigOuts p.1) ℓ p.2
  (res.1, ⟨2 ^ (2 * ℓ + 2), res.2⟩)

private theorem computableInPolyTime_compileWithBudget (d m : ℕ) :
    ComputableInPolyTime (compileWithBudget d m)
      (encProd (Unbounded.encExtCircuit 1) encUnary)
      (encProd encSymAndInstance encSymOutParam) := by
  open ComputableInPolyTime in
  unfold compileWithBudget
  have hcode := (Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature)
    Unbounded.encExtOp 1).comp (fst (Unbounded.encExtCircuit 1) encUnary)
  have hℓ := unary_add'
    (unary_log_two.comp (unary_add' hcode.fst' ((length_list _).comp hcode.snd'.fst'))) (const 1)
  have hres := computableInPolyTime_compileCircuit d m hcode.fst' hcode.snd'.fst' hcode.snd'.snd'
    hℓ (snd _ _)
  exact (hres.fst'.prod (encSymOutParam_mk_polyTime
    (binary_two_pow.comp (unary_add' (unary_mul' (const 2) hℓ) (const 2)))
    hres.snd')).of_enc_eq fun _ => rfl

/-- **Executable `ACC⁰ → SYM ∘ AND` compiler** for fixed tower depth `d` and modulus `m`:
computes `(inst, outParam)` representing `ACC0ToSymAnd.compile c.2.program m ℓ d (c.2.outputs 0)`,
where `ℓ = ⌊log₂ (c.1 + c.2.size)⌋ + 1`. -/
def compileSymAndFixed (d m : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    SymAndInstance × SymOutParam :=
  compileWithBudget d m (c, 2 ^ budgetExpOf d m (Nat.log 2 (c.1 + c.2.size) + 1))

/-- The compiled `SymAndInstance` preserves the input arity `c.1`. -/
theorem compileSymAndFixed_n (d m : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    (compileSymAndFixed d m c).1.n = c.1 := by
  simp [compileSymAndFixed, compileWithBudget, sigArity]

private theorem size_topMulti_one_le (m ℓ : ℕ) {n g : ℕ} (outs : Fin 1 → Wire n g) :
    (topMulti (m := m) ℓ outs).size ≤ 2 ^ baseBound m ℓ := by
  have hb := baseBound_ge m ℓ
  rw [size_topMulti, mul_one, BinaryField.card (by omega)]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- **Exact agreement with `ACC0ToSymAnd.compile`**: for `m > 0`, `compileSymAndFixed d m c`
produces the exact `SYM ∘ AND` circuit `ACC0ToSymAnd.compile c.2.program m ℓ d (c.2.outputs 0)`. -/
theorem compileSymAndFixed_eq_compile (d : ℕ) {m : ℕ} (hm : 0 < m)
    (c : Σ n, Circuit Unbounded.extSignature n 1) :
    (compileSymAndFixed_n d m c ▸
      (compileSymAndFixed d m c).1.toSymAnd (compileSymAndFixed d m c).2.eval) =
      ACC0ToSymAnd.compile c.2.program m (Nat.log 2 (c.1 + c.2.size) + 1) d (c.2.outputs 0) := by
  let ℓ := Nat.log 2 (c.1 + c.2.size) + 1
  obtain ⟨_, _, hgates, -, -, hOut, -, -⟩ :=
    compileCircuit_spec d hm c.2 (ℓ := ℓ) (Nat.lt_pow_succ_log_self one_lt_two _)
      (size_topMulti_one_le m ℓ c.2.outputs) (U := 2 ^ budgetExpOf d m ℓ) le_rfl
  rw [baseBound_eq] at hgates hOut
  rw [toSymAnd_cast _ _ (compileSymAndFixed_n d m c)]
  dsimp only [compileSymAndFixed, compileWithBudget, sigArity, sigGates, sigOuts]
  rw [Circuit.length_code_fst c.2]
  have hg_eq : ((compileCircuit d m c.1 c.2.code.1 c.2.code.2 ℓ
      (2 ^ budgetExpOf d m ℓ)).1.gates.map (gateSet c.1) : Multiset _) =
      (ACC0ToSymAnd.compile c.2.program m ℓ d (c.2.outputs 0)).gates := by
    rw [hgates, ACC0ToSymAnd.compile, SymAnd.restrict, SymAnd.restrict,
      collapseRun_gates_congr _ _ (gates_topMulti_one ℓ c.2.outputs)]
  have ho_eq : (SymOutParam.mk (2 ^ (2 * ℓ + 2))
      (compileCircuit d m c.1 c.2.code.1 c.2.code.2 ℓ (2 ^ budgetExpOf d m ℓ)).2).eval =
      (ACC0ToSymAnd.compile c.2.program m ℓ d (c.2.outputs 0)).out := funext fun z => by
    rw [ACC0ToSymAnd.compile, SymAnd.restrict, hOut _ z]
    simp only [top, SymOutParam.eval, Seed, BinaryField.card (show 2 * ℓ + 2 ≠ 0 by omega)]
  cases hC : ACC0ToSymAnd.compile c.2.program m ℓ d (c.2.outputs 0)
  rw [hC] at hg_eq ho_eq
  exact congrArg₂ SymAnd.mk hg_eq ho_eq

/-- **Correctness of `compileSymAndFixed`**: for `m > 0` and any circuit `c` of depth at most `d`,
the compiled `SYM ∘ AND` circuit computes `c.2.eval (Unbounded.extInterpretation (modGate m)) · 0`.
-/
theorem eval_compileSymAndFixed (d : ℕ) {m : ℕ} (hm : 0 < m)
    (c : Σ n, Circuit Unbounded.extSignature n 1) (hd : c.2.depth ≤ d) :
    (compileSymAndFixed_n d m c ▸
      (compileSymAndFixed d m c).1.toSymAnd (compileSymAndFixed d m c).2.eval).eval =
      fun x => c.2.eval (Unbounded.extInterpretation (modGate m)) x 0 := by
  rw [compileSymAndFixed_eq_compile d hm c]
  let ℓ := Nat.log 2 (c.1 + c.2.size) + 1
  have hN : c.1 + c.2.size < 2 ^ ℓ := Nat.lt_pow_succ_log_self one_lt_two _
  obtain ⟨hLs, hT⟩ := towerS_lift_bounds_core c.2.program d hm hN
  have hb := baseBound_ge m ℓ
  have hf : (top ℓ (Sum.inl (c.2.outputs 0) : Slot c.1 c.2.size m)).fanIn ≤ baseBound m ℓ :=
    (fanIn_top_le _).trans (by omega)
  have hs : (top ℓ (Sum.inl (c.2.outputs 0) : Slot c.1 c.2.size m)).size ≤ 2 ^ baseBound m ℓ := by
    rw [size_top, BinaryField.card (by omega)]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [baseBound_eq] at hLs hT hf hs
  funext x
  rw [ACC0ToSymAnd.compile, SymAnd.eval_restrict, SymAnd.eval_collapseRun _ _ hLs hT hf hs,
    eval_top]
  refine decide_majority (fun r => Good c.2.program m x r) _ _ (fun r hr => ?_) ?_
  · rw [SLayer.run_lift]
    simp only [slotInput_elim]
    exact wiresOK_run_towerS c.2.program hm x hr d _ ((c.2.outputDepths_le_depth 0).trans hd)
  · have h1 := card_not_good_le (ℓ := ℓ) c.2.program m x
    have h2 := four_mul_lt_card_seed (ℓ := ℓ) (g := c.2.size) hN
    exact lt_of_le_of_lt ((Nat.mul_le_mul_left 2 h1).trans_eq
      (by rw [Nat.mul_left_comm c.2.size 2, ← Nat.mul_assoc])) h2

/-- Explicit shape and size bounds on the output of `compileSymAndFixed d m c`. -/
theorem compileSymAndFixed_bounds (d : ℕ) {m : ℕ} (hm : 0 < m)
    (c : Σ n, Circuit Unbounded.extSignature n 1) :
    let ℓ := Nat.log 2 (c.1 + c.2.size) + 1
    let B₀ := 3 * ((m + 1) ^ 2 + ℓ + 1)
    let res := compileSymAndFixed d m c
    res.1.n = c.1 ∧
    (∀ g ∈ res.1.gates, g.length = c.1) ∧
    res.1.gates.length ≤ 2 ^ (2 * B₀) ^ 5 ^ (d * (m + 2)) ∧
    res.2.thresh = 2 ^ (2 * ℓ + 2) ∧
    res.2.mods.length ≤ d * (m + 2) ∧
    ∀ M ∈ res.2.mods, M ≤ 2 ^ ((B₀ + 2) * (2 * B₀) ^ 5 ^ (d * (m + 2))) := by
  let ℓ := Nat.log 2 (c.1 + c.2.size) + 1
  obtain ⟨hn, hlen, -, hcard, -, -, hModsLen, hMods⟩ :=
    compileCircuit_spec d hm c.2 (Nat.lt_pow_succ_log_self one_lt_two _)
      (size_topMulti_one_le m ℓ c.2.outputs) (U := 2 ^ budgetExpOf d m ℓ) le_rfl
  dsimp only [compileSymAndFixed, compileWithBudget, sigArity, sigGates, sigOuts]
  rw [Circuit.length_code_fst c.2]
  exact ⟨hn, hlen, hcard, rfl, hModsLen, hMods⟩

/-- **Williams's Lemma 4.1 on multi-tape Turing machines** ([Williams2014], Lemma 4.1, author full
version of 31 July 2012, Section 4, p. 14 and Appendix A): for every fixed depth bound `d` and
modulus `m`, `compileSymAndFixed d m` computes an encoding of the equivalent `SYM ∘ AND`
circuit and its symmetric output gate parameters in time and space
`O((|enc c| + 1) ^ C * 2 ^ (C * (⌊log₂ (c.1 + c.2.size)⌋ + 2) ^ (5 ^ (d * (m + 2)) + 1)))`. -/
theorem computableInO_compileSymAndFixed (d m : ℕ) :
    ∃ C, ComputableInOWithOutput (compileSymAndFixed d m) (Unbounded.encExtCircuit 1)
      (encProd encSymAndInstance encSymOutParam)
      (fun c => ((Unbounded.encExtCircuit 1 c).length + 1) ^ C *
        2 ^ (C * (Nat.log 2 (c.1 + c.2.size) + 2) ^ (5 ^ (d * (m + 2)) + 1)))
      (fun c => ((Unbounded.encExtCircuit 1 c).length + 1) ^ C *
        2 ^ (C * (Nat.log 2 (c.1 + c.2.size) + 2) ^ (5 ^ (d * (m + 2)) + 1))) := by
  open ComputableInPolyTime in
  have hcode := Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature)
    Unbounded.encExtOp 1
  have hℓ : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 => Nat.log 2 (c.1 + c.2.size) + 1)
      (Unbounded.encExtCircuit 1) encUnary :=
    unary_add' (unary_log_two.comp (unary_add' hcode.fst'
      (((length_list _).comp hcode.snd'.fst').of_enc_eq fun c =>
        congrArg encUnary (Circuit.length_code_fst c.2).symm))) (const 1)
  exact computableInO_compileFixed_core (K := 5 ^ (d * (m + 2)))
    (A := (6 * ((m + 1) ^ 2 + 2)) ^ (5 ^ (d * (m + 2)) + 1))
    (computableInPolyTime_budgetExpOf d m hℓ)
    (computableInPolyTime_compileWithBudget d m) (fun _ => four_le_budgetExpOf d m _)
    fun c => budgetExpOf_le_of_mul_le <| by
      set L := Nat.log 2 (c.1 + c.2.size) + 2
      have h1 : (m + 1) ^ 2 ≤ (m + 1) ^ 2 * L :=
        Nat.le_mul_of_pos_right _ (Nat.add_pos_right _ (by decide))
      simp only [baseBound_eq, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
      dsimp only [L] at h1 ⊢
      omega

/-- **Executable compiler matching `Circuit.toSymAnd`** for all circuits of depth at most `d`:
runs `compileSymAndFixed (min c.2.depth d) m c`. -/
def compileToSymAnd (d m : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    SymAndInstance × SymOutParam :=
  compileSymAndFixed (min c.2.depth d) m c

/-- `compileToSymAnd` preserves the input arity `c.1`. -/
theorem compileToSymAnd_n (d m : ℕ) (c : Σ n, Circuit Unbounded.extSignature n 1) :
    (compileToSymAnd d m c).1.n = c.1 :=
  compileSymAndFixed_n (min c.2.depth d) m c

/-- For `m > 0` and `c.2.depth ≤ d`, `compileToSymAnd d m c` equals `c.2.toSymAnd m` identically. -/
theorem compileToSymAnd_eq_toSymAnd (d : ℕ) {m : ℕ} (hm : 0 < m)
    (c : Σ n, Circuit Unbounded.extSignature n 1) (hd : c.2.depth ≤ d) :
    (compileToSymAnd_n d m c ▸
      (compileToSymAnd d m c).1.toSymAnd (compileToSymAnd d m c).2.eval) = c.2.toSymAnd m := by
  have haux : ∀ d' (hd' : d' = c.2.depth),
      (compileSymAndFixed_n d' m c ▸
        (compileSymAndFixed d' m c).1.toSymAnd (compileSymAndFixed d' m c).2.eval) =
        c.2.toSymAnd m := by
    rintro _ rfl
    exact compileSymAndFixed_eq_compile c.2.depth hm c
  exact haux (min c.2.depth d) (Nat.min_eq_left hd)

/-- **Williams's Lemma 4.1 for `Circuit.toSymAnd` on multi-tape Turing machines** ([Williams2014],
Lemma 4.1): for every fixed depth bound `d` and modulus `m`, `compileToSymAnd d m` computes an
encoding of `c.2.toSymAnd m` (for all `c` with `c.2.depth ≤ d`) in time and space
`O((|enc c| + 1) ^ C * 2 ^ (C * (⌊log₂ (c.1 + c.2.size)⌋ + 2) ^ (5 ^ (d * (m + 2)) + 1)))`. -/
theorem computableInO_compileToSymAnd (d m : ℕ) :
    ∃ C, ComputableInOWithOutput (compileToSymAnd d m) (Unbounded.encExtCircuit 1)
      (encProd encSymAndInstance encSymOutParam)
      (fun c => ((Unbounded.encExtCircuit 1 c).length + 1) ^ C *
        2 ^ (C * (Nat.log 2 (c.1 + c.2.size) + 2) ^ (5 ^ (d * (m + 2)) + 1)))
      (fun c => ((Unbounded.encExtCircuit 1 c).length + 1) ^ C *
        2 ^ (C * (Nat.log 2 (c.1 + c.2.size) + 2) ^ (5 ^ (d * (m + 2)) + 1))) := by
  induction d with
  | zero =>
    obtain ⟨C, hC⟩ := computableInO_compileSymAndFixed 0 m
    exact ⟨C, hC.of_enc_eq fun c => by simp [compileToSymAnd]⟩
  | succ d ih =>
    obtain ⟨C₁, h₁⟩ := ih
    obtain ⟨C₂, h₂⟩ := computableInO_compileSymAndFixed (d + 1) m
    obtain ⟨dc, _, hcondDeg⟩ :=
      (ComputableInPolyTime.unary_le'
        (Circuit.computableInPolyTime_circuitDepth (σ := Unbounded.extSignature)
          Unbounded.encExtOp 1)
        (ComputableInPolyTime.const d)).exists_degree
    have hite := hcondDeg.inO.ite h₁ h₂
    have heq : (fun c : Σ n, Circuit Unbounded.extSignature n 1 =>
        if decide (c.2.depth ≤ d) then compileToSymAnd d m c else compileSymAndFixed (d + 1) m c) =
        compileToSymAnd (d + 1) m := funext fun c => by
      simp only [compileToSymAnd]
      by_cases hd : c.2.depth ≤ d
      · simp only [hd, decide_true, ↓reduceIte, Nat.min_eq_left hd,
          Nat.min_eq_left (hd.trans (Nat.le_succ d))]
      · simp only [hd, decide_false, Bool.false_eq_true, ↓reduceIte,
          Nat.min_eq_right (show d + 1 ≤ c.2.depth by omega)]
    rw [heq] at hite
    let C := max (max C₁ C₂) dc
    have hbound (c : Σ n, Circuit Unbounded.extSignature n 1) :
        let E := (Unbounded.encExtCircuit 1 c).length + 1
        let L := Nat.log 2 (c.1 + c.2.size) + 2
        E ^ dc + (if decide (c.2.depth ≤ d) = true then
            E ^ C₁ * 2 ^ (C₁ * L ^ (5 ^ (d * (m + 2)) + 1))
          else E ^ C₂ * 2 ^ (C₂ * L ^ (5 ^ ((d + 1) * (m + 2)) + 1))) ≤
        4 * (E ^ C * 2 ^ (C * L ^ (5 ^ ((d + 1) * (m + 2)) + 1)) + 1) := by
      set E := (Unbounded.encExtCircuit 1 c).length + 1
      set L := Nat.log 2 (c.1 + c.2.size) + 2
      have hE1 : 1 ≤ E := Nat.succ_pos _
      have hL_le : L ^ (5 ^ (d * (m + 2)) + 1) ≤ L ^ (5 ^ ((d + 1) * (m + 2)) + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.add_le_add_right
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ d))) 1)
      have hTarget_dc : E ^ dc ≤ E ^ C * 2 ^ (C * L ^ (5 ^ ((d + 1) * (m + 2)) + 1)) :=
        (Nat.pow_le_pow_right hE1 (le_max_right _ _)).trans
          (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      have hmono (C' k' : ℕ) (hC' : C' ≤ C) (hk' : k' ≤ L ^ (5 ^ ((d + 1) * (m + 2)) + 1)) :
          E ^ C' * 2 ^ (C' * k') ≤ E ^ C * 2 ^ (C * L ^ (5 ^ ((d + 1) * (m + 2)) + 1)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hE1 hC')
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hC' hk'))
      have h1' := hmono C₁ _ ((le_max_left _ _).trans (le_max_left _ _)) hL_le
      have h2' := hmono C₂ _ ((le_max_right _ _).trans (le_max_left _ _)) le_rfl
      split_ifs <;> omega
    exact ⟨C, hite.mono 4 hbound hbound⟩

/-! ### 3. Multi-output seed-averaged sum compiler (`compileMultiSumFixed`) -/

section MultiSum

private theorem count_restrict {T ι : Type*} [DecidableEq ι] (C : SymAnd T)
    (ρ : T → Option ι) (x : ι → Bool) :
    (C.restrict ρ).count x = C.count fun t => (ρ t).elim false x := by
  let C' : SymAnd T := ⟨C.gates, fun z => decide (z = C.count fun t => (ρ t).elim false x)⟩
  exact of_decide_eq_true (by simpa only [C', SymAnd.eval, SymAnd.restrict, SymAnd.count,
    decide_true] using SymAnd.eval_restrict C' ρ x)

private theorem nestedMod_count_collapseRun {T : Type*} [Fintype T] [DecidableEq T]
    (C : SymAnd T) (Ls : List (ModPolyLayer T)) {B : ℕ} (mods : List ℕ)
    (hOut : ∀ (C' : SymAnd T) z,
      (SymAnd.collapseRun C' Ls B).out z = C'.out (SymOutParam.nestedMod mods z))
    (hLs : ∀ L ∈ Ls, L.p.Prime ∧ L.p ≤ B ∧ ∀ t, L.q t ∈ lowDegree ℤ T B)
    (hT : Fintype.card T + 1 ≤ 2 ^ B) (hf : C.fanIn ≤ B) (hs : C.size ≤ 2 ^ B)
    (v : T → Bool) :
    SymOutParam.nestedMod mods ((SymAnd.collapseRun C Ls B).count v) =
      C.count (ModPolyLayer.run Ls v) := by
  let C' : SymAnd T := ⟨C.gates, fun z => decide (z = C.count (ModPolyLayer.run Ls v))⟩
  have hev := SymAnd.eval_collapseRun C' Ls hLs hT hf hs v
  have hcount_eq : (SymAnd.collapseRun C' Ls B).count v = (SymAnd.collapseRun C Ls B).count v := by
    rw [SymAnd.count, SymAnd.count, collapseRun_gates_congr Ls B (A₁ := C') (A₂ := C) rfl]
  rw [SymAnd.eval, hOut C', hcount_eq] at hev
  exact of_decide_eq_true (by simpa only [C', SymAnd.eval, SymAnd.count, decide_true] using hev)

private theorem decodeCount_seedAvg_eq {F : Type*} [Fintype F] {w M W : ℕ}
    (hw : 1 ≤ w) (hcard : Fintype.card F = 2 ^ w)
    (G : F → Prop) [DecidablePred G] (f : F → ℕ)
    (hG : ∀ r, G r → f r = W) (hbound : ∀ r, f r ≤ M) (hWM : W ≤ M)
    (hbad : #{r : F | ¬ G r} * M < 2 ^ (w - 1)) :
    ((∑ r : F, f r) + 2 ^ (w - 1)) / 2 ^ w = W := by
  have h2w : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ', Nat.sub_add_cancel hw]
  have hsplit_card : #{r : F | G r} + #{r : F | ¬ G r} = 2 ^ w :=
    hcard ▸ card_univ (α := F) ▸ card_filter_add_card_filter_not G
  have hsplit_sum := (Finset.sum_filter_add_sum_filter_not univ G f).symm
  have hgood_sum : (∑ r ∈ univ.filter G, f r) = #{r : F | G r} * W := by
    rw [Finset.sum_congr rfl fun r hr => hG r (Finset.mem_filter.1 hr).2, Finset.sum_const,
      smul_eq_mul]
  have hbad_sum : (∑ r ∈ univ.filter fun r => ¬ G r, f r) ≤ #{r : F | ¬ G r} * M :=
    (Finset.sum_le_sum fun r _ => hbound r).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
  have hbadW : #{r : F | ¬ G r} * W ≤ #{r : F | ¬ G r} * M := Nat.mul_le_mul_left _ hWM
  refine Nat.div_eq_of_lt_le ?_ ?_
  · rw [mul_comm, hsplit_sum, hgood_sum, ← hsplit_card, Nat.add_mul]
    omega
  · rw [hsplit_sum, hgood_sum, Nat.succ_mul, mul_comm W]
    have : #{r : F | G r} * W ≤ 2 ^ w * W := Nat.mul_le_mul_right W (by omega)
    omega

private def multiSeedLog (c : MultiOutACC0) : ℕ :=
  Nat.log 2 (c.numInputs + c.circuit.size) + Nat.log 2 (c.numOutputs + 1) + 3

private theorem multiSeedLog_eq (c : MultiOutACC0) :
    multiSeedLog c = Nat.log 2 (c.numInputs + c.circuit.size) + Nat.log 2 (c.numOutputs + 1) + 3 :=
  rfl

private theorem computableInPolyTime_multiView :
    ComputableInPolyTime
      (fun c : MultiOutACC0 => (c.numInputs, (c.numOutputs, c.circuit.code)))
      encMultiOutACC0
      (encProd encUnary (encProd encUnary (Circuit.encCode Unbounded.encExtOp))) :=
  ComputableInPolyTime.of_enc_eq (f := id) (encMid := encMultiOutACC0)
    (ComputableInPolyTime.id' (encIn := encMultiOutACC0)) fun c => (encMultiOutACC0_apply c).symm

private def compileMultiWithBudget (d m : ℕ) (p : MultiOutACC0 × ℕ) :
    SymAndInstance × SymCountParam :=
  let ℓ := Nat.log 2 (p.1.numInputs + p.1.circuit.code.1.length) +
    Nat.log 2 (p.1.numOutputs + 1) + 3
  let res := compileCircuit d m p.1.numInputs p.1.circuit.code.1 p.1.circuit.code.2 ℓ p.2
  (res.1, ⟨2 * ℓ + 2, res.2⟩)

private theorem computableInPolyTime_compileMultiWithBudget (d m : ℕ) :
    ComputableInPolyTime (compileMultiWithBudget d m)
      (encProd encMultiOutACC0 encUnary) (encProd encSymAndInstance encSymCountParam) := by
  open ComputableInPolyTime in
  unfold compileMultiWithBudget
  have hv := computableInPolyTime_multiView.comp (fst encMultiOutACC0 encUnary)
  have hmg := (fst _ _).comp hv.snd'.snd'
  have hℓ := unary_add'
    (unary_add' (unary_log_two.comp (unary_add' hv.fst' ((length_list _).comp hmg)))
      (unary_log_two.comp (unary_add' hv.snd'.fst' (const 1)))) (const 3)
  have hres := computableInPolyTime_compileCircuit d m hv.fst' hmg ((snd _ _).comp hv.snd'.snd')
    hℓ (snd _ _)
  exact (hres.fst'.prod (encSymCountParam_mk_polyTime
    (unary_add' (unary_mul' (const 2) hℓ) (const 2)) hres.snd')).of_enc_eq fun _ => rfl

/-- **Seed-averaged Beigel–Tarui multi-output sum compiler**: compiles any depth-`≤ d` multi-output
`AC⁰[m]` circuit `c : MultiOutACC0` into `(S : SymAndInstance, p : SymCountParam)` with
`S.n = c.numInputs` such that `p.decodeCount ((S.toSymAnd (fun _ => false)).count x) =
c.sumEval m x` for every input `x : BitString c.numInputs`. -/
def compileMultiSumFixed (d m : ℕ) (c : MultiOutACC0) : SymAndInstance × SymCountParam :=
  compileMultiWithBudget d m (c, 2 ^ budgetExpOf d m (multiSeedLog c))

private theorem multiSeedLog_lt (c : MultiOutACC0) :
    c.numInputs + c.circuit.size < 2 ^ multiSeedLog c :=
  (Nat.lt_pow_succ_log_self one_lt_two _).trans_le
    (Nat.pow_le_pow_right (by decide) ((Nat.add_le_add_left (by decide : 1 ≤ 3) _).trans
      (Nat.add_le_add_right (Nat.le_add_right _ _) 3)))

private theorem size_topMulti_le_baseBound (m : ℕ) (c : MultiOutACC0) :
    (topMulti (m := m) (multiSeedLog c) c.circuit.outputs).size ≤
      2 ^ baseBound m (multiSeedLog c) := by
  have hb := baseBound_ge m (multiSeedLog c)
  have hM : c.numOutputs < 2 ^ multiSeedLog c :=
    (Nat.lt_succ_self _).trans ((Nat.lt_pow_succ_log_self one_lt_two _).trans_le
      (Nat.pow_le_pow_right (by decide) ((Nat.add_le_add_left (by decide : 1 ≤ 3) _).trans
        (Nat.add_le_add_right (Nat.le_add_left _ _) 3))))
  rw [size_topMulti, BinaryField.card (by omega)]
  exact ((Nat.mul_le_mul_left _ hM.le).trans_eq (pow_add 2 _ _).symm).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

/-- Explicit shape, size, and AND-gate fan-in bounds on the output of `compileMultiSumFixed d m c`.
-/
theorem compileMultiSumFixed_bounds (d : ℕ) {m : ℕ} (hm : 0 < m) (c : MultiOutACC0) :
    let ℓ := Nat.log 2 (c.numInputs + c.circuit.size) + Nat.log 2 (c.numOutputs + 1) + 3
    let B₀ := 3 * ((m + 1) ^ 2 + ℓ + 1)
    let res := compileMultiSumFixed d m c
    res.1.n = c.numInputs ∧
    (∀ g ∈ res.1.gates, g.length = c.numInputs) ∧
    res.1.gates.length ≤ 2 ^ (2 * B₀) ^ 5 ^ (d * (m + 2)) ∧
    (∀ g ∈ res.1.gates, #(gateSet c.numInputs g) ≤ (2 * B₀) ^ 5 ^ (d * (m + 2))) ∧
    res.2.seedBits = 2 * ℓ + 2 ∧
    res.2.mods.length ≤ d * (m + 2) ∧
    ∀ M ∈ res.2.mods, M ≤ 2 ^ ((B₀ + 2) * (2 * B₀) ^ 5 ^ (d * (m + 2))) := by
  obtain ⟨hn, hlen, -, hcard, hfan, -, hModsLen, hMods⟩ :=
    compileCircuit_spec d hm c.circuit (multiSeedLog_lt c) (size_topMulti_le_baseBound m c)
      (U := 2 ^ budgetExpOf d m (multiSeedLog c)) le_rfl
  dsimp only [compileMultiSumFixed, compileMultiWithBudget]
  rw [Circuit.length_code_fst c.circuit]
  exact ⟨hn, hlen, hcard, hfan, rfl, hModsLen, hMods⟩

/-- **Exactness of `compileMultiSumFixed`**: for `m > 0` and any `c : MultiOutACC0` of depth at
most `d`, decoding the satisfied-AND count of `(compileMultiSumFixed d m c).1` with
`(compileMultiSumFixed d m c).2` recovers the exact integer output sum `c.sumEval m x` at every
input `x : BitString c.numInputs`. -/
theorem decodeCount_compileMultiSumFixed (d : ℕ) {m : ℕ} (hm : 0 < m) (c : MultiOutACC0)
    (hd : c.circuit.depth ≤ d) (x : BitString c.numInputs) :
    (compileMultiSumFixed d m c).2.decodeCount
      (((compileMultiSumFixed d m c).1.toSymAnd (fun _ => false)).count
        ((compileMultiSumFixed_bounds d hm c).1.symm ▸ x)) =
      c.sumEval m x := by
  let ℓ := multiSeedLog c
  obtain ⟨_, _, _, -, -, hOut, -, -⟩ := compileCircuit_spec d hm c.circuit (multiSeedLog_lt c)
    (size_topMulti_le_baseBound m c) (U := 2 ^ budgetExpOf d m ℓ) le_rfl
  obtain ⟨hLs, hT⟩ := towerS_lift_bounds_core c.circuit.program d hm (multiSeedLog_lt c)
  have hf : (topMulti (m := m) ℓ c.circuit.outputs).fanIn ≤ baseBound m ℓ :=
    (fanIn_topMulti_le _ _).trans (Nat.le_trans (by omega) (baseBound_ge m ℓ))
  rw [SymCountParam.decodeCount,
    count_toSymAnd_cast _ _ (compileMultiSumFixed_bounds d hm c).1 _ (by
      dsimp only [compileMultiSumFixed, compileMultiWithBudget]
      rwa [Circuit.length_code_fst c.circuit, ← multiSeedLog_eq])]
  dsimp only [compileMultiSumFixed, compileMultiWithBudget]
  rw [Circuit.length_code_fst c.circuit, ← multiSeedLog_eq, count_restrict,
    nestedMod_count_collapseRun _ _ _ hOut hLs hT hf (size_topMulti_le_baseBound m c) _,
    count_topMulti]
  refine decodeCount_seedAvg_eq (hw := by omega) (hcard := BinaryField.card (by omega))
    (G := fun r : Seed ℓ => Good c.circuit.program m x r)
    (f := fun r : Seed ℓ => ∑ j : Fin c.numOutputs,
      (ModPolyLayer.run ((towerS c.circuit.program m ℓ d).map SLayer.lift)
        (fun t => (slotInput t).elim false x) (r, Sum.inl (c.circuit.outputs j))).toNat)
    (W := c.sumEval m x) (M := c.numOutputs)
    (fun r hr => Finset.sum_congr rfl fun j _ => congrArg Bool.toNat <| by
      rw [SLayer.run_lift]
      simp only [slotInput_elim]
      exact wiresOK_run_towerS c.circuit.program hm x hr d _
        ((c.circuit.outputDepths_le_depth j).trans hd))
    (fun _ => (Finset.sum_le_sum fun _ _ => Bool.toNat_le _).trans_eq (by simp))
    ((Finset.sum_le_sum fun _ _ => Bool.toNat_le _).trans_eq (by simp)) ?_
  have hA : (c.numInputs + c.circuit.size) ^ 2 <
      (2 ^ (Nat.log 2 (c.numInputs + c.circuit.size) + 1)) ^ 2 :=
    Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self one_lt_two _) two_ne_zero
  have hB : c.numOutputs < (2 ^ (Nat.log 2 (c.numOutputs + 1) + 1)) ^ 2 :=
    (Nat.lt_succ_self _).trans <|
      (Nat.lt_pow_succ_log_self one_lt_two _).trans_le (Nat.le_self_pow two_ne_zero _)
  have hbad : #{r : Seed ℓ | ¬ Good c.circuit.program m x r} ≤
      2 * (c.numInputs + c.circuit.size) ^ 2 :=
    (card_not_good_le (ℓ := ℓ) c.circuit.program m x).trans <| by
      rw [sq, ← Nat.mul_left_comm]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have h2ℓ : 2 * ℓ + 2 - 1 = 3 + (Nat.log 2 (c.numInputs + c.circuit.size) + 1) * 2 +
      (Nat.log 2 (c.numOutputs + 1) + 1) * 2 := by
    dsimp only [ℓ, multiSeedLog]
    omega
  rw [h2ℓ, pow_add, pow_add, pow_mul, pow_mul]
  exact ((Nat.mul_le_mul_right _ hbad).trans_lt (Nat.mul_lt_mul_of_le_of_lt
    (Nat.mul_le_mul_left 2 hA.le) hB
    (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.two_pow_pos _))))).trans_le
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

/-- **Multi-output Beigel–Tarui sum compilation on native `MultiTapeTM`**: for every fixed depth
`d` and modulus `m`, `compileMultiSumFixed d m` runs in time and space
`O((|enc c| + 1) ^ C₀ * 2 ^ (C₀ * (⌊log₂(n + M + g + 2)⌋ + 2) ^ (5 ^ (d * (m + 2)) + 1)))`. -/
theorem computableInO_compileMultiSumFixed (d m : ℕ) :
    ∃ C₀ : ℕ, ComputableInOWithOutput (compileMultiSumFixed d m) encMultiOutACC0
      (encProd encSymAndInstance encSymCountParam)
      (fun c => ((encMultiOutACC0 c).length + 1) ^ C₀ *
        2 ^ (C₀ * (Nat.log 2 (c.numInputs + c.numOutputs + c.circuit.size + 2) + 2) ^
          (5 ^ (d * (m + 2)) + 1)))
      (fun c => ((encMultiOutACC0 c).length + 1) ^ C₀ *
        2 ^ (C₀ * (Nat.log 2 (c.numInputs + c.numOutputs + c.circuit.size + 2) + 2) ^
          (5 ^ (d * (m + 2)) + 1))) := by
  open ComputableInPolyTime in
  have hv := computableInPolyTime_multiView
  have hℓ : ComputableInPolyTime multiSeedLog encMultiOutACC0 encUnary :=
    unary_add' (unary_add' (unary_log_two.comp (unary_add' hv.fst'
      (((length_list _).comp ((fst _ _).comp hv.snd'.snd')).of_enc_eq fun c =>
        congrArg encUnary (Circuit.length_code_fst c.circuit).symm)))
      (unary_log_two.comp (unary_add' hv.snd'.fst' (const 1)))) (const 3)
  exact computableInO_compileFixed_core (K := 5 ^ (d * (m + 2)))
    (A := (12 * ((m + 1) ^ 2 + 4)) ^ (5 ^ (d * (m + 2)) + 1))
    (computableInPolyTime_budgetExpOf d m hℓ)
    (computableInPolyTime_compileMultiWithBudget d m) (fun _ => four_le_budgetExpOf d m _)
    fun c => budgetExpOf_le_of_mul_le <| by
      set L := Nat.log 2 (c.numInputs + c.numOutputs + c.circuit.size + 2) + 2
      have hlog1 : Nat.log 2 (c.numInputs + c.circuit.size) ≤ L - 2 := Nat.log_mono_right (by omega)
      have hlog2 : Nat.log 2 (c.numOutputs + 1) ≤ L - 2 := Nat.log_mono_right (by omega)
      have h1 : (m + 1) ^ 2 ≤ (m + 1) ^ 2 * L :=
        Nat.le_mul_of_pos_right _ (Nat.add_pos_right _ (by decide))
      have hℓ_le : multiSeedLog c + 1 ≤ 2 * L := by dsimp only [multiSeedLog]; omega
      simp only [baseBound_eq, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
      omega

end MultiSum

end Cslib.Circuits.Boolean.SymAnd
