/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.PolyLength
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Circuit.Boolean.BarringtonAperiodic.Monoids
public import CslibFrontier.Computability.Circuit.Boolean.BarringtonAperiodic.Green
public import CslibFrontier.Computability.Circuit.Boolean.BarringtonAperiodic.Forward
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Computability.Circuit.Boolean.ACC0
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Tactic.CircuitBound
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Barrington–Thérien characterization of `AC⁰` and solvable-monoid `ACC⁰` inclusion

This module formalizes the **Barrington–Thérien (1988)** algebraic characterization of nonuniform
`AC⁰` by finite aperiodic (group-free) monoids, together with the forward finite solvable-monoid
inclusion `ACC⁰ ⊆ ⋃_{M solvable} PolyLength Bool M` (only the `⊆` direction of the solvable-monoid
/ `ACC⁰` characterization is proved here; the converse `PolyLength Bool M ⊆ ACC⁰` for finite
solvable monoids `M` remains open) and the resulting unconditional lower bounds against all finite
aperiodic monoid programs [BarringtonTherien1988].

The development is split across three focused submodules re-exported here:
`BarringtonAperiodic.Monoids` (solvable monoids, separation witnesses, and reset-wreath monoid
families), `BarringtonAperiodic.Green` (finite semigroup Green's ideal lemmas and trivial
`H`-classes), and `BarringtonAperiodic.Forward` (ideal-stratified one-hot `AC⁰` compilation of
aperiodic monoid programs). This barrel defines the headline theorems, the converse `AC⁰` and
`AC⁰[q]`/`ACC⁰` reset-wreath compilers, and the unconditional lower bounds.

## Main definitions

* `Cslib.BranchingPrograms.LocalMonoid`,
  `Cslib.BranchingPrograms.IsSolvableMonoid`: local submonoids and solvable monoids (reusing
  `Cslib.IsAperiodicMonoid` from `CslibFrontier.Foundations.Algebra.AperiodicMonoid`).
* `Cslib.BranchingPrograms.BoolAnd`, `Cslib.BranchingPrograms.ShiftReset`,
  `Cslib.BranchingPrograms.ResetWreath`, `Cslib.BranchingPrograms.AperiodicResetMonoid`,
  `Cslib.BranchingPrograms.SolvableResetMonoid`: inductive finite monoid constructions.

## Main results

* `Cslib.BranchingPrograms.green_left_eq_of_ideal_eq_and_dvd`,
  `Cslib.BranchingPrograms.green_right_eq_of_ideal_eq_and_dvd`,
  `Cslib.BranchingPrograms.hClass_subsingleton_of_isAperiodic`: Green's ideal lemmas and trivial
  `H`-classes for finite aperiodic monoids.
* `Cslib.Circuits.Boolean.exists_ac0_circuit_of_aperiodic_monoidProgram`,
  `Cslib.Circuits.Boolean.polyLength_aperiodic_subset_AC0`: `PolyLength Bool M ⊆ AC0` for every
  finite aperiodic monoid `M`.
* `Cslib.Circuits.Boolean.exists_aperiodic_monoidProgram_of_ac0_circuit`,
  `Cslib.Circuits.Boolean.mem_AC0_iff_exists_aperiodic_monoid`,
  `Cslib.Circuits.Boolean.AC0_eq_iUnion_polyLength_aperiodic`: exact Barrington–Thérien
  characterization `AC⁰ = ⋃_{M aperiodic} PolyLength Bool M`.
* `Cslib.Circuits.Boolean.exists_solvable_monoidProgram_of_ac0Mod_circuit`,
  `Cslib.Circuits.Boolean.exists_solvableMonoid_polyLength_of_mem_AC0Mod`,
  `Cslib.Circuits.Boolean.exists_solvableMonoid_polyLength_of_mem_ACC0`,
  `Cslib.Circuits.Boolean.ACC0_subset_iUnion_polyLength_solvable`: forward solvable-monoid
  inclusion for `AC⁰[q]` and `ACC⁰` (converse `PolyLength Bool M ⊆ ACC⁰` remains open).
* `Cslib.Circuits.Boolean.parity_notMem_polyLength_of_isAperiodic`,
  `Cslib.Circuits.Boolean.majority_notMem_polyLength_of_isAperiodic`,
  `Cslib.Circuits.Boolean.exists_mem_P_notMem_polyLength_of_isAperiodic`: unconditional lower
  bounds against all finite aperiodic monoid programs.

## References

* [D. A. Mix Barrington, D. Thérien, *Finite monoids and the fine structure of NC¹*,
  JACM 35(4):941–952, 1988][BarringtonTherien1988]
* [M. Furst, J. B. Saxe, M. Sipser, *Parity, circuits, and the polynomial-time hierarchy*,
  Math. Systems Theory 17(1):13–27, 1984][FurstSaxeSipser1984]
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*, STOC 1986,
  pp. 6–20][Hastad1986]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.BranchingPrograms Cslib.Complexity Turing.MultiTapeTM Finset Function

/-! ### 1. Forward Barrington–Thérien (`PolyLength Bool M ⊆ AC⁰`) -/

/-- **Barrington–Thérien forward simulation (`PolyLength(Aperiodic) ⊆ AC⁰`)**
[BarringtonTherien1988]: every program `P` of length `L` over a finite
aperiodic monoid `M` deciding a Boolean function `f` is computed by an unbounded fan-in Boolean
circuit of depth at most `6 * Nat.card M` and size at most `5 * (Nat.card M + 1) ^ 3 * (L + 1) ^ 3`
(proved directly via ideal-stratified prefix contraction rather than Krohn–Rhodes decomposition).
-/
theorem exists_ac0_circuit_of_aperiodic_monoidProgram {M : Type*} [Monoid M] [Finite M]
    (hM : IsAperiodicMonoid M) {n : ℕ} (P : MonoidProgram (Fin n) Bool M) (S : Set M)
    {f : BooleanFunction n} (hf : P.Decides S f) :
    ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single f) ∧
      C.depth ≤ 6 * Nat.card M ∧
      C.size ≤ 5 * (Nat.card M + 1) ^ 3 * (P.toList.length + 1) ^ 3 := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  rw [Nat.card_eq_fintype_card]
  have hcM_pos : 1 ≤ Fintype.card M := Fintype.card_pos
  let eM : M ≃ Fin (Fintype.card M) := Fintype.equivFin M
  obtain ⟨oneHot, hEval, hDepth, hSize⟩ :=
    exists_oneHot_circuit_of_aperiodic_monoidProgram hM P eM
  let accFin : Finset M := Finset.univ.filter fun m => m ∈ S
  let finalOr : Circuit Unbounded.signature (Fintype.card M) 1 :=
    Circuit.oneGate (σ := Unbounded.signature) (.or #accFin) fun k =>
      eM (accFin.equivFin.symm k).val
  refine ⟨finalOr.comp oneHot, fun x => funext fun o => ?_, ?_, ?_⟩
  · rw [Subsingleton.elim o 0, single_apply, Circuit.eval_comp, Circuit.eval_oneGate,
      Unbounded.interpretation_or, Bool.eq_iff_iff, decide_eq_true_iff, hf x]
    refine ⟨fun ⟨k, hk⟩ => ?_, fun hmem =>
      ⟨accFin.equivFin ⟨P.eval x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem⟩⟩,
        by simp [hEval x]⟩⟩
    rw [hEval x, decide_eq_true_iff] at hk
    exact hk ▸ (Finset.mem_filter.1 (accFin.equivFin.symm k).property).2
  · circuit_bound [finalOr]
  · rw [Circuit.size_comp, show finalOr.size = 1 from rfl]
    omega

/-- **Barrington–Thérien forward inclusion**: every language decided by polynomial-length programs
over a finite aperiodic monoid belongs to `AC⁰` [BarringtonTherien1988]. -/
theorem polyLength_aperiodic_subset_AC0 {M : Type*} [Monoid M] [Finite M]
    (hM : IsAperiodicMonoid M) : PolyLength Bool M ⊆ AC0 := by
  rintro L ⟨s, hs, hP⟩
  refine ConstDepth.mem_iff.2 ⟨6 * Nat.card M,
    fun n => 5 * (Nat.card M + 1) ^ 3 * (s n + 1) ^ 3, by fun_prop, fun n => ?_⟩
  obtain ⟨P, S, hPS, hlen⟩ := hP n
  obtain ⟨C, hCc, hCd, hCs⟩ := exists_ac0_circuit_of_aperiodic_monoidProgram hM P S hPS
  exact ⟨C, hCc, hCd,
    hCs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) 3))⟩

/-! ### 2. Converse Barrington–Thérien (`AC⁰`, `AC⁰[q]`, `ACC⁰`) and separations -/

section ConverseAndSeparations

private abbrev HasWireProg {σ : Signature} (I : Interpretation σ Bool) (M : Type) [Monoid M]
    {n g : ℕ} (p : Program σ n g) (d : ℕ) (w : Wire n g) : Prop :=
  ∃ (P : MonoidProgram (Fin n) Bool M) (S : Set M),
    P.Decides S (fun x => p.trace I x w) ∧ P.toList.length ≤ (n + g + 2) ^ (d + 1)

/-- Shared `ResetWreath` block builder: extracts deduplicated child programs on `ws = image wires`,
concatenates `(Pu u).map embed * const (readReset (fn u))` with length `≤ (n + g + 2) ^ (d + 2)`,
and reduces `Decides` to the ordered list product in `N`. -/
private theorem exists_resetWreath_of_children {σ : Signature} {I : Interpretation σ Bool}
    {N M : Type} [Monoid N] [Monoid M] {n g d m : ℕ} (p : Program σ n g) (i₀ : Fin n)
    (wires : Fin m → Wire n g) (hchild : ∀ a, p.wireDepths (wires a) ≤ d)
    (ih : ∀ u : Wire n g, p.wireDepths u ≤ d → HasWireProg I M p d u)
    (fn : Wire n g → Set M → M → N) (P : N → Prop) (f : BitString n → Bool)
    (hdec : ∀ (Pu : {u // u ∈ Finset.univ.image wires} → MonoidProgram (Fin n) Bool M)
      (Su : {u // u ∈ Finset.univ.image wires} → Set M),
      (∀ u, (Pu u).Decides (Su u) (fun x => p.trace I x u.val)) →
      ∀ x, f x = true ↔ P (((Finset.univ.image wires).attach.toList.map fun u =>
        fn u.val (Su u) ((Pu u).eval x)).prod)) :
    ∃ (Q : MonoidProgram (Fin n) Bool (ResetWreath N M)) (S : Set (ResetWreath N M)),
      Q.Decides S f ∧ Q.toList.length ≤ (n + g + 2) ^ (d + 2) := by
  classical
  let ws : Finset (Wire n g) := Finset.univ.image wires
  have hws_dep : ∀ u ∈ ws, p.wireDepths u ≤ d := fun u hu => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hu
    exact hchild a
  choose Pu Su hPu hlenu using fun u : ws => ih u.val (hws_dep u.val u.property)
  let items := ws.attach.toList.map fun u => (Pu u, fn u.val (Su u))
  let Q : MonoidProgram (Fin n) Bool (ResetWreath N M) :=
    (items.map fun r =>
      r.1.map ResetWreath.embed *
        FreeMonoid.of (Instruction.const i₀ (ResetWreath.readReset r.2))).prod
  refine ⟨Q, {e | P (e.update 1)}, fun x => ?_, ?_⟩
  · change f x = true ↔ P ((Q.eval x).update 1)
    rw [(ResetWreath.eval_prod_embed_readReset (N := N) i₀ items x).1, hdec Pu Su hPu x]
    simp only [items, List.map_map, Function.comp_def]
    rfl
  · rw [FreeMonoid.toList_prod, List.length_flatten, List.map_map, List.map_map]
    dsimp only [Function.comp_def]
    have hws_card : #ws ≤ n + g := (Finset.card_le_univ ws).trans_eq (by simp only [Wire.card])
    have hle_sum :
        (items.map fun r =>
          (r.1.map ResetWreath.embed *
            FreeMonoid.of (Instruction.const i₀ (ResetWreath.readReset r.2))).toList.length).sum ≤
          #ws * ((n + g + 2) ^ (d + 1) + 1) := by
      calc _ ≤ (items.map fun _ => (n + g + 2) ^ (d + 1) + 1).sum :=
            List.sum_le_sum fun r hr => by
              obtain ⟨u, -, rfl⟩ := List.mem_map.1 hr
              simp only [FreeMonoid.toList_mul, List.length_append, MonoidProgram.length_map,
                FreeMonoid.toList_of, List.length_singleton]
              exact Nat.add_le_add_right (hlenu u) 1
        _ = #ws * ((n + g + 2) ^ (d + 1) + 1) := by
            rw [List.map_const', List.sum_replicate, smul_eq_mul]
            simp [items]
    have hpow_ge : n + g + 2 ≤ (n + g + 2) ^ (d + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero d) (n + g + 2)
    rw [pow_succ']
    nlinarith

/-- Unified `ResetWreath` step compiling an `AND` (`isAnd = true`) or `OR` (`isAnd = false`) gate
into any outer accumulator `N` equipped with a `BoolAnd` retraction `(π, ιN)`. -/
private theorem exists_resetWreath_boolAnd_of_children {σ : Signature} {I : Interpretation σ Bool}
    {N M : Type} [Monoid N] [Monoid M] {n g d m : ℕ} (p : Program σ n g) (i₀ : Fin n)
    (π : N →* BoolAnd) (ιN : BoolAnd → N) (hπι : ∀ b, π (ιN b) = b)
    (wires : Fin m → Wire n g) (hchild : ∀ a, p.wireDepths (wires a) ≤ d)
    (ih : ∀ u : Wire n g, p.wireDepths u ≤ d → HasWireProg I M p d u) (isAnd : Bool) :
    ∃ (Q : MonoidProgram (Fin n) Bool (ResetWreath N M)) (S : Set (ResetWreath N M)),
      Q.Decides S (fun x =>
        if isAnd then decide (∀ a : Fin m, p.trace I x (wires a) = true)
        else decide (∃ a : Fin m, p.trace I x (wires a) = true)) ∧
      Q.toList.length ≤ (n + g + 2) ^ (d + 2) := by
  classical
  refine exists_resetWreath_of_children p i₀ wires hchild ih
    (fun _ S s => ιN ⟨if isAnd then decide (s ∈ S) else decide (s ∉ S)⟩)
    (fun z => π z = ⟨isAnd⟩) _ fun Pu Su hPu x => ?_
  have hmem : ∀ (Q : Wire n g → Prop),
      (∀ u : Finset.univ.image wires, Q u.val) ↔ ∀ a : Fin m, Q (wires a) := fun Q =>
    ⟨fun h a => h ⟨wires a, Finset.mem_image_of_mem wires (Finset.mem_univ a)⟩,
      fun h u => by
        obtain ⟨a, -, ha⟩ := Finset.mem_image.1 u.property
        exact ha ▸ h a⟩
  rw [map_list_prod, List.map_map, BoolAnd.ext_iff]
  cases isAnd
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, Bool.eq_false_iff, ne_eq,
      BoolAnd.list_prod_val_eq_true, List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, Function.comp_apply, hπι, ← hPu _ x,
      hmem fun w => p.trace I x w ≠ true]
    push Not
    rfl
  · simp only [↓reduceIte, decide_eq_true_eq, BoolAnd.list_prod_val_eq_true, List.mem_map,
      Finset.mem_toList, Finset.mem_attach, true_and, forall_exists_index, forall_apply_eq_imp_iff,
      Function.comp_apply, hπι, ← hPu _ x, hmem fun w => p.trace I x w = true]

private theorem exists_boolAnd_program_of_wire_zero {σ : Signature} {I : Interpretation σ Bool}
    {n g : ℕ} (p : Program σ n g) (w : Wire n g) (hw : p.wireDepths w ≤ 0) :
    HasWireProg I BoolAnd p 0 w := by
  cases w with
  | input i =>
    refine ⟨FreeMonoid.of (Instruction.cond i ⟨true⟩ ⟨false⟩), {⟨true⟩}, fun x => ?_, by simp⟩
    change x i = true ↔
      (bif x i then (⟨true⟩ : BoolAnd) else ⟨false⟩) ∈ ({⟨true⟩} : Set BoolAnd)
    cases x i <;> simp [BoolAnd.ext_iff]
  | gate k =>
    have hpos : 0 < p.depths k := p.depths_pos k
    rw [← Program.wireDepthsWith_one, Program.wireDepthsWith_gateWire, Program.depthsWith_one] at hw
    omega

private theorem exists_resetWreath_program_of_wire_step
    {σ : Signature} {I : Interpretation σ Bool} {N M : Type} [Monoid N] [Monoid M]
    {n g d : ℕ} (p : Program σ n g)
    (ih : ∀ u : Wire n g, p.wireDepths u ≤ d → HasWireProg I M p d u)
    (hgate : ∀ (k : Fin g) (line : Line σ n g), line = p.lines k →
      (∀ a : Fin (σ.Arity line.op), p.wireDepths (line.wires a) ≤ d) →
      (∀ x : BitString n,
        p.trace I x (.gate k) = I line.op (fun a => p.trace I x (line.wires a))) →
      HasWireProg I (ResetWreath N M) p (d + 1) (.gate k))
    (w : Wire n g) (hw : p.wireDepths w ≤ d + 1) :
    HasWireProg I (ResetWreath N M) p (d + 1) w := by
  by_cases hle : p.wireDepths w ≤ d
  · obtain ⟨P, S, hPS, hlen⟩ := ih w hle
    exact ⟨P.map ResetWreath.embed, ResetWreath.embed '' S, hPS.map ResetWreath.embed_injective, by
      rw [MonoidProgram.length_map]
      exact hlen.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))⟩
  · cases w with
    | input i =>
      rw [← Program.wireDepthsWith_one, Program.wireDepthsWith_input] at hle
      exact absurd (Nat.zero_le d) hle
    | gate k =>
      refine hgate k (p.lines k) rfl (fun a => ?_) (fun x => ?_)
      · have hlt := p.wireDepths_lines_lt k a
        rw [← Program.wireDepthsWith_one, Program.wireDepthsWith_gateWire,
          Program.depthsWith_one] at hw
        omega
      · change p.eval I x k = _
        rw [← p.lines_eval I x k]
        rfl

/-- Unified compilation of any `Unbounded.Op` gate (`not`, `and`, `or`) into `ResetWreath N M`,
shared by both the `AC⁰` and `AC⁰[q]` converse compilers. -/
private theorem exists_resetWreath_acOp_of_children
    {σ : Signature} {I : Interpretation σ Bool} {N M : Type} [Monoid N] [Monoid M]
    {n g d : ℕ} (p : Program σ n g) (i₀ : Fin n)
    (proj : N →* BoolAnd) (lift : BoolAnd → N) (hproj : ∀ b, proj (lift b) = b)
    (ih : ∀ u : Wire n g, p.wireDepths u ≤ d → HasWireProg I M p d u) (op0 : Unbounded.Op) :
    ∀ (wires : Fin op0.arity → Wire n g),
      (∀ a, p.wireDepths (wires a) ≤ d) →
      ∀ {f : BitString n → Bool},
      (∀ x, f x = Unbounded.interpretation op0 (fun a => p.trace I x (wires a))) →
      ∃ (P : MonoidProgram (Fin n) Bool (ResetWreath N M)) (S : Set (ResetWreath N M)),
        P.Decides S f ∧ P.toList.length ≤ (n + g + 2) ^ (d + 2) := by
  cases op0 with
  | not =>
    intro wires hchild f hsem
    obtain ⟨P₀, S₀, hP₀, hlen₀⟩ := ih (wires 0) (hchild 0)
    refine ⟨P₀.map ResetWreath.embed, (ResetWreath.embed '' S₀)ᶜ, fun x => ?_, ?_⟩
    · rw [hsem x, Unbounded.interpretation_not, Set.mem_compl_iff,
        ← (hP₀.map (ResetWreath.embed_injective (N := N))) x]
      dsimp only
      cases p.trace I x (wires 0) <;> decide
    · rw [MonoidProgram.length_map]
      exact hlen₀.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  | and m =>
    intro wires hchild f hsem
    obtain ⟨Q, S, hQ, hlen⟩ :=
      exists_resetWreath_boolAnd_of_children p i₀ proj lift hproj wires hchild ih true
    exact ⟨Q, S, fun x => by
      simpa only [hsem x, Unbounded.interpretation_and, ↓reduceIte] using hQ x, hlen⟩
  | or m =>
    intro wires hchild f hsem
    obtain ⟨Q, S, hQ, hlen⟩ :=
      exists_resetWreath_boolAnd_of_children p i₀ proj lift hproj wires hchild ih false
    exact ⟨Q, S, fun x => by
      simpa only [hsem x, Unbounded.interpretation_or, Bool.false_eq_true, ↓reduceIte] using hQ x,
      hlen⟩

private theorem exists_monoidProgram_of_circuit_of_wire
    {σ : Signature} {I : Interpretation σ Bool} {M : Type} [Monoid M] {d n : ℕ}
    (C : Circuit σ n 1) (hd : C.depth ≤ d)
    (hwire : 0 < n → ∀ w : Wire n C.size, C.program.wireDepths w ≤ d →
      HasWireProg I M C.program d w) :
    ∃ (P : MonoidProgram (Fin n) Bool M) (S : Set M),
      P.Decides S (fun x => C.eval I x 0) ∧
      P.toList.length ≤ (n + C.size + 2) ^ (d + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, _, MonoidProgram.decides_one _, Nat.zero_le _⟩
  · have hdep : C.program.wireDepths (C.outputs 0) ≤ d := by
      have h := C.wireDepthsWith_outputs_le_depthWith 1 0
      rw [Program.wireDepthsWith_one, Circuit.depthWith_one] at h
      exact h.trans hd
    exact hwire hn (C.outputs 0) hdep

private theorem mem_polyLength_of_constDepth {σ : Signature} {I : Interpretation σ Bool}
    {M : ℕ → Type} [∀ d, Monoid (M d)] {L : Language Bool}
    (hcompile : ∀ {d n : ℕ} (C : Circuit σ n 1), C.depth ≤ d →
      ∃ (P : MonoidProgram (Fin n) Bool (M d)) (S : Set (M d)),
        P.Decides S (fun x => C.eval I x 0) ∧ P.toList.length ≤ (n + C.size + 2) ^ (d + 1))
    (hL : L ∈ ConstDepth I) : ∃ d, L ∈ PolyLength Bool (M d) := by
  obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 hL
  refine ⟨d, fun n => (n + s n + 2) ^ (d + 1), by fun_prop, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  obtain ⟨P, S, hPS, hlen⟩ := hcompile C hCd
  refine ⟨P, S, fun x => ?_, hlen.trans (Nat.pow_le_pow_left (by omega) (d + 1))⟩
  have hx := congrFun (hCc x) 0
  simp only [single_apply] at hx
  rw [← hx]
  exact hPS x

/-- **Barrington–Thérien converse compiler (`AC⁰ → AperiodicResetMonoid d`)**
[BarringtonTherien1988]: any unbounded fan-in Boolean circuit `C` of depth
at most `d` on `n` inputs is decided by a program over the finite aperiodic monoid
`AperiodicResetMonoid d` of length at most `(n + C.size + 2) ^ (d + 1)`. -/
theorem exists_aperiodic_monoidProgram_of_ac0_circuit {d n : ℕ}
    (C : Circuit Unbounded.signature n 1) (hd : C.depth ≤ d) :
    ∃ (P : MonoidProgram (Fin n) Bool (AperiodicResetMonoid d))
      (S : Set (AperiodicResetMonoid d)),
      P.Decides S (fun x => C.eval Unbounded.interpretation x 0) ∧
      P.toList.length ≤ (n + C.size + 2) ^ (d + 1) := by
  refine exists_monoidProgram_of_circuit_of_wire C hd fun hn => ?_
  clear hd
  induction d with
  | zero => exact fun w hw => exists_boolAnd_program_of_wire_zero C.program w hw
  | succ d ih =>
    refine exists_resetWreath_program_of_wire_step C.program ih fun k line _ hchild htrace => ?_
    rcases line with ⟨op0, wires'⟩
    exact exists_resetWreath_acOp_of_children C.program ⟨0, hn⟩ (MonoidHom.id BoolAnd) id
      (fun _ => rfl) ih op0 wires' hchild htrace

/-- **Barrington–Thérien characterization of `AC⁰` (existential form)**
[BarringtonTherien1988]: a language belongs to `AC⁰` if and only if it is
decided by polynomial-length programs over some finite aperiodic monoid. -/
theorem mem_AC0_iff_exists_aperiodic_monoid {L : Language Bool} :
    L ∈ AC0 ↔ ∃ (M : Type) (_ : Monoid M) (_ : Finite M),
      IsAperiodicMonoid M ∧ L ∈ PolyLength Bool M := by
  refine ⟨fun hL => ?_, fun ⟨M, _, _, hM, hL⟩ => polyLength_aperiodic_subset_AC0 hM hL⟩
  obtain ⟨d, hd⟩ := mem_polyLength_of_constDepth
    (fun C hcd => exists_aperiodic_monoidProgram_of_ac0_circuit C hcd) hL
  exact ⟨AperiodicResetMonoid d, inferInstance, inferInstance,
    isAperiodic_aperiodicResetMonoid d, hd⟩

/-- **Barrington–Thérien theorem (`AC⁰ = ⋃_{M aperiodic} PolyLength Bool M`)**
[BarringtonTherien1988]: nonuniform `AC⁰` is exactly the union of
`PolyLength Bool M` over all finite aperiodic monoids `M`. -/
theorem AC0_eq_iUnion_polyLength_aperiodic :
    AC0 = ⋃ M : FiniteAperiodicMonoid, PolyLength Bool M.Carrier := by
  ext L
  rw [mem_AC0_iff_exists_aperiodic_monoid, Set.mem_iUnion]
  exact ⟨fun ⟨M, _, _, hAp, hL⟩ => ⟨⟨M, hAp⟩, hL⟩,
    fun ⟨M, hL⟩ => ⟨M.Carrier, M.monoid, M.finite, M.aperiodic, hL⟩⟩

/-! #### Solvable-monoid simulation of `AC⁰[q]` and `ACC⁰` -/

private theorem prod_ofAdd_mult_eq {q m : ℕ} {α : Type*} [DecidableEq α]
    (wires : Fin m → α) (pred : α → Bool) :
    let ws : Finset α := Finset.univ.image wires
    let mult (u : α) : ℕ := (Finset.univ.filter fun a : Fin m => wires a = u).card
    ((ws.attach.toList.map fun u =>
      Multiplicative.ofAdd (if pred u.val = true then (mult u.val : ZMod (max q 1)) else 0)).prod) =
      Multiplicative.ofAdd
        (((Finset.univ.filter fun a : Fin m => pred (wires a) = true).card : ℕ) :
          ZMod (max q 1)) := by
  intro ws mult
  rw [show (ws.attach.toList.map fun u =>
      Multiplicative.ofAdd (if pred u.val = true then (mult u.val : ZMod (max q 1)) else 0)) =
      (ws.attach.toList.map fun u =>
        if pred u.val = true then (mult u.val : ZMod (max q 1)) else 0).map Multiplicative.ofAdd
      from List.map_map.symm, ← ofAdd_list_prod]
  congr 1
  simp only [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList,
    ← Finset.sum_eq_multiset_sum]
  rw [Finset.sum_attach ws (fun u => if pred u = true then (mult u : ZMod (max q 1)) else 0),
    Finset.card_eq_sum_card_fiberwise (f := wires) (t := ws)
      (fun a _ => Finset.mem_image_of_mem wires (Finset.mem_univ a)),
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs with hu
  · exact congrArg Nat.cast <| congrArg Finset.card <| Finset.ext fun a => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_and_self]
      rintro rfl
      exact hu
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact fun hwa => hu (hwa ▸ ha)), Nat.cast_zero]

private theorem exists_resetWreath_modGate_of_children {σ : Signature} {I : Interpretation σ Bool}
    {q n g d m : ℕ} (hq : 1 ≤ q) (p : Program σ n g) (i₀ : Fin n)
    (wires : Fin m → Wire n g) (hchild : ∀ a, p.wireDepths (wires a) ≤ d)
    (ih : ∀ u : Wire n g, p.wireDepths u ≤ d → HasWireProg I (SolvableResetMonoid q d) p d u) :
    ∃ (Q : MonoidProgram (Fin n) Bool (SolvableResetMonoid q (d + 1)))
      (S : Set (SolvableResetMonoid q (d + 1))),
      Q.Decides S (fun x =>
        decide ((Finset.univ.filter fun a : Fin m => p.trace I x (wires a) = true).card % q ≠ 0)) ∧
      Q.toList.length ≤ (n + g + 2) ^ (d + 2) := by
  classical
  have hmaxq : max q 1 = q := Nat.max_eq_left hq
  let Nq := BoolAnd × Multiplicative (ZMod (max q 1))
  let mult (u : Wire n g) : ℕ := (Finset.univ.filter fun a : Fin m => wires a = u).card
  refine exists_resetWreath_of_children (N := Nq) p i₀ wires hchild ih
    (fun u S s => (1, Multiplicative.ofAdd (if s ∈ S then (mult u : ZMod (max q 1)) else 0)))
    (fun z => z.2 ≠ 1) _ fun Pu Su hPu x => ?_
  rw [decide_eq_true_eq]
  change _ ↔ (MonoidHom.snd BoolAnd (Multiplicative (ZMod (max q 1)))) _ ≠ 1
  rw [map_list_prod, List.map_map]
  simp only [Function.comp_def, MonoidHom.snd_apply, ← hPu _ x]
  rw [prod_ofAdd_mult_eq wires (p.trace I x), ← ofAdd_zero]
  simp only [ne_eq, Equiv.apply_eq_iff_eq, ZMod.natCast_eq_zero_iff, hmaxq,
    Nat.dvd_iff_mod_eq_zero]

/-- **Solvable-monoid compiler for `AC⁰[q]` circuits** (forward `⊆` direction of the
Barrington–Thérien solvable-monoid / `ACC⁰` characterization [BarringtonTherien1988]; the
converse `PolyLength Bool M ⊆ ACC⁰` for finite solvable monoids `M` remains open): for any modulus
`q ≥ 1`, any `AC⁰[q]` circuit `C` of depth at most `d` on `n` inputs is decided by a program over
the finite solvable monoid `SolvableResetMonoid q d` of length at most
`(n + C.size + 2) ^ (d + 1)`. -/
theorem exists_solvable_monoidProgram_of_ac0Mod_circuit {q d n : ℕ} (hq : 1 ≤ q)
    (C : Circuit Unbounded.extSignature n 1) (hd : C.depth ≤ d) :
    ∃ (P : MonoidProgram (Fin n) Bool (SolvableResetMonoid q d))
      (S : Set (SolvableResetMonoid q d)),
      P.Decides S (fun x => C.eval (Unbounded.extInterpretation (modGate q)) x 0) ∧
      P.toList.length ≤ (n + C.size + 2) ^ (d + 1) := by
  classical
  refine exists_monoidProgram_of_circuit_of_wire C hd fun hn => ?_
  clear hd
  let Nq := BoolAnd × Multiplicative (ZMod (max q 1))
  induction d with
  | zero => exact fun w hw => exists_boolAnd_program_of_wire_zero C.program w hw
  | succ d ih =>
    refine exists_resetWreath_program_of_wire_step (N := Nq) C.program ih
      fun k line _ hchild htrace => ?_
    rcases line with ⟨op', wires'⟩
    dsimp only at hchild htrace
    cases op' with
    | ac op0 =>
      exact exists_resetWreath_acOp_of_children C.program ⟨0, hn⟩
        (MonoidHom.fst BoolAnd (Multiplicative (ZMod (max q 1)))) (fun b => (b, 1))
        (fun _ => rfl) ih op0 wires' hchild fun x => by
          simpa only [Unbounded.extInterpretation_ac] using htrace x
    | gate m =>
      obtain ⟨Q, S, hQ, hlen⟩ :=
        exists_resetWreath_modGate_of_children hq C.program ⟨0, hn⟩ wires' hchild ih
      dsimp only [SolvableResetMonoid] at Q S hQ hlen
      refine ⟨Q, S, fun x => ?_, hlen⟩
      dsimp only
      rw [htrace x, Unbounded.extInterpretation_gate, modGate]
      convert hQ x
      rfl

/-- Every language in `AC⁰[q]` (for any modulus `q : ℕ`, including `q = 0, 1`) is decided by
polynomial-length programs over some finite solvable monoid (forward `⊆` direction of the
Barrington–Thérien solvable-monoid / `ACC⁰` characterization [BarringtonTherien1988]; the
converse `PolyLength Bool M ⊆ ACC⁰` for finite solvable monoids `M` remains open). -/
theorem exists_solvableMonoid_polyLength_of_mem_AC0Mod {q : ℕ} {L : Language Bool}
    (hL : L ∈ AC0Mod q) :
    ∃ (M : Type) (_ : Monoid M) (_ : Finite M),
      IsSolvableMonoid M ∧ L ∈ PolyLength Bool M := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rw [AC0Mod_zero] at hL
    obtain ⟨M, hMon, hFin, hAp, hLM⟩ := mem_AC0_iff_exists_aperiodic_monoid.1 hL
    exact ⟨M, hMon, hFin, isSolvableMonoid_of_isAperiodic hAp, hLM⟩
  · obtain ⟨d, hd⟩ := mem_polyLength_of_constDepth
      (fun C hcd => exists_solvable_monoidProgram_of_ac0Mod_circuit hq C hcd) hL
    exact ⟨SolvableResetMonoid q d, inferInstance, inferInstance,
      isSolvable_solvableResetMonoid q d, hd⟩

/-- Every language in `ACC⁰` is decided by polynomial-length programs over some finite solvable
monoid (forward `⊆` direction of the Barrington–Thérien solvable-monoid / `ACC⁰` characterization
[BarringtonTherien1988]; the converse `PolyLength Bool M ⊆ ACC⁰` for finite solvable monoids `M`
remains open). -/
theorem exists_solvableMonoid_polyLength_of_mem_ACC0 {L : Language Bool} (hL : L ∈ ACC0) :
    ∃ (M : Type) (_ : Monoid M) (_ : Finite M),
      IsSolvableMonoid M ∧ L ∈ PolyLength Bool M := by
  obtain ⟨q, -, hLq⟩ := mem_ACC0_iff.1 hL
  exact exists_solvableMonoid_polyLength_of_mem_AC0Mod hLq

/-- **`ACC⁰ ⊆ ⋃_{M solvable} PolyLength Bool M`** (over finite solvable monoids): proves only the
forward `⊆` direction of the Barrington–Thérien solvable-monoid / `ACC⁰` characterization
[BarringtonTherien1988]; the converse `PolyLength Bool M ⊆ ACC⁰` for finite solvable monoids `M`
remains open. -/
theorem ACC0_subset_iUnion_polyLength_solvable :
    ACC0 ⊆ ⋃ M : FiniteSolvableMonoid, PolyLength Bool M.Carrier := fun _ hL => by
  rw [Set.mem_iUnion]
  obtain ⟨M, _, _, hSolv, hLM⟩ := exists_solvableMonoid_polyLength_of_mem_ACC0 hL
  exact ⟨⟨M, hSolv⟩, hLM⟩

/-! #### Unconditional lower bounds against all finite aperiodic monoid programs -/

/-- **Parity is not decided by polynomial-length programs over any finite aperiodic monoid**
[BarringtonTherien1988], [Hastad1986, Section 4]. -/
theorem parity_notMem_polyLength_of_isAperiodic {M : Type*} [Monoid M] [Finite M]
    (hM : IsAperiodicMonoid M) : Language.ofSlices parity ∉ PolyLength Bool M :=
  fun h => parity_notMem_AC0 (polyLength_aperiodic_subset_AC0 hM h)

/-- **Majority is not decided by polynomial-length programs over any finite aperiodic monoid**
[BarringtonTherien1988], [FurstSaxeSipser1984]. -/
theorem majority_notMem_polyLength_of_isAperiodic {M : Type*} [Monoid M] [Finite M]
    (hM : IsAperiodicMonoid M) : Language.ofSlices majority ∉ PolyLength Bool M :=
  fun h => majority_notMem_AC0 (polyLength_aperiodic_subset_AC0 hM h)

/-- **Unconditional separation `P ⊄ ⋃_{M aperiodic} PolyLength Bool M`**: parity lies in `P` and
escapes polynomial-length programs over every finite aperiodic monoid simultaneously. -/
theorem exists_mem_P_notMem_polyLength_of_isAperiodic.{u} :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ P encBits ∧
      ∀ (M : Type u) [Monoid M] [Finite M], IsAperiodicMonoid M → L ∉ PolyLength Bool M :=
  ⟨Language.ofSlices parity, parity_mem_P,
    fun _ _ _ hM => parity_notMem_polyLength_of_isAperiodic hM⟩

end ConverseAndSeparations

end Cslib.Circuits.Boolean
