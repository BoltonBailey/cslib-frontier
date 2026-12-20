/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.FpFourierSwitching.DNFSwitching
public import CslibFrontier.Computability.Circuit.Boolean.FpFourierSwitching.GenAndL1
import CslibFrontier.Foundations.Combinatorics.Hypergeometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multi-stage switching for generalized `AC⁰(ZMod p)` circuits over `(ZMod p)^n`

This module defines acyclic unbounded fan-in `AC⁰(ZMod p)` circuits `FpCircuit p n` over arbitrary
cyclic alphabets `ZMod p` (prime or composite; zero internal `MOD_p` gates) with unary literals
`xᵢ ∈ S`, `NOT`, unbounded `AND`, and unbounded `OR` gates, extracts width-`d` generalized DNFs from
depth-`d` `p`-ary decision trees (`FpTree.toDNF`), proves the multi-stage switching theorem
`fpCircuit_card_not_shallow_le` via the `p`-ary Razborov encoding in `DNFSwitching` [Hastad1986],
and deduces both the exponential lower bound `2^s ≤ C.size` for computing generalized parity
`∑ xᵢ = 0` over `ZMod p` (`fpCircuit_genParityZero_size_ge`; cf. [Wang2026]) and the
Linial–Mansour–Nisan `L₂` Fourier tail bound `W^{≥k}[C] ≤ 2 * C.size / 2^s`
(`fpCircuit_fpFourierTail_le`, [LinialMansourNisan1993]).

## Main definitions

* `Cslib.Circuits.Boolean.FpFourierSwitching.FpTree.toDNF`: extracts an equivalent width-`d`
  generalized DNF from a `p`-ary decision tree of depth `d`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.FpGate`: unary literal, `NOT`, unbounded `AND`/`OR`
  gate referencing strictly earlier gates.
* `Cslib.Circuits.Boolean.FpFourierSwitching.FpCircuit`: acyclic unbounded fan-in `𝔽_p` circuit.

## Main results

* `Cslib.Circuits.Boolean.FpFourierSwitching.ShallowFp.mono`: restriction monotonicity of
  `p`-ary decision tree shallowness.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpCircuit_card_not_shallow_le`: multi-stage random
  restriction switching bound for `FpCircuit p n`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpCircuit_genParityZero_size_ge`: exponential
  circuit-size lower bound `2^s ≤ C.size` for generalized parity `∑ xᵢ = 0` over `𝔽_p`.
* `Cslib.Circuits.Boolean.FpFourierSwitching.fpCircuit_fpFourierTail_le`: Linial–Mansour–Nisan
  `L₂` Fourier tail bound `W^{≥k}[C] ≤ 2 * C.size / 2^s` for `FpCircuit p n`.

## References

* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
* [N. Linial, Y. Mansour, N. Nisan, *Constant depth circuits, Fourier transform, and
  learnability*][LinialMansourNisan1993]
* [Y. Wang, *A Fourier-Analytic Switching Lemma over `𝔽_p` and the `AC⁰` Lower Bound for
  Generalized Parity*][Wang2026]
-/

public section

namespace Cslib.Circuits.Boolean.FpFourierSwitching

open Finset Cslib.Fourier

variable {p n : ℕ}

/-! ### Decision-tree transformations and DNF extraction -/

/-- Apply `g` to every leaf of a `p`-ary decision tree. -/
@[expose] def FpTree.mapLeaf (g : ℂ → ℂ) : FpTree p n → FpTree p n
  | .leaf v => .leaf (g v)
  | .branch i c => .branch i fun a => (c a).mapLeaf g

/-- Restrict a `p`-ary decision tree by `ρ : FpRestrict p n`. -/
@[expose] def FpTree.restrict (ρ : FpRestrict p n) : FpTree p n → FpTree p n
  | .leaf v => .leaf v
  | .branch i c =>
    match ρ i with
    | some a => (c a).restrict ρ
    | none => .branch i fun a => (c a).restrict ρ

theorem FpTree.eval_mapLeaf (g : ℂ → ℂ) (t : FpTree p n) (x : Fin n → ZMod p) :
    (t.mapLeaf g).eval x = g (t.eval x) := by
  induction t <;> simp_all [FpTree.mapLeaf, FpTree.eval]

theorem FpTree.depth_mapLeaf [NeZero p] (g : ℂ → ℂ) (t : FpTree p n) :
    (t.mapLeaf g).depth = t.depth := by
  induction t <;> simp_all [FpTree.mapLeaf, FpTree.depth]

theorem FpTree.eval_restrict (ρ : FpRestrict p n) (t : FpTree p n) (x : Fin n → ZMod p) :
    (t.restrict ρ).eval x = t.eval (fill ρ x) := by
  induction t with
  | leaf _ => rfl
  | branch i c ih => cases h : ρ i <;> simp_all [FpTree.restrict, FpTree.eval, fill]

theorem FpTree.depth_restrict_le [NeZero p] (ρ : FpRestrict p n) (t : FpTree p n) :
    (t.restrict ρ).depth ≤ t.depth := by
  induction t with
  | leaf _ => exact le_rfl
  | branch i c ih =>
    simp only [FpTree.restrict, FpTree.depth]
    cases ρ i with
    | none => exact Nat.add_le_add_left (Finset.sup_mono_fun fun a _ => ih a) 1
    | some a =>
      exact (ih a).trans <| (le_sup (f := fun b => (c b).depth) (mem_univ a)).trans (by omega)

/-- Shallowness is monotone under extending a restriction. -/
theorem ShallowFp.mono [NeZero p] {s : ℕ} {ρ θ : FpRestrict p n} {f : (Fin n → ZMod p) → Bool}
    (hExt : Extends θ ρ) (hsh : ShallowFp s ρ f) : ShallowFp s θ f :=
  let ⟨t, ht, hd⟩ := hsh
  ⟨t.restrict θ, fun x => by rw [t.eval_restrict, ht, hExt.fill_eq],
    (t.depth_restrict_le θ).trans_lt hd⟩

/-- Shallowness is closed under Boolean negation. -/
theorem ShallowFp.not [NeZero p] {s : ℕ} {ρ : FpRestrict p n} {f : (Fin n → ZMod p) → Bool}
    (hsh : ShallowFp s ρ f) : ShallowFp s ρ (fun x => !f x) :=
  let ⟨t, ht, hd⟩ := hsh
  ⟨t.mapLeaf (1 - ·), fun x => by cases hf : f (fill ρ x) <;> simp [t.eval_mapLeaf, ht, hf],
    t.depth_mapLeaf _ ▸ hd⟩

private def FpTree.NoQuery (i : Fin n) : FpTree p n → Prop
  | .leaf _ => True
  | .branch j c => j ≠ i ∧ ∀ a, (c a).NoQuery i

private lemma FpTree.noQuery_subst {i j : Fin n} (a : ZMod p) (t : FpTree p n)
    (h : j = i ∨ t.NoQuery i) : (t.subst j a).NoQuery i := by
  induction t <;> grind [FpTree.subst, FpTree.NoQuery]

/-- Extract a width-`t.depth` generalized DNF whose evaluation equals `t.eval x = target`. -/
@[expose] noncomputable def FpTree.toDNF [NeZero p] (target : ℂ) : FpTree p n → FpDNF p n
  | .leaf v => if v = target then [[]] else []
  | .branch i c =>
    (univ : Finset (ZMod p)).toList.flatMap fun a =>
      (((c a).subst i a).toDNF target).map fun term => (i, {a}) :: term
termination_by t => t.depth
decreasing_by exact FpTree.depth_subst_lt_branch i c a

private lemma FpTree.toDNF_notMem_of_noQuery [NeZero p] (target : ℂ) (i : Fin n) :
    ∀ (t : FpTree p n), t.NoQuery i → ∀ term ∈ t.toDNF target, i ∉ term.map Prod.fst
  | .leaf _, _, _, h => by
    unfold FpTree.toDNF at h
    split_ifs at h <;> simp_all
  | .branch j c, hnq, _, h => by
    simp only [FpTree.toDNF, List.mem_flatMap, List.mem_map] at h
    rcases h with ⟨a, _, _, ht', rfl⟩
    simp only [List.map_cons, List.mem_cons, not_or]
    exact ⟨hnq.1.symm,
      toDNF_notMem_of_noQuery target i _ (noQuery_subst a _ (Or.inr (hnq.2 a))) _ ht'⟩
termination_by t => t.depth
decreasing_by exact FpTree.depth_subst_lt_branch j c a

theorem FpTree.toDNF_wellFormed [NeZero p] (target : ℂ) :
    ∀ (t : FpTree p n), (t.toDNF target).WellFormed t.depth
  | .leaf _ => fun _ h => by
    unfold FpTree.toDNF at h
    split_ifs at h <;> simp_all [FpTerm.WellFormed]
  | .branch i c => fun _ h => by
    simp only [FpTree.toDNF, List.mem_flatMap, List.mem_map] at h
    rcases h with ⟨a, _, term', ht', rfl⟩
    have ⟨hlen, hnd, hne⟩ := toDNF_wellFormed target ((c a).subst i a) term' ht'
    have := FpTree.depth_subst_lt_branch i c a
    exact ⟨by simp only [List.length_cons]; omega,
      List.nodup_cons.2 ⟨toDNF_notMem_of_noQuery target i _ (noQuery_subst a _ (Or.inl rfl)) _ ht',
        hnd⟩,
      fun l hl => (List.mem_cons.1 hl).elim (· ▸ singleton_nonempty a) (hne l)⟩
termination_by t => t.depth
decreasing_by exact FpTree.depth_subst_lt_branch i c a

theorem FpTree.toDNF_eval [NeZero p] (target : ℂ) :
    ∀ (t : FpTree p n) (x : Fin n → ZMod p),
      (t.toDNF target).eval x = true ↔ t.eval x = target
  | .leaf v, x => by
    unfold FpTree.toDNF
    by_cases hv : v = target <;> simp [hv, FpDNF.eval, FpTerm.eval, FpTree.eval]
  | .branch i c, x => by
    have hrec := toDNF_eval target ((c (x i)).subst i (x i)) x
    rw [FpTree.eval_subst, Function.update_eq_self] at hrec
    rw [FpTree.eval, ← hrec]
    simp [FpTree.toDNF, FpDNF.eval, FpTerm.eval]
termination_by t => t.depth
decreasing_by exact FpTree.depth_subst_lt_branch i c (x i)

/-! ### Acyclic unbounded fan-in circuits over `𝔽_p` -/

/-- A gate in an acyclic unbounded fan-in circuit over `𝔽_p`, referencing strictly earlier gates. -/
inductive FpGate (p n : ℕ) (k : ℕ) where
  | lit (i : Fin n) (S : Finset (ZMod p))
  | not (src : Fin k)
  | and (srcs : List (Fin k))
  | or (srcs : List (Fin k))

/-- An acyclic unbounded fan-in circuit over `(ZMod p)^n` with `size` gates and output `out`. -/
structure FpCircuit (p n : ℕ) where
  /-- Number of gates in the circuit. -/
  size : ℕ
  /-- Gate specification for each gate index `k < size`, referencing strictly earlier gates. -/
  gate : ∀ k : Fin size, FpGate p n k.val
  /-- Index of the output gate. -/
  out : Fin size

/-- Evaluate gate `k` of `C : FpCircuit p n` on input `x`. -/
@[expose] def FpCircuit.evalGate (C : FpCircuit p n) (x : Fin n → ZMod p) (k : Fin C.size) : Bool :=
  match C.gate k with
  | .lit i S => decide (x i ∈ S)
  | .not src => !C.evalGate x ⟨src.val, src.isLt.trans k.isLt⟩
  | .and srcs => srcs.attach.all fun s => C.evalGate x ⟨s.val.val, s.val.isLt.trans k.isLt⟩
  | .or srcs => srcs.attach.any fun s => C.evalGate x ⟨s.val.val, s.val.isLt.trans k.isLt⟩
termination_by k.val
decreasing_by
  all_goals exact Fin.isLt _

/-- Depth of gate `k` in `C : FpCircuit p n` (literals have depth `0`). -/
@[expose] def FpCircuit.gateDepth (C : FpCircuit p n) (k : Fin C.size) : ℕ :=
  match C.gate k with
  | .lit _ _ => 0
  | .not src => 1 + C.gateDepth ⟨src.val, src.isLt.trans k.isLt⟩
  | .and srcs =>
    1 + (srcs.attach.map fun s => C.gateDepth ⟨s.val.val, s.val.isLt.trans k.isLt⟩).foldr max 0
  | .or srcs =>
    1 + (srcs.attach.map fun s => C.gateDepth ⟨s.val.val, s.val.isLt.trans k.isLt⟩).foldr max 0
termination_by k.val
decreasing_by
  all_goals exact Fin.isLt _

/-- Evaluate the output gate of `C : FpCircuit p n` on `x`. -/
@[expose] def FpCircuit.eval (C : FpCircuit p n) (x : Fin n → ZMod p) : Bool :=
  C.evalGate x C.out

/-- Output depth of `C : FpCircuit p n`. -/
@[expose] def FpCircuit.depth (C : FpCircuit p n) : ℕ :=
  C.gateDepth C.out

private lemma shallowFp_congr [NeZero p] {s : ℕ} {ρ : FpRestrict p n}
    {f g : (Fin n → ZMod p) → Bool} (hfg : ∀ x, f (fill ρ x) = g (fill ρ x)) :
    ShallowFp s ρ f ↔ ShallowFp s ρ g := by
  constructor <;> rintro ⟨t, ht, hd⟩ <;> exact ⟨t, fun x => by rw [ht, hfg x], hd⟩

private lemma gate_card_not_shallow_of_srcs [NeZero p] {s j ℓ₂ : ℕ} (C : FpCircuit p n)
    {k : Fin C.size} {srcs : List (Fin k.val)} {ρ₁ : FpRestrict p n} (want : Bool)
    (hdk : 1 + (srcs.attach.map fun t =>
      C.gateDepth ⟨t.val.val, t.val.isLt.trans k.isLt⟩).foldr max 0 = j + 1)
    (hℓ : (4 * p ^ 2 * s + 1) * ℓ₂ ≤ #(freeCoords ρ₁))
    (hprev : ∀ k' : Fin C.size, C.gateDepth k' ≤ j → ShallowFp s ρ₁ (fun x => C.evalGate x k'))
    (heval : ∀ x, (C.evalGate x k == want) =
      srcs.attach.any fun t => C.evalGate x ⟨t.val.val, t.val.isLt.trans k.isLt⟩ == want)
    [DecidablePred fun ρ₂ : FpRestrict p n => ¬ ShallowFp s ρ₂ (fun x => C.evalGate x k)] :
    2 ^ s * #((withFreeExt ρ₁ ℓ₂).filter fun ρ₂ => ¬ ShallowFp s ρ₂ (fun x => C.evalGate x k)) ≤
      #(withFreeExt ρ₁ ℓ₂) := by
  classical
  have hmax : ∀ {L : List ℕ} {a : ℕ}, a ∈ L → a ≤ L.foldr max 0 := fun {L} => by
    induction L <;> grind
  have hsh : ∀ src ∈ srcs,
      ShallowFp s ρ₁ (fun x => C.evalGate x ⟨src.val, src.isLt.trans k.isLt⟩) := fun src hsrc =>
    hprev _ <| by
      have : C.gateDepth ⟨src.val, src.isLt.trans k.isLt⟩ ≤
          (srcs.attach.map fun t => C.gateDepth ⟨t.val.val, t.val.isLt.trans k.isLt⟩).foldr max 0 :=
        hmax (List.mem_map.2 ⟨⟨src, hsrc⟩, List.mem_attach _ _, rfl⟩)
      omega
  let target : ℂ := if want then 1 else 0
  let F : FpDNF p n := srcs.attach.flatMap fun src => (hsh src.val src.property).choose.toDNF target
  have hF : F.WellFormed s := fun term hterm => by
    simp only [F, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hterm
    rcases hterm with ⟨src, hsrc, ht⟩
    have ⟨hlen, hnd, hne⟩ := FpTree.toDNF_wellFormed target _ term ht
    exact ⟨hlen.trans (hsh src hsrc).choose_spec.2.le, hnd, hne⟩
  have hcongr (ρ₂ : FpRestrict p n) (hExt : Extends ρ₂ ρ₁) :
      ShallowFp s ρ₂ (fun x => C.evalGate x k) ↔ ShallowFp s ρ₂ F.eval := by
    have hFeq (x : Fin n → ZMod p) : F.eval (fill ρ₂ x) = (C.evalGate (fill ρ₂ x) k == want) := by
      rw [Bool.eq_iff_iff, heval, FpDNF.eval, List.any_flatMap, List.any_eq_true, List.any_eq_true]
      simp only [List.mem_attach, true_and, Subtype.exists]
      refine exists_congr fun src => exists_congr fun hsrc => ?_
      change ((hsh src hsrc).choose.toDNF target).eval (fill ρ₂ x) = true ↔ _
      rw [FpTree.toDNF_eval, (hsh src hsrc).choose_spec.1, hExt.fill_eq]
      cases hb : C.evalGate (fill ρ₂ x) ⟨src.val, src.isLt.trans k.isLt⟩ <;> cases want <;>
        simp [hb, target]
    cases want
    · have h := shallowFp_congr (s := s) (ρ := ρ₂)
        (f := fun x => !C.evalGate x k) (g := F.eval) fun x => by simpa using (hFeq x).symm
      exact ⟨fun hs => h.1 hs.not, fun hs => by simpa [Bool.not_not] using (h.2 hs).not⟩
    · exact shallowFp_congr fun x => by simpa using (hFeq x).symm
  convert fpDNF_card_not_shallow_le hF ρ₁ hℓ using 3
  exact filter_congr fun ρ₂ hρ₂ => not_congr (hcongr ρ₂ (mem_withFreeExt_iff.1 hρ₂).1)

private lemma gate_card_not_shallow_le [NeZero p] {s j ℓ₂ : ℕ} (C : FpCircuit p n)
    {k : Fin C.size} (hdk : C.gateDepth k = j + 1) {ρ₁ : FpRestrict p n}
    (hℓ : (4 * p ^ 2 * s + 1) * ℓ₂ ≤ #(freeCoords ρ₁))
    (hprev : ∀ k' : Fin C.size, C.gateDepth k' ≤ j → ShallowFp s ρ₁ (fun x => C.evalGate x k'))
    [DecidablePred fun ρ₂ : FpRestrict p n => ¬ ShallowFp s ρ₂ (fun x => C.evalGate x k)] :
    2 ^ s * #((withFreeExt ρ₁ ℓ₂).filter fun ρ₂ => ¬ ShallowFp s ρ₂ (fun x => C.evalGate x k)) ≤
      #(withFreeExt ρ₁ ℓ₂) := by
  classical
  unfold FpCircuit.gateDepth at hdk
  cases hgate : C.gate k with
  | lit _ _ => simp [hgate] at hdk
  | not src =>
    simp only [hgate] at hdk
    rw [filter_eq_empty_iff.2 fun ρ₂ hρ₂ hns => hns <| (shallowFp_congr fun x => by
      conv_rhs => unfold FpCircuit.evalGate
      simp [hgate]).1 ((hprev ⟨src.val, src.isLt.trans k.isLt⟩ (by omega)).mono
        (mem_withFreeExt_iff.1 hρ₂).1).not]
    simp
  | or srcs =>
    simp only [hgate] at hdk
    refine gate_card_not_shallow_of_srcs C true hdk hℓ hprev fun x => ?_
    conv_lhs => unfold FpCircuit.evalGate
    simp [hgate]
  | and srcs =>
    simp only [hgate] at hdk
    refine gate_card_not_shallow_of_srcs C false hdk hℓ hprev fun x => Bool.eq_iff_iff.2 ?_
    conv_lhs => unfold FpCircuit.evalGate
    simp [hgate]

private lemma fpCircuit_stage_card_not_shallow_le [NeZero p] {s : ℕ} (hs : 2 ≤ s)
    (C : FpCircuit p n) (j : ℕ) :
    let q := 4 * p ^ 2 * s + 1
    let ℓ := n / q ^ j
    open Classical in
    2 ^ s * #((withFree p n ℓ).filter fun ρ =>
        ∃ k : Fin C.size, C.gateDepth k ≤ j ∧ ¬ ShallowFp s ρ (fun x => C.evalGate x k)) ≤
      #(univ.filter fun k : Fin C.size => C.gateDepth k ≤ j) * #(withFree p n ℓ) := by
  classical
  dsimp only
  set q := 4 * p ^ 2 * s + 1
  induction j with
  | zero =>
    rw [filter_eq_empty_iff.2]
    · simp
    · rintro ρ _ ⟨k, hk0, hns⟩
      unfold FpCircuit.gateDepth at hk0
      cases hgate : C.gate k with
      | lit i S =>
        let t0 : FpTree p n := .branch i fun a => .leaf (if a ∈ S then 1 else 0)
        refine hns ⟨t0.restrict ρ, fun x => ?_, (t0.depth_restrict_le ρ).trans_lt ?_⟩
        · conv_rhs => unfold FpCircuit.evalGate
          simp [t0, FpTree.eval_restrict, FpTree.eval, hgate]
        · simp only [t0, FpTree.depth, sup_const univ_nonempty]; omega
      | not _ | and _ | or _ => simp [hgate] at hk0
  | succ j ih =>
    set ℓ₁ := n / q ^ j
    set ℓ₂ := n / q ^ (j + 1)
    have hdiv : ℓ₂ = ℓ₁ / q := by simp only [ℓ₁, ℓ₂, pow_succ, ← Nat.div_div_eq_div_mul]
    set B₁ := (withFree p n ℓ₁).filter fun ρ =>
      ∃ k : Fin C.size, C.gateDepth k ≤ j ∧ ¬ ShallowFp s ρ (fun x => C.evalGate x k)
    let P (ρ : FpRestrict p n) : Prop :=
      ∃ k : Fin C.size, C.gateDepth k ≤ j + 1 ∧ ¬ ShallowFp s ρ (fun x => C.evalGate x k)
    set G := univ.filter fun k : Fin C.size => C.gateDepth k = j + 1
    have hstep : ∀ ρ₁ ∈ withFree p n ℓ₁, ρ₁ ∉ B₁ →
        2 ^ s * #((withFreeExt ρ₁ ℓ₂).filter P) ≤ #G * #(withFreeExt ρ₁ ℓ₂) := by
      intro ρ₁ hρ₁ hnotB₁
      set W₂ := withFreeExt ρ₁ ℓ₂
      have hprev : ∀ k' : Fin C.size, C.gateDepth k' ≤ j →
          ShallowFp s ρ₁ (fun x => C.evalGate x k') := fun k' hk' =>
        by_contra fun hns => hnotB₁ (mem_filter.2 ⟨hρ₁, k', hk', hns⟩)
      have hsub : W₂.filter P ⊆ G.biUnion fun k =>
          W₂.filter fun ρ₂ => ¬ ShallowFp s ρ₂ (fun x => C.evalGate x k) := fun ρ₂ hρ₂ => by
        rcases mem_filter.1 hρ₂ with ⟨hExt₂, k, hk, hns⟩
        have hdk : C.gateDepth k = j + 1 := (Nat.le_succ_iff.1 hk).elim
          (fun hle => absurd ((hprev k hle).mono (mem_withFreeExt_iff.1 hExt₂).1) hns) id
        exact mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ k, hdk⟩, mem_filter.2 ⟨hExt₂, hns⟩⟩
      refine (Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)).trans ?_
      rw [mul_sum]
      exact (sum_le_sum fun k hk => gate_card_not_shallow_le C (mem_filter.1 hk).2
        ((mem_filter.1 hρ₁).2.symm ▸ hdiv ▸ Nat.mul_div_le ℓ₁ q) hprev).trans_eq
        (by rw [sum_const, smul_eq_mul])
    have hsplit : #(univ.filter fun k : Fin C.size => C.gateDepth k ≤ j) + #G =
        #(univ.filter fun k : Fin C.size => C.gateDepth k ≤ j + 1) := by
      rw [← card_union_of_disjoint (disjoint_filter.2 fun _ _ => by omega)]
      exact congrArg card (by ext k; simp only [mem_union, mem_filter, mem_univ, true_and]; omega)
    rw [← hsplit]
    exact card_filter_withFree_step (hdiv ▸ Nat.div_le_self _ _) (Nat.div_le_self _ _) B₁ P ih hstep

/-- **Multi-stage switching theorem for generalized `AC⁰` circuits over `𝔽_p`**: for any acyclic
unbounded fan-in circuit `C : FpCircuit p n` of depth `d` and size `g`, and any `s ≥ 2`, at most a
`g / 2^s` fraction of restrictions in `withFree p n (n / (4 * p^2 * s + 1)^d)` fail to reduce
`C.eval` to a `p`-ary decision tree of depth `< s`. -/
theorem fpCircuit_card_not_shallow_le [NeZero p] {s : ℕ} (hs : 2 ≤ s) (C : FpCircuit p n)
    [DecidablePred fun ρ : FpRestrict p n => ¬ ShallowFp s ρ C.eval] :
    let ℓ := n / (4 * p ^ 2 * s + 1) ^ C.depth
    2 ^ s * #((withFree p n ℓ).filter fun ρ => ¬ ShallowFp s ρ C.eval) ≤
      C.size * #(withFree p n ℓ) := by
  classical
  refine (Nat.mul_le_mul_left _ <| card_le_card fun ρ hρ => ?_).trans
    ((fpCircuit_stage_card_not_shallow_le hs C C.depth).trans <|
      Nat.mul_le_mul_right _ <| (card_le_univ _).trans_eq (Fintype.card_fin C.size))
  rcases mem_filter.1 hρ with ⟨hmem, hns⟩
  exact mem_filter.2 ⟨hmem, C.out, le_rfl, hns⟩

/-- **Fourier-analytic non-shallowness of restricted generalized parity**: for `p ≥ 2` and any
restriction `ρ` leaving at least `s` free coordinates, `genParityZero` is not `s`-shallow. -/
theorem not_shallowFp_genParityZero [NeZero p] (hp : 2 ≤ p) {s : ℕ}
    {ρ : FpRestrict p n} (hfc : s ≤ #(freeCoords ρ)) :
    ¬ ShallowFp s ρ (fun x => decide (∑ i, x i = 0)) := by
  rintro ⟨t, ht, hd⟩
  have : Fact (1 < p) := ⟨by omega⟩
  set J := freeCoords ρ
  let z : Fin n → ZMod p := fun i => (ρ i).getD 0
  let β : Fin n → ZMod p := fun i => if i ∈ J then 1 else 0
  have hzero : fourierCoeff (fun x => genParityZero p n (J.piecewise x z)) (zmodPiChar β) = 0 := by
    rw [show (fun x => genParityZero p n (J.piecewise x z)) = t.eval from funext fun x => by
      have hfill : fill ρ x = J.piecewise x z := by
        ext i; cases h : ρ i <;> simp [fill, z, J, freeCoords, h]
      simpa [genParityZero, hfill] using (ht x).symm]
    exact fpFourierCoeff_eval_eq_zero_of_depth_lt t <| by
      rw [show freqSupp β = J by ext i; by_cases hi : i ∈ J <;> simp [freqSupp, β, hi]]; omega
  obtain ⟨i₀, hi₀⟩ := card_pos.1 (by omega : 0 < #J)
  have hn1 : 1 ≤ n := Fin.pos i₀
  rw [fourierCoeff_piecewise, sum_eq_single_of_mem (fun _ : Fin n => (1 : ZMod p))
      (mem_filter.2 ⟨mem_univ _, by ext i; by_cases hi : i ∈ J <;> simp [β, hi]⟩)] at hzero
  · rw [fpFourierCoeff_genParityZero hn1, ite_eq_left_iff.2 fun h => absurd ⟨1, rfl⟩ h] at hzero
    have hnorm := congrArg norm hzero
    simp only [norm_mul, norm_inv, Complex.norm_natCast, AddChar.norm_apply, mul_one, norm_zero,
      inv_eq_zero, Nat.cast_eq_zero] at hnorm
    omega
  · intro α hα hne
    rw [fpFourierCoeff_genParityZero hn1]
    split_ifs with hr
    · rcases hr with ⟨r, rfl⟩
      have hr1 : r = 1 := by simpa [β, hi₀] using congrFun (mem_filter.1 hα).2 i₀
      exact absurd (by rw [hr1]) hne
    · simp

/-- **Exponential generalized-parity lower bound for `AC⁰` over `𝔽_p`**: any acyclic unbounded
fan-in `𝔽_p` circuit `C` computing `1[∑ xᵢ = 0]` with `s ≤ n / (4 * p^2 * s + 1)^C.depth`
(`p ≥ 2`, `s ≥ 2`) has at least `2^s` gates. -/
theorem fpCircuit_genParityZero_size_ge [NeZero p] (hp : 2 ≤ p) {s : ℕ} (hs : 2 ≤ s)
    (C : FpCircuit p n) (hC : ∀ x, C.eval x = decide (∑ i, x i = 0))
    (hn : s ≤ n / (4 * p ^ 2 * s + 1) ^ C.depth) : 2 ^ s ≤ C.size := by
  classical
  set ℓ := n / (4 * p ^ 2 * s + 1) ^ C.depth
  have hsw := fpCircuit_card_not_shallow_le hs C
  dsimp only at hsw
  have hall : (withFree p n ℓ).filter (fun ρ => ¬ ShallowFp s ρ C.eval) = withFree p n ℓ :=
    filter_eq_self.2 fun ρ hρ h => not_shallowFp_genParityZero hp ((mem_filter.1 hρ).2.symm ▸ hn)
      ((shallowFp_congr fun x => hC _).1 h)
  rw [hall] at hsw
  refine Nat.le_of_mul_le_mul_right hsw ?_
  rw [card_withFree]
  exact Nat.mul_pos (Nat.choose_pos (Nat.div_le_self _ _)) (pow_pos (by omega) _)

/-- **Linial–Mansour–Nisan `L₂` Fourier tail bound over `𝔽_p`** ([LinialMansourNisan1993]):
for any acyclic unbounded fan-in circuit `C : FpCircuit p n`, letting
`ℓ = ⌊n / (4 p² s + 1)^C.depth⌋`, whenever `max 8 (2 * s) * n ≤ k * ℓ` (`n ≥ 1`), the
degree-`≥ k` `L₂` Fourier tail of `C`'s `{0, 1}`-indicator is at most `2 * C.size / 2^s`. -/
theorem fpCircuit_fpFourierTail_le [NeZero p] {s k : ℕ} (hn : 1 ≤ n)
    (C : FpCircuit p n)
    (hk : max 8 (2 * s) * n ≤ k * (n / (4 * p ^ 2 * s + 1) ^ C.depth)) :
    fourierTail (fun x => if C.eval x then (1 : ℂ) else 0) k ≤
      2 * (C.size : ℝ) / (2 : ℝ) ^ s := by
  classical
  let f : (Fin n → ZMod p) → ℂ := fun x => if C.eval x then 1 else 0
  have hf1 : ∀ x, ‖f x‖ ≤ 1 := fun x => by by_cases h : C.eval x <;> simp [f, h]
  by_cases hs : 2 ≤ s
  case neg =>
    have hsz : (1 : ℝ) ≤ C.size := by exact_mod_cast Fin.pos C.out
    have h2s : (2 : ℝ) ^ s ≤ 2 := by interval_cases s <;> norm_num
    exact (fourierTail_le_one hf1 k).trans <| (le_div_iff₀ (by positivity)).2 (by nlinarith)
  set ℓ := n / (4 * p ^ 2 * s + 1) ^ C.depth
  set P := (univ : Finset (Fin n)).powersetCard ℓ
  set Bad := (withFree p n ℓ).filter fun ρ => ¬ ShallowFp s ρ C.eval
  have hℓn : ℓ ≤ n := Nat.div_le_self _ _
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))
  have hhit (α : Fin n → ZMod p) (hα : k ≤ #(freqSupp α)) :
      (n.choose ℓ : ℝ) ≤ 2 * (#(P.filter fun J => s ≤ #(freqSupp α ∩ J)) : ℝ) := by
    have hmul : max 8 (2 * s) * #(univ : Finset (Fin n)) ≤ #(freqSupp α) * ℓ :=
      (card_univ.trans (Fintype.card_fin n)).symm ▸ hk.trans (Nat.mul_le_mul_right ℓ hα)
    have hlt := Cslib.two_mul_card_filter_card_inter_lt_le (subset_univ (freqSupp α))
      ((card_univ.trans (Fintype.card_fin n)).symm ▸ hn)
      ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans hmul)
      ((Nat.mul_le_mul_right _ (le_max_right _ _)).trans hmul)
    have hadd := card_filter_add_card_filter_not (s := P) (p := fun J => #(freqSupp α ∩ J) < s)
    simp only [P, card_powersetCard, card_univ, Fintype.card_fin, not_lt] at hlt hadd
    exact_mod_cast (show n.choose ℓ ≤ 2 * #((univ.powersetCard ℓ).filter _) by omega)
  have hpt (J : Finset (Fin n)) (z : Fin n → ZMod p) :
      fourierTail (fun x => f (J.piecewise x z)) s ≤
        if ¬ ShallowFp s (outside J z) C.eval then 1 else 0 := by
    split_ifs with hsh
    · rcases hsh with ⟨t, ht, hd⟩
      rw [show (fun x => f (J.piecewise x z)) = t.eval from
        funext fun x => by rw [ht x, fill_outside], fourierTail_eq_sum]
      exact (sum_eq_zero fun β hβ => by
        rw [fpFourierCoeff_eval_eq_zero_of_depth_lt t (hd.trans_le (mem_filter.1 hβ).2),
          norm_zero, zero_pow two_ne_zero]).le
    · exact fourierTail_le_one (fun x => hf1 _) s
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (Nat.choose_pos hℓn))
  calc (n.choose ℓ : ℝ) * fourierTail f k
      = ∑ α with k ≤ #(freqSupp α), (n.choose ℓ : ℝ) * ‖fourierCoeff f (zmodPiChar α)‖ ^ 2 := by
        rw [fourierTail_eq_sum, mul_sum]
    _ ≤ ∑ α, 2 * ∑ J ∈ P with s ≤ #(freqSupp α ∩ J), ‖fourierCoeff f (zmodPiChar α)‖ ^ 2 :=
        (sum_le_sum fun α hα => (mul_le_mul_of_nonneg_right (hhit α (mem_filter.1 hα).2)
          (sq_nonneg _)).trans_eq (by rw [mul_assoc, ← nsmul_eq_mul, ← sum_const])).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
    _ = 2 * ((p : ℝ) ^ n)⁻¹ * ∑ J ∈ P, ∑ z, fourierTail (fun x => f (J.piecewise x z)) s := by
        rw [← mul_sum, mul_assoc]
        refine congrArg (2 * ·) ?_
        calc _ = ∑ J ∈ P, ∑ α with s ≤ #(freqSupp α ∩ J), ‖fourierCoeff f (zmodPiChar α)‖ ^ 2 := by
              simp_rw [sum_filter]
              exact sum_comm
          _ = _ := (sum_congr rfl fun J _ => (avg_fpFourierTail_restrictFp f J s).symm).trans
              (mul_sum ..).symm
    _ ≤ 2 * ((p : ℝ) ^ n)⁻¹ * ((p : ℝ) ^ ℓ * (#Bad : ℝ)) :=
        (mul_le_mul_of_nonneg_left (sum_le_sum fun J _ =>
          (sum_le_sum fun z _ => hpt J z).trans_eq (sum_boole ..)) (by positivity)).trans_eq
          (congrArg (2 * ((p : ℝ) ^ n)⁻¹ * ·) <| by
            exact_mod_cast sum_card_filter_outside ℓ (fun ρ => ¬ ShallowFp s ρ C.eval))
    _ ≤ (n.choose ℓ : ℝ) * (2 * (C.size : ℝ) / (2 : ℝ) ^ s) := by
        have hsw : (2 : ℝ) ^ s * (#Bad : ℝ) ≤
            (C.size : ℝ) * ((n.choose ℓ : ℝ) * (p : ℝ) ^ (n - ℓ)) := by
          have h := fpCircuit_card_not_shallow_le hs C
          dsimp only at h
          rw [card_withFree] at h
          exact_mod_cast h
        rw [show (p : ℝ) ^ n = (p : ℝ) ^ ℓ * (p : ℝ) ^ (n - ℓ) by
          rw [← pow_add, Nat.add_sub_of_le hℓn], mul_div_assoc', le_div_iff₀ (by positivity)]
        calc _ = 2 * ((p : ℝ) ^ (n - ℓ))⁻¹ * ((2 : ℝ) ^ s * (#Bad : ℝ)) := by field_simp
          _ ≤ 2 * ((p : ℝ) ^ (n - ℓ))⁻¹ *
                ((C.size : ℝ) * ((n.choose ℓ : ℝ) * (p : ℝ) ^ (n - ℓ))) :=
              mul_le_mul_of_nonneg_left hsw (by positivity)
          _ = _ := by field_simp

end Cslib.Circuits.Boolean.FpFourierSwitching

