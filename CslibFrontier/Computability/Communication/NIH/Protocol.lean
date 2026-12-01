/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Streaming.MultiPass
public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multiparty Number-in-Hand Communication Protocols and Multi-Pass Streaming Simulation

This module formalizes deterministic and public-coin `K`-player number-in-hand (NIH) communication
protocols, the rectangle discrepancy method, Yao's minimax averaging principle, and the reduction
from `K`-part `p`-pass streaming algorithms to `K`-player NIH protocols.

## Main definitions

* `NIHProtocol`: deterministic `K`-player number-in-hand protocol tree (`output` and `speak`),
  with execution `NIHProtocol.run`, worst-case communication cost `NIHProtocol.depth`, multi-bit
  broadcast `NIHProtocol.sendBits`, and leaf-rectangle partition `NIHProtocol.leaves`.
* `RandNIHProtocol`, `RandNIHProtocol.CostLE`: public-coin randomized `K`-player NIH protocols
  and worst-case bit-cost bounds.
* `detAdv`, `randAdv`: distributional distinguishing advantage between two input distributions.
* `fullStream`, `toNIHProtocol`: `K`-player NIH simulation of `p` passes of a `b`-bit streaming
  algorithm over a `K`-part concatenated stream.

## Main results

* `NIHProtocol.run_sendBits`, `NIHProtocol.depth_sendBits_le`: correctness and depth bound for
  `b`-bit broadcasts.
* `discrepancy_of_partition`, `discrepancy_method`: the
  distributional advantage of a deterministic NIH protocol is at most half the total discrepancy
  across its leaf rectangles, with equality under optimal leaf labels.
* `exists_det_protocol_adv_ge`: Yao averaging for public-coin NIH protocols.
* `depth_toNIHProtocol_le`, `run_toNIHProtocol`: a `p`-pass `b`-bit streaming algorithm over a
  `K`-part stream is simulated exactly by a `K`-player NIH protocol of depth at most
  `(p * K - 1) * b + 1`.
-/

public section

namespace Cslib.Communication.NIH

open Finset
open scoped BigOperators

universe u v w

/-- A deterministic multi-party number-in-hand (NIH) communication protocol tree for players
indexed by `ι`, with private input types `X i` and output type `Z`. At each internal node, player
`i` broadcasts one bit depending only on their own input `x i`. -/
inductive NIHProtocol {ι : Type u} (X : ι → Type v) (Z : Type w) : Type (max u v w) where
  /-- Leaf outputting `z : Z`. -/
  | output (z : Z) : NIHProtocol X Z
  /-- Player `i` broadcasts `send (x i) : Bool`, branching to `p₀` (on `false`) or `p₁` (`true`). -/
  | speak (i : ι) (send : X i → Bool) (p₀ p₁ : NIHProtocol X Z) : NIHProtocol X Z

namespace NIHProtocol

section General

variable {ι : Type u} {X : ι → Type v} {Z : Type w}

/-- Execute an NIH protocol on input tuple `x : ∀ i, X i`. -/
@[expose] def run : NIHProtocol X Z → (∀ i, X i) → Z
  | output z, _ => z
  | speak i send p₀ p₁, x => cond (send (x i)) (p₁.run x) (p₀.run x)

/-- Worst-case communication cost (tree depth, i.e. total bits broadcast). -/
@[expose] def depth : NIHProtocol X Z → ℕ
  | output _ => 0
  | speak _ _ p₀ p₁ => max p₀.depth p₁.depth + 1

@[simp] theorem run_output (z : Z) (x : ∀ i, X i) : (output z : NIHProtocol X Z).run x = z := rfl

@[simp] theorem run_speak (i : ι) (send : X i → Bool) (p₀ p₁ : NIHProtocol X Z)
    (x : ∀ j, X j) :
    (speak i send p₀ p₁).run x = cond (send (x i)) (p₁.run x) (p₀.run x) := rfl

@[simp] theorem depth_output (z : Z) : (output z : NIHProtocol X Z).depth = 0 := rfl

@[simp] theorem depth_speak (i : ι) (send : X i → Bool) (p₀ p₁ : NIHProtocol X Z) :
    (speak i send p₀ p₁).depth = max p₀.depth p₁.depth + 1 := rfl

end General

variable {K : ℕ} {X : Fin K → Type*} {Z : Type*}

/-- Player `i` broadcasts `b` bits computed from their private input `x i`. -/
def sendBits (i : Fin K) : (b : ℕ) → (X i → Cslib.BitString b) →
    (Cslib.BitString b → NIHProtocol X Z) → NIHProtocol X Z
  | 0, _, cont => cont (fun j => j.elim0)
  | b + 1, enc, cont =>
      speak i (fun xi => enc xi 0)
        (sendBits i b (fun xi j => enc xi j.succ) fun w =>
          cont (Fin.cons false w))
        (sendBits i b (fun xi j => enc xi j.succ) fun w =>
          cont (Fin.cons true w))

theorem run_sendBits (i : Fin K) (b : ℕ) (enc : X i → Cslib.BitString b)
    (cont : Cslib.BitString b → NIHProtocol X Z) (x : ∀ j, X j) :
    (sendBits i b enc cont).run x = (cont (enc (x i))).run x := by
  induction b with
  | zero =>
    simp only [sendBits]
    congr 2
    funext j
    exact j.elim0
  | succ b ih =>
    simp only [sendBits, run_speak]
    cases h : enc (x i) 0
    · simp only [Bool.cond_false, ih]
      congr 2
      funext j
      refine Fin.cases ?_ (fun k => rfl) j
      exact h.symm
    · simp only [Bool.cond_true, ih]
      congr 2
      funext j
      refine Fin.cases ?_ (fun k => rfl) j
      exact h.symm

theorem depth_sendBits_le (i : Fin K) (b : ℕ) (enc : X i → Cslib.BitString b)
    (cont : Cslib.BitString b → NIHProtocol X Z) {d : ℕ}
    (hcont : ∀ w, (cont w).depth ≤ d) :
    (sendBits i b enc cont).depth ≤ b + d := by
  induction b with
  | zero => simpa [sendBits] using hcont _
  | succ b ih =>
    simp only [sendBits, depth_speak]
    have h0 := ih (fun xi j => enc xi j.succ) (fun w => cont (Fin.cons false w))
      (fun w => hcont _)
    have h1 := ih (fun xi j => enc xi j.succ) (fun w => cont (Fin.cons true w))
      (fun w => hcont _)
    omega

/-- Leaf rectangles and output bits of a deterministic `NIHProtocol` starting from rectangle `R`. -/
def leaves [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] :
    NIHProtocol X Bool → (∀ i, Finset (X i)) → List ((∀ i, Finset (X i)) × Bool)
  | .output b, R => [(R, b)]
  | .speak i send p₀ p₁, R =>
      let R₀ := Function.update R i ((R i).filter fun x => send x = false)
      let R₁ := Function.update R i ((R i).filter fun x => send x = true)
      p₀.leaves R₀ ++ p₁.leaves R₁

theorem leaves_spec [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (prot : NIHProtocol X Bool) (R : ∀ i, Finset (X i)) :
    (∀ x : ∀ i, X i, (∀ i, x i ∈ R i) →
      ∃ p ∈ prot.leaves R, (∀ i, x i ∈ p.1 i)) ∧
    (∀ p ∈ prot.leaves R, ∀ i, p.1 i ⊆ R i) ∧
    ((prot.leaves R).Pairwise fun p q => Disjoint (Fintype.piFinset p.1) (Fintype.piFinset q.1)) ∧
    (∀ p ∈ prot.leaves R, ∀ x : ∀ i, X i, (∀ i, x i ∈ p.1 i) → prot.run x = p.2) := by
  induction prot generalizing R with
  | output b =>
    refine ⟨fun x hx => ⟨(R, b), List.mem_cons_self .., hx⟩,
      fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact fun _ => Subset.rfl,
      by simp [NIHProtocol.leaves],
      fun p hp x _ => by rcases List.mem_singleton.mp hp with rfl; rfl⟩
  | speak i send p₀ p₁ ih₀ ih₁ =>
    set R₀ := Function.update R i ((R i).filter fun x => send x = false)
    set R₁ := Function.update R i ((R i).filter fun x => send x = true)
    rcases ih₀ R₀ with ⟨hcov₀, hsub₀, hdisj₀, hrun₀⟩
    rcases ih₁ R₁ with ⟨hcov₁, hsub₁, hdisj₁, hrun₁⟩
    have hR₀_sub (j : Fin K) : R₀ j ⊆ R j := by
      by_cases hji : j = i
      · subst hji; simp [R₀, filter_subset]
      · simp [R₀, hji]
    have hR₁_sub (j : Fin K) : R₁ j ⊆ R j := by
      by_cases hji : j = i
      · subst hji; simp [R₁, filter_subset]
      · simp [R₁, hji]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      cases hs : send (x i)
      · have hx₀ : ∀ j, x j ∈ R₀ j := fun j => by
          by_cases hji : j = i
          · subst hji; simp [R₀, hx j, hs]
          · simp [R₀, hji, hx j]
        obtain ⟨p, hp, hxp⟩ := hcov₀ x hx₀
        exact ⟨p, List.mem_append_left _ hp, hxp⟩
      · have hx₁ : ∀ j, x j ∈ R₁ j := fun j => by
          by_cases hji : j = i
          · subst hji; simp [R₁, hx j, hs]
          · simp [R₁, hji, hx j]
        obtain ⟨p, hp, hxp⟩ := hcov₁ x hx₁
        exact ⟨p, List.mem_append_right _ hp, hxp⟩
    · intro p hp j
      rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact (hsub₀ p hp₀ j).trans (hR₀_sub j)
      · exact (hsub₁ p hp₁ j).trans (hR₁_sub j)
    · rw [NIHProtocol.leaves, List.pairwise_append]
      refine ⟨hdisj₀, hdisj₁, fun p hp₀ q hp₁ => ?_⟩
      rw [Finset.disjoint_left]
      intro x hxp hxq
      have h1 : x i ∈ R i ∧ send (x i) = false := by
        simpa [R₀] using hsub₀ p hp₀ i (Fintype.mem_piFinset.mp hxp i)
      have h2 : x i ∈ R i ∧ send (x i) = true := by
        simpa [R₁] using hsub₁ q hp₁ i (Fintype.mem_piFinset.mp hxq i)
      have hc := h1.2; rw [hc] at h2; cases h2.2
    · intro p hp x hxp
      rcases List.mem_append.mp hp with hp₀ | hp₁
      · have h1 : x i ∈ R i ∧ send (x i) = false := by
          simpa [R₀] using hsub₀ p hp₀ i (hxp i)
        rw [NIHProtocol.run_speak, h1.2]
        exact hrun₀ p hp₀ x hxp
      · have h2 : x i ∈ R i ∧ send (x i) = true := by
          simpa [R₁] using hsub₁ p hp₁ i (hxp i)
        rw [NIHProtocol.run_speak, h2.2]
        exact hrun₁ p hp₁ x hxp

end NIHProtocol

/-- A public-coin randomized `K`-player NIH protocol: a probability distribution over deterministic
protocols. -/
abbrev RandNIHProtocol {K : ℕ} (X : Fin K → Type*) (Z : Type*) : Type _ :=
  PMF (NIHProtocol X Z)

/-- Every deterministic protocol in the support of `μ` has communication depth at most `c`. -/
def RandNIHProtocol.CostLE {K : ℕ} {X : Fin K → Type*} {Z : Type*}
    (μ : RandNIHProtocol X Z) (c : ℕ) : Prop :=
  ∀ prot ∈ μ.support, prot.depth ≤ c

theorem RandNIHProtocol.costLE_iff {K : ℕ} {X : Fin K → Type*} {Z : Type*}
    {μ : RandNIHProtocol X Z} {c : ℕ} :
    μ.CostLE c ↔ ∀ prot ∈ μ.support, prot.depth ≤ c :=
  Iff.rfl

/-- Distributional distinguishing advantage of a deterministic NIH protocol. -/
noncomputable def detAdv {K : ℕ} {X : Fin K → Type*} (D₁ D₀ : PMF (∀ i, X i))
    (prot : NIHProtocol X Bool) : ℝ :=
  |(D₁.toOuterMeasure {y | prot.run y = true}).toReal -
    (D₀.toOuterMeasure {y | prot.run y = true}).toReal|

/-- Distributional distinguishing advantage of a public-coin randomized NIH protocol. -/
noncomputable def randAdv {K : ℕ} {X : Fin K → Type*} (D₁ D₀ : PMF (∀ i, X i))
    (μ : RandNIHProtocol X Bool) : ℝ :=
  |((μ.bind fun prot => D₁.map prot.run).toOuterMeasure {true}).toReal -
    ((μ.bind fun prot => D₀.map prot.run).toOuterMeasure {true}).toReal|

/-- Discrepancy inequality on any finite disjoint partition `L` on which `f` is constant. -/
theorem discrepancy_of_partition {α : Type*}
    (D₁ D₀ : PMF α) (f : α → Bool) (L : List (Finset α × Bool))
    (hcov : ∀ x : α, ∃ p ∈ L, x ∈ p.1)
    (hdisj : L.Pairwise fun p q => Disjoint p.1 q.1)
    (hconst : ∀ p ∈ L, ∀ x ∈ p.1, f x = p.2) :
    |(D₁.toOuterMeasure {x | f x = true}).toReal -
      (D₀.toOuterMeasure {x | f x = true}).toReal| ≤
      (1 / 2 : ℝ) * (L.map fun p =>
        |(D₁.toOuterMeasure (p.1 : Set α)).toReal -
          (D₀.toOuterMeasure (p.1 : Set α)).toReal|).sum := by
  classical
  have hmeas_sum (D : PMF α) (L' : List (Finset α × Bool))
      (hd : L'.Pairwise fun p q => Disjoint p.1 q.1) :
      (D.toOuterMeasure ((L'.foldr (fun p acc => p.1 ∪ acc) ∅ : Finset α) : Set α)).toReal =
        (L'.map fun p => (D.toOuterMeasure (p.1 : Set α)).toReal).sum := by
    induction L' with
    | nil => simp
    | cons a t ih =>
      rw [List.pairwise_cons] at hd
      have hdisj_a : Disjoint a.1 (t.foldr (fun p acc => p.1 ∪ acc) ∅) := by
        rw [Finset.disjoint_left]
        intro x hxa hxt
        have hmem_fold : ∀ (M : List (Finset α × Bool)),
            x ∈ M.foldr (fun p acc => p.1 ∪ acc) ∅ → ∃ p ∈ M, x ∈ p.1 := by
          intro M
          induction M with
          | nil => intro h; simp at h
          | cons b s ihs =>
            intro h
            rcases mem_union.mp h with hb | hs
            · exact ⟨b, List.mem_cons_self .., hb⟩
            · obtain ⟨p, hp, hxp⟩ := ihs hs
              exact ⟨p, List.mem_cons_of_mem _ hp, hxp⟩
        obtain ⟨p, hp, hxp⟩ := hmem_fold t hxt
        exact Finset.disjoint_left.mp (hd.1 p hp) hxa hxp
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      have hadd : D.toOuterMeasure ((a.1 ∪ t.foldr (fun p acc => p.1 ∪ acc) ∅ : Finset α) : Set α) =
          D.toOuterMeasure (a.1 : Set α) +
            D.toOuterMeasure ((t.foldr (fun p acc => p.1 ∪ acc) ∅ : Finset α) : Set α) := by
        rw [PMF.toOuterMeasure_apply_finset, PMF.toOuterMeasure_apply_finset,
          PMF.toOuterMeasure_apply_finset, Finset.sum_union hdisj_a]
      rw [hadd, ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top D _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top D _), ih hd.2]
  have hmem_fold_iff (M : List (Finset α × Bool)) (x : α) :
      x ∈ M.foldr (fun p acc => p.1 ∪ acc) ∅ ↔ ∃ p ∈ M, x ∈ p.1 := by
    induction M with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldr_cons, mem_union, ih, List.mem_cons, exists_eq_or_imp]
  have huniv : ((L.foldr (fun p acc => p.1 ∪ acc) ∅ : Finset α) : Set α) = Set.univ := by
    ext x; simp [hmem_fold_iff, hcov x]
  have hsum_all (D : PMF α) : (L.map fun p => (D.toOuterMeasure (p.1 : Set α)).toReal).sum = 1 := by
    have huniv_one : D.toOuterMeasure Set.univ = 1 := by
      rw [PMF.toOuterMeasure_apply_eq_one_iff]; exact Set.subset_univ _
    rw [← hmeas_sum D L hdisj, huniv, huniv_one, ENNReal.toReal_one]
  set Lt := L.filter fun p => p.2 = true
  set Lf := L.filter fun p => p.2 = false
  have htrue_set : {x : α | f x = true} =
      ((Lt.foldr (fun p acc => p.1 ∪ acc) ∅ : Finset α) : Set α) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, hmem_fold_iff, Lt, List.mem_filter,
      decide_eq_true_eq]
    constructor
    · intro hfx
      obtain ⟨p, hpL, hxp⟩ := hcov x
      exact ⟨p, ⟨hpL, (hconst p hpL x hxp).symm.trans hfx⟩, hxp⟩
    · rintro ⟨p, ⟨hpL, hp2⟩, hxp⟩
      exact (hconst p hpL x hxp).trans hp2
  have hsplit_sum (g : Finset α × Bool → ℝ) (M : List (Finset α × Bool)) :
      (M.map g).sum = ((M.filter fun p => p.2 = true).map g).sum +
        ((M.filter fun p => p.2 = false).map g).sum := by
    induction M with
    | nil => simp
    | cons a t ih => cases ha : a.2 <;> simp [ha, ih] <;> ring
  let Δ (p : Finset α × Bool) : ℝ :=
    (D₁.toOuterMeasure (p.1 : Set α)).toReal - (D₀.toOuterMeasure (p.1 : Set α)).toReal
  have hsum_sub (M : List (Finset α × Bool)) :
      (M.map Δ).sum =
        (M.map fun p => (D₁.toOuterMeasure (p.1 : Set α)).toReal).sum -
          (M.map fun p => (D₀.toOuterMeasure (p.1 : Set α)).toReal).sum := by
    induction M with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, Δ, ih]; ring
  have habs_sum_le (M : List (Finset α × Bool)) :
      |(M.map Δ).sum| ≤ (M.map fun p => |Δ p|).sum := by
    induction M with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (add_le_add le_rfl ih)
  have htot0 : (L.map Δ).sum = 0 := by rw [hsum_sub, hsum_all D₁, hsum_all D₀, sub_self]
  have hS_eq : (Lt.map Δ).sum = -((Lf.map Δ).sum) := by linarith [hsplit_sum Δ L]
  have hLHS : (D₁.toOuterMeasure {x | f x = true}).toReal -
      (D₀.toOuterMeasure {x | f x = true}).toReal = (Lt.map Δ).sum := by
    rw [htrue_set, hmeas_sum D₁ Lt (hdisj.filter _), hmeas_sum D₀ Lt (hdisj.filter _), hsum_sub]
  rw [hLHS]
  have h1 := habs_sum_le Lt
  have h2 := habs_sum_le Lf
  have h3 := hsplit_sum (fun p => |Δ p|) L
  have hneg : |(Lt.map Δ).sum| = |(Lf.map Δ).sum| := by rw [hS_eq, abs_neg]
  linarith

/-- Rectangle discrepancy bound for any deterministic `K`-player NIH protocol. -/
theorem discrepancy_method {K : ℕ} {X : Fin K → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (D₁ D₀ : PMF (∀ i, X i)) (prot : NIHProtocol X Bool) :
    detAdv D₁ D₀ prot ≤
      (1 / 2 : ℝ) * ((prot.leaves fun _ => univ).map fun p =>
        |(D₁.toOuterMeasure (Fintype.piFinset p.1 : Set (∀ i, X i))).toReal -
          (D₀.toOuterMeasure (Fintype.piFinset p.1 : Set (∀ i, X i))).toReal|).sum := by
  classical
  rcases prot.leaves_spec (fun _ => univ) with ⟨hcov, _, hdisj, hrun⟩
  let L := (prot.leaves fun _ => univ).map fun p => (Fintype.piFinset p.1, p.2)
  have h := discrepancy_of_partition D₁ D₀ prot.run L
    (fun x => by
      obtain ⟨p, hp, hxp⟩ := hcov x (fun _ => mem_univ _)
      exact ⟨(Fintype.piFinset p.1, p.2), List.mem_map.mpr ⟨p, hp, rfl⟩,
        Fintype.mem_piFinset.mpr hxp⟩)
    (by rw [List.pairwise_map]; exact hdisj)
    (fun q hq x hxq => by
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      exact hrun p hp x (Fintype.mem_piFinset.mp hxq))
  simpa only [detAdv, L, List.map_map, Function.comp_def] using h

/-- Yao averaging: every public-coin NIH protocol of cost at most `c` admits a deterministic
protocol of depth at most `c` with at least as large distributional advantage. -/
theorem exists_det_protocol_adv_ge {K : ℕ} {X : Fin K → Type*}
    (D₁ D₀ : PMF (∀ i, X i)) (μ : RandNIHProtocol X Bool) {c : ℕ} (hcost : μ.CostLE c) :
    ∃ prot : NIHProtocol X Bool, prot.depth ≤ c ∧ randAdv D₁ D₀ μ ≤ detAdv D₁ D₀ prot := by
  have hprob_eq (D : PMF (∀ i, X i)) :
      ((μ.bind fun prot => D.map prot.run).toOuterMeasure {true}).toReal =
        ∑' prot : NIHProtocol X Bool,
          (μ prot).toReal * (D.toOuterMeasure {y | prot.run y = true}).toReal := by
    rw [PMF.toOuterMeasure_bind_apply]
    have hfin (prot : NIHProtocol X Bool) :
        μ prot * (D.map prot.run).toOuterMeasure {true} ≠ ⊤ :=
      ENNReal.mul_ne_top (PMF.apply_ne_top μ prot)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    rw [ENNReal.tsum_toReal_eq hfin]
    congr 1; funext prot
    rw [ENNReal.toReal_mul, PMF.toOuterMeasure_map_apply]
    rfl
  have hμ_sum : Summable (fun prot : NIHProtocol X Bool => (μ prot).toReal) :=
    ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top : (∑' p, μ p) ≠ ⊤)
  have hμ_tsum : ∑' prot : NIHProtocol X Bool, (μ prot).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun p => PMF.apply_ne_top μ p), μ.tsum_coe, ENNReal.toReal_one]
  have hD_le1 (D : PMF (∀ i, X i)) (prot : NIHProtocol X Bool) :
      (D.toOuterMeasure {y | prot.run y = true}).toReal ≤ 1 := by
    have h1 : D.toOuterMeasure {y | prot.run y = true} ≤ 1 :=
      Cslib.Probability.PMF.toOuterMeasure_le_one D _
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
  have hsum1 : Summable fun prot =>
      (μ prot).toReal * (D₁.toOuterMeasure {y | prot.run y = true}).toReal :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun p => mul_le_of_le_one_right ENNReal.toReal_nonneg (hD_le1 D₁ p)) hμ_sum
  have hsum0 : Summable fun prot =>
      (μ prot).toReal * (D₀.toOuterMeasure {y | prot.run y = true}).toReal :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun p => mul_le_of_le_one_right ENNReal.toReal_nonneg (hD_le1 D₀ p)) hμ_sum
  have hsum_adv : Summable fun prot => (μ prot).toReal * detAdv D₁ D₀ prot := by
    refine Summable.of_nonneg_of_le
      (fun p => mul_nonneg ENNReal.toReal_nonneg (by rw [detAdv]; exact abs_nonneg _))
      (fun p => ?_) (hμ_sum.mul_left 2)
    have hbd : detAdv D₁ D₀ p ≤ 2 := by
      rw [detAdv]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
        linarith [hD_le1 D₁ p, hD_le1 D₀ p])
    calc (μ p).toReal * detAdv D₁ D₀ p ≤ (μ p).toReal * 2 :=
          mul_le_mul_of_nonneg_left hbd ENNReal.toReal_nonneg
      _ = 2 * (μ p).toReal := mul_comm _ _
  have hrand_le_tsum : randAdv D₁ D₀ μ ≤
      ∑' prot : NIHProtocol X Bool, (μ prot).toReal * detAdv D₁ D₀ prot := by
    rw [randAdv, hprob_eq D₁, hprob_eq D₀, ← hsum1.tsum_sub hsum0]
    have heq : (fun prot =>
          (μ prot).toReal * (D₁.toOuterMeasure {y | prot.run y = true}).toReal -
            (μ prot).toReal * (D₀.toOuterMeasure {y | prot.run y = true}).toReal) =
        fun prot => (μ prot).toReal *
          ((D₁.toOuterMeasure {y | prot.run y = true}).toReal -
            (D₀.toOuterMeasure {y | prot.run y = true}).toReal) := by
      funext prot; ring
    rw [heq]
    have habs_eq : (fun prot => |(μ prot).toReal *
          ((D₁.toOuterMeasure {y | prot.run y = true}).toReal -
            (D₀.toOuterMeasure {y | prot.run y = true}).toReal)|) =
        fun prot => (μ prot).toReal * detAdv D₁ D₀ prot := by
      funext prot; rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, detAdv]
    have hle := norm_tsum_le_tsum_norm (f := fun prot => (μ prot).toReal *
      ((D₁.toOuterMeasure {y | prot.run y = true}).toReal -
        (D₀.toOuterMeasure {y | prot.run y = true}).toReal))
      (by simpa only [Real.norm_eq_abs, habs_eq] using hsum_adv)
    simpa only [Real.norm_eq_abs, habs_eq] using hle
  by_contra hnone
  push Not at hnone
  have hlt_supp : ∀ prot ∈ μ.support, detAdv D₁ D₀ prot < randAdv D₁ D₀ μ := fun prot hp =>
    hnone prot (RandNIHProtocol.costLE_iff.mp hcost prot hp)
  obtain ⟨prot₀, hprot₀⟩ := μ.support_nonempty
  have hμ₀_pos : 0 < (μ prot₀).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff μ prot₀).mp hprot₀) (PMF.apply_ne_top μ prot₀)
  have hstrict : (∑' prot, (μ prot).toReal * detAdv D₁ D₀ prot) <
      ∑' prot, (μ prot).toReal * randAdv D₁ D₀ μ := by
    refine hsum_adv.tsum_lt_tsum (i := prot₀) (fun prot => ?_) ?_ (hμ_sum.mul_right _)
    · by_cases hp : prot ∈ μ.support
      · exact mul_le_mul_of_nonneg_left (hlt_supp prot hp).le ENNReal.toReal_nonneg
      · have h0 : μ prot = 0 := by simpa [PMF.mem_support_iff] using hp
        simp [h0]
    · exact mul_lt_mul_of_pos_left (hlt_supp prot₀ hprot₀) hμ₀_pos
  rw [tsum_mul_right, hμ_tsum, one_mul] at hstrict
  linarith

/-! ### Multi-Player Multi-Pass Streaming Simulation -/

/-- Concatenation of `K` player stream chunks `part i (x i)`. -/
def fullStream {K : ℕ} {X : Fin K → Type*} {α : Type*}
    (part : ∀ i : Fin K, X i → List α) (x : ∀ i, X i) : List α :=
  (List.finRange K).flatMap fun i => part i (x i)

private theorem prefix_flatMap_take {α β : Type*} (f : α → List β) (l : List α) (m : ℕ) :
    (l.take m).flatMap f <+: l.flatMap f :=
  ⟨(l.drop m).flatMap f, by rw [← List.flatMap_append, List.take_append_drop]⟩

private noncomputable def simTurns {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) (p M b : ℕ) (enc : σ → Cslib.BitString b)
    (hK : 0 < K) (part : ∀ i : Fin K, X i → List α) (dec : β → Bool) :
    ℕ → ℕ → σ → NIHProtocol X Bool
  | 0, t, q =>
      let i : Fin K := ⟨t % K, Nat.mod_lt t hK⟩
      NIHProtocol.speak i
        (fun xi => dec (A.output (A.endPass (A.stateFrom q (part i xi)))))
        (NIHProtocol.output false) (NIHProtocol.output true)
  | rem + 1, t, q =>
      let i : Fin K := ⟨t % K, Nat.mod_lt t hK⟩
      NIHProtocol.sendBits i b
        (fun xi =>
          let q' := A.stateFrom q (part i xi)
          enc (if t % K + 1 = K then A.endPass q' else q'))
        (fun w => simTurns A p M b enc hK part dec rem (t + 1) (A.decode p M b enc w))

/-- `K`-player NIH protocol simulating `p` passes of a `b`-bit streaming algorithm `A` over
`fullStream part x` and applying decision function `dec` to the output. -/
noncomputable def toNIHProtocol {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) (p M b : ℕ) (enc : σ → Cslib.BitString b)
    (hK : 0 < K) (part : ∀ i : Fin K, X i → List α) (dec : β → Bool) :
    NIHProtocol X Bool :=
  simTurns A p M b enc hK part dec (p * K - 1) 0 A.init

private theorem depth_simTurns_le {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) (p M b : ℕ) (enc : σ → Cslib.BitString b)
    (hK : 0 < K) (part : ∀ i : Fin K, X i → List α) (dec : β → Bool)
    (rem t : ℕ) (q : σ) :
    (simTurns A p M b enc hK part dec rem t q).depth ≤ rem * b + 1 := by
  induction rem generalizing t q with
  | zero => simp [simTurns]
  | succ rem ih =>
    simp only [simTurns]
    exact (NIHProtocol.depth_sendBits_le _ _ _ _ fun w => ih (t + 1) _).trans
      (le_of_eq (by ring))

/-- The `K`-player simulation of `p` passes of a `b`-bit streaming algorithm has depth at most
`(p * K - 1) * b + 1`. -/
theorem depth_toNIHProtocol_le {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) (p M b : ℕ) (enc : σ → Cslib.BitString b)
    (hK : 0 < K) (part : ∀ i : Fin K, X i → List α) (dec : β → Bool) :
    (toNIHProtocol A p M b enc hK part dec).depth ≤ (p * K - 1) * b + 1 :=
  depth_simTurns_le A p M b enc hK part dec (p * K - 1) 0 A.init

private theorem run_simTurns {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) {p M b : ℕ} {enc : σ → Cslib.BitString b}
    (henc : Set.InjOn enc (A.reachable p M)) (hK : 0 < K)
    (part : ∀ i : Fin K, X i → List α) (dec : β → Bool)
    {x : ∀ i, X i} (hm : (fullStream part x).length ≤ M)
    (rem t : ℕ) (ht : t + rem + 1 = p * K) :
    (simTurns A p M b enc hK part dec rem t
      (A.stateFrom (A.passes (fullStream part x) (t / K))
        (((List.finRange K).take (t % K)).flatMap fun j => part j (x j)))).run x =
      dec (A.run p (fullStream part x)) := by
  set s := fullStream part x
  induction rem generalizing t with
  | zero =>
    have ht_eq : t + 1 = p * K := by omega
    have hmod : t % K + 1 = K := by
      have h1 : (t + 1) % K = 0 := by rw [ht_eq, Nat.mul_mod_left]
      have h2 : t % K < K := Nat.mod_lt t hK
      have h3 : (t % K + 1) % K = 0 := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h1
      by_contra hne
      have hlt : t % K + 1 < K := by omega
      rw [Nat.mod_eq_of_lt hlt] at h3
      omega
    have hdiv : t / K + 1 = p := by
      have h1 := Nat.div_add_mod t K
      have h2 : K * (t / K + 1) = K * p := by nlinarith
      exact Nat.eq_of_mul_eq_mul_left hK h2
    have hstep :
        A.stateFrom (A.stateFrom (A.passes s (t / K))
          (((List.finRange K).take (t % K)).flatMap fun j => part j (x j)))
          (part ⟨t % K, Nat.mod_lt t hK⟩ (x ⟨t % K, Nat.mod_lt t hK⟩)) =
        A.stateFrom (A.passes s (t / K)) s := by
      rw [← A.stateFrom_append]
      congr 1
      have htake : ((List.finRange K).take (t % K)).flatMap (fun j => part j (x j)) ++
            part ⟨t % K, Nat.mod_lt t hK⟩ (x ⟨t % K, Nat.mod_lt t hK⟩) =
          ((List.finRange K).take (t % K + 1)).flatMap fun j => part j (x j) := by
        rw [List.take_succ_finRange (Nat.mod_lt t hK), List.flatMap_append]
        simp
      rw [htake, hmod, List.take_of_length_le (by simp)]
      rfl
    simp only [simTurns, NIHProtocol.run_speak, NIHProtocol.run_output]
    rw [hstep, ← Cslib.Streaming.MultiPass.pass, ← Cslib.Streaming.MultiPass.passes_succ,
      hdiv, ← Cslib.Streaming.MultiPass.run]
    cases dec (A.run p s) <;> rfl
  | succ rem ih =>
    simp only [simTurns, NIHProtocol.run_sendBits]
    have ht_lt : t < p * K := by omega
    have hdiv_lt : t / K < p := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hstep :
        A.stateFrom (A.stateFrom (A.passes s (t / K))
          (((List.finRange K).take (t % K)).flatMap fun j => part j (x j)))
          (part ⟨t % K, Nat.mod_lt t hK⟩ (x ⟨t % K, Nat.mod_lt t hK⟩)) =
        A.stateFrom (A.passes s (t / K))
          (((List.finRange K).take (t % K + 1)).flatMap fun j => part j (x j)) := by
      rw [← A.stateFrom_append]
      congr 1
      rw [List.take_succ_finRange (Nat.mod_lt t hK), List.flatMap_append]
      simp
    rw [hstep]
    by_cases hmod : t % K + 1 = K
    · rw [ite_eq_left_iff.mpr fun h => absurd hmod h]
      have htake_full :
          ((List.finRange K).take (t % K + 1)).flatMap (fun j => part j (x j)) = s := by
        rw [hmod, List.take_of_length_le (by simp)]; rfl
      rw [htake_full, ← Cslib.Streaming.MultiPass.pass, ← Cslib.Streaming.MultiPass.passes_succ]
      have hdiv_succ : (t + 1) / K = t / K + 1 := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K + 1) := by linarith
        rw [h2, Nat.mul_div_right _ hK]
      have hmod_succ : (t + 1) % K = 0 := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K + 1) := by linarith
        rw [h2, Nat.mul_mod_right]
      have hdiv_next_lt : t / K + 1 < p := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 < p * K := by omega
        nlinarith
      rw [A.decode_enc henc (A.passes_mem_reachable hm hdiv_next_lt)]
      have hrec := ih (t + 1) (by omega)
      rw [hdiv_succ, hmod_succ] at hrec
      simpa using hrec
    · rw [ite_eq_right_iff.mpr fun h => absurd h hmod]
      have hmod_lt : t % K + 1 < K := by have := Nat.mod_lt t hK; omega
      have hdiv_same : (t + 1) / K = t / K := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K) + (t % K + 1) := by omega
        rw [h2, Nat.mul_add_div hK, Nat.div_eq_of_lt hmod_lt, add_zero]
      have hmod_same : (t + 1) % K = t % K + 1 := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K) + (t % K + 1) := by omega
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
      have hpref :
          ((List.finRange K).take (t % K + 1)).flatMap (fun j => part j (x j)) <+: s :=
        prefix_flatMap_take (fun j => part j (x j)) (List.finRange K) (t % K + 1)
      rw [A.decode_enc henc (A.stateFrom_mem_reachable hm hdiv_lt hpref)]
      have hrec := ih (t + 1) (by omega)
      rw [hdiv_same, hmod_same] at hrec
      exact hrec

/-- Exact correctness of `toNIHProtocol`: whenever `enc` is injective on `A.reachable p M` and
`fullStream part x` has length at most `M`, the `K`-player simulation outputs
`dec (A.run p (fullStream part x))`. -/
theorem run_toNIHProtocol {σ α β : Type*} {K : ℕ} {X : Fin K → Type*}
    (A : Cslib.Streaming.MultiPass σ α β) {p M b : ℕ} (hp : 0 < p)
    {enc : σ → Cslib.BitString b} (henc : Set.InjOn enc (A.reachable p M))
    (hK : 0 < K) (part : ∀ i : Fin K, X i → List α) (dec : β → Bool)
    {x : ∀ i, X i} (hm : (fullStream part x).length ≤ M) :
    (toNIHProtocol A p M b enc hK part dec).run x = dec (A.run p (fullStream part x)) := by
  have h1 : 0 + (p * K - 1) + 1 = p * K := by
    have : 1 ≤ p * K := Nat.mul_pos hp hK
    omega
  have h := run_simTurns A henc hK part dec hm (p * K - 1) 0 h1
  simpa [toNIHProtocol] using h

end Cslib.Communication.NIH
