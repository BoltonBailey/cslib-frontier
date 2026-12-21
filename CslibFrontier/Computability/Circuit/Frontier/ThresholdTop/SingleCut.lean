/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation
public import CslibFrontier.Computability.Circuit.Frontier.Ledger.Sweep
public import CslibFrontier.Computability.Circuit.Frontier.ThresholdTop.HalfspaceComb
public import CslibFrontier.Computability.Communication.SignRank
public import CslibFrontier.Computability.DecisionTree.Leaves
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Components
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound
import CslibFrontier.Computability.Circuit.Frontier.ThresholdTop.Internal.LiveCut
import CslibFrontier.Computability.DecisionTree.Separable
import CslibFrontier.Foundations.Analysis.Asymptotics.Eventually
import CslibFrontier.Foundations.Data.Set.Card
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog

/-!
# Single-cut sign-rank and adaptive threshold decision-tree bounds

Single-cut sign-rank bounds for `1`-halfspace combinations and single-perceptron `ThresholdTop`
circuits, together with cut-fiber separable-tree reductions and quadratic-form / `hardForm`
inner-gate lower bounds for adaptive wire-threshold decision trees.

## Main results

* `Cslib.Circuits.Frontier.signRank_le_two_of_isHalfspaceComb_one`,
  `Cslib.Circuits.Frontier.signRank_thresholdTop_le`: single-cut sign-rank bounds.
* `Cslib.Circuits.Frontier.card_le_card_pow_edgeCut_mul_leafCount_sq`,
  `Cslib.Circuits.Frontier.two_pow_cutRank_le_of_thresholdTree_quadForm`: single-cut leaf-count and
  quadratic-form cut-rank bounds for adaptive threshold trees.
* `Cslib.Circuits.Frontier.eventually_lt_innerSize_thresholdTree_quadForm_of_layoutBound`,
  `Cslib.Circuits.Frontier.eventually_lt_innerSize_thresholdTree_hardForm`,
  `Cslib.Circuits.Frontier.eventually_lt_innerSize_thresholdTop_hardForm_of_layoutBound`,
  `Cslib.Circuits.Frontier.eventually_lt_innerSize_thresholdTop_hardForm`,
  `Cslib.Circuits.Frontier.eventually_lt_innerSize_thresholdTop_hardForm_189399`: asymptotic
  inner-gate lower bounds on quadratic forms and `hardForm`.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Filter Asymptotics Real ThresholdTop.Internal Cslib.ForMathlib.Asymptotics
open scoped Finset Matrix

universe u v w

/-! ### Cut-fiber rectangle decomposition and separable-tree reduction -/

private theorem cutFiber_eq_rectangle {σ : Signature.{v}} {U : Type u} {n g : ℕ}
    (p : Program σ n g) (I : Interpretation σ U)
    (P : Set (Compiler.Vertex (liveCirc p))) (τ : (liveNet p U).edgeCut P → U) :
    {z : Fin n → U | (fun e => p.trace I z e.val.signal.val) = τ} =
      rectangle ((liveNet p U).readIn P)
        {a | ∃ x : Fin n → U, ((liveNet p U).readIn P).domRestrict x = a ∧
          (fun e => p.trace I x e.val.signal.val) = τ}
        {b | ∃ y : Fin n → U, ((liveNet p U).readIn P)ᶜ.domRestrict y = b ∧
          (fun e => p.trace I y e.val.signal.val) = τ} := by
  ext z
  refine ⟨fun hz => ⟨⟨z, rfl, hz⟩, ⟨z, rfl, hz⟩⟩, ?_⟩
  rintro ⟨⟨x, hxa, hxτ⟩, ⟨y, hyb, hyτ⟩⟩
  have hsp := (unitLedger p I).trace_of_splice (x := x) (y := y) rfl rfl
    (fun e he => (congrFun hxτ ⟨e, he⟩).trans (congrFun hyτ ⟨e, he⟩).symm)
    (domRestrict_eq_domRestrict_iff.mp hxa.symm)
    (domRestrict_eq_domRestrict_iff.mp hyb.symm)
  ext e
  by_cases hw : e.val.signal.val ∈ wiresIn P
  · exact ((hsp e.val.signal.val).1 hw).trans (congrFun hxτ e)
  · exact ((hsp e.val.signal.val).2 hw).trans (congrFun hyτ e)

open Classical in
private theorem exists_separableTree_on_cut {σ : Signature.{v}} {U : Type u} {Q : Type w}
    {β : Type*} {n g : ℕ} (t : DecisionTree Q β) (weight : Q → Wire n g → U → ℝ) (bias : Q → ℝ)
    (p : Program σ n g) (I : Interpretation σ U)
    (P : Set (Compiler.Vertex (liveCirc p))) (τ : (liveNet p U).edgeCut P → U) :
    ∃ s : DecisionTree (SeparableComparison ((liveNet p U).readIn P → U)
        (↥((liveNet p U).readIn P)ᶜ → U)) β,
      s.leafCount = t.leafCount ∧
      ∀ z : Fin n → U, (fun e => p.trace I z e.val.signal.val) = τ →
        s.eval (fun q => q.eval (((liveNet p U).readIn P).domRestrict z)
          (((liveNet p U).readIn P)ᶜ.domRestrict z)) =
        t.eval (fun q => decide (0 ≤ bias q + ∑ w : Wire n g, weight q w (p.trace I z w))) := by
  obtain ⟨φ, ψ, h⟩ := exists_scores_on_cut weight bias p I P τ
  refine ⟨t.mapQueries fun q => ⟨φ q, ψ q, 0⟩, DecisionTree.leafCount_mapQueries _ _,
    fun z hz => ?_⟩
  simp only [DecisionTree.eval_mapQueries, Function.comp_def, SeparableComparison.eval, h z hz]

/-! ### Single-cut sign-rank bounds -/

private theorem exists_mul_signRepresents_of_isHalfspaceComb_one {α β : Type*}
    [Finite α] [Finite β] {f : α → β → Bool} (hf : IsHalfspaceComb 1 f) :
    ∃ (U_mat : Matrix α (Fin 2) ℝ) (V_mat : Matrix (Fin 2) β ℝ),
      Communication.SignRepresents (U_mat * V_mat) f := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  obtain ⟨G, φ, ψ, h⟩ := hf
  obtain ⟨rk, hrk_iff⟩ := exists_orderRank_lt_iff (φ 0) (ψ 0)
  let Ucd (c d : ℝ) : Matrix α (Fin 2) ℝ :=
    fun a i => if i = 0 then c * ((rk (.inl a) : ℝ) + 1 / 2) + d else c
  let V₀ : Matrix (Fin 2) β ℝ := fun i b => if i = 0 then 1 else -(rk (.inr b) : ℝ)
  have hmul (c d : ℝ) (a : α) (b : β) :
      (Ucd c d * V₀) a b = c * ((rk (.inl a) : ℝ) - rk (.inr b) + 1 / 2) + d := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, Ucd, V₀, ↓reduceIte, one_ne_zero]
    ring
  have hfab (a : α) (b : β) : f a b = G fun _ => decide (rk (.inl a) < rk (.inr b)) := by
    simpa only [h a b] using congrArg G (funext fun r => by
      rw [Fin.eq_zero r]
      exact decide_eq_decide.mpr (hrk_iff a b))
  cases hb0 : G (fun _ => false) <;> cases hb1 : G (fun _ => true) <;>
    [refine ⟨Ucd 0 1, V₀, ?_⟩; refine ⟨Ucd 1 0, V₀, ?_⟩; refine ⟨Ucd (-1) 0, V₀, ?_⟩;
      refine ⟨Ucd 0 (-1), V₀, ?_⟩] <;>
  refine Communication.SignRepresents.iff_lt.mpr fun a b => ?_ <;>
  rw [hfab, hmul] <;>
  rcases lt_or_ge (rk (.inl a) : ℕ) (rk (.inr b) : ℕ) with hlt | hlt <;>
  simp only [Fin.lt_def, hlt, not_lt.mpr, decide_true, decide_false, hb0, hb1, Bool.false_eq_true,
    ↓reduceIte] <;>
  cast_linarith

/-- **Sign-rank of a two-party halfspace (`t = 1`).** Every `1`-halfspace combination over finite
domains has sign-rank at most `2`. -/
theorem signRank_le_two_of_isHalfspaceComb_one {α β : Type*} [Finite α] [Finite β]
    {f : α → β → Bool} (hf : IsHalfspaceComb 1 f) :
    Communication.signRank f ≤ 2 := by
  obtain ⟨U_mat, V_mat, hrep⟩ := exists_mul_signRepresents_of_isHalfspaceComb_one hf
  simpa only [Fintype.card_fin] using Communication.signRank_le_card_of_mul hrep

open Classical in
/-- **Single-cut sign-rank bound for `ThresholdTop` (`t = 1`).** Across any vertex cut `P` of
`liveNetwork p (fun _ => False) U`, letting `X = readIn P`, the single-perceptron top
`T : ThresholdTop U n g 1` has communication sign-rank at most `2 * |U| ^ |edgeCut P|` across
`(X, Xᶜ)`. -/
theorem signRank_thresholdTop_le {σ : Signature.{v}} {U : Type u} [Fintype U]
    {n g : ℕ} (T : ThresholdTop U n g 1) (p : Program σ n g) (I : Interpretation σ U)
    (P : Set (Compiler.Vertex (liveCircuit p (fun _ => False)))) :
    Communication.signRank
      (fun (a : (liveNetwork p (fun _ => False) U).readIn P → U)
          (b : ↥((liveNetwork p (fun _ => False) U).readIn P)ᶜ → U) =>
        T.eval p I
          ((Equiv.piEquivPiSubtypeProd
            (· ∈ (liveNetwork p (fun _ => False) U).readIn P) fun _ => U).symm (a, b))) ≤
      2 * Fintype.card U ^ ((liveNetwork p (fun _ => False) U).edgeCut P).ncard := by
  set X := (liveNet p U).readIn P
  set Ecut := (liveNet p U).edgeCut P
  cases nonempty_fintype Ecut
  let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => U
  have hglue_X (a : X → U) (b : ↥Xᶜ → U) : X.domRestrict (e.symm (a, b)) = a :=
    congrArg Prod.fst (e.apply_symm_apply (a, b))
  have hglue_Xc (a : X → U) (b : ↥Xᶜ → U) : Xᶜ.domRestrict (e.symm (a, b)) = b :=
    congrArg Prod.snd (e.apply_symm_apply (a, b))
  let cutVal (z : Fin n → U) : Ecut → U := fun ed => p.trace I z ed.val.signal.val
  let Aset (τ : Ecut → U) : Set (X → U) :=
    {a | ∃ x : Fin n → U, X.domRestrict x = a ∧ cutVal x = τ}
  let Bset (τ : Ecut → U) : Set (↥Xᶜ → U) :=
    {b | ∃ y : Fin n → U, Xᶜ.domRestrict y = b ∧ cutVal y = τ}
  have hrect_iff (τ : Ecut → U) (a : X → U) (b : ↥Xᶜ → U) :
      (a ∈ Aset τ ∧ b ∈ Bset τ) ↔ cutVal (e.symm (a, b)) = τ := by
    have h := (Set.ext_iff.mp (cutFiber_eq_rectangle p I P τ) (e.symm (a, b))).symm
    change (X.domRestrict (e.symm (a, b)) ∈ Aset τ ∧ Xᶜ.domRestrict (e.symm (a, b)) ∈ Bset τ) ↔
      cutVal (e.symm (a, b)) = τ at h
    rwa [hglue_X, hglue_Xc] at h
  choose f_slice hf_comb hf_eval using fun τ : Ecut → U => exists_isHalfspaceComb_on_cut T p I P τ
  choose U_slice V_slice hrep_slice using fun τ : Ecut → U =>
    exists_mul_signRepresents_of_isHalfspaceComb_one (hf_comb τ)
  let U_big : Matrix (X → U) ((Ecut → U) × Fin 2) ℝ :=
    fun a q => if a ∈ Aset q.1 then U_slice q.1 a q.2 else 0
  let V_big : Matrix ((Ecut → U) × Fin 2) (↥Xᶜ → U) ℝ :=
    fun q b => if b ∈ Bset q.1 then V_slice q.1 q.2 b else 0
  refine (Communication.signRank_le_card_of_mul (U := U_big) (V := V_big) <|
    Communication.SignRepresents.iff_lt.mpr fun a b => ?_).trans_eq <| by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_comm,
        ← Nat.card_eq_fintype_card (α := Ecut), Nat.card_coe_set_eq]
  set τ₀ := cutVal (e.symm (a, b))
  have hmul : (U_big * V_big) a b = (U_slice τ₀ * V_slice τ₀) a b := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single τ₀ (fun τ _ hτ => ?_)
      (fun h => absurd (Finset.mem_univ τ₀) h)]
    · obtain ⟨ha, hb⟩ := (hrect_iff τ₀ a b).mpr rfl
      simp only [U_big, V_big, ha, hb, ↓reduceIte, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases ha : a ∈ Aset τ
    · simp only [U_big, V_big,
        show b ∉ Bset τ from fun hb => hτ ((hrect_iff τ a b).mp ⟨ha, hb⟩).symm,
        ↓reduceIte, mul_zero]
    · simp only [U_big, V_big, ha, ↓reduceIte, zero_mul]
  have heval_eq : T.eval p I (e.symm (a, b)) = f_slice τ₀ a b := by
    have h1 := hf_eval τ₀ (e.symm (a, b)) rfl
    rwa [hglue_X, hglue_Xc] at h1
  rw [hmul, heval_eq]
  exact Communication.SignRepresents.iff_lt.mp (hrep_slice τ₀) a b

/-! ### Single-cut bounds for adaptive threshold decision trees -/

private theorem ncard_readIn_component_ge_of_bisection {σ : Signature.{v}} {n g : ℕ}
    (p : Program σ n g) {S W : Set (Compiler.Vertex (liveCirc p))} {d : ℝ} (hdn : 4 * d + 4 ≤ n)
    (hXs : ((liveNet p Bool).readIn S).ncard = n / 2) (hW_cut : (liveNet p Bool).edgeCut W = ∅)
    (hfront_W : (liveNet p Bool).edgeCut S ⊆ (liveNet p Bool).touching W)
    (hclosed : ∀ Pset : Set (Compiler.Vertex (liveCirc p)),
      (liveNet p Bool).edgeCut Pset = ∅ → ((liveNet p Bool).readIn Pset).ncard ≤ n / 2 →
      (((liveNet p Bool).readIn Pset).ncard : ℝ) ≤ d) :
    (n : ℝ) - d ≤ ((liveNet p Bool).readIn W).ncard := by
  set Nnet := liveNet p Bool
  by_cases hhalf : (Nnet.readIn W).ncard ≤ n / 2
  · exfalso
    have hB_le := hclosed (S \ W) (Multigraph.edgeCut_sdiff_eq_empty hW_cut hfront_W)
      ((ncard_le_ncard (show Nnet.readIn (S \ W) ⊆ Nnet.readIn S from
        fun _ ⟨v, hv, hi⟩ => ⟨v, hv.1, hi⟩) (toFinite _)).trans_eq hXs)
    have hB_ge : n / 2 ≤ (Nnet.readIn (S \ W)).ncard + (Nnet.readIn W).ncard :=
      hXs ▸ (ncard_le_ncard (show Nnet.readIn S ⊆ Nnet.readIn (S \ W) ∪ Nnet.readIn W from
        fun _ ⟨v, hv, hi⟩ => (em (v ∈ W)).elim (Or.inr ⟨v, ·, hi⟩) (Or.inl ⟨v, ⟨hv, ·⟩, hi⟩))
        (toFinite _)).trans (ncard_union_le _ _)
    cast_linarith only [hclosed W hW_cut hhalf, hB_le, hB_ge, hdn,
      (by omega : n ≤ 2 * (n / 2) + 1)]
  · have hWc_cut : Nnet.edgeCut Wᶜ = ∅ := Nnet.edgeCut_eq_empty_iff.mpr fun e =>
      not_iff_not.mpr (Nnet.edgeCut_eq_empty_iff.mp hW_cut e)
    have hcompl : Nnet.readIn Wᶜ = (Nnet.readIn W)ᶜ := Set.ext fun i => by
      have hsite := Compiler.site_of_reach (reach_input (p := p) (special := fun _ => False) i)
      refine ⟨?_, fun hi => ⟨_, fun hP => hi ⟨_, hP, hsite⟩, hsite⟩⟩
      rintro ⟨v, hvP, hvi⟩ ⟨w, hwP, hwi⟩
      exact hvP ((Option.some_injective _ (hvi.symm.trans hsite)) ▸
        (Option.some_injective _ (hwi.symm.trans hsite)) ▸ hwP)
    have hsum_n : (Nnet.readIn W).ncard + (Nnet.readIn Wᶜ).ncard = n := by
      rw [hcompl, ncard_add_ncard_compl, Nat.card_fin]
    cast_linarith only [hsum_n, hclosed Wᶜ hWc_cut (by omega)]

/-- **Single-cut leaf-count bound for adaptive threshold trees.** Across any vertex cut `P` of
`liveNetwork p (fun _ => False) U`, if every monochromatic rectangle across
`(readIn P, (readIn P)ᶜ)` for an adaptive real-weighted wire-threshold decision tree `t` has
cardinality at most `R`, then `|U|^n ≤ |U|^{|edgeCut P|} · R · t.leafCount^2`. -/
theorem card_le_card_pow_edgeCut_mul_leafCount_sq {σ : Signature.{v}} {U : Type u} [Finite U]
    {Q : Type w} {β : Type*} {n g : ℕ} (t : DecisionTree Q β)
    (weight : Q → Wire n g → U → ℝ) (bias : Q → ℝ)
    (p : Program σ n g) (I : Interpretation σ U)
    (P : Set (Compiler.Vertex (liveCircuit p (fun _ => False)))) {R : ℕ}
    (hR : ∀ (A : Set ((liveNetwork p (fun _ => False) U).readIn P → U))
      (B : Set (↥((liveNetwork p (fun _ => False) U).readIn P)ᶜ → U)) (b : β),
      (∀ z ∈ rectangle ((liveNetwork p (fun _ => False) U).readIn P) A B,
        t.eval (fun q => decide (0 ≤ bias q + ∑ w : Wire n g, weight q w (p.trace I z w))) = b) →
        (rectangle ((liveNetwork p (fun _ => False) U).readIn P) A B).ncard ≤ R) :
    Nat.card U ^ n ≤
      Nat.card U ^ ((liveNetwork p (fun _ => False) U).edgeCut P).ncard * R * t.leafCount ^ 2 := by
  classical
  cases nonempty_fintype U
  set X := (liveNet p U).readIn P
  set Ecut := (liveNet p U).edgeCut P
  cases nonempty_fintype Ecut
  let cutVal (z : Fin n → U) : Ecut → U := fun e => p.trace I z e.val.signal.val
  have hfiber (τ : Ecut → U) : {z : Fin n → U | cutVal z = τ}.ncard ≤ R * t.leafCount ^ 2 := by
    set A : Set (X → U) := {a | ∃ x : Fin n → U, X.domRestrict x = a ∧ cutVal x = τ}
    set B : Set (↥Xᶜ → U) := {b | ∃ y : Fin n → U, Xᶜ.domRestrict y = b ∧ cutVal y = τ}
    have hrect := cutFiber_eq_rectangle p I P τ
    rw [hrect, ncard_rectangle, ncard_eq_toFinset_card' A, ncard_eq_toFinset_card' B]
    rcases A.toFinset.eq_empty_or_nonempty with hA | hA
    · simp [hA]
    rcases B.toFinset.eq_empty_or_nonempty with hB | hB
    · simp [hB]
    obtain ⟨s, hleaf, hs⟩ := exists_separableTree_on_cut t weight bias p I P τ
    rw [← hleaf]
    refine s.card_mul_le_mul_leafCount_sq A.toFinset B.toFinset hA hB fun A' hA' B' hB' b hb => ?_
    have hR' := hR (A' : Set (X → U)) (B' : Set (↥Xᶜ → U)) b fun z hz =>
      (hs z <| (Set.ext_iff.mp hrect z).mpr
        ⟨mem_toFinset.mp (hA' hz.1), mem_toFinset.mp (hB' hz.2)⟩).symm.trans (hb _ hz.1 _ hz.2)
    rwa [ncard_rectangle, ncard_coe_finset, ncard_coe_finset] at hR'
  calc Nat.card U ^ n = Nat.card (Fin n → U) := by rw [Nat.card_fun, Nat.card_fin]
    _ = ∑ τ : Ecut → U, {z : Fin n → U | cutVal z = τ}.ncard := (Set.sum_ncard_fiber cutVal).symm
    _ ≤ ∑ _τ : Ecut → U, R * t.leafCount ^ 2 := Finset.sum_le_sum fun τ _ => hfiber τ
    _ = Nat.card U ^ Ecut.ncard * R * t.leafCount ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
          ← Nat.card_eq_fintype_card (α := Ecut), Nat.card_coe_set_eq,
          ← Nat.card_eq_fintype_card (α := U), mul_assoc]

/-- **Single-cut cut-rank bound for adaptive threshold trees on quadratic forms.** If an adaptive
real-weighted wire-threshold decision tree `t` over a program `p` computes `BitString.quadForm M`,
then across every vertex cut `P` of `liveNetwork p (fun _ => False) Bool`,
`2 ^ (M + Mᵀ).cutRank (readIn P) ≤ 2 ^ |edgeCut P| * t.leafCount ^ 2`. -/
theorem two_pow_cutRank_le_of_thresholdTree_quadForm {σ : Signature.{v}} {Q : Type w}
    {n g : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2))
    (t : DecisionTree Q Bool) (weight : Q → Wire n g → Bool → ℝ) (bias : Q → ℝ)
    (p : Program σ n g) (I : Interpretation σ Bool)
    (ht : ∀ z : Fin n → Bool,
      t.eval (fun q => decide (0 ≤ bias q + ∑ w : Wire n g, weight q w (p.trace I z w))) =
        BitString.quadForm M z)
    (P : Set (Compiler.Vertex (liveCircuit p (fun _ => False)))) :
    2 ^ (M + Mᵀ).cutRank ((liveNetwork p (fun _ => False) Bool).readIn P) ≤
      2 ^ ((liveNetwork p (fun _ => False) Bool).edgeCut P).ncard * t.leafCount ^ 2 := by
  set X := (liveNet p Bool).readIn P
  set ρ := (M + Mᵀ).cutRank X
  have hρ : ρ ≤ n :=
    ((M + Mᵀ).cutRank_le_ncard X).trans ((ncard_le_card X).trans_eq (Nat.card_fin n))
  have hmain := card_le_card_pow_edgeCut_mul_leafCount_sq t weight bias p I P
    (R := 2 ^ (n - ρ)) fun A B b hb => by
      set Rset := rectangle X A B
      rcases Nat.eq_zero_or_pos Rset.ncard with h0 | hpos
      · exact h0 ▸ Nat.zero_le _
      have hL := sq_signedCount_quadForm_rectangle_mul_le M X A B
      have hsc : signedCount {x | BitString.quadForm M x} Rset ^ 2 = (Rset.ncard : ℝ) ^ 2 := by
        cases b
        · rw [signedCount_congr (D' := ∅) fun z hz => by simp [← ht z, hb z hz]]
          simp [signedCount]
        · rw [signedCount_congr (D' := univ) fun z hz => by simp [← ht z, hb z hz]]
          simp [signedCount]
      rw [hsc, sq, mul_assoc, Fintype.card_fin] at hL
      have hmul : Rset.ncard * 2 ^ ρ ≤ 2 ^ (n - ρ) * 2 ^ ρ := by
        rw [← pow_add, Nat.sub_add_cancel hρ]
        exact_mod_cast le_of_mul_le_mul_left hL (Nat.cast_pos.mpr hpos)
      exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  rw [Nat.card_eq_fintype_card, Fintype.card_bool] at hmain
  have hsplit : 2 ^ ρ * 2 ^ (n - ρ) ≤
      (2 ^ ((liveNet p Bool).edgeCut P).ncard * t.leafCount ^ 2) * 2 ^ (n - ρ) := by
    rw [← pow_add, Nat.add_sub_cancel' hρ, mul_right_comm]
    exact hmain
  exact Nat.le_of_mul_le_mul_right hsplit (by positivity)

/-- **Single-cut quadratic-form lower bound for adaptive threshold trees under `LayoutBound 3 A`.**
If `M n` is a family of quadratic forms over `𝔽₂` whose bisection cut-rank deficiency `e n` is
`o(n)` and `L : ℕ → ℕ` satisfies `log (L n) = o(n)`, then for every `ε > 0` and all sufficiently
large `n`, every fan-in-two program `p` topped with an adaptive real-weighted wire-threshold
decision tree `t` of at most `L n` leaves computing `BitString.quadForm (M n)` needs more than
`(1 + 1 / (2 * A) - ε) * n` inner gates. -/
theorem eventually_lt_innerSize_thresholdTree_quadForm_of_layoutBound {A : ℝ} (hA : 0 < A)
    (hlayout : LayoutBound 3 A) {ε : ℝ} (hε : 0 < ε)
    (M : ∀ n, Matrix (Fin n) (Fin n) (ZMod 2)) (e : ℕ → ℝ)
    (he : e =o[atTop] fun n => (n : ℝ))
    (hM : ∀ᶠ n in atTop, ∀ U : Set (Fin n), U.ncard = n / 2 →
      ((n / 2 : ℕ) : ℝ) ≤ (M n + (M n)ᵀ).cutRank U + e n)
    (L : ℕ → ℕ) (hL : (fun n => Real.log (L n)) =o[atTop] fun n => (n : ℝ)) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (g : ℕ)
      (p : Program σ n g) {Q : Type w} (t : DecisionTree Q Bool)
      (weight : Q → Wire n g → Bool → ℝ) (bias : Q → ℝ),
      p.FanInAtMost 2 → t.leafCount ≤ L n →
      (∀ z, t.eval (fun q => decide (0 ≤ bias q + ∑ w : Wire n g, weight q w (p.trace I z w))) =
        BitString.quadForm (M n) z) →
        (1 + 1 / (2 * A) - ε) * n < p.innerGates.card := by
  set B : ℝ := 8 * (1 + 1 / (2 * A)) + 2
  set η : ℝ := A * ε / 2 / B
  have hη : 0 < η := by positivity
  have hηB : 2 * η * B = A * ε := by
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity : B ≠ 0), mul_div_cancel₀ _ two_ne_zero]
  obtain ⟨C, hC⟩ := hlayout.exists_layout_componentwise hη
  set d : ℕ → ℝ := fun n => |e n| + 2 * |Real.logb 2 (L n)|
  have hd_o : d =o[atTop] fun n => (n : ℝ) :=
    he.norm_left.add ((IsLittleO.logb hL 2).norm_left.const_mul_left 2)
  filter_upwards [hM, IsLittleO.eventually_le_mul
      ((hd_o.const_mul_left (2 + 2 * (A + η))).add
        (isLittleO_const_id_atTop (2 * |C| + 2 * (A + η) + 1)).natCast_atTop)
      (show (0 : ℝ) < A * ε / 2 by positivity),
    IsLittleO.eventually_le_mul hd_o (by norm_num : (0 : ℝ) < 1 / 8),
    eventually_ge_atTop 8] with n hMn herrn hd8 hn8 σ I g p Q t weight bias hfan htL ht
  by_contra! hsize
  set N := liveNet p Bool
  set G := Compiler.graph (liveCirc p)
  set V := Nat.card (Compiler.Vertex (liveCirc p))
  obtain ⟨lay, hlay⟩ := hC _ _ G Compiler.loopless
    (Compiler.maxDegreeLE le_rfl (fanInAtMost_liveCircuit hfan))
  have hd_ge : e n + 2 * Real.logb 2 (L n) ≤ d n :=
    add_le_add (le_abs_self _) (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two)
  have hcut (P) : (((M n + (M n)ᵀ).cutRank (N.readIn P) : ℕ) : ℝ) ≤
      (N.edgeCut P).ncard + 2 * Real.logb 2 (L n) := by
    have hpow : (2 : ℝ) ^ ((M n + (M n)ᵀ).cutRank (N.readIn P)) ≤
        (2 : ℝ) ^ (N.edgeCut P).ncard * (L n : ℝ) ^ 2 := by
      exact_mod_cast (two_pow_cutRank_le_of_thresholdTree_quadForm (M n) t weight bias p I ht P
        ).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htL 2))
    have hLpos : (0 : ℝ) < L n := Nat.cast_pos.mpr (lt_of_lt_of_le t.leafCount_pos htL)
    real_log [Real.logb, hpow, hLpos]
  obtain ⟨s, hsV, hXs⟩ := N.exists_ncard_readIn_initial_eq (k := n / 2) lay
    (Compiler.ncard_readAt_le (I.withConstants ((unitLedger p I).readout ())) (fun _ => univ))
    (by simpa only [N, read_liveNetwork, ncard_univ, Nat.card_fin] using Nat.div_le_self n 2)
  have hs_lt : s < V := hsV.lt_of_ne fun h => (by omega : n ≠ n / 2) <| by
    simpa only [h, lay.initial_of_card_le le_rfl, show N.readIn univ = univ from read_liveNetwork,
      ncard_univ, Nat.card_fin] using hXs
  set W := N.component (lay.symm ⟨s, hs_lt⟩)
  have hlay_s := hlay s hs_lt s le_rfl (by omega)
  have hρW : (G.connectedRankOn W : ℝ) ≤ p.innerGates.card - n + d n + 1 := by
    have hW := ncard_readIn_component_ge_of_bisection p (d := d n) (by cast_linarith [hd8, hn8])
      hXs (N.edgeCut_component _) hlay_s.1 fun Pset hP hP_half => by
        have hcr := hcut Pset
        rw [show N.edgeCut Pset = ∅ from hP, ncard_empty] at hcr
        cast_linarith [hcr, hd_ge, ncard_le_cutRank_add_of_bisection hMn hP_half]
    cast_linarith only [hW,
      connectedRankOn_component_add_ncard_readIn_le I hfan (lay.symm ⟨s, hs_lt⟩)]
  have hAse : 2 * A * p.innerGates.card ≤ (2 * A + 1 - 2 * A * ε) * n :=
    (mul_le_mul_of_nonneg_left hsize (by positivity : (0 : ℝ) ≤ 2 * A)).trans_eq (by field_simp)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hf : ((N.edgeCut (lay.initial s)).ncard : ℝ) ≤ (A + η) * G.connectedRankOn W + η * V + C :=
    hlay_s.2
  cast_linarith [hMn _ hXs, hcut (lay.initial s), (by omega : n ≤ 2 * (n / 2) + 1),
    mul_le_mul_of_nonneg_left hρW (by positivity : (0 : ℝ) ≤ 2 * (A + η)),
    mul_le_mul_of_nonneg_left hf zero_le_two,
    mul_le_mul_of_nonneg_left (show (V : ℝ) + p.innerGates.card - n ≤ B * n by
      cast_linarith [card_vertex_liveCircuit_le hfan, mul_nonneg hε.le hn_pos.le])
      (by positivity : (0 : ℝ) ≤ 2 * η),
    congrArg (· * (n : ℝ)) hηB, mul_pos (mul_pos hA hε) hn_pos, le_abs_self C, herrn]

/-- **Matched-pair `hardForm` lower bound for adaptive threshold trees (`777773 / 277773 n`).**
For every `ε > 0` and every subexponential leaf-count bound `L : ℕ → ℕ` with `log (L n) = o(n)`,
for all sufficiently large `n`, every fan-in-two program `p` topped with an adaptive real-weighted
wire-threshold decision tree of at most `L n` leaves computing the nonconstructively chosen
bilinear form `hardForm n` needs more than `(777773 / 277773 - ε) * n` (`≈ 2.800031 n`) inner
gates. Original to this library (via `layoutBound_pairBound`). -/
theorem eventually_lt_innerSize_thresholdTree_hardForm {ε : ℝ} (hε : 0 < ε) (L : ℕ → ℕ)
    (hL : (fun n => Real.log (L n)) =o[atTop] fun n => (n : ℝ)) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (g : ℕ)
      (p : Program σ n g) {Q : Type w} (t : DecisionTree Q Bool)
      (weight : Q → Wire n g → Bool → ℝ) (bias : Q → ℝ),
      p.FanInAtMost 2 → t.leafCount ≤ L n →
      (∀ z, t.eval (fun q => decide (0 ≤ bias q + ∑ w : Wire n g, weight q w (p.trace I z w))) =
        hardForm n z) →
        (777773 / 277773 - ε) * n < p.innerGates.card := by
  have h := eventually_lt_innerSize_thresholdTree_quadForm_of_layoutBound.{v, w}
    (mul_pos two_pos Gaussian.PairBound.pairBoundCoefficient_pos) layoutBound_pairBound hε
    hardMatrix _ isLittleO_hardDeficiency (Eventually.of_forall half_le_cutRank_hardMatrix_add) L hL
  rwa [show 1 + 1 / (2 * (2 * Gaussian.PairBound.pairBoundCoefficient)) = 777773 / 277773 by
    norm_num [Gaussian.PairBound.pairBoundCoefficient]] at h

/-- **Single-cut `hardForm` lower bound for `ThresholdTop` (`t = 1`) under `LayoutBound 3 A`.**
Every fan-in-two program `p` topped with a single arbitrary-real-weight linear threshold unit `T`
(including direct input skip-wires) computing the nonconstructively chosen bilinear form
`hardForm n` (selected via `Classical.choose`) needs more than `(1 + 1 / (4 A) - ε) n` inner
gates. -/
theorem eventually_lt_innerSize_thresholdTop_hardForm_of_layoutBound {A : ℝ} (hA : 0 < A)
    (hlayout : LayoutBound 3 A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (g : ℕ)
      (p : Program σ n g) (T : ThresholdTop Bool n g 1),
      p.FanInAtMost 2 → (∀ x, T.eval p I x = hardForm n x) →
        (1 + 1 / (4 * A) - ε) * n < p.innerGates.card := by
  have h := eventually_lt_innerSize_thresholdTree_quadForm_of_layoutBound.{v, 0} hA hlayout hε
    hardMatrix _ isLittleO_hardDeficiency (Eventually.of_forall half_le_cutRank_hardMatrix_add)
    (fun _ => 2) ((isLittleO_const_id_atTop (Real.log ((2 : ℕ) : ℝ))).natCast_atTop)
  filter_upwards [h] with n hn σ I g p T hfan hTeval
  let t : DecisionTree PUnit.{1} Bool :=
    .node PUnit.unit (.leaf (T.combine fun _ => true)) (.leaf (T.combine fun _ => false))
  have hlt := hn σ I g p t (fun _ => T.weight 0) (fun _ => T.bias 0) hfan le_rfl fun z => by
    change _ = hardForm n z
    rw [← hTeval z, ThresholdTop.eval]
    dsimp only [t, DecisionTree.eval]
    have hnot : (fun r => decide (T.bias r + ∑ w : Wire n g, T.weight r w (p.trace I z w) < 0)) =
        fun _ => !decide (0 ≤ T.bias 0 + ∑ w : Wire n g, T.weight 0 w (p.trace I z w)) :=
      funext fun r => by
        rw [Fin.eq_zero r, ← decide_not]
        exact decide_eq_decide.mpr not_le.symm
    rw [hnot]
    cases decide (0 ≤ T.bias 0 + ∑ w : Wire n g, T.weight 0 w (p.trace I z w)) <;> rfl
  have hdiv : 1 / (4 * A) ≤ 1 / (2 * A) := one_div_le_one_div_of_le (by positivity) (by linarith)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)) hlt

/-- **Median-switched `hardForm` lower bound for `ThresholdTop` (`1.893993 n`).** Every fan-in-two
program `p` topped with a single arbitrary-real-weight linear threshold unit `T` (including direct
input skip-wires) computing the nonconstructively chosen bilinear form `hardForm n` needs more than
`(1 + π / (6 * arccos (5 / 6)) - ε) * n` inner gates. -/
theorem eventually_lt_innerSize_thresholdTop_hardForm {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (g : ℕ)
      (p : Program σ n g) (T : ThresholdTop Bool n g 1),
      p.FanInAtMost 2 → (∀ x, T.eval p I x = hardForm n x) →
        (1 + π / (6 * arccos (5 / 6)) - ε) * n < p.innerGates.card := by
  have h := eventually_lt_innerSize_thresholdTop_hardForm_of_layoutBound.{v}
    (mul_pos two_pos Switched.switchedCoefficient_pos) layoutBound_switched hε
  have hcoef : 1 + 1 / (4 * (2 * Switched.switchedCoefficient)) =
      1 + π / (6 * arccos (5 / 6)) := by
    have h2 : 1 / (2 * Switched.switchedCoefficient) = 2 * π / (3 * arccos (5 / 6)) := by
      linarith [Switched.one_add_inv_two_mul_switchedCoefficient]
    rw [show 1 / (4 * (2 * Switched.switchedCoefficient)) =
      1 / (2 * Switched.switchedCoefficient) / 4 by field_simp, h2]
    ring
  rwa [hcoef] at h

/-- **Rational `(1.89399 - ε) n` lower bound for `ThresholdTop` (`t = 1`) on `hardForm n`.** -/
theorem eventually_lt_innerSize_thresholdTop_hardForm_189399 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (σ : Signature.{v}) (I : Interpretation σ Bool) (g : ℕ)
      (p : Program σ n g) (T : ThresholdTop Bool n g 1),
      p.FanInAtMost 2 → (∀ x, T.eval p I x = hardForm n x) →
        (189399 / 100000 - ε) * n < p.innerGates.card := by
  filter_upwards [eventually_lt_innerSize_thresholdTop_hardForm.{v} hε] with n hn σ I g p T hfan hT
  refine lt_of_le_of_lt ?_ (hn σ I g p T hfan hT)
  have hge : (189399 / 100000 : ℝ) ≤ 1 + π / (6 * arccos (5 / 6)) := by
    linarith [Switched.circuitCoefficient_ge_457597,
      show π / (6 * arccos (5 / 6)) = (2 * π / (3 * arccos (5 / 6))) / 4 by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

end Cslib.Circuits.Frontier
