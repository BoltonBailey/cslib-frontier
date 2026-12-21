/-
Copyright (c) 2026 vhalan anandarajah. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vhalan anandarajah
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.TableauDNF
import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.Hardness
import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.Membership
import CslibFrontier.Logics.Propositional.CNF.ThreeCNF.PolyTime
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Complexity.Classes.PH.Closure
import CslibFrontier.Tactic.PolyTime

/-!
# Width-three quantified normal-form completeness

Apply the 3CNF splitting transformation or its dual under fixed original assignments.
The fresh variables join the final block at its existing polarity. This gives the bounded-
alternation normal forms based on Exercise 5 §1 of [Arora and Barak][AroraBarak07].

## Main definitions

* `SigmaWidthThree` and `PiWidthThree`: width-three problems at each alternation level.

## Main results

* `sigmaWidthThree_complete` and `piWidthThree_complete`: completeness at every positive level.

## References

* [Arora and Barak, Computational Complexity, Exercise 5 §1][AroraBarak07]
-/

public section

namespace Cslib.Complexity.QuantifiedSAT.WidthThree

open Cslib.Logic.PL Cslib.Complexity _root_.Turing.MultiTapeTM ComputableInPolyTime

/-- Fresh names in occurrence order. Repeated occurrences are harmless because the same
assignment bit is copied for each occurrence when witnessing a particular assignment. -/
private def freshVariables (d : DNF ℕ) : List (ℕ × ℕ) :=
  d.negate.to3CNF.vars.flatMap (Sum.elim (fun _ => []) fun v => [v])

private theorem freshVariables_mem (d : DNF ℕ) (v : ℕ × ℕ) :
    v ∈ freshVariables d ↔ Sum.inr v ∈ d.negate.to3CNF.vars := by
  simp [freshVariables, Sum.exists]

@[local fun_prop]
private theorem polytime_freshVariables : ComputableInPolyTime freshVariables (encCNFOver encNat)
    (encList (encProd encUnary encUnary)) := by
  polytime [freshVariables]

private theorem updates_map_agree {V : Type} [DecidableEq V] (names : List V)
    (σ τ : V → Bool) (v : V) (h : v ∈ names) :
    QBF.updates σ names (names.map τ) v = τ v := by
  induction names generalizing σ with
  | nil => cases h
  | cons w ws ih =>
    simp only [List.map_cons, QBF.updates]
    exact (em (v ∈ ws)).elim (ih _) fun hm => (List.mem_cons.mp h).resolve_right hm ▸
      (QBF.updates_of_notMem hm (ws.map τ) ▸ Function.update_self v (τ v) σ)

/-- The finite auxiliary prefix and numbered width-three matrix, in the natural-number format
used by Frontier's prenex encoding. Old variables occupy the even names. -/
private def numberedWidthThree (d : DNF ℕ) : List ℕ × DNF ℕ :=
  ((freshVariables d).map (splitVarToNat ∘ Sum.inr),
    CNF.negate (toThreeSAT (DNF.negate d)))

@[local fun_prop]
private theorem polytime_numberedWidthThree : ComputableInPolyTime numberedWidthThree
    (encCNFOver encNat) (encProd (encList encNat) (encCNFOver encNat)) := by
  polytime [numberedWidthThree]

private theorem updates_numbered {V : Type} [DecidableEq V] (f : V → ℕ)
    (injective : Function.Injective f) (names : List V) (w : List Bool) (σ : ℕ → Bool) :
    QBF.updates σ (names.map f) w ∘ f = QBF.updates (σ ∘ f) names w := by
  induction names generalizing w σ with
  | nil => cases w <;> rfl
  | cons v vs ih => cases w with
    | nil => rfl
    | cons b w => rw [List.map_cons, QBF.updates, QBF.updates, ih,
        show Function.update σ (f v) b ∘ f = Function.update (σ ∘ f) v b from
          funext fun u => by by_cases h : u = v <;> simp [h, injective.ne]]

private theorem numberedWidthThree_eval (d : DNF ℕ) (σ : ℕ → Bool) :
    (QBF.alls (numberedWidthThree d).1 (matrix (numberedWidthThree d).2)).eval σ =
      true ↔
      d.eval (fun n => σ (2 * n)) = true := by
  let names := (freshVariables d).map (Sum.inr (α := ℕ))
  have hbase (w) (n : ℕ) : QBF.updates (σ ∘ splitVarToNat) names w (.inl n) = σ (2 * n) :=
    QBF.updates_of_notMem (by simp [names]) w
  simp only [numberedWidthThree, toThreeSAT, QBF.eval_alls_iff_word, List.length_map,
    eval_matrix, CNF.eval_negate, CNF.eval_relabel, Bool.not_eq_true']
  simp_rw [← List.map_map, updates_numbered _ splitVarToNat_injective]
  refine ⟨fun h => by_contra fun hd => ?_, fun hd w _ => by_contra fun hφ => ?_⟩
  · let assign := d.negate.to3CNFAssignment (fun n => σ (2 * n))
    have bad := h (names.map assign) (by simp [names])
    rw [CNF.eval_congr (φ := d.negate.to3CNF) (fun
        | .inl n, _ => hbase _ n
        | .inr k, hv => updates_map_agree names _ assign (.inr k)
            (List.mem_map.mpr ⟨k, (freshVariables_mem d k).mpr hv, rfl⟩)),
      CNF.eval_to3CNF_to3CNFAssignment (by simp [hd])] at bad
    exact Bool.noConfusion bad
  · have hcnf := CNF.eval_comp_inl_of_eval_to3CNF (Bool.eq_true_of_not_eq_false hφ)
    rw [show _ ∘ Sum.inl = _ from funext (hbase w)] at hcnf
    simp [hd] at hcnf

private theorem eval_blocks_map {q : Bool} (bs : List (List ℕ)) (φ ψ : QBF ℕ)
    (h : ∀ σ, φ.eval σ = true ↔ ψ.eval (σ ∘ (2 * ·)) = true)
    (σ : ℕ → Bool) :
    (QBF.blocks q (bs.map (List.map (2 * ·))) φ).eval σ = true ↔
      (QBF.blocks q bs ψ).eval (σ ∘ (2 * ·)) = true := by
  have hlen : (bs.map (List.map (2 * ·))).map List.length = bs.map List.length := by
    simp [List.map_map, Function.comp_def]
  rw [QBF.eval_blocks_eq_true_iff, QBF.eval_blocks_eq_true_iff, hlen]
  refine alternation_congr fun word => ?_
  rw [h, ← List.map_flatten, updates_numbered _ (fun _ _ he => by omega)]

private theorem numbered_width (d : DNF ℕ) (t : Term ℕ) (ht : t ∈ (numberedWidthThree d).2) :
    t.length ≤ 3 := by
  obtain ⟨_, hc, rfl⟩ := List.mem_map.mp ht
  obtain ⟨_, hcl, rfl⟩ := List.mem_map.mp hc
  exact (Clause.length_negate ..).trans_le <|
    (List.length_map ..).trans_le (CNF.length_le_three_of_mem_to3CNF hcl)

private theorem width_mem_P : {i : Instance | ∀ t ∈ i.matrix, t.length ≤ 3} ∈ P encoding :=
  ⟨fun i => i.matrix.all fun c => decide (c.length ≤ 3), by polytime, by simp⟩

/-- Width restriction of the last-polarity normal form for existential-first formulas. -/
@[expose] def SigmaWidthThree (i : ℕ) : Set Instance :=
  {p | prenexAt (!(Bool.not^[i] true)) p ∈ PrenexQBF.SigmaSAT i} ∩
    {p | ∀ t ∈ p.matrix, t.length ≤ 3}

private instance (p : Instance) : Decidable (∀ t ∈ p.matrix, t.length ≤ 3) :=
  decidable_of_iff (p.matrix.all (fun t => decide (t.length ≤ 3)) = true) (by simp)

/-- Membership is decidable by testing both the quantified formula and the matrix width. -/
instance (i : ℕ) : DecidablePred (fun p => p ∈ SigmaWidthThree i) := fun p =>
  let q := prenexAt (!(Bool.not^[i] true)) p
  inferInstanceAs (Decidable ((q.WellFormed i ∧ (q.formula true).eval (fun _ => false) = true) ∧
    ∀ t ∈ p.matrix, t.length ≤ 3))

private def compileDNF (p : Instance) : Instance :=
  let d := numberedWidthThree p.matrix
  ⟨QBF.appendLast (p.blocks.map (List.map (2 * ·))) d.1, d.2⟩

private theorem polytime_compileDNF :
    ComputableInPolyTime compileDNF encoding encoding := by
  unfold compileDNF
  simp only [QBF.appendLast_eq_reverse]
  exact encoding_mk_polyTime ((listReverse (encList encNat)).comp (by fun_prop)) (by polytime)

private theorem compileDNF_wellFormed (p : Instance) {i : ℕ} (hi : 1 ≤ i)
    (hp : (prenexAt false p).WellFormed i) : (prenexAt false (compileDNF p)).WellFormed i := by
  have hlen : p.blocks.length = i := hp.1
  refine ⟨(QBF.length_appendLast (List.ne_nil_of_length_pos
      (by simp [hlen, Nat.lt_of_lt_of_le Nat.zero_lt_one hi])) _).trans (by simp [hlen]),
    QBF.quantifierFree_not.mpr (QBF.quantifierFree_ofCNF _), fun v hv => ?_⟩
  simp only [prenexAt, compileDNF, Bool.false_eq_true, ↓reduceIte, matrix, numberedWidthThree,
    toThreeSAT, QBF.freeVars_not, CNF.negate_negate, QBF.mem_freeVars_ofCNF, CNF.vars_relabel,
    List.mem_map, QBF.flatten_appendLast, List.mem_toFinset, List.mem_append] at hv ⊢
  obtain ⟨n | n, hu, rfl⟩ := hv
  · obtain ⟨b, hb, hn⟩ := List.mem_flatten.mp <| List.mem_toFinset.mp <| hp.2.2
      (show n ∈ (matrix p.matrix).freeVars by
        simpa only [matrix, QBF.freeVars_not, QBF.mem_freeVars_ofCNF] using
          CNF.mem_vars_of_inl_mem_vars_to3CNF p.matrix.negate n hu)
    exact .inl (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hb, List.mem_map_of_mem hn⟩)
  · exact .inr ⟨n, (freshVariables_mem p.matrix n).mpr hu, rfl⟩

private def compileWidthThree (r : Bool) (p : Instance) : Instance :=
  orientMatrix r (compileDNF (orientMatrix r p))

private theorem polytime_compileWidthThree (r : Bool) :
    ComputableInPolyTime (compileWidthThree r) encoding encoding :=
  (polytime_orientMatrix r).comp (polytime_compileDNF.comp (polytime_orientMatrix r))

private theorem compileWidthThree_wellFormed (r : Bool) (p : Instance) {i : ℕ} (hi : 1 ≤ i)
    (hp : (prenexAt false p).WellFormed i) :
    (prenexAt false (compileWidthThree r p)).WellFormed i :=
  (orientMatrix_wf r _ i).mpr (compileDNF_wellFormed _ hi ((orientMatrix_wf r _ i).mpr hp))

private theorem negateMatrix_width (p : Instance) :
    (∀ t ∈ (negateMatrix p).matrix, t.length ≤ 3) ↔ ∀ t ∈ p.matrix, t.length ≤ 3 := by
  simp [negateMatrix, DNF.negate]

private theorem compileWidthThree_width (r : Bool) (p : Instance) :
    ∀ t ∈ (compileWidthThree r p).matrix, t.length ≤ 3 :=
  r.rec (numbered_width _) ((negateMatrix_width _).mpr (numbered_width _))

private theorem compileWidthThree_eval (q r : Bool) (p : Instance) (h : p.blocks ≠ [])
    (hr : (Bool.not)^[p.blocks.length] q = !r) :
    ((prenexAt r (compileWidthThree r p)).formula q).eval (fun _ => false) = true ↔
      ((prenexAt r p).formula q).eval (fun _ => false) = true := by
  cases r <;>
    simp only [compileWidthThree, compileDNF, orientMatrix, negateMatrix, prenexAt,
      PrenexQBF.formula, Bool.false_eq_true, ↓reduceIte] <;>
    rw [QBF.blocks_appendLast _ _ (by simpa using h) (by simpa only [List.length_map] using hr)] <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    refine eval_blocks_map p.blocks _ _ (fun τ => ?_) _
  · simp [numberedWidthThree_eval, eval_matrix, Function.comp_def]
  · rw [← not_iff_not]
    simp only [QBF.eval_exs_iff_word, not_exists, not_and, QBF.eval_ofCNF, DNF.eval_negate,
      Bool.not_eq_true', Bool.not_eq_false, ← eval_matrix, ← QBF.eval_alls_iff_word,
      numberedWidthThree_eval, show DNF.negate p.matrix = CNF.negate p.matrix from rfl,
      CNF.eval_negate, Bool.not_eq_true, Function.comp_def]

private theorem sigmaWidthThree_hard_valid {α : Type} (enc : α ↪ List Bool)
    (A : Set α) {i : ℕ} (hi : 1 ≤ i) (hA : A ∈ SigmaP i enc) :
    ∃ f : α → Instance, ComputableInPolyTime f enc encoding ∧
      (∀ a, (prenexAt false (f a)).WellFormed i ∧ ∀ t ∈ (f a).matrix, t.length ≤ 3) ∧
      ∀ a, a ∈ A ↔ f a ∈ SigmaWidthThree i := by
  obtain ⟨f, hf, hw, hc⟩ := exists_normalFormReduction hi hA
  let r := !(Bool.not^[i] true)
  refine ⟨compileWidthThree r ∘ f, (polytime_compileWidthThree r).comp hf,
    fun a => ⟨compileWidthThree_wellFormed r _ hi (hw a).1, compileWidthThree_width r _⟩,
    fun a => ?_⟩
  simpa only [SigmaWidthThree, Set.mem_inter_iff, Set.mem_ofPred_eq, PrenexQBF.SigmaSAT,
    Function.comp_apply, and_iff_left (compileWidthThree_width r (f a)),
    and_iff_right ((prenexAt_wf_iff r _ _).mpr (compileWidthThree_wellFormed r _ hi (hw a).1)), r,
    compileWidthThree_eval true r (f a)
      (List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one ((hw a).1.1.symm ▸ hi)))
      (by simp [r, show (f a).blocks.length = i from (hw a).1.1])] using hc a

/-- All positive existential-first levels are complete with width-three matrices. Odd
levels use a 3CNF and even levels a 3DNF, as determined by the last block's polarity. -/
theorem sigmaWidthThree_complete {i : ℕ} (hi : 1 ≤ i) :
    SigmaPComplete i encoding (SigmaWidthThree i) :=
  ⟨inter_mem_SigmaP (PolyTimeReducible.mem_SigmaP ⟨_, polytime_prenexAt _, fun _ => Iff.rfl⟩
      (PrenexQBF.mem_SigmaP i)) (SigmaP_mono (Nat.zero_le _) (SigmaP_zero.superset width_mem_P)),
    fun _ enc A hA => (sigmaWidthThree_hard_valid enc A hi hA).imp fun _ h => ⟨h.1, h.2.2⟩⟩

/-- Universal-first width-three formulas use the complementary matrix polarity. -/
@[expose] def PiWidthThree (i : ℕ) : Set Instance :=
  {p | prenexAt (Bool.not^[i] true) p ∈ PrenexQBF.PiSAT i} ∩
    {p | ∀ t ∈ p.matrix, t.length ≤ 3}

/-- Membership is decidable by testing both the quantified formula and the matrix width. -/
instance (i : ℕ) : DecidablePred (fun p => p ∈ PiWidthThree i) := fun p =>
  let q := prenexAt (Bool.not^[i] true) p
  inferInstanceAs (Decidable ((q.WellFormed i ∧ (q.formula false).eval (fun _ => false) = true) ∧
    ∀ t ∈ p.matrix, t.length ≤ 3))

private theorem dual_starts (r : Bool) (p : Instance) :
    ((prenexAt r (negateMatrix p)).formula false).eval (fun _ => false) = true ↔
      ¬ ((prenexAt (!r) p).formula true).eval (fun _ => false) = true := by
  rw [PrenexQBF.formula, PrenexQBF.formula, QBF.eval_blocks_eq_true_iff,
    QBF.eval_blocks_eq_true_iff, not_alternation]
  refine alternation_congr fun _ => ?_
  cases r <;> simp [prenexAt, negateMatrix, matrix, QBF.eval_not,
    show DNF.negate p.matrix = CNF.negate p.matrix from rfl]

/-- At each positive universal-first level, odd levels use 3DNF and even levels
use 3CNF. The reduction always emits well-formed instances, including on no inputs. -/
theorem piWidthThree_complete {i : ℕ} (hi : 1 ≤ i) :
    PiPComplete i encoding (PiWidthThree i) := by
  refine ⟨inter_mem_PiP (PolyTimeReducible.mem_PiP ⟨_, polytime_prenexAt _, fun _ => Iff.rfl⟩
      (PrenexQBF.mem_PiP i)) (PiP_mono (Nat.zero_le _) (PiP_zero.superset width_mem_P)),
    fun _ enc A hA => ?_⟩
  obtain ⟨f, hf, hvalid, hc⟩ :=
    sigmaWidthThree_hard_valid enc Aᶜ hi (compl_mem_SigmaP_of_mem_PiP hA)
  refine ⟨negateMatrix ∘ f, polytime_negateMatrix.comp hf, fun a => ?_⟩
  have eq := hc a
  simp only [Set.mem_compl_iff, SigmaWidthThree, Set.mem_inter_iff, Set.mem_ofPred_eq,
    PrenexQBF.SigmaSAT, and_iff_left (hvalid a).2,
    and_iff_right ((prenexAt_wf_iff (!(Bool.not^[i] true)) _ _).mpr (hvalid a).1)] at eq
  simp only [PiWidthThree, Set.mem_inter_iff, Set.mem_ofPred_eq, PrenexQBF.PiSAT,
    Function.comp_apply, and_iff_left ((negateMatrix_width _).mpr (hvalid a).2),
    and_iff_right ((prenexAt_wf_iff (Bool.not^[i] true) (negateMatrix (f a)) i).mpr
      ((orientMatrix_wf true _ _).mpr (hvalid a).1)), dual_starts, ← eq, not_not]

end Cslib.Complexity.QuantifiedSAT.WidthThree
