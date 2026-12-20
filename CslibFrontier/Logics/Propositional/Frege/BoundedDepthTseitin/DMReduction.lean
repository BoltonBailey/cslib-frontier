/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Logics.Propositional.Frege.BoundedDepthCountTwo
public import CslibFrontier.Logics.Propositional.Frege.BoundedDepthTseitin.Routing
public import CslibFrontier.Logics.Propositional.Frege.TreeKEval
public import CslibFrontier.Logics.Propositional.Tseitin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unbounded-Fan-In `DMFrege` Substitution and `Count₂` Lower-Bound Transfer

Implements structural `DMFormula` substitution `dmSubst`, depth-2 `DMFrege` derivations of
routed Tseitin clauses from `countTwoHypotheses n`, and the generic `dm_tseitin_lb_of_routing`
transfer of `Count₂(2n + 1)` stretched-exponential lower bounds to any bounded-degree Tseitin
family equipped with a `RoutingSpec`.
-/

public section

namespace Cslib.Logic.PL.Tseitin

open Finset Cslib.Logic.PL Cslib.Logic.PL.PHP

/-- Structural `DMFormula` substitution. -/
private def dmSubst {α β : Type*} (g : α → DMFormula β) : DMFormula α → DMFormula β
  | .lit v true => g v
  | .lit v false => (g v).neg
  | .or fs => .or (fs.map (dmSubst g))
  | .and fs => .and (fs.map (dmSubst g))

private theorem subSize_dmSubst_le {α β : Type*} (g : α → DMFormula β) (M : ℕ) (hM : 1 ≤ M)
    (hg : ∀ a, (g a).subSize ≤ M) (f : DMFormula α) : (dmSubst g f).subSize ≤ M * f.subSize := by
  induction f using DMFormula.ind with
  | lit v b => cases b <;> simp [dmSubst, hg v]
  | or fs ih | and fs ih =>
    simp only [dmSubst, DMFormula.subSize_or, DMFormula.subSize_and, List.map_map,
      Nat.mul_add, mul_one]
    have hrec : (fs.map (DMFormula.subSize ∘ dmSubst g)).sum ≤ M * (fs.map DMFormula.subSize).sum :=
      (List.sum_le_sum ih).trans_eq (List.sum_map_mul_left fs DMFormula.subSize M)
    omega

private theorem depth_dmSubst_le {α β : Type*} (g : α → DMFormula β) (k : ℕ)
    (hg : ∀ a, (g a).depth ≤ k) (f : DMFormula α) : (dmSubst g f).depth ≤ f.depth + k := by
  induction f using DMFormula.ind with
  | lit v b => cases b <;> simp [dmSubst, hg v]
  | or fs ih | and fs ih =>
    cases fs with
    | nil => simp [dmSubst]
    | cons a fs =>
      simp only [dmSubst, List.map_cons, DMFormula.depth_or_cons, DMFormula.depth_and_cons]
      have hlist : DMFormula.listDepth (dmSubst g a :: fs.map (dmSubst g)) ≤
          DMFormula.listDepth (a :: fs) + k :=
        DMFormula.listDepth_le_iff.mpr fun y hy => by
          rw [← List.map_cons] at hy
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          have := DMFormula.depth_le_listDepth hx
          have := ih x hx
          omega
      omega

private theorem dmSubst_neg {α β : Type*} (g : α → DMFormula β) (f : DMFormula α) :
    dmSubst g f.neg = (dmSubst g f).neg := by
  induction f using DMFormula.ind with
  | lit v b => cases b <;> simp [dmSubst]
  | or fs ih | and fs ih =>
    simp only [DMFormula.neg_or, DMFormula.neg_and, dmSubst, List.map_map]
    exact congrArg _ (List.map_congr_left ih)

private theorem dmProof_subst {α β : Type*} (g : α → DMFormula β)
    {Γ L : List (DMFormula α)} (h : PHP.DMFrege.IsProof Γ L) :
    PHP.DMFrege.IsProof (Γ.map (dmSubst g)) (L.map (dmSubst g)) := by
  induction h with
  | nil => exact .nil
  | hyp _ hf ih => exact .hyp ih (List.mem_map_of_mem hf)
  | excludedMiddle f _ ih =>
    simpa only [List.map_cons, dmSubst, dmSubst_neg] using .excludedMiddle (dmSubst g f) ih
  | weaken _ hm hsub ih =>
    simpa only [List.map_cons, dmSubst] using .weaken ih
      (by simpa only [dmSubst] using List.mem_map_of_mem (f := dmSubst g) hm) fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact List.mem_map_of_mem (hsub y hy)
  | orMerge _ hm ih =>
    simpa only [List.map_cons, dmSubst, List.map_append] using .orMerge ih
      (by simpa only [dmSubst, List.map_append, List.map_singleton] using
        List.mem_map_of_mem (f := dmSubst g) hm)
  | orUnmerge _ hm ih =>
    simpa only [List.map_cons, dmSubst, List.map_append, List.map_singleton] using .orUnmerge ih
      (by simpa only [dmSubst, List.map_append] using List.mem_map_of_mem (f := dmSubst g) hm)
  | andIntro _ hprem ih =>
    simpa only [List.map_cons, dmSubst] using .andIntro ih fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      simpa only [dmSubst, List.map_cons] using List.mem_map_of_mem (f := dmSubst g) (hprem x hx)
  | cut _ h1 h2 ih =>
    simpa only [List.map_cons, dmSubst, List.map_append] using .cut ih
      (by simpa only [dmSubst, List.map_cons] using List.mem_map_of_mem (f := dmSubst g) h1)
      (by simpa only [dmSubst, List.map_cons, dmSubst_neg] using
        List.mem_map_of_mem (f := dmSubst g) h2)

/-- Helper: in `DMFrege`, any formula `.or fs` already present in `L` can be repeated via
`weaken`, allowing cutting any list `Δ` of `.or`-formulas derived in `L`. -/
private theorem dmProof_cut_or_hyps {V : Type*} {Γ Δ M L : List (DMFormula V)}
    (hM : PHP.DMFrege.IsProof Δ M) (hL : PHP.DMFrege.IsProof Γ L)
    (hΔ_or : ∀ δ ∈ Δ, ∃ fs, δ = .or fs) (hΔ : ∀ δ ∈ Δ, δ ∈ L) :
    PHP.DMFrege.IsProof Γ (M ++ L) :=
  hM.append_of_hyp hL fun ih hsub hf => by
    obtain ⟨fs, hEq⟩ := hΔ_or _ hf
    rw [hEq]
    exact .weaken ih (hEq ▸ hsub _ (hΔ _ hf)) fun _ h => h

private theorem dmProof_combine_list {V α : Type*} {Γ : List (DMFormula V)}
    (F : α → DMFormula V) {d B : ℕ} (xs : List α)
    (hxs : ∀ a ∈ xs, ∃ L, PHP.DMFrege.IsProof Γ L ∧ F a ∈ L ∧
      (∀ f ∈ L, f.depth ≤ d) ∧ PHP.DMFrege.proofSize L ≤ B) :
    ∃ L, PHP.DMFrege.IsProof Γ L ∧ (∀ a ∈ xs, F a ∈ L) ∧
      (∀ f ∈ L, f.depth ≤ d) ∧ PHP.DMFrege.proofSize L ≤ xs.length * B := by
  induction xs with
  | nil => exact ⟨[], .nil, by simp, by simp, by simp [PHP.DMFrege.proofSize]⟩
  | cons a t ih =>
    obtain ⟨La, hLa, hma, hda, hsa⟩ := hxs a List.mem_cons_self
    obtain ⟨Lt, hLt, hmt, hdt, hst⟩ := ih fun x hx => hxs x (List.mem_cons_of_mem _ hx)
    refine ⟨La ++ Lt, hLa.append hLt, by grind, by grind, ?_⟩
    rw [PHP.DMFrege.proofSize_append, List.length_cons, Nat.add_mul, one_mul]
    omega

private theorem dmProofSize_map_dmSubst_le {α β : Type*} (g : α → DMFormula β) {M : ℕ}
    (hM : 1 ≤ M) (hg : ∀ a, (g a).subSize ≤ M) (L : List (DMFormula α)) :
    PHP.DMFrege.proofSize (L.map (dmSubst g)) ≤ M * PHP.DMFrege.proofSize L := by
  simpa only [PHP.DMFrege.proofSize, List.map_map, Function.comp_def] using
    (List.sum_le_sum fun f _ => subSize_dmSubst_le g M hM hg f).trans_eq
      (List.sum_map_mul_left L DMFormula.subSize M)

private theorem depth_or_map_lit {V : Type*} (ls : List V) (b : Bool) :
    (DMFormula.or (ls.map fun e => DMFormula.lit e b)).depth ≤ 1 :=
  DMFormula.depth_or_le (by simp)

private theorem sum_map_subSize_lit {V : Type*} (l : List V) (b : Bool) :
    (l.map (DMFormula.subSize ∘ fun e => DMFormula.lit e b)).sum = l.length := by
  simp [Function.comp_def]

private theorem subSize_and_map_lit {V : Type*} (l : List V) (b : Bool) :
    (DMFormula.and (l.map fun e => DMFormula.lit e b)).subSize = 1 + l.length := by
  simp [Function.comp_def]

private theorem sum_map_subSize_and_lit_le {V : Type*} {M : ℕ} (rs : List (List V))
    (hrs : ∀ ls ∈ rs, ls.length ≤ M) :
    (rs.map (DMFormula.subSize ∘ fun ls =>
      DMFormula.and (ls.map fun e => DMFormula.lit e false))).sum ≤ rs.length * (M + 1) := by
  refine (List.sum_le_length_nsmul _ (M + 1) fun x hx => ?_).trans_eq (by simp)
  obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hx
  have := hrs ls hls
  rw [Function.comp_apply, subSize_and_map_lit]
  omega

private theorem dm_weaken_single {V : Type*} {Γ : List (DMFormula V)}
    {fs gs : List (DMFormula V)} (hsrc : PHP.DMFrege.IsProof Γ [.or fs])
    (hsub : ∀ x ∈ fs, x ∈ gs) (hdep_g : (DMFormula.or gs).depth ≤ 1)
    (hdep_f : (DMFormula.or fs).depth ≤ 1) {B : ℕ}
    (hsz : (DMFormula.or gs).subSize + (DMFormula.or fs).subSize ≤ B) :
    ∃ L, PHP.DMFrege.IsProof Γ L ∧ .or gs ∈ L ∧ (∀ f ∈ L, f.depth ≤ 1) ∧
      PHP.DMFrege.proofSize L ≤ B :=
  ⟨[.or gs, .or fs], .weaken hsrc List.mem_cons_self hsub, List.mem_cons_self,
    fun f hf => by grind,
    by simpa only [PHP.DMFrege.proofSize, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] using hsz⟩

/-- Blocked-choice condition for `Count₂(2n + 1)`: either `P ∩ negs ≠ ∅`, or `negs` contains two
distinct incident edges (`atMostOne`), or `P` covers all edges incident to some vertex `u`
(`atLeastOne`). -/
private def CountTwoBlocked {n : ℕ} (P negs : List (CountEdge (2 * n + 1))) : Prop :=
  (∃ a ∈ negs, a ∈ P) ∨
  (∃ a ∈ negs, ∃ b ∈ negs, a ≠ b ∧ ∃ u : Fin (2 * n + 1),
    (a.val.1 = u ∨ a.val.2 = u) ∧ (b.val.1 = u ∨ b.val.2 = u)) ∨
  (∃ u : Fin (2 * n + 1), ∀ (v : Fin (2 * n + 1)) (h : u ≠ v), countEdgeOfNe u v h ∈ P)

/-- Depth-2 `DMFrege` derivation from `countTwoHypotheses n` of a base literal disjunction
`.or (P.map (.lit · true) ++ negs.map (.lit · false))` whenever `CountTwoBlocked P negs`
holds. -/
private theorem dm_derives_base_clause {n : ℕ} (P negs : List (CountEdge (2 * n + 1)))
    (hcase : CountTwoBlocked P negs) :
    let target : DMFormula (CountEdge (2 * n + 1)) :=
      .or (P.map (fun e => .lit e true) ++ negs.map (fun e => .lit e false))
    ∃ L, PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) L ∧
      target ∈ L ∧ (∀ f ∈ L, f.depth ≤ 1) ∧
      PHP.DMFrege.proofSize L ≤ 2 * (P.length + negs.length + (2 * n + 1)) + 8 := by
  intro target
  have htarget_sub : target.subSize = 1 + P.length + negs.length := by
    simp only [target, DMFormula.subSize_or, List.map_append, List.sum_append, List.map_map,
      sum_map_subSize_lit]
    omega
  have htarget_dep : target.depth ≤ 1 := DMFormula.depth_or_le fun x hx => by
    simp only [List.mem_append, List.mem_map] at hx
    rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  rcases hcase with ⟨a, haN, haP⟩ | ⟨a, haN, b, hbN, hab, u, hau, hbu⟩ | ⟨u, huP⟩
  · exact dm_weaken_single (.excludedMiddle (.lit a true) .nil)
      (by grind [DMFormula.neg_lit]) htarget_dep (DMFormula.depth_or_le (by simp))
      (by simp [target, htarget_sub]; omega)
  · obtain ⟨v, huv, rfl⟩ := exists_countEdgeOfNe_of_incident a hau
    obtain ⟨w, huw, rfl⟩ := exists_countEdgeOfNe_of_incident b hbu
    have hvw : v ≠ w := fun hEq => hab (hEq ▸ rfl)
    obtain ⟨v₁, v₂, h₁, h₂, hlt, hm₁, hm₂⟩ :
        ∃ (v₁ v₂ : Fin (2 * n + 1)) (h₁ : u ≠ v₁) (h₂ : u ≠ v₂),
          v₁ < v₂ ∧ countEdgeOfNe u v₁ h₁ ∈ negs ∧ countEdgeOfNe u v₂ h₂ ∈ negs :=
      (lt_or_gt_of_ne hvw).elim (fun h => ⟨v, w, huv, huw, h, haN, hbN⟩)
        (fun h => ⟨w, v, huw, huv, h, hbN, haN⟩)
    exact dm_weaken_single
      (.hyp .nil (CountTwo.DMFrege.mem_countTwoHypotheses.mpr
        (Or.inr ⟨u, v₁, v₂, hlt, h₁, h₂, rfl⟩)))
      (by grind) htarget_dep (DMFormula.depth_or_le (by simp))
      (by simp [target, htarget_sub]; omega)
  · let al := (List.finRange (2 * n + 1)).filterMap fun v =>
      if h : u ≠ v then some (DMFormula.lit (countEdgeOfNe u v h) true) else none
    have hal_mem : ∀ x ∈ al, ∃ (v : Fin (2 * n + 1)) (h : u ≠ v),
        x = DMFormula.lit (countEdgeOfNe u v h) true := fun x hx => by
      simp only [al, List.mem_filterMap, List.mem_finRange, true_and] at hx
      obtain ⟨v, hv⟩ := hx
      split_ifs at hv with h
      exact ⟨v, h, (Option.some.inj hv).symm⟩
    have hal_sub : (DMFormula.or al).subSize ≤ 1 + (2 * n + 1) := by
      rw [DMFormula.subSize_or]
      have hsum : (al.map DMFormula.subSize).sum ≤ al.length := by
        refine (List.sum_le_length_nsmul _ 1 (by grind [DMFormula.subSize_lit])).trans_eq (by simp)
      have hlen : al.length ≤ 2 * n + 1 := (List.length_filterMap_le _ _).trans (by simp)
      omega
    exact dm_weaken_single
      (.hyp .nil (CountTwo.DMFrege.mem_countTwoHypotheses.mpr (Or.inl ⟨u, rfl⟩)))
      (by grind) htarget_dep (DMFormula.depth_or_le (by grind [DMFormula.depth_lit]))
      (by
        change target.subSize + (DMFormula.or al).subSize ≤ _
        omega)

private theorem dm_depth_clause_side_le_one {V : Type*} (P negs : List V) (Ns : List (List V))
    {x : DMFormula V}
    (hx : x ∈ P.map (fun e => .lit e true) ++ negs.map (fun e => .lit e false) ++
      Ns.map (fun ls => .and (ls.map (fun e => .lit e false)))) : x.depth ≤ 1 := by
  simp only [List.mem_append, List.mem_map] at hx
  rcases hx with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨ls, _, rfl⟩
  · simp
  · simp
  · exact DMFormula.depth_and_le (by simp)

private theorem dm_derives_and_or_size_step {n M nP nNegs nNsLen kLen sLall : ℕ}
    {conjSub targetSub : ℕ} (hk : kLen ≤ M)
    (hconj : conjSub ≤ 2 + nP + nNegs + (nNsLen + 1) * (M + 1))
    (htarget : targetSub ≤ 2 + nP + nNegs + (nNsLen + 1) * (M + 1))
    (hszAll : sLall ≤ kLen * ((2 * M + 2) ^ nNsLen *
      (4 * (nP + (nNegs + 1) + nNsLen * (M + 1) + (2 * n + 1) + 4) + 16) +
      (2 + nP + nNegs + (nNsLen * (M + 1) + 1)))) :
    targetSub + (conjSub + sLall) ≤ (2 * M + 2) ^ (nNsLen + 1) *
      (4 * (nP + nNegs + (nNsLen + 1) * (M + 1) + (2 * n + 1) + 4) + 16) := by
  set K' := 4 * (nP + nNegs + (nNsLen + 1) * (M + 1) + (2 * n + 1) + 4) + 16
  set S0 := 2 + nP + nNegs + (nNsLen + 1) * (M + 1)
  set P := (2 * M + 2) ^ nNsLen
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hS0_R : S0 ≤ P * K' := (by omega : S0 ≤ K').trans (Nat.le_mul_of_pos_left K' hP)
  have hmul : (nNsLen + 1) * (M + 1) = nNsLen * (M + 1) + M + 1 := by ring
  have hLall : sLall ≤ M * (P * K' + S0) :=
    hszAll.trans (Nat.mul_le_mul hk (Nat.add_le_add (Nat.mul_le_mul_left P (by omega)) (by omega)))
  rw [pow_succ', Nat.mul_assoc]
  change targetSub + (conjSub + sLall) ≤ (2 * M + 2) * (P * K')
  nlinarith

/-- Depth-2 `DMFrege` derivation of `.or (P.map (.lit · true) ++ negs.map (.lit · false) ++
Ns.map (fun ls => .and (ls.map (.lit · false))))` by peeling at most `|Ns|` conjunctions via
`andIntro`. -/
private theorem dm_derives_and_or {n : ℕ} (P : List (CountEdge (2 * n + 1))) :
    ∀ (Ns : List (List (CountEdge (2 * n + 1)))) (negs : List (CountEdge (2 * n + 1)))
      {M : ℕ}, (∀ ls ∈ Ns, ls.length ≤ M) →
      (∀ choice : List (CountEdge (2 * n + 1)),
        List.Forall₂ (· ∈ ·) choice Ns → CountTwoBlocked P (negs ++ choice)) →
      let target : DMFormula (CountEdge (2 * n + 1)) :=
        .or (P.map (fun e => .lit e true) ++ negs.map (fun e => .lit e false) ++
          Ns.map (fun ls => .and (ls.map (fun e => .lit e false))))
      ∃ L, PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) L ∧
        target ∈ L ∧ (∀ f ∈ L, f.depth ≤ 2) ∧
        PHP.DMFrege.proofSize L ≤
          (2 * M + 2) ^ Ns.length *
            (4 * (P.length + negs.length + Ns.length * (M + 1) + (2 * n + 1) + 4) + 16) := by
  intro Ns
  induction Ns with
  | nil =>
    intro negs M _ hch
    obtain ⟨L, hL, hmem, hdep, hsz⟩ := dm_derives_base_clause P negs (by
      simpa only [List.append_nil] using hch [] .nil)
    refine ⟨L, hL, by simpa only [List.map_nil, List.append_nil] using hmem,
      fun f hf => (hdep f hf).trans (by decide), ?_⟩
    simp only [List.length_nil, pow_zero, one_mul, zero_mul, add_zero]
    omega
  | cons ns rest ih =>
    intro negs M hM hch target
    have hrest_M : ∀ ls ∈ rest, ls.length ≤ M := fun ls hls => hM ls (List.mem_cons_of_mem _ hls)
    let side := P.map (fun e => DMFormula.lit e true) ++
      negs.map (fun e => DMFormula.lit e false) ++
      rest.map (fun ls => DMFormula.and (ls.map (fun e => DMFormula.lit e false)))
    have hsub_rest := sum_map_subSize_and_lit_le rest hrest_M
    have hsub_side : (side.map DMFormula.subSize).sum ≤
        P.length + negs.length + rest.length * (M + 1) := by
      simp only [side, List.map_append, List.sum_append, List.map_map, sum_map_subSize_lit]
      omega
    obtain ⟨Lall, hLall, hmemAll, hdepAll, hszAll⟩ :=
      dmProof_combine_list (fun a => .or (.lit a false :: side)) ns
        (B := (2 * M + 2) ^ rest.length *
            (4 * (P.length + (negs.length + 1) + rest.length * (M + 1) + (2 * n + 1) + 4) + 16) +
          (2 + P.length + negs.length + (rest.length * (M + 1) + 1))) fun a ha => by
        obtain ⟨L0, hL0, hmem0, hdep0, hsz0⟩ := ih (a :: negs) hrest_M fun ch hch' => by
          have hp : ∀ x, x ∈ (a :: negs) ++ ch ↔ x ∈ negs ++ a :: ch := by grind
          simpa only [CountTwoBlocked, hp] using hch (a :: ch) (.cons ha hch')
        refine ⟨.or (.lit a false :: side) :: L0, .weaken hL0 hmem0 (by grind),
          List.mem_cons_self, fun f hf => (List.mem_cons.mp hf).elim (· ▸ DMFormula.depth_or_le
            fun x hx => (List.mem_cons.mp hx).elim (fun h => by simp [h])
              (dm_depth_clause_side_le_one P negs rest)) (hdep0 f), ?_⟩
        simp only [PHP.DMFrege.proofSize, List.map_cons, List.sum_cons, List.length_cons,
          DMFormula.subSize_or, DMFormula.subSize_lit] at hsz0 ⊢
        omega
    let conjLine := DMFormula.or (.and (ns.map (fun e => DMFormula.lit e false)) :: side)
    refine ⟨target :: conjLine :: Lall,
      .weaken (.andIntro hLall (by grind)) List.mem_cons_self (by grind),
      List.mem_cons_self, fun f hf => ?_, ?_⟩
    · rcases List.mem_cons.mp hf with rfl | hf1
      · exact DMFormula.depth_or_le fun _ => dm_depth_clause_side_le_one P negs (ns :: rest)
      · exact (List.mem_cons.mp hf1).elim (· ▸ DMFormula.depth_or_le fun x hx =>
          (List.mem_cons.mp hx).elim (· ▸ DMFormula.depth_and_le (by simp))
            (dm_depth_clause_side_le_one P negs rest)) (hdepAll f)
    · have hsub_ct : conjLine.subSize ≤ 2 + P.length + negs.length + (rest.length + 1) * (M + 1) ∧
          target.subSize ≤ 2 + P.length + negs.length + (rest.length + 1) * (M + 1) := by
        simp only [conjLine, target, DMFormula.subSize_or, List.map_append, List.sum_append,
          List.map_map, List.map_cons, List.sum_cons, subSize_and_map_lit, sum_map_subSize_lit,
          Nat.add_mul, one_mul]
        have := hM ns List.mem_cons_self
        omega
      simpa only [PHP.DMFrege.proofSize, List.map_cons, List.sum_cons, List.length_cons] using
        dm_derives_and_or_size_step (hM ns List.mem_cons_self) hsub_ct.1 hsub_ct.2 hszAll

/-- Unmerge a list of positive `.or` blocks one by one inside a `DMFrege` disjunction, keeping
depth `≤ 2`. -/
private theorem dm_unmerge_orBlocks {V : Type*} {Γ : List (DMFormula V)}
    (side : List (DMFormula V)) (hside_dep : ∀ x ∈ side, x.depth ≤ 1) :
    ∀ (Bs : List (List (DMFormula V))) (pre : List (DMFormula V)),
      (∀ x ∈ pre, x.depth ≤ 1) →
      (∀ B ∈ Bs, ∀ x ∈ B, x.depth = 0) →
      ∀ L₀, PHP.DMFrege.IsProof Γ L₀ →
      .or (pre ++ Bs.flatten ++ side) ∈ L₀ →
      (∀ f ∈ L₀, f.depth ≤ 2) →
      ∃ L, PHP.DMFrege.IsProof Γ L ∧
        .or (pre ++ Bs.map DMFormula.or ++ side) ∈ L ∧
        (∀ f ∈ L, f.depth ≤ 2) ∧
        PHP.DMFrege.proofSize L ≤ PHP.DMFrege.proofSize L₀ +
          Bs.length * (1 + Bs.length + (pre.map DMFormula.subSize).sum +
            (Bs.flatten.map DMFormula.subSize).sum + (side.map DMFormula.subSize).sum) := by
  intro Bs
  induction Bs with
  | nil => exact fun pre _ _ L₀ hL₀ hmem hdep => ⟨L₀, hL₀, hmem, hdep, by simp⟩
  | cons B rest ih =>
    intro pre hpre_dep hB_dep L₀ hL₀ hmem hdep
    have hrest0 : ∀ B' ∈ rest, ∀ x ∈ B', x.depth = 0 :=
      fun B' hB' => hB_dep B' (List.mem_cons_of_mem _ hB')
    let pre' := pre ++ [.or B]
    have hpre'_dep : ∀ x ∈ pre', x.depth ≤ 1 := fun x hx => by
      rcases List.mem_append.mp hx with hp | hb
      · exact hpre_dep x hp
      · rw [List.mem_singleton.mp hb]
        exact DMFormula.depth_or_le fun y hy => (hB_dep B List.mem_cons_self y hy).le
    let line : DMFormula V := .or (pre' ++ rest.flatten ++ side)
    have hstep : PHP.DMFrege.IsProof Γ (line :: L₀) := by
      simpa only [line, pre', List.append_assoc] using
        PHP.DMFrege.IsProof.orUnmerge hL₀
          (by simpa only [List.flatten_cons, List.append_assoc] using hmem)
    have hdep_line : line.depth ≤ 2 := DMFormula.depth_or_le fun x hx => by
      simp only [List.mem_append, List.mem_flatten] at hx
      rcases hx with (hp | ⟨B', hB', hxB'⟩) | hs
      · exact hpre'_dep x hp
      · exact (hrest0 B' hB' x hxB').le.trans (by decide)
      · exact hside_dep x hs
    obtain ⟨L1, hL1, hmem1, hdep1, hsz1⟩ := ih pre' hpre'_dep hrest0 (line :: L₀) hstep
      List.mem_cons_self fun f hf => (List.mem_cons.mp hf).elim (· ▸ hdep_line) (hdep f)
    refine ⟨L1, hL1,
      by simpa only [pre', List.map_cons, List.append_assoc, List.singleton_append] using hmem1,
      hdep1, ?_⟩
    simp only [pre', line, PHP.DMFrege.proofSize, DMFormula.subSize_or, List.map_cons,
      List.sum_cons, List.map_nil, List.sum_nil, List.map_append, List.sum_append,
      List.flatten_cons, List.length_cons] at hsz1 ⊢
    nlinarith only [hsz1]

private theorem dm_tseitin_weaken_subset {E : Type*} {n : ℕ}
    (edgeList : E → List (CountEdge (2 * n + 1))) (c0 : Clause E) :
    let g : E → DMFormula (CountEdge (2 * n + 1)) :=
      fun e => .or ((edgeList e).map fun x => .lit x true)
    let posE : List E := (c0.filter fun l => l.2).map Prod.fst
    let negE : List E := (c0.filter fun l => !l.2).map Prod.fst
    let Bs : List (List (DMFormula (CountEdge (2 * n + 1)))) :=
      posE.map fun e => (edgeList e).map fun x => .lit x true
    let Ns : List (List (CountEdge (2 * n + 1))) := negE.map edgeList
    let side : List (DMFormula (CountEdge (2 * n + 1))) :=
      Ns.map fun ls => .and (ls.map fun x => .lit x false)
    ∀ x ∈ [] ++ Bs.map DMFormula.or ++ side,
      x ∈ (c0.map fun l => DMFormula.lit l.1 l.2).map (dmSubst g) := by
  intro g posE negE Bs Ns side x hx
  simp only [Bs, Ns, side, posE, negE, List.nil_append, List.mem_append, List.mem_map,
    List.mem_filter, Bool.not_eq_true'] at hx ⊢
  rcases hx with ⟨_, ⟨_, ⟨l, ⟨hlc, hlt⟩, rfl⟩, rfl⟩, rfl⟩ |
      ⟨_, ⟨_, ⟨l, ⟨hlc, hlf⟩, rfl⟩, rfl⟩, rfl⟩
  · exact ⟨.lit l.1 l.2, ⟨l, hlc, rfl⟩, by simp [hlt, dmSubst, g]⟩
  · exact ⟨.lit l.1 l.2, ⟨l, hlc, rfl⟩, by simp [hlf, dmSubst, g, List.map_map]⟩

private theorem depth_dmSubst_ofClause_le_two {E : Type*} {n : ℕ}
    (edgeList : E → List (CountEdge (2 * n + 1))) (c0 : Clause E) :
    (dmSubst (fun e => .or ((edgeList e).map fun x => .lit x true))
      (DMFormula.ofClause c0)).depth ≤ 2 := by
  rw [DMFormula.ofClause, dmSubst]
  refine DMFormula.depth_or_le fun x hx => ?_
  simp only [List.mem_map] at hx
  obtain ⟨_, ⟨⟨e, b⟩, _, rfl⟩, rfl⟩ := hx
  cases b
  · rw [dmSubst, DMFormula.depth_neg]
    exact depth_or_map_lit (edgeList e) true
  · simpa only [dmSubst] using depth_or_map_lit (edgeList e) true

private theorem subSize_dmSubst_ofClause_le {E : Type*} {n : ℕ}
    (edgeList : E → List (CountEdge (2 * n + 1)))
    (hlen : ∀ e, (edgeList e).length ≤ 2 * n + 1) (c0 : Clause E) :
    (dmSubst (fun e => .or ((edgeList e).map fun x => .lit x true))
        (DMFormula.ofClause c0)).subSize ≤
      1 + c0.length * (2 * n + 2) := by
  rw [DMFormula.ofClause, dmSubst, DMFormula.subSize_or, List.map_map]
  refine Nat.add_le_add_left ?_ 1
  refine (List.sum_le_length_nsmul _ (2 * n + 2) fun x hx => ?_).trans_eq (by simp)
  simp only [List.mem_map, Function.comp_apply] at hx
  obtain ⟨_, ⟨⟨e, b⟩, _, rfl⟩, rfl⟩ := hx
  have := hlen e
  cases b
  · simp only [dmSubst, DMFormula.subSize_neg, DMFormula.subSize_or, List.map_map,
      sum_map_subSize_lit]
    omega
  · simp only [dmSubst, DMFormula.subSize_or, List.map_map, sum_map_subSize_lit]
    omega

private theorem dm_tseitin_size_arith {n k nBs nNs nP sL0 sL1 sFlat sSide sGoal : ℕ}
    (hBs_len : nBs ≤ k) (hNs_len : nNs ≤ k) (hP_len : nP ≤ k * (2 * n + 1))
    (hsFlat : sFlat ≤ k * (2 * n + 1)) (hsSide : sSide ≤ k * (2 * n + 2))
    (hsGoal : sGoal ≤ 1 + k * (2 * n + 2))
    (hsz0 : sL0 ≤ (2 * (2 * n + 1) + 2) ^ nNs *
      (4 * (nP + 0 + nNs * (2 * n + 1 + 1) + (2 * n + 1) + 4) + 16))
    (hsz1 : sL1 ≤ sL0 + nBs * (1 + nBs + 0 + sFlat + sSide)) :
    sGoal + sL1 ≤ (4 * n + 4) ^ k * (16 * (k + 1) * (2 * n + 2) + 64) := by
  set P := (4 * n + 4) ^ k
  have hpow_le : (2 * (2 * n + 1) + 2) ^ nNs ≤ P := by
    rw [show 2 * (2 * n + 1) + 2 = 4 * n + 4 by ring]
    exact Nat.pow_le_pow_right (by omega) hNs_len
  have hpow1 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hk_pow : k ≤ P := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) k)
  have hL0' : sL0 ≤ P * (10 * (k + 1) * (2 * n + 2) + 60) :=
    hsz0.trans (Nat.mul_le_mul hpow_le (by nlinarith))
  have hstep_le : nBs * (1 + nBs + 0 + sFlat + sSide) ≤ P * (4 * (k + 1) * (2 * n + 2)) :=
    Nat.mul_le_mul (hBs_len.trans hk_pow) (by nlinarith)
  have hgoal_le : sGoal ≤ P * (2 * (k + 1) * (2 * n + 2) + 2) :=
    (by nlinarith : sGoal ≤ 2 * (k + 1) * (2 * n + 2) + 2).trans (Nat.le_mul_of_pos_left _ hpow1)
  nlinarith

private theorem dm_derives_clause_of_choice {E : Type*} {n k : ℕ}
    (edgeList : E → List (CountEdge (2 * n + 1)))
    (hlen : ∀ e, (edgeList e).length ≤ 2 * n + 1)
    (c0 : Clause E) (hc0_len : c0.length ≤ k)
    (hchoice :
      let posE : List E := (c0.filter fun l => l.2).map Prod.fst
      let negE : List E := (c0.filter fun l => !l.2).map Prod.fst
      let P : List (CountEdge (2 * n + 1)) := (posE.map edgeList).flatten
      let Ns : List (List (CountEdge (2 * n + 1))) := negE.map edgeList
      ∀ choice : List (CountEdge (2 * n + 1)),
        List.Forall₂ (· ∈ ·) choice Ns → CountTwoBlocked P ([] ++ choice)) :
    let g : E → DMFormula (CountEdge (2 * n + 1)) :=
      fun e => .or ((edgeList e).map fun x => .lit x true)
    ∃ L, PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) L ∧
      dmSubst g (DMFormula.ofClause c0) ∈ L ∧ (∀ f ∈ L, f.depth ≤ 2) ∧
      PHP.DMFrege.proofSize L ≤ (4 * n + 4) ^ k * (16 * (k + 1) * (2 * n + 2) + 64) := by
  intro g
  let posE := (c0.filter fun l => l.2).map Prod.fst
  let negE := (c0.filter fun l => !l.2).map Prod.fst
  let Bs := posE.map fun e => (edgeList e).map fun x => DMFormula.lit x true
  let P := (posE.map edgeList).flatten
  let Ns := negE.map edgeList
  have hneg_k : negE.length ≤ k :=
    (List.length_map _).trans_le ((List.length_filter_le _ _).trans hc0_len)
  have hpos_k : posE.length ≤ k :=
    (List.length_map _).trans_le ((List.length_filter_le _ _).trans hc0_len)
  have hP_len : P.length ≤ k * (2 * n + 1) := by
    have hflat : P.length ≤ posE.length * (2 * n + 1) := by
      rw [show P.length = ((posE.map edgeList).map List.length).sum from List.length_flatten]
      refine (List.sum_le_length_nsmul _ (2 * n + 1) (by grind)).trans_eq (by simp)
    exact hflat.trans (Nat.mul_le_mul_right _ hpos_k)
  obtain ⟨L0, hL0, hmem0, hdep0, hsz0⟩ := dm_derives_and_or P Ns [] (M := 2 * n + 1)
    (by grind) hchoice
  have hP_flat : Bs.flatten = P.map (fun x => DMFormula.lit x true) := by
    simp only [Bs, P, List.map_flatten, List.map_map, Function.comp_def]
  let side := Ns.map (fun ls => DMFormula.and (ls.map fun x => DMFormula.lit x false))
  obtain ⟨L1, hL1, hmem1, hdep1, hsz1⟩ := dm_unmerge_orBlocks side
    (fun x hx => by
      obtain ⟨ls, _, rfl⟩ := List.mem_map.mp hx
      exact DMFormula.depth_and_le (by simp))
    Bs [] (by simp) (by grind [DMFormula.depth_lit]) L0 hL0
    (by simpa only [List.nil_append, List.map_nil, List.append_nil, hP_flat] using hmem0) hdep0
  let goal := dmSubst g (DMFormula.ofClause c0)
  have hfinal : PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) (goal :: L1) := by
    rw [show goal = dmSubst g (DMFormula.ofClause c0) from rfl, DMFormula.ofClause, dmSubst]
    exact .weaken hL1 hmem1 (dm_tseitin_weaken_subset edgeList c0)
  refine ⟨goal :: L1, hfinal, List.mem_cons_self,
    fun f hf => (List.mem_cons.mp hf).elim (· ▸ depth_dmSubst_ofClause_le_two edgeList c0)
      (hdep1 f), ?_⟩
  have hBs_flat_sub : (Bs.flatten.map DMFormula.subSize).sum ≤ k * (2 * n + 1) := by
    simpa only [hP_flat, List.map_map, sum_map_subSize_lit] using hP_len
  have hside_sub : (side.map DMFormula.subSize).sum ≤ k * (2 * n + 2) := by
    rw [show side = Ns.map _ from rfl, List.map_map]
    exact (sum_map_subSize_and_lit_le Ns (by grind)).trans
      (Nat.mul_le_mul_right _ ((List.length_map _).trans_le hneg_k))
  have hgoal_sub : goal.subSize ≤ 1 + k * (2 * n + 2) :=
    (subSize_dmSubst_ofClause_le edgeList hlen c0).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc0_len) 1)
  change goal.subSize + PHP.DMFrege.proofSize L1 ≤ _
  simpa only [List.length_nil, List.map_nil, List.sum_nil] using
    dm_tseitin_size_arith ((List.length_map _).trans_le hpos_k)
      ((List.length_map _).trans_le hneg_k) hP_len hBs_flat_sub hside_sub hgoal_sub hsz0 hsz1

private theorem forall2_mem_of_mem {α : Type*} {xs : List α} {ys : List (List α)}
    (h : List.Forall₂ (· ∈ ·) xs ys) {s : List α} (hs : s ∈ ys) : ∃ a ∈ xs, a ∈ s := by
  induction h with
  | nil => cases hs
  | cons ha _ ih =>
    rcases List.mem_cons.mp hs with rfl | hm
    · exact ⟨_, List.mem_cons_self, ha⟩
    · obtain ⟨a', ha', ha's⟩ := ih hm
      exact ⟨a', List.mem_cons_of_mem _ ha', ha's⟩

private theorem evalList_eq_of_choice_not_blocked {E V : Type*} [Fintype E]
    [DecidableEq V] {n : ℕ}
    (ends : E → Sym2 V) (edgeList : E → List (CountEdge (2 * n + 1)))
    (v : V) (y : E → Bool) (choice : List (CountEdge (2 * n + 1)))
    (hch : List.Forall₂ (· ∈ ·) choice
      (((Clause.exclude (Multigraph.incidence ends v) y).filter fun l => !l.2).map Prod.fst
        |>.map edgeList))
    (hnoA : ∀ a ∈ choice,
      a ∉ (((Clause.exclude (Multigraph.incidence ends v) y).filter fun l => l.2).map Prod.fst
        |>.map edgeList).flatten) :
    ∀ e ∈ Multigraph.incidence ends v,
      evalList (fun x => decide (x ∈ choice)) (edgeList e) = y e := by
  intro e he
  set c0 := Clause.exclude (Multigraph.incidence ends v) y
  cases hye : y e
  · rw [evalList, Bool.eq_false_iff]
    intro hany
    obtain ⟨a, hae, hsa⟩ := List.any_eq_true.mp hany
    exact hnoA a (of_decide_eq_true hsa) (List.mem_flatten.mpr ⟨edgeList e,
      List.mem_map_of_mem (List.mem_map.mpr ⟨(e, true),
        List.mem_filter.mpr ⟨Clause.mem_exclude.mpr ⟨he, by simp [hye]⟩, rfl⟩, rfl⟩), hae⟩)
  · obtain ⟨a, ha_ch, ha_e⟩ := forall2_mem_of_mem hch (List.mem_map_of_mem
      (List.mem_map.mpr ⟨(e, false),
        List.mem_filter.mpr ⟨Clause.mem_exclude.mpr ⟨he, by simp [hye]⟩, rfl⟩, rfl⟩))
    exact List.any_eq_true.mpr ⟨a, ha_e, by simp [ha_ch]⟩

/-- Routing specification for transferring `Count₂(2n + 1)` bounded-depth `DMFrege` lower bounds to
a bounded-degree Tseitin CNF family `CNF.tseitinFormula (ends n) (χ n)`. -/
structure RoutingSpec (E V : ℕ → Type) [∀ n, DecidableEq (E n)] [∀ n, Fintype (E n)]
    [∀ n, DecidableEq (V n)] [∀ n, Fintype (V n)] where
  /-- Constant vertex degree bound `k`. -/
  k : ℕ
  /-- Constant quadratic vertex-count factor `vertexConst`. -/
  vertexConst : ℕ
  /-- Multigraph endpoint map at parameter `n`. -/
  ends : ∀ n, E n → Sym2 (V n)
  /-- Vertex parity charge map at parameter `n`. -/
  χ : ∀ n, V n → Bool
  /-- Edge-list assignment routing each Tseitin variable into `CountEdge (2 * n + 1)`. -/
  edgeList : ∀ n, E n → List (CountEdge (2 * n + 1))
  /-- Quadratic bound on vertex count. -/
  hcardV : ∀ n, Fintype.card (V n) ≤ vertexConst * (2 * n + 1) ^ 2
  /-- Constant degree bound `≤ k`. -/
  hdeg : ∀ n v, #(Multigraph.incidence (ends n) v) ≤ k
  /-- Each routed edge list has length at most `2 * n + 1`. -/
  hlen : ∀ n e, (edgeList n e).length ≤ 2 * n + 1
  /-- Diagonal coverage and matching-parity property. -/
  hpar : ∀ n (σ : CountEdge (2 * n + 1) → Bool), IsMatching σ → ∀ v : V n,
    (χ n v = true → ∃ u : Fin (2 * n + 1),
      ∀ (w : Fin (2 * n + 1)) (h : u ≠ w),
        ∃ e ∈ Multigraph.incidence (ends n) v, countEdgeOfNe u w h ∈ edgeList n e) ∧
    ((χ n v = true → ∃ e ∈ Multigraph.incidence (ends n) v, evalList σ (edgeList n e) = true) →
      parityOn (Multigraph.incidence (ends n) v) (fun e => evalList σ (edgeList n e)) = χ n v)

/-- Generic depth-2 `DMFrege` derivation of a single substituted Tseitin clause from
`countTwoHypotheses n` for any `RoutingSpec`. -/
private theorem dm_derives_tseitin_clause {E V : ℕ → Type} [∀ n, DecidableEq (E n)]
    [∀ n, Fintype (E n)] [∀ n, DecidableEq (V n)] [∀ n, Fintype (V n)]
    (spec : RoutingSpec E V) (n : ℕ)
    {c : Clause (E n)} (hc : c ∈ CNF.tseitinFormula (spec.ends n) (spec.χ n)) :
    let g : E n → DMFormula (CountEdge (2 * n + 1)) :=
      fun e => .or ((spec.edgeList n e).map fun x => .lit x true)
    ∃ L, PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n) L ∧
      dmSubst g (DMFormula.ofClause c) ∈ L ∧ (∀ f ∈ L, f.depth ≤ 2) ∧
      PHP.DMFrege.proofSize L ≤ (4 * n + 4) ^ spec.k * (16 * (spec.k + 1) * (2 * n + 2) + 64) := by
  intro g
  obtain ⟨v, hcv⟩ := CNF.mem_tseitinFormula.mp hc
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hcv
  simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_powerset] at hA
  obtain ⟨_, hA_ne⟩ := hA
  set y : E n → Bool := fun e => decide (e ∈ A)
  set c0 := Clause.exclude (Multigraph.incidence (spec.ends n) v) y
  refine dm_derives_clause_of_choice (spec.edgeList n) (spec.hlen n) c0
    ((Clause.length_exclude ..).trans_le (spec.hdeg n v)) ?_
  intro posE negE P Ns choice hch
  by_contra hnot
  simp only [CountTwoBlocked, List.nil_append] at hnot
  push Not at hnot
  obtain ⟨hnoA, hnoB, hnoC⟩ := hnot
  let σ : CountEdge (2 * n + 1) → Bool := fun x => decide (x ∈ choice)
  have hatMost : IsMatching σ := fun u e₁ e₂ h1 h2 hne ⟨hs1, hs2⟩ => by
    simp only [σ, decide_eq_true_eq] at hs1 hs2
    grind
  have hagree := evalList_eq_of_choice_not_blocked (spec.ends n) (spec.edgeList n) v y choice hch
    hnoA
  obtain ⟨hcov, hpar_v⟩ := spec.hpar n σ hatMost v
  refine hA_ne ((parityOn_congr hagree).symm.trans (hpar_v fun hχv => ?_))
  by_contra hnone
  push Not at hnone
  obtain ⟨u, hu⟩ := hcov hχv
  obtain ⟨w, hne_uw, hnotP⟩ := hnoC u
  obtain ⟨e, he_inc, he_mem⟩ := hu w hne_uw
  have hye : y e = false := by
    have := hnone e he_inc
    rw [hagree e he_inc] at this
    cases h : y e <;> simp_all
  exact hnotP (List.mem_flatten.mpr ⟨spec.edgeList n e,
    List.mem_map_of_mem (List.mem_map.mpr ⟨(e, true),
      List.mem_filter.mpr ⟨Clause.mem_exclude.mpr ⟨he_inc, by simp [hye]⟩, rfl⟩, rfl⟩), he_mem⟩)

/-- Arithmetic helper: if `2 ^ (2 * s) ≤ P(n) + M(n) * S` and `P(n) + M(n) < 2 ^ s`, then
`2 ^ s ≤ S`. -/
private theorem two_pow_half_le_of_poly_mul_add {s P M S : ℕ}
    (h1 : 2 ^ (2 * s) ≤ P + M * S) (h2 : P + M < 2 ^ s) : 2 ^ s ≤ S := by
  by_contra hlt
  have hsq : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [two_mul, pow_add]
  have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  nlinarith

private theorem dm_tseitin_routing_poly_bound {E V : ℕ → Type} [∀ n, DecidableEq (E n)]
    [∀ n, Fintype (E n)] [∀ n, DecidableEq (V n)] [∀ n, Fintype (V n)]
    (spec : RoutingSpec E V) {d n sLpre : ℕ}
    (hn_c : spec.vertexConst * 16 ^ spec.k * 1000 * (spec.k + 1) + 100 ≤ n)
    (hdom : n ^ ((spec.k + 5) + 2) < 2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 2) : ℝ))) / 512))
    (hpre_sz : sLpre ≤ (CNF.tseitinFormula (spec.ends n) (spec.χ n)).length *
      ((4 * n + 4) ^ spec.k * (16 * (spec.k + 1) * (2 * n + 2) + 64))) :
    sLpre + (2 * n + 2) < 2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 2) : ℝ))) / 512) := by
  have hn8 : 8 ≤ n := by omega
  have hlen_cnf : (CNF.tseitinFormula (spec.ends n) (spec.χ n)).length ≤
      spec.vertexConst * (2 * n + 1) ^ 2 * 2 ^ spec.k :=
    (CNF.length_tseitinFormula_le (spec.hdeg n)).trans (Nat.mul_le_mul_right _ (spec.hcardV n))
  have h48 : (4 * n + 4) ^ spec.k ≤ 8 ^ spec.k * n ^ spec.k :=
    (Nat.pow_le_pow_left (by omega) spec.k).trans_eq (Nat.mul_pow 8 n spec.k)
  have hpre_bound : sLpre ≤
      spec.vertexConst * 16 ^ spec.k * 900 * (spec.k + 1) * n ^ (spec.k + 3) := calc
    sLpre ≤ (spec.vertexConst * (2 * n + 1) ^ 2 * 2 ^ spec.k) *
        ((4 * n + 4) ^ spec.k * (16 * (spec.k + 1) * (2 * n + 2) + 64)) :=
      hpre_sz.trans (Nat.mul_le_mul_right _ hlen_cnf)
    _ ≤ (spec.vertexConst * (9 * n ^ 2) * 2 ^ spec.k) *
        ((8 ^ spec.k * n ^ spec.k) * (32 * (spec.k + 1) * (3 * n))) := by gcongr <;> nlinarith
    _ = spec.vertexConst * (2 * 8) ^ spec.k * 864 * (spec.k + 1) * (n ^ spec.k * n ^ 3) := by
      rw [Nat.mul_pow]
      ring
    _ ≤ spec.vertexConst * 16 ^ spec.k * 900 * (spec.k + 1) * n ^ (spec.k + 3) := by
      rw [← pow_add]
      gcongr
      decide
  have h2n_le : 2 * n + 2 ≤ 3 * n ^ (spec.k + 3) := by
    have := Nat.le_self_pow (by omega : spec.k + 3 ≠ 0) n
    omega
  have hsum_le : sLpre + (2 * n + 2) ≤ n ^ ((spec.k + 5) + 2) := calc
    sLpre + (2 * n + 2)
        ≤ (spec.vertexConst * 16 ^ spec.k * 900 * (spec.k + 1) + 3) * n ^ (spec.k + 3) := by
          simpa only [Nat.add_mul] using Nat.add_le_add hpre_bound h2n_le
    _ ≤ n * n ^ (spec.k + 3) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = n ^ (spec.k + 4) := (pow_succ' ..).symm
    _ ≤ n ^ ((spec.k + 5) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact lt_of_le_of_lt hsum_le hdom

/-- Generic `DMFrege` stretched-exponential lower bound transfer from `Count₂(2n + 1)` to any
bounded-degree Tseitin CNF admitting a diagonal L-routing `RoutingSpec`. -/
theorem dm_tseitin_lb_of_routing {E V : ℕ → Type} [∀ n, DecidableEq (E n)] [∀ n, Fintype (E n)]
    [∀ n, DecidableEq (V n)] [∀ n, Fintype (V n)]
    (spec : RoutingSpec E V) (d : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : List (DMFormula (E n)),
      PHP.DMFrege.IsProof ((CNF.tseitinFormula (spec.ends n) (spec.χ n)).map DMFormula.ofClause) L →
      .or [] ∈ L → (∀ f ∈ L, f.depth ≤ d) →
      2 ^ (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 2) : ℝ))) / 512) ≤ PHP.DMFrege.proofSize L := by
  let coeffP := spec.vertexConst * 16 ^ spec.k * 1000 * (spec.k + 1) + 100
  obtain ⟨n₁, _, hdom⟩ := Frege.exists_forall_pow_lt_two_pow_floor_div (C := 512) (by omega)
    (d + 2) ((spec.k + 5) + 2)
  refine ⟨max n₁ (max (256 ^ (2 * 4 ^ (d + 2))) coeffP), fun n hn L hL hbot hdep => ?_⟩
  obtain ⟨hn1, hn_256, hn_c⟩ : n₁ ≤ n ∧ 256 ^ (2 * 4 ^ (d + 2)) ≤ n ∧ coeffP ≤ n := by
    simpa only [max_le_iff] using hn
  let g : E n → DMFormula (CountEdge (2 * n + 1)) :=
    fun e => .or ((spec.edgeList n e).map fun x => .lit x true)
  have hg_dep : ∀ e, (g e).depth ≤ 1 := fun e => depth_or_map_lit (spec.edgeList n e) true
  have hg_sub : ∀ e, (g e).subSize ≤ 2 * n + 2 := fun e => by
    simp only [g, DMFormula.subSize_or, List.map_map, sum_map_subSize_lit]
    have := spec.hlen n e
    omega
  obtain ⟨Lpre, hLpre, hpre_mem, hpre_dep, hpre_sz⟩ := dmProof_combine_list
    (fun c => dmSubst g (DMFormula.ofClause c)) (CNF.tseitinFormula (spec.ends n) (spec.χ n))
    fun c hc => dm_derives_tseitin_clause spec n hc
  have hcomb : PHP.DMFrege.IsProof (CountTwo.DMFrege.countTwoHypotheses n)
      (L.map (dmSubst g) ++ Lpre) :=
    dmProof_cut_or_hyps (dmProof_subst g hL) hLpre
      (fun δ hδ => by
        simp only [List.mem_map] at hδ
        obtain ⟨_, ⟨c, _, rfl⟩, rfl⟩ := hδ
        exact ⟨_, by rw [DMFormula.ofClause, dmSubst]⟩)
      (by grind)
  have hbot' : DMFormula.or [] ∈ L.map (dmSubst g) ++ Lpre := by
    simpa only [dmSubst, List.map_nil] using
      List.mem_append_left Lpre (List.mem_map_of_mem (f := dmSubst g) hbot)
  have hdep' : ∀ f ∈ L.map (dmSubst g) ++ Lpre, f.depth ≤ d + 2 := fun f hf => by
    rcases List.mem_append.mp hf with hm | hp
    · obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hm
      have := hdep f₀ hf₀
      exact (depth_dmSubst_le g 1 hg_dep f₀).trans (by omega)
    · exact (hpre_dep f hp).trans (by omega)
  have hlb := CountTwo.DMFrege.two_pow_le_proofSize_of_countTwo_refutation hcomb hbot' hdep' hn_256
  have hsz_comb : PHP.DMFrege.proofSize (L.map (dmSubst g) ++ Lpre) ≤
      PHP.DMFrege.proofSize Lpre + (2 * n + 2) * PHP.DMFrege.proofSize L := by
    rw [PHP.DMFrege.proofSize_append]
    have := dmProofSize_map_dmSubst_le g (M := 2 * n + 2) (by omega) hg_sub L
    omega
  have h1 : 2 ^ (2 * (Nat.floor ((n : ℝ) ^ (1 / (2 * 4 ^ (d + 2) : ℝ))) / 512)) ≤
      PHP.DMFrege.proofSize Lpre + (2 * n + 2) * PHP.DMFrege.proofSize L :=
    (Nat.pow_le_pow_right (by decide) (by omega)).trans (hlb.trans hsz_comb)
  exact two_pow_half_le_of_poly_mul_add h1
    (dm_tseitin_routing_poly_bound spec hn_c (hdom n hn1) hpre_sz)

end Cslib.Logic.PL.Tseitin
