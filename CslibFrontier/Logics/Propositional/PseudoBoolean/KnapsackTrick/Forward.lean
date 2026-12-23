/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackTrick.Encoding
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Logics.Propositional.PseudoBoolean.NormalForm
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Two-equality knapsack propagator: nodes, transitions, and forward pass

Specifications for the decision-diagram nodes (`NodeOk`, `mkLayer_spec`), item transitions
(`dim_trans`, `trSteps_spec`, `TrOk`, `OutOk`, `transOut_spec`, `trans_spec`), and the forward pass
(`LayOk`, `Chain`, `fwd_spec`, `forward_spec`) of the two-equality knapsack propagator
(`CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackTrick`).
-/

public section

namespace Cslib.Logic.PL.VeriPB.Knapsack.Trick

open PBConstr
open Knapsack.Inst (part_const holds_clause consistent_append trans_gen rup_clause
  rup_clause_append vars_clause_append rup_alo_clause emitMap_spec emitFwd_spec DPLayOk DPChain
  lit_of vars_clause Sub Sub.refl Sub.trans)

namespace Inst

variable (I : Inst)

/-! ### Nodes -/

private theorem dimS_le {i : ℕ} {st : St} (h : st.1 ≤ I.tot I.cw i ∧ st.2 ≤ I.tot I.cp i) (d : ℕ) :
    dimS st d ≤ I.tot (I.dimA d) i := by
  simp only [dimS, dimA]
  split_ifs <;> simp [h.1, h.2]

private theorem sat_cD {i : ℕ} {st : St} (h : st.1 ≤ I.tot I.cw i ∧ st.2 ≤ I.tot I.cp i) (d : ℕ) :
    ∃ σ, (I.cD i st d).Holds σ := by
  refine ⟨fun _ => dimPol d, ?_⟩
  rw [cD, holds_dimC', part_const]
  have := I.dimS_le h d
  split_ifs
  · exact this
  · exact Nat.sub_le _ _

/-- **The facts about a node** of layer `i` in the database `db`, its variables below `V`. -/
structure NodeOk (i : ℕ) (db : List (ℕ × PBConstr)) (V : ℕ) (u : Node) : Prop where
  /-- The state is within the totals. -/
  bnd : u.st.1 ≤ I.tot I.cw i ∧ u.st.2 ≤ I.tot I.cp i
  /-- The variables are extension variables. -/
  nv : I.M ≤ u.v
  /-- The variables are below `V`. -/
  lt : u.v + 4 < V
  /-- `z_d ⇒ …`. -/
  fw : ∀ d < 4, lookup db (u.fwd d) = some (impl [(u.z d, true)] (I.cD i u.st d)).normalize
  /-- `… ⇒ z_d`. -/
  bw : ∀ d < 4, lookup db (u.bwd d) = some (impl [(u.z d, false)] (I.cD i u.st d).negate).normalize
  /-- `S ⇒ …`. -/
  sf : lookup db (u.fwd 4) = some (impl [(u.S, true)] (cS u.v)).normalize
  /-- `… ⇒ S`. -/
  sb : lookup db (u.bwd 4) = some (impl [(u.S, false)] (cS u.v).negate).normalize

theorem NodeOk.mono {i : ℕ} {db db' : List (ℕ × PBConstr)} {V V' : ℕ} {u : Node}
    (h : I.NodeOk i db V u) (hs : Sub db db') (hV : V ≤ V') : I.NodeOk i db' V' u :=
  ⟨h.bnd, h.nv, Nat.lt_of_lt_of_le h.lt hV, fun d hd => hs.apply (h.fw d hd),
    fun d hd => hs.apply (h.bw d hd), hs.apply h.sf, hs.apply h.sb⟩

/-- **Creating a layer runs**, and gives nodes with their facts. -/
private theorem mkLayer_spec {i : ℕ} (hi : i ≤ I.n) : ∀ (sts : List St) (e : ProofLog)
    (db : List (ℕ × PBConstr)), I.Run e db →
    (∀ st ∈ sts, st.1 ≤ I.tot I.cw i ∧ st.2 ≤ I.tot I.cp i) →
    ∃ db', I.Run (I.mkLayer i e sts).1 db' ∧ Sub db db' ∧
      (I.mkLayer i e sts).2.map (·.st) = sts ∧
      (∀ u ∈ (I.mkLayer i e sts).2, I.NodeOk i db' (I.mkLayer i e sts).1.var u) ∧
      e.var ≤ (I.mkLayer i e sts).1.var
  | [], e, db, h, _ => ⟨db, h, Sub.refl _, rfl, by simp [mkLayer], by simp [mkLayer]⟩
  | st :: sts, e, db, h, hst => by
    have hb := hst st List.mem_cons_self
    have hcv (d k : ℕ) : ∀ v ∈ (I.cD i st d).vars, v < e.var + k := fun v hv => by
      have := I.vars_dimC hv
      have := I.off_le_wBase hi
      grind [M, pBase, h.base.base_le]
    obtain ⟨d₁, h₁, s₁, f₁, b₁⟩ := Run.reify' I h (c := I.cD i st 0) (hcv 0 0) (I.sat_cD hb 0)
    obtain ⟨d₂, h₂, s₂, f₂, b₂⟩ := Run.reify' I h₁ (c := I.cD i st 1) (hcv 1 1) (I.sat_cD hb 1)
    obtain ⟨d₃, h₃, s₃, f₃, b₃⟩ := Run.reify' I h₂ (c := I.cD i st 2) (hcv 2 2) (I.sat_cD hb 2)
    obtain ⟨d₄, h₄, s₄, f₄, b₄⟩ := Run.reify' I h₃ (c := I.cD i st 3) (hcv 3 3) (I.sat_cD hb 3)
    obtain ⟨d₅, h₅, s₅, f₅, b₅⟩ := Run.reify' I h₄ (c := cS e.var) (fun v hv => by
        simp only [cS, PBConstr.vars, List.map_map, List.mem_map, List.mem_range,
          Function.comp_apply, termVar_mk] at hv
        grind [ProofLog.push])
      ⟨fun _ => true, by simp [cS, Holds, lhs, termVal, List.range_succ]⟩
    simp only [ProofLog.push] at f₁ b₁ f₂ b₂ f₃ b₃ f₄ b₄ f₅ b₅ h₂ h₃ h₄ h₅
    have h₅' : I.Run (e.push (I.nodeSteps i (mkNode e st)) 20 5) d₅ := by
      convert h₅ using 1
      simp [ProofLog.push, nodeSteps, mkNode, Node.z, Node.S, List.reverse_append,
        List.append_assoc]
    obtain ⟨db', hr, hs, hmap, hok, hv⟩ := mkLayer_spec hi sts _ _ h₅'
      (fun s hs => hst s (List.mem_cons_of_mem _ hs))
    have hs₄ := s₅.trans hs
    have hs₃ := s₄.trans hs₄
    have hs₂ := s₃.trans hs₃
    have hs₁ := s₂.trans hs₂
    refine ⟨db', hr, s₁.trans hs₁, ?_, ?_, le_trans (by simp [ProofLog.push]) hv⟩
    · simp only [mkLayer, List.map_cons, hmap]
      rfl
    simp only [mkLayer, List.mem_cons]
    rintro u (rfl | hu)
    · have hfb : ∀ d < 4, lookup db' (e.next + 4 * d + 1) =
            some (impl [(e.var + d, true)] (I.cD i st d)).normalize ∧
          lookup db' (e.next + 4 * d + 3) =
            some (impl [(e.var + d, false)] (I.cD i st d).negate).normalize := fun d hd => by
        rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl
        · exact ⟨hs₁.apply f₁, hs₁.apply b₁⟩
        · exact ⟨hs₂.apply (by simpa [Nat.add_assoc] using f₂),
            hs₂.apply (by simpa [Nat.add_assoc] using b₂)⟩
        · exact ⟨hs₃.apply (by simpa [Nat.add_assoc] using f₃),
            hs₃.apply (by simpa [Nat.add_assoc] using b₃)⟩
        · exact ⟨hs₄.apply (by simpa [Nat.add_assoc] using f₄),
            hs₄.apply (by simpa [Nat.add_assoc] using b₄)⟩
      exact ⟨hb, h.base.base_le, by grind [ProofLog.push, mkNode],
        fun d hd => (hfb d hd).1, fun d hd => (hfb d hd).2,
        hs.apply (by simpa [Node.fwd, Node.S, mkNode, Nat.add_assoc] using f₅),
        hs.apply (by simpa [Node.bwd, Node.S, mkNode, Nat.add_assoc] using b₅)⟩
    · exact hok u hu

/-! ### Transitions -/

private theorem dimA_le_rowTot {i k : ℕ} (hk : k < I.len i) (a : ℕ → ℕ → ℕ) :
    a i k ≤ I.rowTot a i :=
  I.rowTot_def a i ▸ List.le_sum_of_mem (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)

/-- **A partial state follows the transition**: if `u` of layer `i` is in its partial state `d` and
the assignment picks the position `k` of item `i`, the sum of the two halves puts the successor
`t` in its partial state `d`. -/
private theorem dim_trans {i k d : ℕ} (hi : i < I.n) {u t : Node}
    {db : List (ℕ × PBConstr)} {V : ℕ} (hu : I.NodeOk i db V u) (ht : I.NodeOk (i + 1) db V t)
    (hst : t.st = I.succ i u.st k) {σ : ℕ → Bool} (hp : I.Picks σ i k)
    (hA : ((impl [(u.z d, true)] (I.cD i u.st d)).normalize.add
      (impl [(t.z d, false)] (I.cD (i + 1) t.st d).negate).normalize).Holds σ)
    (hz : σ (u.z d) = true) : σ (t.z d) = true := by
  have h1 := I.off_le_wBase hi
  have h2 := I.off_mono (Nat.le_add_right i 1)
  have huz : I.off i ≤ u.z d := by grind [Node.z, I.wBase_le_M, hu.nv]
  have htz : I.off (i + 1) ≤ t.z d := by grind [Node.z, I.wBase_le_M, ht.nv]
  have hub := I.dimS_le hu.bnd d
  have htb := I.dimS_le ht.bnd d
  have hrow := I.dimA_le_rowTot (I.picks_iff.1 hp).1 (I.dimA d)
  have htot := I.tot_succ (I.dimA d) hi
  have hsd : dimS t.st d = dimS u.st d + I.dimA d i k := by
    rw [hst]
    simp only [dimS, succ, dimA]
    split_ifs <;> rfl
  simp only [cD] at hA
  cases hpol : dimPol d
  · have hrp := I.rowPart_false hp (I.dimA d)
    simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hA
    exact trans_gen huz htz (I.part_off_succ σ (I.dimA d) false hi)
      (show I.tot (I.dimA d) (i + 1) - dimS t.st d ≤ _ by omega) (Nat.sub_le _ _) hA hz
  · have hδ := I.part_off_succ σ (I.dimA d) true hi
    rw [I.rowPart_true hp] at hδ
    simp only [hpol, ↓reduceIte] at hA
    exact trans_gen huz htz hδ (by omega) htb hA hz

/-- The literals that make the other positions of item `i` false. -/
private def othersFalse (i k : ℕ) : List (Literal ℕ) :=
  ((List.range (I.len i)).filter (· != k)).map fun k' => (I.var i k', false)

private theorem picks_of {σ : ℕ → Bool} {i k : ℕ} (hk : k < I.len i) (h1 : σ (I.var i k) = true)
    (h2 : Consistent σ (I.othersFalse i k)) : I.Picks σ i k :=
  I.picks_iff.2 ⟨hk, h1, fun k' hk' hne => by
    simpa using h2 (I.var i k', false) (List.mem_map.2 ⟨k', by simp [hk', hne], rfl⟩)⟩

private theorem consistent_othersFalse {σ : ℕ → Bool} {i k : ℕ} (hk : k < I.len i)
    (hamo : (amo (I.off i) (I.len i)).Holds σ) (h1 : σ (I.var i k) = true) :
    Consistent σ (I.othersFalse i k) := by
  intro l hl
  simp only [othersFalse, List.mem_map, List.mem_filter, List.mem_range, bne_iff_ne] at hl
  obtain ⟨k', ⟨hk', hne⟩, rfl⟩ := hl
  simpa [var] using eq_false_of_amo (base := I.off i) hamo hk h1 hk' hne

theorem nodeSteps_vars {i : ℕ} {u : Node} {db : List (ℕ × PBConstr)} {V : ℕ}
    (hu : I.NodeOk i db V u) : u.S < V := by
  grind [Node.S, hu.lt]

/-- One RUP step unfolding a node's `S ⇒ z₀ ∧ z₁ ∧ z₂ ∧ z₃` implication. -/
theorem rupOk_node_fwd {db : List (ℕ × PBConstr)} {neg : PBConstr} {u : Node}
    {hs : List Hint} {K : List (Literal ℕ)}
    (hsf : lookup db (u.fwd 4) = some (impl [(u.S, true)] (cS u.v)).normalize)
    (hS : (u.S, true) ∈ K)
    (hrest : RupOk db neg hs
      ([(u.z 0, true), (u.z 1, true), (u.z 2, true), (u.z 3, true)] ++ K)) :
    RupOk db neg (.id (u.fwd 4) :: hs) K :=
  Knapsack.Inst.RupOk.id_imp hsf (nodup_termVar_normalize _) (fun σ hσ hc' => by
    rw [holds_normalize, holds_impl] at hc'
    have := (holds_cS σ _).1 (hc' (by simp [lit_of hσ hS]))
    simp [Consistent, Node.z, this]) hrest

/-- Close a RUP derivation by conflict against `z₀ ∧ z₁ ∧ z₂ ∧ z₃ ⇒ S`. -/
private theorem rupOk_node_bwd_conflict {db : List (ℕ × PBConstr)} {neg : PBConstr} {t : Node}
    {hs : List Hint} {K : List (Literal ℕ)}
    (hsb : lookup db (t.bwd 4) = some (impl [(t.S, false)] (cS t.v).negate).normalize)
    (h0 : (t.z 0, true) ∈ K) (h1 : (t.z 1, true) ∈ K) (h2 : (t.z 2, true) ∈ K)
    (h3 : (t.z 3, true) ∈ K) (hS : (t.S, false) ∈ K) :
    RupOk db neg (.id (t.bwd 4) :: hs) K :=
  Knapsack.Inst.RupOk.id_conflict hsb (nodup_termVar_normalize _) fun σ hσ hc' => by
    rw [holds_normalize, holds_impl_neg_negate] at hc'
    have ha := hc' ((holds_cS σ _).2 ⟨lit_of hσ h0, lit_of hσ h1, lit_of hσ h2, lit_of hσ h3⟩)
    have hb := lit_of hσ hS
    grind

/-- **A transition runs**: from a node `u` of layer `i` by the position `k` of item `i` to its
successor `t`, the four additions and the RUP step derive `S_u ∧ [xᵢ = v] ⇒ S_t`. -/
private theorem trSteps_spec {i k : ℕ} (hi : i < I.n) (hk : k < I.len i) {e : ProofLog}
    {db : List (ℕ × PBConstr)} (h : I.Run e db) {u t : Node} (hu : I.NodeOk i db e.var u)
    (ht : I.NodeOk (i + 1) db e.var t) (hst : t.st = I.succ i u.st k) :
    ∃ db', I.Run (e.push (I.trSteps i k u t e) 5 0) db' ∧ Sub db db' ∧
      lookup db' (e.next + 4) = some (I.trClause i k u t).normalize := by
  obtain ⟨h₁, s₁⟩ := Run.add I h (hu.fw 0 (by decide)) (ht.bw 0 (by decide))
  obtain ⟨h₂, s₂⟩ := Run.add I h₁ (s₁.apply (hu.fw 1 (by decide))) (s₁.apply (ht.bw 1 (by decide)))
  have s₁₂ := s₁.trans s₂
  obtain ⟨h₃, s₃⟩ := Run.add I h₂ (s₁₂.apply (hu.fw 2 (by decide)))
    (s₁₂.apply (ht.bw 2 (by decide)))
  have s₁₃ := s₁₂.trans s₃
  obtain ⟨h₄, s₄⟩ := Run.add I h₃ (s₁₃.apply (hu.fw 3 (by decide)))
    (s₁₃.apply (ht.bw 3 (by decide)))
  have hsub := s₁₃.trans s₄
  simp only [ProofLog.push] at h₂ h₃ h₄ hsub
  set c := fun d => (impl [(u.z d, true)] (I.cD i u.st d)).normalize.add
    (impl [(t.z d, false)] (I.cD (i + 1) t.st d).negate).normalize
  set db₄ := (e.next + 1 + 1 + 1, c 3) :: (e.next + 1 + 1, c 2) :: (e.next + 1, c 1) ::
    (e.next, c 0) :: db with hdb₄
  have hl : ∀ d < 4, lookup db₄ (e.next + d) = some (c d) := fun d hd => by
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;>
      simp (disch := omega) only [hdb₄, lookup_cons, ite_eq_right, ↓reduceIte, Nat.add_zero]
  have hr : rup db₄ (I.trClause i k u t) [.neg, .id (amoId i), .id (u.fwd 4), .id e.next,
      .id (e.next + 1), .id (e.next + 2), .id (e.next + 3), .id (t.bwd 4)] = true := by
    refine rup_clause ?_
    simp only [List.map_cons, List.map_nil, Std.Internal.Sat.Literal.negate,
      Bool.not_false, Bool.not_true, List.append_nil]
    refine Knapsack.Inst.RupOk.id_imp (L := I.othersFalse i k)
      (hsub.apply (I.lookup_item h hi).2) (nodup_termVar_normalize _)
      (fun σ hσ hc' =>
        I.consistent_othersFalse hk ((holds_normalize σ _).1 hc') (lit_of hσ (by simp)))
      (rupOk_node_fwd (hsub.apply hu.sf) (by simp) ?_)
    set K₀ := [(u.z 0, true), (u.z 1, true), (u.z 2, true), (u.z 3, true)] ++
        (I.othersFalse i k ++ [(u.S, true), (I.var i k, true), (t.S, false)])
    have hdim : ∀ d < 4, ∀ {hs K}, (∀ l ∈ K₀, l ∈ K) →
        RupOk db₄ (I.trClause i k u t).negate hs ((t.z d, true) :: K) →
        RupOk db₄ (I.trClause i k u t).negate (.id (e.next + d) :: hs) K :=
      fun d hd {hs K} hsubK => Knapsack.Inst.RupOk.id_imp (L := [(t.z d, true)]) (hl d hd)
        (nodup_termVar_normalize _) fun σ hσ hc' => by
          have hσ₀ : Consistent σ K₀ := fun l hl => hσ l (hsubK l hl)
          have hpk : I.Picks σ i k := I.picks_of hk (lit_of hσ₀ (by simp [K₀]))
            (fun l hl => hσ₀ l (by simp [K₀, hl]))
          have hz : σ (u.z d) = true := lit_of hσ₀ (by
            rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl | rfl <;>
              simp [K₀])
          simp [Consistent, I.dim_trans hi hu ht hst hpk hc' hz]
    refine hdim 0 (by decide) (fun _ h => h) (hdim 1 (by decide) (by grind)
      (hdim 2 (by decide) (by grind) (hdim 3 (by decide) (by grind) ?_)))
    exact rupOk_node_bwd_conflict (hsub.apply ht.sb) (by simp) (by simp) (by simp) (by simp)
      (by simp [K₀])
  obtain ⟨h₅, s₅⟩ := Run.rup I h₄ hr fun v hv => by
    obtain ⟨l, hl, rfl⟩ := vars_clause hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact I.nodeSteps_vars hu
    · exact lt_of_lt_of_le (I.var_lt hi hk) (le_trans I.wBase_le_M h.base.base_le)
    · exact I.nodeSteps_vars ht
  refine ⟨_, ?_, hsub.trans s₅,
    by simp [show e.next + 1 + 1 + 1 + 1 = e.next + 4 by omega, lookup_cons]⟩
  simp only [ProofLog.push] at h₅ ⊢
  convert h₅ using 2
  simp [trSteps]

private theorem tgt_spec {L : List Node} {st : St} (h : ∃ t ∈ L, t.st = st) :
    tgt L st ∈ L ∧ (tgt L st).st = st := by
  obtain ⟨y, hy, hf, hst⟩ := List.find?_of_mem_map (List.mem_map.2 h)
  simpa [tgt, hf] using ⟨hy, hst⟩

theorem mem_livePos {D : Dom} {k : ℕ} : k ∈ livePos D ↔ k < D.length ∧ dlive D k = true := by
  simp [livePos]

/-- The facts about a transition out of `u` into `L'`. -/
def TrOk (i : ℕ) (db : List (ℕ × PBConstr)) (L' : List Node) (u : Node) (x : Tr) :
    Prop :=
  x.tgt ∈ L' ∧ x.tgt.st = I.succ i u.st x.pos ∧ x.pos < I.len i ∧
    lookup db x.id = some (I.trClause i x.pos u x.tgt).normalize

theorem trOk_iff {i : ℕ} {db : List (ℕ × PBConstr)} {L' : List Node} {u : Node} {x : Tr} :
    I.TrOk i db L' u x ↔
      x.tgt ∈ L' ∧ x.tgt.st = I.succ i u.st x.pos ∧ x.pos < I.len i ∧
        lookup db x.id = some (I.trClause i x.pos u x.tgt).normalize := by rfl

private theorem trans1_spec {i : ℕ} (hi : i < I.n) {L' : List Node} {u : Node}
    (ks : List ℕ) (e : ProofLog) (db : List (ℕ × PBConstr)) (h : I.Run e db)
    (hu : I.NodeOk i db e.var u) (hL' : ∀ t ∈ L', I.NodeOk (i + 1) db e.var t)
    (hks : ∀ k ∈ ks, k < I.len i ∧ ∃ t ∈ L', t.st = I.succ i u.st k) :
    ∃ db', I.Run (I.trans1 i L' u e ks).1 db' ∧ Sub db db' ∧
      (I.trans1 i L' u e ks).2.map (·.pos) = ks ∧
      (∀ x ∈ (I.trans1 i L' u e ks).2, I.TrOk i db' L' u x) ∧
      (I.trans1 i L' u e ks).1.var = e.var := by
  have hres := emitMap_spec (f := I.trans1 i L' u)
    (step := fun e k =>
      let t := tgt L' (I.succ i u.st k)
      (e.push (I.trSteps i k u t e) 5 0, ⟨k, t, e.next + 4⟩))
    (key := Tr.pos) (keyIn := id)
    (ElemOk := fun db V k => I.NodeOk i db V u ∧ (∀ t ∈ L', I.NodeOk (i + 1) db V t) ∧
      k < I.len i ∧ ∃ t ∈ L', t.st = I.succ i u.st k)
    (OutOk := fun db _ x => I.TrOk i db L' u x)
    (fun _ => rfl) (fun _ _ _ => rfl)
    (fun s ⟨hu', hL'', hk⟩ => ⟨hu'.mono I s le_rfl, fun t ht => (hL'' t ht).mono I s le_rfl, hk⟩)
    (fun s ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, s.apply h4⟩)
    (fun {e' db' k} hr ⟨hu', hL'', hk, hcov⟩ => by
      obtain ⟨htm, hts⟩ := tgt_spec hcov
      obtain ⟨db₁, h₁, s₁, hl₁⟩ := I.trSteps_spec hi hk hr hu' (hL'' _ htm) hts
      exact ⟨db₁, h₁, s₁, rfl, ⟨htm, hts, hk, hl₁⟩, by simp [ProofLog.push]⟩)
    ks e db h (fun k hk => ⟨hu, hL', hks k hk⟩)
  simpa only [List.map_id] using hres

/-- **The facts about the transitions out of a node** of layer `i` into the layer `L'`. -/
structure OutOk (i : ℕ) (db : List (ℕ × PBConstr)) (V : ℕ) (L' : List Node) (o : Out) : Prop where
  /-- The node's facts. -/
  u : I.NodeOk i db V o.u
  /-- The positions. -/
  pos : o.tr.map (·.pos) = livePos (I.dom i)
  /-- The transitions' facts. -/
  tr : ∀ x ∈ o.tr, I.TrOk i db L' o.u x
  /-- `S ∧ D ⇒ ⋁ S'`. -/
  succ : lookup db o.succ = some (I.succClause i o.u o.tr).normalize

theorem OutOk.mono {i : ℕ} {db db' : List (ℕ × PBConstr)} {V V' : ℕ}
    {L' : List Node} {o : Out} (h : I.OutOk i db V L' o) (hs : Sub db db') (hV : V ≤ V') :
    I.OutOk i db' V' L' o :=
  ⟨h.u.mono I hs hV, h.pos, fun x hx => by
    obtain ⟨h1, h2, h3, h4⟩ := h.tr x hx
    exact ⟨h1, h2, h3, hs.apply h4⟩, hs.apply h.succ⟩

theorem holds_trClause {σ : ℕ → Bool} {i k : ℕ} {u t : Node} :
    (I.trClause i k u t).normalize.Holds σ ↔
      (σ u.S = true → σ (I.var i k) = true → σ t.S = true) := by
  simp only [holds_normalize, trClause, holds_clause, List.mem_cons, List.not_mem_nil, or_false,
    or_and_right, exists_or, exists_eq_left, Literal.eval_mk, beq_iff_eq]
  cases σ u.S <;> cases σ (I.var i k) <;> cases σ t.S <;> decide

private theorem mem_negItem {i : ℕ} {l : Literal ℕ} :
    l ∈ I.negItem i ↔ ∃ k < I.len i, dlive (I.dom i) k = false ∧ l = (I.var i k, true) := by
  simp only [negItem, List.mem_filterMap, List.mem_range]
  refine exists_congr fun k => and_congr_right fun _ => ?_
  cases dlive (I.dom i) k <;> simp [eq_comm]

/-- **A node's transitions run**, then `S_u ∧ D ⇒ ⋁ S_t` by RUP. -/
private theorem transOut_spec {i : ℕ} (hi : i < I.n) {L' : List Node} {e : ProofLog}
    {db : List (ℕ × PBConstr)} (h : I.Run e db) {u : Node} (hu : I.NodeOk i db e.var u)
    (hL' : ∀ t ∈ L', I.NodeOk (i + 1) db e.var t)
    (hks : ∀ k ∈ livePos (I.dom i), ∃ t ∈ L', t.st = I.succ i u.st k) :
    ∃ db', I.Run (I.transOut i L' e u).1 db' ∧ Sub db db' ∧
      (I.transOut i L' e u).2.u = u ∧
      I.OutOk i db' (I.transOut i L' e u).1.var L' (I.transOut i L' e u).2 ∧
      (I.transOut i L' e u).1.var = e.var := by
  obtain ⟨db₁, h₁, s₁, hmap, hall, hv⟩ := I.trans1_spec hi (livePos (I.dom i)) e db h hu hL'
    (fun k hk => ⟨(mem_livePos.1 hk).1, hks k hk⟩)
  have hvo : (I.transOut i L' e u).1.var = e.var := by simpa [transOut, ProofLog.push] using hv
  set r := I.trans1 i L' u e (livePos (I.dom i)) with hr
  have hrup : rup db₁ (I.succClause i u r.2) (.neg :: r.2.map (fun x => .id x.id) ++
      [.id (aloId i)]) = true := by
    refine rup_clause ?_
    set K := ((u.S, false) :: I.negItem i ++ r.2.map fun x => (x.tgt.S, true)).map
      Std.Internal.Sat.Literal.negate ++ [] with hK
    refine Knapsack.Inst.RupOk.id_imps (neg := (I.succClause i u r.2).negate)
      (rest := [.id (aloId i)]) r.2 Tr.id (fun x => (I.var i x.pos, false))
      (K₀ := K) (fun _ hl => hl) (fun x hx => ⟨_, (hall x hx).2.2.2, fun σ hσ hc => by
        have h1 := I.holds_trClause.1 hc (lit_of hσ (by simp [hK, Std.Internal.Sat.Literal.negate]))
        have h2 := lit_of hσ (v := x.tgt.S) (b := false)
          (List.mem_append_left _ (List.mem_map.2 ⟨(x.tgt.S, true), List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩)), rfl⟩))
        cases hσx : σ (I.var i x.pos) <;> simp_all⟩) ?_
    refine Knapsack.Inst.RupOk.id_conflict (I.lookup_item h₁ hi).1 (nodup_termVar_normalize _)
      fun σ hσ hc => ?_
    obtain ⟨k, hk, hσk⟩ := (holds_alo σ _ _).1 ((holds_normalize σ _).1 hc)
    by_cases hl : dlive (I.dom i) k = true
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hmap ▸ mem_livePos.2 ⟨hk, hl⟩)
      have := lit_of hσ (v := I.var i x.pos) (b := false)
        (List.mem_append_left _ (List.mem_map.2 ⟨x, hx, rfl⟩))
      grind [var]
    · have hm : (I.var i k, false) ∈ K :=
        List.mem_append_left _ (List.mem_map.2 ⟨(I.var i k, true), List.mem_cons_of_mem _
          (List.mem_append_left _ (I.mem_negItem.2 ⟨k, hk, by simpa using hl, rfl⟩)), rfl⟩)
      have := lit_of hσ (v := I.var i k) (b := false) (List.mem_append_right _ hm)
      grind [var]
  obtain ⟨h₂, s₂⟩ := Run.rup I h₁ hrup fun v hv' => by
    obtain ⟨l, hl, rfl⟩ := vars_clause hv'
    simp only [List.mem_cons, List.mem_append, List.mem_map] at hl
    rw [hv]
    rcases hl with (rfl | hl) | ⟨x, hx, rfl⟩
    · exact I.nodeSteps_vars hu
    · obtain ⟨k, hk, -, rfl⟩ := I.mem_negItem.1 hl
      exact lt_of_lt_of_le (I.var_lt hi hk) (le_trans I.wBase_le_M h.base.base_le)
    · exact I.nodeSteps_vars (hL' _ (hall x hx).1)
  exact ⟨_, h₂, s₁.trans s₂, rfl, ⟨hu.mono I (s₁.trans s₂) hvo.ge, hmap, fun x hx =>
    ⟨(hall x hx).1, (hall x hx).2.1, (hall x hx).2.2.1, s₂.apply (hall x hx).2.2.2⟩,
    lookup_cons_self⟩, hvo⟩

private theorem trans_spec {i : ℕ} (hi : i < I.n) {L' : List Node}
    (L : List Node) (e : ProofLog) (db : List (ℕ × PBConstr)) (h : I.Run e db)
    (hL : ∀ u ∈ L, I.NodeOk i db e.var u) (hL' : ∀ t ∈ L', I.NodeOk (i + 1) db e.var t)
    (hs : ∀ u ∈ L, ∀ k ∈ livePos (I.dom i), ∃ t ∈ L', t.st = I.succ i u.st k) :
    ∃ db', I.Run (I.trans i L' e L).1 db' ∧ Sub db db' ∧
      (I.trans i L' e L).2.map (·.u) = L ∧
      (∀ o ∈ (I.trans i L' e L).2, I.OutOk i db' (I.trans i L' e L).1.var L' o) ∧
      (I.trans i L' e L).1.var = e.var := by
  have hres := emitMap_spec (f := I.trans i L') (step := I.transOut i L')
    (key := Out.u) (keyIn := id)
    (ElemOk := fun db V u => I.NodeOk i db V u ∧ (∀ t ∈ L', I.NodeOk (i + 1) db V t) ∧
      ∀ k ∈ livePos (I.dom i), ∃ t ∈ L', t.st = I.succ i u.st k)
    (OutOk := fun db V o => I.OutOk i db V L' o)
    (fun _ => rfl) (fun _ _ _ => rfl)
    (fun s he => ⟨he.1.mono I s le_rfl, fun t ht => (he.2.1 t ht).mono I s le_rfl, he.2.2⟩)
    (fun s ho => ho.mono I s le_rfl)
    (fun hr he => I.transOut_spec hi hr he.1 he.2.1 he.2.2)
    L e db h (fun u hu => ⟨hL u hu, hL', hs u hu⟩)
  simpa only [List.map_id] using hres

/-! ### The antecedent and the layers -/

theorem vars_antecedent {l : Literal ℕ} (h : l ∈ I.antecedent) : l.1 < I.M := by
  simp only [antecedent, List.mem_append, List.mem_flatMap, List.mem_filterMap,
    List.mem_range] at h
  rcases h with (⟨j, hj, k, hk, hl⟩ | ⟨k, hk, hl⟩) | ⟨k, hk, hl⟩ <;>
    split_ifs at hl <;> cases hl
  · exact lt_of_lt_of_le (I.var_lt hj hk) I.wBase_le_M
  · grind [M, pBase]
  · grind [M]

theorem mem_nextL {i : ℕ} {L : List St} {t : St} :
    t ∈ I.nextL i L ↔ ∃ st ∈ L, ∃ k ∈ livePos (I.dom i), t = I.succ i st k := by
  simp [nextL, eq_comm]

private theorem le_tot_of_mem_lay : ∀ {i : ℕ} {st : St}, i ≤ I.n → st ∈ I.lay i →
    st.1 ≤ I.tot I.cw i ∧ st.2 ≤ I.tot I.cp i
  | 0, _, _, h => by
    rw [lay, List.mem_singleton] at h
    simp [h]
  | i + 1, _, hi, h => by
    obtain ⟨s, hs, k, hk, rfl⟩ := I.mem_nextL.1 h
    have := le_tot_of_mem_lay (by omega) hs
    have hk := (mem_livePos.1 hk).1
    have := I.dimA_le_rowTot hk I.cw
    have := I.dimA_le_rowTot hk I.cp
    rw [I.tot_succ _ (by omega), I.tot_succ _ (by omega)]
    grind [succ]

/-- Under the antecedent and the falsity of every node of `L'`, the clause `S_u ∧ D ⇒ ⋁ S_t`
of a node whose targets are in `L'` makes `S_u` false. -/
theorem succ_false {i : ℕ} (hi : i < I.n) {o : Out} {σ : ℕ → Bool}
    {K : List (Literal ℕ)} (hD : ∀ l ∈ I.antecedent, l ∈ K)
    (hL' : ∀ x ∈ o.tr, (x.tgt.S, false) ∈ K) (hσ : Consistent σ K)
    (hc : (I.succClause i o.u o.tr).normalize.Holds σ) : σ o.u.S = false := by
  obtain ⟨l, hl, hev⟩ := (holds_clause σ _).1 ((holds_normalize σ _).1 hc)
  simp only [List.mem_cons, List.mem_append, List.mem_map] at hl
  rcases hl with (rfl | hl) | ⟨x, hx, rfl⟩
  · simpa using hev
  · obtain ⟨k, hk, hlv, rfl⟩ := I.mem_negItem.1 hl
    have hmem : (I.var i k, false) ∈ I.antecedent := by
      simp only [antecedent, List.mem_append, List.mem_flatMap, List.mem_filterMap, List.mem_range]
      exact .inl (.inl ⟨i, hi, k, hk, by simp [hlv]⟩)
    simp [lit_of hσ (hD _ hmem)] at hev
  · simp [lit_of hσ (hL' x hx)] at hev

/-- **The at-least-one constraint of the next layer runs.** -/
private theorem rup_alo {i : ℕ} (hi : i < I.n) {db : List (ℕ × PBConstr)} {V : ℕ}
    {L L' : List Node} {outs : List Out} {a : ℕ} (hmap : outs.map (·.u) = L)
    (houts : ∀ o ∈ outs, I.OutOk i db V L' o)
    (halo : lookup db a = some (I.aloClause L).normalize) :
    rup db (I.aloClause L') (.neg :: outs.map (fun o => .id o.succ) ++ [.id a]) = true :=
  rup_alo_clause Node.S Out.u Out.succ hmap
    (fun o ho => ⟨_, (houts o ho).succ, fun _ hσ hc => I.succ_false hi
      (fun _ hl => List.mem_append_left _ hl)
      (fun _ hx => List.mem_append_right _ (List.mem_map.2 ⟨_, ((houts o ho).tr _ hx).1, rfl⟩))
      hσ hc⟩)
    halo

/-- **The facts about a layer** `i` of the forward pass. -/
abbrev LayOk (i : ℕ) (db : List (ℕ × PBConstr)) (V : ℕ) (r : Layer) : Prop :=
  DPLayOk Layer.i Layer.nodes Layer.alo Node.st I.lay I.NodeOk I.aloClause i db V r

/-- **The layers before layer `j`**, latest first, the nodes of layer `j` being `L'`: each with
its facts and its transitions into the layer after it. -/
abbrev Chain (db : List (ℕ × PBConstr)) (V : ℕ) : ℕ → List Node → List Layer → Prop :=
  DPChain Layer.i Layer.nodes Layer.outs Layer.alo Node.st Out.u I.lay I.NodeOk I.OutOk
    I.aloClause db V

theorem Chain.mono {db db' : List (ℕ × PBConstr)} {V V' : ℕ} (hs : Sub db db')
    (hV : V ≤ V') {j : ℕ} {L' : List Node} {rs : List Layer} (h : I.Chain db V j L' rs) :
    I.Chain db' V' j L' rs :=
  DPChain.mono (fun hs hV hu => hu.mono I hs hV) (fun hs hV ho => ho.mono I hs hV) hs hV h

/-- **The forward pass runs**: from layer `i`, the layers `i + 1, …, n` with their transitions and
at-least-one constraints. -/
private theorem fwd_spec : ∀ (k i : ℕ) (e : ProofLog) (L : List Node) (a : ℕ)
    (recs : List Layer) (db : List (ℕ × PBConstr)), i + k = I.n → I.Run e db →
    I.LayOk i db e.var ⟨i, L, [], a⟩ → I.Chain db e.var i L recs →
    recs.map (·.i) = (List.range i).reverse →
    ∃ db', I.Run (I.fwd k i e L a recs).1 db' ∧ Sub db db' ∧
      ∃ rn rs, (I.fwd k i e L a recs).2 = rn :: rs ∧
        I.LayOk I.n db' (I.fwd k i e L a recs).1.var rn ∧
        I.Chain db' (I.fwd k i e L a recs).1.var I.n rn.nodes rs ∧
        rs.map (·.i) = (List.range I.n).reverse :=
  emitFwd_spec (Run := I.Run) (NodeOk := I.NodeOk) (OutOk := I.OutOk) (D := I.antecedent) (n := I.n)
    Layer.mk Layer.i Layer.nodes Layer.outs Layer.alo Node.st Node.S Out.u Out.succ
    I.lay I.nextL I.mkLayer I.trans I.fwd
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun hs hV hu => hu.mono I hs hV) (fun hs hV ho => ho.mono I hs hV)
    (fun hu => I.nodeSteps_vars hu)
    (fun hr hrup hv => Run.rup I hr hrup hv)
    (fun hr _ hl => lt_of_lt_of_le (I.vars_antecedent hl) hr.base.base_le)
    (fun {i e db} hi hr => I.mkLayer_spec (i := i + 1) (by omega)
      (I.lay (i + 1)) e db hr fun st hst => I.le_tot_of_mem_lay (i := i + 1) (by omega) hst)
    (fun {i e db L L'} hi hr hL hL' hmap => I.trans_spec hi L e db hr hL hL' fun u hu k hk =>
      List.mem_map.1 (hmap ▸ I.mem_nextL.2 ⟨u.st, List.mem_map_of_mem hu, k, hk, rfl⟩))
    (fun hi hmap houts halo => I.rup_alo hi hmap houts halo)

/-- **The forward pass from the start runs.** -/
theorem forward_spec :
    ∃ db, I.Run I.forward.1 db ∧ ∃ rn rs, I.forward.2 = rn :: rs ∧
      I.LayOk I.n db I.forward.1.var rn ∧
      I.Chain db I.forward.1.var I.n rn.nodes rs ∧
      rs.map (·.i) = (List.range I.n).reverse := by
  obtain ⟨db₁, h₀, _, hmap₀, hok₀, _⟩ := I.mkLayer_spec (i := 0) (Nat.zero_le _)
    (I.lay 0) ⟨[], I.start, I.M⟩ _ I.run_init fun _ => I.le_tot_of_mem_lay (Nat.zero_le _)
  set r₀ := I.mkLayer 0 ⟨[], I.start, I.M⟩ (I.lay 0)
  obtain ⟨u₀, hu₀, hst₀⟩ := List.map_eq_singleton_iff.1 hmap₀
  have hn₀ := hok₀ u₀ (hu₀ ▸ List.mem_cons_self)
  have hz : ∀ d < 4, ∀ σ, (I.cD 0 u₀.st d).Holds σ := fun d _ σ => by
    rw [cD, holds_dimC', hst₀]
    split_ifs <;> simp [dimS, tot_eq, off, Knapsack.Inst.tot]
  have hrup : rup db₁ (I.aloClause r₀.2) [.neg, .id ((r₀.2.headD noNode).bwd 0),
      .id ((r₀.2.headD noNode).bwd 1), .id ((r₀.2.headD noNode).bwd 2),
      .id ((r₀.2.headD noNode).bwd 3), .id ((r₀.2.headD noNode).bwd 4)] = true := by
    rw [hu₀]
    refine rup_clause_append ?_
    simp only [List.headD_cons, List.map_cons, List.map_nil, Std.Internal.Sat.Literal.negate,
      Bool.not_true]
    have hbw : ∀ d < 4, ∀ {hs K},
        RupOk db₁ (I.aloClause [u₀]).negate hs ([(u₀.z d, true)] ++ K) →
        RupOk db₁ (I.aloClause [u₀]).negate (.id (u₀.bwd d) :: hs) K := fun d hd =>
      Knapsack.Inst.RupOk.id_imp (hn₀.bw d hd) (nodup_termVar_normalize _) fun σ _ hc => by
        rw [holds_normalize, holds_impl_neg_negate] at hc
        simp [Consistent, hc (hz d hd σ)]
    refine hbw 0 (by decide) (hbw 1 (by decide) (hbw 2 (by decide) (hbw 3 (by decide) ?_)))
    exact rupOk_node_bwd_conflict hn₀.sb (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨h₁, s₁⟩ := Run.rup I h₀ hrup fun _ hv => vars_clause_append
    (fun _ hl => lt_of_lt_of_le (I.vars_antecedent hl) h₀.base.base_le)
    (fun _ hl => (List.mem_map.1 hl).elim fun t ⟨ht, h⟩ => h ▸ I.nodeSteps_vars (hok₀ t ht)) hv
  obtain ⟨db₂, h₂, -, rest⟩ := I.fwd_spec I.n 0 _ r₀.2 r₀.1.next [] _ (Nat.zero_add _) h₁
    ⟨rfl, hmap₀, fun u hu => (hok₀ u hu).mono I s₁ (by simp [ProofLog.push]),
      lookup_cons_self⟩ Knapsack.Inst.DPChain.nil rfl
  exact ⟨db₂, h₂, rest⟩

end Inst

end Cslib.Logic.PL.VeriPB.Knapsack.Trick
