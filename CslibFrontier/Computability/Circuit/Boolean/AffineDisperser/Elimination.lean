/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.AffineDisperser.MinimalAnd
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.UpdateSimp

/-!
# Eliminating the minimal AND

Section 4.3 of [Mishra and Santhanam][MishraSanthanam2026]: in a normal state with `d < a`,
eliminating a minimal AND `G` on the inputs `x` and `y` (`State.MinimalAnd`) is a step of gate
elimination (`State.Valid.step_of_minimalAnd`):

* Case 7, `State.SharedSecondChild`: `deg x = deg y = 2` and `x`, `y` share their second child
  `B`; restricting to a line of `𝔽₂²` on which `G` and `B` are constant (`exists_line_const`)
  deletes both (`State.Valid.step_of_sharedSecondChild`), `ΔW ≤ -18`, `Δa = -1`;
* the bottleneck configuration, `State.Bottleneck`: `deg x = 2` and the unique child `D` of `G`
  reads an unpaired isolated parameter `z`. If `D` is AND-type, fixing `x` and `y` makes `G` and
  `D` constant (Case 9, `State.Valid.step_of_bottleneck_and`, `ΔW ≤ -28`, `Δa = -2`); otherwise
  `D` is XOR-type and the quadratic reparameterisation deletes `G` and `D` (Case 10,
  `State.Valid.step_of_bottleneck_xor`, `ΔW ≤ -14`, `Δa = -1`);
* Case 8, otherwise: fixing `x` so that `G` becomes constant deletes all children of `x` and of
  `G` (`State.Valid.step_fixInput`), `Δa = -1`; only the unpaired isolated parameters below `G`
  can gain weight, at most `deg G` of them (`State.Valid.card_isolated_le`,
  `State.Reduction.wt_add_le_fixInput`).

## Main definitions

* `Cslib.Circuits.Boolean.AffineDisperser.State.SharedSecondChild`,
  `Cslib.Circuits.Boolean.AffineDisperser.State.Bottleneck`: the configurations of Section 4.3.
* `Cslib.Circuits.Boolean.AffineDisperser.State.IsolatedBelow`,
  `Cslib.Circuits.Boolean.AffineDisperser.State.fixInputDeleted`: unpaired isolated parameters
  sharing a child with `G` and constraints deleted by fixing an input of `G`.

## Main results

* `Cslib.Circuits.Boolean.AffineDisperser.State.Valid.step_of_minimalAnd`: eliminating the
  minimal AND is a step of gate elimination.

## References

* [O. S. Mishra and R. Santhanam, *An Explicit 3.5n − o(n) Size Lower Bound against General
  Boolean Circuits*][MishraSanthanam2026]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.AffineDisperser

open Finset Cslib.BitString SemiCircuit AffineDisperserCore

namespace State

open AffineDisperserCore.State

variable {n : ℕ} {f : BooleanFunction n}

/-! ### Case 7: a shared second child -/

/-- The configuration of Case 7 of [Mishra and Santhanam][MishraSanthanam2026]: `deg x = 2` and
the inputs of the minimal AND share their second child `B`. -/
def SharedSecondChild (S : State n) (G x y : ℕ) : Prop :=
  S.deg x = 2 ∧ ∃ B, B ≠ .inl G ∧ B ∈ S.children x ∧ B ∈ S.children y

/-- Restricting one input `x'` of the minimal AND and deleting its two children `G` and `B`,
which are also the children of the other input `y'`, is a step: `Δa = -1`, `ΔW ≤ -18`. -/
private theorem Reduction.step_of_shared {S S' : State n} (hS : S.Valid f) {G x' y' : ℕ}
    {B : ℕ ⊕ ℕ} (hx' : x' ∈ S.unpaired) (hy' : y' ∈ S.unpaired) (hxy : x' ≠ y')
    (hx'2 : S.deg x' = 2) (hy'2 : S.deg y' = 2) (hcy : S.children y' = {.inl G, B})
    (h : Reduction f S S' {x'} [.inl G, B] []) : Step f S S' := by
  refine h.step hS (by simp) (by simp) ?_
  have hW := h.W_le (fun u => if u = y' then 7 else 0) (fun _ => 0) fun u _ => by
    rcases eq_or_ne u y' with rfl | huy
    · simp only [↓reduceIte, h.wt_eq_zero_of_subset (u := u) (by simp [hcy]) (by simp),
        wt_of_mem hy', weight_of_two_le hy'2.ge, Nat.zero_add, le_refl]
    · simpa [huy] using Reduction.wt_le h hS
        (fun z hz hzu => (mem_unpaired.1 hx').2 (Finset.mem_singleton.1 hz ▸ hzu.paired)) (by simp)
  simp only [Finset.sum_ite_eq_of_mem' _ _ _ (Finset.mem_sdiff.2 ⟨(mem_unpaired.1 hy').1,
      Finset.notMem_singleton.2 hxy.symm⟩), Finset.sum_singleton, wt_of_mem hx',
    weight_of_two_le hx'2.ge, hS.card_pairsMeeting_singleton, ite_eq_right (mem_unpaired.1 hx').2,
    Finset.sum_const_zero, List.length_cons, List.length_nil, Finset.card_singleton] at hW ⊢
  omega

/-- Case 7 when the shared second child `B` of `x` and `y` is a gate: on one of the lines `x = c`,
`y = c` or `x = y + c` both `G` and `B` are constant, and restricting to it deletes both. -/
private theorem Valid.exists_reduction_sharedGate {S : State n} (hS : S.Valid f) {G x y B : ℕ}
    (h : S.MinimalAnd G x y) (hx2 : S.deg x = 2) (hy2 : S.deg y = 2)
    (hcx : S.children x = {.inl G, .inl B}) (hcy : S.children y = {.inl G, .inl B})
    (hBG : B ≠ G) : ∃ S', Step f S S' := by
  obtain ⟨hB, hBx⟩ := (SemiCircuit.inl_mem_children _).1 (hcx ▸ by simp : Sum.inl B ∈ S.children x)
  obtain ⟨-, hBy⟩ := (SemiCircuit.inl_mem_children _).1 (hcy ▸ by simp : Sum.inl B ∈ S.children y)
  obtain ⟨φ, hφ, hG⟩ := h.exists_op
  obtain ⟨ψ, -, hBψ⟩ := Gate.exists_op_of_args (Gate.args_of_reads h.ne hBx hBy)
  have hBGr : ¬ (S.gate B).Reads G := fun hr => (Gate.eq_or_eq_of_reads h.ne hBx hBy hr).elim
    (fun he => h.ne_gate hS h.mem_params_x he.symm) fun he => h.ne_gate hS h.mem_params_y he.symm
  have hgo {x' y' : ℕ} {ℓ : Lit} {c₁ c₂ : Bool} (hx' : x' ∈ S.unpaired) (hy' : y' ∈ S.unpaired)
      (hxy' : x' ≠ y') (hx'2 : S.deg x' = 2) (hy'2 : S.deg y' = 2)
      (hcy' : S.children y' = {.inl G, .inl B})
      (hℓ : ∀ t, ℓ.Reads t → t ∈ S.params ∧ t ≠ x' ∧ S.children x' ⊆ S.children t ∧
        (S.Paired x' → S.IsPartner x' t))
      (hGc : ∀ val, (S.gate G).eval (Function.update val x' (ℓ.eval val)) = c₁)
      (hBc : ∀ val, (S.gate B).eval (Function.update val x' (ℓ.eval val)) = c₂) :
      ∃ S', Step f S S' := by
    have hℓx : ℓ.arg ≠ .node x' := fun he => (hℓ x' he).2.1 rfl
    have h₁ := Valid.reduction_restrict hS (mem_unpaired.1 hx').1 hℓ
    have h₂ := h₁.valid.reduction_deleteConst (J := G) (c := c₁) h.mem fun val _ _ => by
      simpa only [restrict_gate, Gate.eval_subst_update hℓx] using hGc val
    have hBGr' : ¬ ((S.gate B).subst x' ℓ).Reads G := fun hr => (Gate.reads_of_reads_subst hr).elim
      hBGr fun ⟨_, hr⟩ => hS.wf.notMem_gates_of_mem_params (hℓ G hr).1 h.mem
    have h₃ := h₂.valid.reduction_deleteConst (J := B) (c := c₂) (Finset.mem_erase.2 ⟨hBG, hB⟩)
      fun val _ _ => by
        simpa only [deleteGate_gate, restrict_gate, Gate.eval_subst_of_not_reads hBGr',
          Gate.eval_subst_update hℓx] using hBc val
    exact ⟨_, Reduction.step_of_shared hS hx' hy' hxy' hx'2 hy'2 hcy'
      ((h₁.trans_delete h₂).trans_delete h₃)⟩
  have hyx := h.ne.symm
  rcases exists_line_const (h := ψ) hφ with ⟨c, hφc, hψc⟩ | ⟨c, hφc, hψc⟩ | ⟨c, hφc, hψc⟩
  · exact hgo h.unpaired_x h.unpaired_y h.ne hx2 hy2 hcy (ℓ := .const c) (fun _ h => nomatch h)
      (fun val => by simpa [hG, Lit.eval_const, Function.update_of_ne hyx] using hφc (val y))
      (fun val => by simpa [hBψ, Lit.eval_const, Function.update_of_ne hyx] using hψc (val y))
  · exact hgo h.unpaired_y h.unpaired_x hyx hy2 hx2 hcx (ℓ := .const c) (fun _ h => nomatch h)
      (fun val => by simpa [hG, Lit.eval_const, Function.update_of_ne h.ne] using hφc (val x))
      (fun val => by simpa [hBψ, Lit.eval_const, Function.update_of_ne h.ne] using hψc (val x))
  · exact hgo h.unpaired_x h.unpaired_y h.ne hx2 hy2 hcy (ℓ := ⟨.node y, c⟩)
      (c₁ := φ c false) (c₂ := ψ c false)
      (fun _ ht => Arg.node.inj ht ▸ ⟨h.mem_params_y, hyx, by rw [hcx, hcy],
        fun hp => absurd hp (mem_unpaired.1 h.unpaired_x).2⟩)
      (fun val => by rw [hG, Function.update_self, Function.update_of_ne hyx]; exact hφc _)
      (fun val => by rw [hBψ, Function.update_self, Function.update_of_ne hyx]; exact hψc _)

/-- Case 7 when the shared second child of `x` and `y` is an equation `v + x + y = rhs`:
restricting to the line `x = y + c` on which `G` is constant makes the equation read `v = rhs + c`,
and both are deleted. -/
private theorem Valid.exists_reduction_sharedEqn {S : State n} (hS : S.Valid f) (hN : S.Normal)
    {G x y e : ℕ} (h : S.MinimalAnd G x y) (hcx : S.children x = {.inl G, .inr e})
    (hcy : S.children y = {.inl G, .inr e}) :
    ∃ S', Reduction f S S' {x} [.inl G, .inr e] [] := by
  obtain ⟨he, hxe⟩ := (SemiCircuit.inr_mem_children _).1 (hcx ▸ by simp : Sum.inr e ∈ S.children x)
  obtain ⟨-, hye⟩ := (SemiCircuit.inr_mem_children _).1 (hcy ▸ by simp : Sum.inr e ∈ S.children y)
  obtain ⟨φ, hφ, hG⟩ := h.exists_op
  obtain ⟨α, β, γ, hform⟩ := exists_and_form hφ
  obtain ⟨v, hva, hvx, hvy, hterms⟩ := Valid.eq_insert_of_mem_terms hS hN.no_deletion he
    h.mem_params_x h.mem_params_y h.ne hxe hye
  set c := !(α ^^ β)
  have hxy' : Arg.node y ≠ Arg.node x := fun he => h.ne.symm (Arg.node.inj he)
  have h₁ := Valid.reduction_restrict hS (ℓ := ⟨.node y, c⟩) h.mem_params_x fun _ ht =>
    Arg.node.inj ht ▸ ⟨h.mem_params_y, h.ne.symm, by rw [hcx, hcy],
      fun hp => absurd hp (mem_unpaired.1 h.unpaired_x).2⟩
  have h₂ := h₁.valid.reduction_deleteConst (J := G) (c := γ) h.mem fun val _ _ => by
    rw [restrict_gate, Gate.eval_subst_update hxy', hG, hform, Function.update_self,
      Function.update_of_ne h.ne.symm]
    dsimp only [Lit.eval, Arg.eval, c]
    cases val y <;> cases α <;> cases β <;> cases γ <;> rfl
  exact ⟨_, (h₁.trans_delete h₂).trans_delete
    (h₂.valid.reduction_deleteEqn (e := e) (v := v) (ℓ := Lit.const ((S.eqn e).rhs ^^ c)) (T := [])
      ⟨he, hva, fun val => by
        rw [deleteGate_eqn, Equation.holds_subst_update (by simp [Lit.const]), restrict_eqn,
          Equation.holds_subst_update hxy', Lit.eval_const]
        simp [Lit.eval, Lit.const, Equation.holds_update_iff hterms hvx hvy h.ne,
          Function.update_of_ne
            (show v ≠ G from fun e => hS.wf.notMem_gates_of_mem_aux hva (e ▸ h.mem))],
        fun _ ht => nomatch ht⟩ fun _ ht => nomatch ht)⟩

/-- **Case 7** of [Mishra and Santhanam, Section 4.3][MishraSanthanam2026]: if both inputs `x`,
`y` of the minimal AND have degree two and share their second child `B`, restrict to a line of
`𝔽₂²` on which both `G` and `B` are constant (`exists_line_const`) and delete both; the other
input becomes unused: `Δa = -1`, `ΔW ≤ -18`. -/
theorem Valid.step_of_sharedSecondChild {S : State n} (hS : S.Valid f) (hN : S.Normal)
    {G x y : ℕ} (h : S.MinimalAnd G x y) (h7 : S.SharedSecondChild G x y) :
    ∃ S', Step f S S' := by
  obtain ⟨hx2, B, hBG, hBx, hBy⟩ := h7
  have hy2 : S.deg y = 2 := le_antisymm (hx2 ▸ h.deg_le) h.deg_y
  have hch {w} (hw : S.deg w = 2) (hGw : .inl G ∈ S.children w) (hBw : B ∈ S.children w) :
      S.children w = {.inl G, B} :=
    (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hGw, hBw])
      (hw.trans (Finset.card_pair hBG.symm).symm).le).symm
  have hcx := hch hx2 h.mem_children_x hBx
  have hcy := hch hy2 h.mem_children_y hBy
  rcases B with Bg | e
  · exact Valid.exists_reduction_sharedGate hS h hx2 hy2 hcx hcy fun he => hBG (he ▸ rfl)
  · exact (Valid.exists_reduction_sharedEqn hS hN h hcx hcy).imp fun _ =>
      Reduction.step_of_shared hS h.unpaired_x h.unpaired_y h.ne hx2 hy2 hcy

/-! ### Case 8: fixing an input -/

/-- The bottleneck configuration of [Mishra and Santhanam, Section 4.3][MishraSanthanam2026]:
`deg x = 2` and the minimal AND `G` has a unique child `D`, which reads an unpaired isolated
parameter `z`. -/
def Bottleneck (S : State n) (G x : ℕ) : Prop :=
  S.deg x = 2 ∧ ∃ D z, (∀ K ∈ S.gates, (S.gate K).Reads G ↔ K = D) ∧ D ∈ S.gates ∧
    z ∈ S.unpaired ∧ S.deg z = 1 ∧ (S.gate D).Reads z

/-- The unpaired isolated parameters whose only child is a child of the gate `G`: they may gain
weight when `G` becomes constant. -/
def IsolatedBelow (S : State n) (G u : ℕ) : Prop :=
  u ∈ S.unpaired ∧ S.deg u = 1 ∧ ∃ N ∈ S.children G, N ∈ S.children u

/-- Decidability of `State.IsolatedBelow`. -/
instance (S : State n) (G : ℕ) : DecidablePred (S.IsolatedBelow G) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- At most `deg G` unpaired isolated parameters have their child among the children of the gate
`G`: a child of `G` has at most one parent other than `G`. -/
theorem Valid.card_isolated_le {S : State n} (hS : S.Valid f) {G : ℕ} (hG : G ∈ S.gates)
    (s : Finset ℕ) (hs : s ⊆ S.params) : (s.filter (S.IsolatedBelow G)).card ≤ S.deg G := by
  classical
  simpa only [Fintype.card_coe, SemiCircuit.deg] using Fintype.card_le_of_injective
    (α := s.filter (S.IsolatedBelow G)) (β := S.children G)
    (fun u =>
      let ⟨_, _, _, hex⟩ := Finset.mem_filter.1 u.property
      ⟨hex.choose, hex.choose_spec.1⟩)
    fun ⟨u, hu⟩ ⟨u', hu'⟩ heq => Subtype.ext <| by
      obtain ⟨hus, -, -, hex⟩ := Finset.mem_filter.1 hu
      obtain ⟨hus', -, -, hex'⟩ := Finset.mem_filter.1 hu'
      have hN : hex.choose = hex'.choose := congrArg Subtype.val heq
      have hne {w} (hw : w ∈ s) : w ≠ G :=
        fun e => hS.wf.notMem_gates_of_mem_params (hs hw) (e ▸ hG)
      rcases hK : hex'.choose with K | e
      · exact (Gate.eq_or_eq_of_reads (hne hus).symm
          ((SemiCircuit.inl_mem_children _).1 (hK ▸ hN ▸ hex.choose_spec.1)).2
          ((SemiCircuit.inl_mem_children _).1 (hK ▸ hN ▸ hex.choose_spec.2)).2
          ((SemiCircuit.inl_mem_children _).1 (hK ▸ hex'.choose_spec.2)).2).elim
          (fun h' => absurd h' (hne hus')) Eq.symm
      · obtain ⟨he, hGe⟩ := (SemiCircuit.inr_mem_children _).1 (hK ▸ hex'.choose_spec.1)
        exact absurd hGe (hS.wf.notMem_terms_of_mem_gates hG he)

/-- The constraints deleted by fixing the input `x` of the minimal AND `G`, besides `G` itself:
the other children of `x` and the children of `G`. -/
def fixInputDeleted (S : State n) (G x : ℕ) : Finset (ℕ ⊕ ℕ) :=
  (S.children x).erase (.inl G) ∪ S.children G

/-- Fixing the input `x` of the minimal AND so that `G` becomes constant, and deleting `G`, the
other children of `x` and the children of `G`, is a reduction deleting `deg x + deg G`
constraints. -/
private theorem Valid.exists_reduction_fixInput {S : State n} (hS : S.Valid f) {G x y : ℕ}
    (h : S.MinimalAnd G x y) : ∃ S', Reduction f S S' {x}
      (.inl G :: (S.fixInputDeleted G x).toList) (S.fixInputDeleted G x).toList := by
  have hxG := h.ne_gate hS h.mem_params_x
  obtain ⟨b, c, hc⟩ := Gate.exists_const_of_not_isAffineOp h.and_op (a := y) (w := x) h.args.symm
  have h₁ := Valid.reduction_fixConst hS h.mem_params_x b
  have h₂ := h₁.valid.reduction_deleteConst (J := G) (c := c) h.mem fun val _ _ => by
    simpa only [fixConst_gate, Gate.eval_subst_const] using hc _ (Function.update_self _ _ _)
  refine (h₂.valid.exists_reduction_deleteAll (S.fixInputDeleted G x).toList
    (Finset.nodup_toList _) fun N hNL => ?_).imp fun _ => (h₁.trans_delete h₂).trans_delete
  rcases Finset.mem_union.1 (Finset.mem_toList.1 hNL) with hNx | hNG
  · exact h₂.deletable N (by simpa using Finset.ne_of_mem_erase hNx)
      (deletable_fixConst_child hS _ b (Finset.mem_of_mem_erase hNx))
  · obtain ⟨K, hK, rfl, hKG⟩ := h.eq_inl_of_mem_children hS hNG
    exact deletable_deleteGate_child c hK (fun he => hS.not_reads_self h.mem (he ▸ hKG))
      (by rwa [fixConst_gate, Gate.reads_subst_of_ne hxG.symm (by simp [Lit.const])])

private theorem MinimalAnd.length_fixInput {S : State n} (hS : S.Valid f) {G x y : ℕ}
    (h : S.MinimalAnd G x y) :
    (Sum.inl G :: (S.fixInputDeleted G x).toList).length = S.deg x + S.deg G := by
  have hdisj : Disjoint ((S.children x).erase (.inl G)) (S.children G) :=
    Finset.disjoint_left.2 fun N hNx hNG => by
      obtain ⟨K, hK, rfl, hKG⟩ := h.eq_inl_of_mem_children hS hNG
      exact (h.children K hK hKG).1
        ((SemiCircuit.inl_mem_children _).1 (Finset.mem_of_mem_erase hNx)).2
  simp only [fixInputDeleted, SemiCircuit.deg, List.length_cons, Finset.length_toList]
  finset_card [h.mem_children_x]

/-- The weights after fixing an input of the minimal AND: outside Case 7, only an unpaired
isolated parameter below `G` gains weight, at most one, and `y` loses one when `deg x = 2`. -/
theorem Reduction.wt_add_le_fixInput {S S' : State n} (hS : S.Valid f) (hN : S.Normal)
    {G x y : ℕ} (h : S.MinimalAnd G x y) (h7 : ¬ S.SharedSecondChild G x y)
    (hred : Reduction f S S' {x} (.inl G :: (S.fixInputDeleted G x).toList)
      (S.fixInputDeleted G x).toList) {u : ℕ} (hux : u ≠ x) :
    S'.wt u + (if u = y ∧ S.deg x = 2 then 1 else 0) ≤
      S.wt u + (if S.IsolatedBelow G u then 1 else 0) := by
  split_ifs with huy hg₁ hg₂
  · grind [h.deg_y, h.deg_le, hg₁.2.1]
  · obtain ⟨rfl, hx2⟩ := huy
    have hT : ∀ N ∈ (S.fixInputDeleted G x).toList, N ∉ S.children u := fun N hNL hNy => by
      rcases Finset.mem_union.1 (Finset.mem_toList.1 hNL) with hNx | hNG
      · exact h7 ⟨hx2, N, Finset.ne_of_mem_erase hNx, Finset.mem_of_mem_erase hNx, hNy⟩
      · obtain ⟨K, hK, rfl, hKG⟩ := h.eq_inl_of_mem_children hS hNG
        exact (h.children K hK hKG).2 ((SemiCircuit.inl_mem_children _).1 hNy).2
    have hcard : (S.children u \ (.inl G :: (S.fixInputDeleted G x).toList).toFinset).card ≤ 1 := by
      have := h.deg_le
      finset_card [List.toFinset_cons, SemiCircuit.deg, h.mem_children_y]
    have hwt := (hred.wt_le_weight hT).trans ((weight_mono hcard).trans_eq weight_one)
    grind [wt_of_mem h.unpaired_y, config_weight, weight_of_two_le h.deg_y]
  · grind [wt_of_mem hg₂.1, config_weight, hg₂.2.1, weight_one, config_weightBound,
      S'.wt_le_bound u]
  · by_cases hu' : u ∈ S.unpaired
    · refine Nat.add_le_add_right (Reduction.wt_le_wt hred hu' fun N hNL hNu => ?_) 0
      rcases Finset.mem_union.1 (Finset.mem_toList.1 hNL) with hNx | hNG
      · exact hN.exclusive.two_le_deg hu' hNu h.mem_params_x hux.symm (Finset.mem_of_mem_erase hNx)
      · by_contra hlt
        exact hg₂ ⟨hu', le_antisymm (Nat.lt_succ_iff.1 (not_le.1 hlt)) (Finset.card_pos.2 ⟨N, hNu⟩),
          N, hNG, hNu⟩
    · simp only [hred.wt_eq_zero hS hu' fun w hw hwu =>
        (mem_unpaired.1 h.unpaired_x).2 (Finset.mem_singleton.1 hw ▸ hwu).paired,
        Nat.zero_add, Nat.zero_le]

/-- **Case 8** of [Mishra and Santhanam, Section 4.3][MishraSanthanam2026]: outside Case 7 and
the bottleneck configuration, fix the input `x` of the minimal AND `G` so that `G` becomes
constant and delete all children of `x` and of `G`. Only the `k₁ ≤ k = deg G` unpaired isolated
parameters below `G` may gain weight, and `y` drops to weight six when `deg x = 2`:
`Δa = -1`, `ΔW ≤ -7 - 2 (deg x + k) + k₁ - [deg x = 2] ≤ -14`. -/
theorem Valid.step_fixInput {S : State n} (hS : S.Valid f) (hN : S.Normal) {G x y : ℕ}
    (h : S.MinimalAnd G x y) (h7 : ¬ S.SharedSecondChild G x y) (hbot : ¬ S.Bottleneck G x) :
    ∃ S', Step f S S' := by
  obtain ⟨S', hred⟩ := Valid.exists_reduction_fixInput hS h
  refine ⟨S', hred.step hS (by simp) (by simp) ?_⟩
  have hW := hred.W_le (fun u => if u = y ∧ S.deg x = 2 then 1 else 0)
    (fun u => if S.IsolatedBelow G u then 1 else 0) fun u hu =>
      Reduction.wt_add_le_fixInput hS hN h h7 hred (by simpa using (Finset.mem_sdiff.1 hu).2)
  have hgain := (Finset.card_filter _ _).symm.trans_le
    (Valid.card_isolated_le hS h.mem (S.params \ {x}) Finset.sdiff_subset)
  have hk : 1 ≤ S.deg G := h.has_child.elim fun _ ⟨hK, hKG⟩ =>
    Finset.card_pos.2 ⟨_, (SemiCircuit.inl_mem_children _).2 ⟨hK, hKG⟩⟩
  have hloss : ∑ u ∈ S.params \ {x}, (if u = y ∧ S.deg x = 2 then 1 else 0) =
      if S.deg x = 2 then 1 else 0 := by
    by_cases hx2' : S.deg x = 2 <;> simp [hx2', h.mem_params_y, h.ne.symm]
  simp only [hloss, Finset.sum_singleton, wt_of_mem h.unpaired_x,
    weight_of_two_le (h.deg_y.trans h.deg_le), hS.card_pairsMeeting_singleton,
    ite_eq_right (mem_unpaired.1 h.unpaired_x).2, h.length_fixInput hS,
    Finset.card_singleton] at hW ⊢
  have h0 : S.deg x = 2 → S.deg G = 1 →
      ∑ u ∈ S.params \ {x}, (if S.IsolatedBelow G u then 1 else 0) = 0 := fun hx2 hG1 =>
    Finset.sum_eq_zero fun u _ => ite_eq_right fun ⟨hu1, hu2, N, hNG, hNu⟩ => by
      obtain ⟨K, hK, rfl, hKG⟩ := h.eq_inl_of_mem_children hS hNG
      exact hbot ⟨hx2, K, u, fun K' hK' => ⟨fun hr => Sum.inl.inj (Finset.mem_singleton.1
        (children_eq_singleton hG1.le hNG ▸ (SemiCircuit.inl_mem_children _).2 ⟨hK', hr⟩)),
        fun he => he ▸ hKG⟩, hK, hu1, hu2, ((SemiCircuit.inl_mem_children _).1 hNu).2⟩
  split_ifs at hW <;> grind [h.deg_y, h.deg_le]

/-! ### Cases 9 and 10: the bottleneck -/

/-- The weights after the quadratic reparameterisation: `x` and `y` become paired, `z` is
replaced by `D`, which gains at most seven, and no other weight grows. -/
private theorem QuadOK.wt_add_le {S : State n} (hS : S.Valid f) {x y z G D : ℕ} {α β γ c : Bool}
    (h : S.QuadOK x y z G D α β γ c) (hx : 2 ≤ S.deg x) (hy : 2 ≤ S.deg y) :
    ∀ u ∈ insert D S.params, (S.quad x y z G D α β γ c).wt u + ((if u = x then 7 else 0) +
      (if u = y then 7 else 0) + (if u = z then 6 else 0)) ≤ S.wt u + (if u = D then 7 else 0) := by
  have hDp := hS.wf.notMem_params_of_mem_gates h.mem_D
  have hneD {w} (hw : w ∈ S.params) : w ≠ D := fun he => hDp (he ▸ hw)
  set S' := S.quad x y z G D α β γ c
  intro u _
  rcases eq_or_ne u x with rfl | hux
  · grind [wt_of_paired (S := S') ⟨(u, y), Finset.mem_insert_self _ _, Or.inl rfl⟩,
      wt_of_mem (mem_unpaired.2 ⟨h.mem_x, h.unpaired_x⟩), config_weight, weight_of_two_le hx,
      h.x_ne_y, h.x_ne_z, hneD h.mem_x]
  rcases eq_or_ne u y with rfl | huy
  · grind [wt_of_paired (S := S') ⟨(x, u), Finset.mem_insert_self _ _, Or.inr rfl⟩,
      wt_of_mem (mem_unpaired.2 ⟨h.mem_y, h.unpaired_y⟩), config_weight, weight_of_two_le hy,
      h.x_ne_y, h.y_ne_z, hneD h.mem_y]
  rcases eq_or_ne u z with rfl | huz
  · grind [wt_of_notMem_params (S := S') (x := u) (by simp [S', quad_params, hneD h.mem_z]),
      wt_of_mem (mem_unpaired.2 ⟨h.mem_z, h.unpaired_z⟩), SemiCircuit.deg, h.children_z,
      Finset.card_singleton, weight_one, config_weight, hneD h.mem_z]
  rcases eq_or_ne u D with rfl | huD
  · grind [wt_of_notMem_params hDp, config_weightBound, S'.wt_le_bound u]
  · by_cases hu' : u ∈ S'.unpaired
    · simp only [ite_eq_right hux, ite_eq_right huy, ite_eq_right huz, ite_eq_right huD, add_zero,
        wt_of_mem hu', wt_of_mem (mem_unpaired.2 ⟨by grind [(mem_unpaired.1 hu').1],
          fun ⟨pr, hpr, hu⟩ => (mem_unpaired.1 hu').2 ⟨pr, Finset.mem_insert_of_mem hpr, hu⟩⟩)]
      exact weight_mono (Finset.card_le_card ((quad_children_subset S x y z G D α β γ c u).trans
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))))
    · grind [wt_of_notMem hu']

/-- The quadratic reparameterisation of the bottleneck configuration, when `x` and `y` have
degree at least two, is a step of gate elimination: `Δa = -1`, `ΔW ≤ -14`. -/
private theorem Valid.step_quad {S : State n} (hS : S.Valid f) {x y z G D : ℕ} {α β γ c : Bool}
    (h : S.QuadOK x y z G D α β γ c) (hx : 2 ≤ S.deg x) (hy : 2 ≤ S.deg y) :
    Step f S (S.quad x y z G D α β γ c) := by
  set S' := S.quad x y z G D α β γ c
  have hV := Valid.quad hS h
  have hm : S'.m = S.m :=
    (Finset.card_insert_of_notMem fun h' => hS.wf.notMem_params_of_mem_gates h.mem_D
      (Finset.mem_of_mem_erase h')).trans (Finset.card_erase_add_one h.mem_z)
  have hq : S'.q = S.q + 1 :=
    Finset.card_insert_of_notMem fun h' => h.unpaired_x ⟨_, h', Or.inl rfl⟩
  have hs : S'.s + 2 = S.s := quad_size h
  have hqm : S'.q ≤ S'.m := hV.q_le_m
  have hW := W_add_le (S := S) (S' := S') (N := insert D S.params) (Finset.subset_insert _ _)
    (Finset.insert_subset_insert _ (Finset.erase_subset _ _)) _ _ (h.wt_add_le hS hx hy)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_insert_of_mem h.mem_x,
    Finset.mem_insert_of_mem h.mem_y, Finset.mem_insert_of_mem h.mem_z,
    Finset.mem_insert_self, ↓reduceIte] at hW
  exact ⟨hV, by omega, by grind [a], by grind [a], by grind [a, config_ca]⟩

/-- In the bottleneck configuration, `G` has the unique child `D` and `z` the unique child `D`. -/
private theorem MinimalAnd.children_of_bottleneck {S : State n} (hS : S.Valid f) {G x y D z : ℕ}
    (h : S.MinimalAnd G x y) (hDiff : ∀ K ∈ S.gates, (S.gate K).Reads G ↔ K = D)
    (hD : D ∈ S.gates) (hz1 : S.deg z = 1) (hDz : (S.gate D).Reads z) :
    S.children G = {.inl D} ∧ S.children z = {.inl D} :=
  ⟨Finset.eq_singleton_iff_unique_mem.2
    ⟨(SemiCircuit.inl_mem_children _).2 ⟨hD, (hDiff D hD).2 rfl⟩, fun _ hNG => by
      obtain ⟨K, hK, rfl, hKG⟩ := h.eq_inl_of_mem_children hS hNG
      rw [(hDiff K hK).1 hKG]⟩,
    children_eq_singleton hz1.le ((SemiCircuit.inl_mem_children _).2 ⟨hD, hDz⟩)⟩

/-- In the bottleneck configuration with `D` AND-type, fixing `x` and `y` so that `G` takes the
value making `D` constant deletes `G`, `D` and the second children `Bx`, `By` of `x` and `y`. -/
private theorem Valid.exists_reduction_bottleneck_and {S : State n} (hS : S.Valid f) {G x y D : ℕ}
    (h : S.MinimalAnd G x y) (hD : D ∈ S.gates) (hDG' : D ≠ G)
    {δ c : Bool} (hc : ∀ val : ℕ → Bool, val G = δ → (S.gate D).eval val = c)
    {φ : Bool → Bool → Bool} (hGφ : ∀ val, (S.gate G).eval val = φ (val x) (val y))
    {x₀ y₀ : Bool} (hδ : φ x₀ y₀ = δ) {Bx By : ℕ ⊕ ℕ} (hBx : Bx ∈ S.children x)
    (hBy : By ∈ S.children y) (hBxG : Bx ≠ .inl G) (hByG : By ≠ .inl G) (hBxy : Bx ≠ By)
    (hBxD : Bx ≠ .inl D) (hByD : By ≠ .inl D) :
    ∃ S', Reduction f S S' {x, y} [.inl G, .inl D, Bx, By] [Bx, By] := by
  have h₁ := Valid.reduction_fixConst hS h.mem_params_x x₀
  have h₂ := Valid.reduction_fixConst h₁.valid (Finset.mem_erase.2 ⟨h.ne.symm, h.mem_params_y⟩) y₀
  have h₃ := h₂.valid.reduction_deleteConst (J := G) (c := δ) h.mem fun val _ _ => by
    simpa only [fixConst_gate, Gate.eval_subst_const, hGφ, Function.update_self,
      Function.update_of_ne h.ne.symm] using hδ
  have h₄ := h₃.valid.reduction_deleteConst (J := D) (c := c)
    (Finset.mem_erase.2 ⟨hDG', hD⟩) fun val _ _ => by
      rw [deleteGate_gate, Gate.eval_subst_const, fixConst_gate, Gate.eval_subst_const,
        fixConst_gate, Gate.eval_subst_const]
      exact hc _ (by update_simp [h.ne_gate hS h.mem_params_x, h.ne_gate hS h.mem_params_y])
  rw [Finset.insert_eq]
  refine (h₄.valid.exists_reduction_deleteAll [Bx, By] (by simp [hBxy]) ?_).imp fun _ =>
    (((h₁.trans h₂).trans_delete h₃).trans_delete h₄).trans_delete
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl)
  · exact h₄.deletable _ (by simpa using hBxD) (h₃.deletable _ (by simpa using hBxG)
      (h₂.deletable _ (by simp) (deletable_fixConst_child hS _ x₀ hBx)))
  · exact h₄.deletable _ (by simpa using hByD) (h₃.deletable _ (by simpa using hByG)
      (deletable_fixConst_child h₁.valid _ y₀ (by
        rw [fixConst_children _ _ h.ne.symm]
        exact hBy)))

/-- **Case 9** of [Mishra and Santhanam, Section 4.3][MishraSanthanam2026]: in the bottleneck
configuration with `D` AND-type, fix `x` and `y` so that `D` becomes constant and delete `G`, `D`
and the second children of `x` and `y`; `z` becomes unused: `Δa = -2`, `ΔW ≤ -28`. -/
theorem Valid.step_of_bottleneck_and {S : State n} (hS : S.Valid f) (hN : S.Normal)
    {G x y D z : ℕ} (h : S.MinimalAnd G x y) (h7 : ¬ S.SharedSecondChild G x y)
    (hx2 : S.deg x = 2) (hDiff : ∀ K ∈ S.gates, (S.gate K).Reads G ↔ K = D) (hD : D ∈ S.gates)
    (hz : z ∈ S.unpaired) (hz1 : S.deg z = 1) (hDz : (S.gate D).Reads z)
    (hDand : ¬ IsAffineOp (S.gate D).op) : ∃ S', Step f S S' := by
  have hy2 : S.deg y = 2 := le_antisymm (hx2 ▸ h.deg_le) h.deg_y
  have hDG : (S.gate D).Reads G := (hDiff D hD).2 rfl
  obtain ⟨-, hcz⟩ := h.children_of_bottleneck hS hDiff hD hz1 hDz
  have hzp := (mem_unpaired.1 hz).1
  obtain ⟨δ, c, hc⟩ := Gate.exists_const_of_not_isAffineOp hDand
    (Gate.args_of_reads (h.ne_gate hS hzp) hDz hDG)
  obtain ⟨φ, hφ, hGφ⟩ := h.exists_op
  obtain ⟨x₀, y₀, hδ⟩ := exists_eq_of_not_isAffineOp' hφ δ
  obtain ⟨Bx, hBx, hBxG⟩ := Finset.exists_mem_ne (hx2.symm ▸ Nat.one_lt_two) (.inl G)
  obtain ⟨By, hBy, hByG⟩ := Finset.exists_mem_ne (hy2.symm ▸ Nat.one_lt_two) (.inl G)
  have hBxD : Bx ≠ .inl D :=
    fun e => (h.children D hD hDG).1 ((SemiCircuit.inl_mem_children _).1 (e ▸ hBx)).2
  have hByD : By ≠ .inl D :=
    fun e => (h.children D hD hDG).2 ((SemiCircuit.inl_mem_children _).1 (e ▸ hBy)).2
  obtain ⟨S', hred⟩ := Valid.exists_reduction_bottleneck_and hS h hD
    (fun he => hS.not_reads_self h.mem (he ▸ hDG)) hc hGφ hδ
    hBx hBy hBxG hByG (fun he => h7 ⟨hx2, Bx, hBxG, hBx, he ▸ hBy⟩) hBxD hByD
  refine ⟨S', hred.step hS (Finset.card_le_two.trans (Nat.le_add_left _ _)) (by simp) ?_⟩
  have hW := hred.W_le (fun u => if u = z then 6 else 0) (fun _ => 0) fun u hu => by
    have huF : u ≠ x ∧ u ≠ y := by simpa using (Finset.mem_sdiff.1 hu).2
    rcases eq_or_ne u z with rfl | huz
    · grind [hred.wt_eq_zero_of_subset (u := u) (by simp [hcz]) (by simp [hcz, hBxD, hByD]),
        wt_of_mem hz, weight_one, config_weight]
    · simpa [huz] using Reduction.wt_le_of_exclusive hred hS hN.exclusive
        (fun w hw hwu => (Finset.mem_insert.1 hw).elim
          (fun e => (mem_unpaired.1 h.unpaired_x).2 (e ▸ hwu).paired)
          fun e => (mem_unpaired.1 h.unpaired_y).2 (Finset.mem_singleton.1 e ▸ hwu).paired)
        fun N hNL _ => (by simpa using hNL : N = Bx ∨ N = By).elim
          (· ▸ ⟨x, h.mem_params_x, huF.1.symm, hBx⟩) (· ▸ ⟨y, h.mem_params_y, huF.2.symm, hBy⟩)
  simp only [Finset.sum_ite_eq_of_mem' _ _ _ (by
      simp [hzp, show z ≠ x from fun e => (h.children D hD hDG).1 (e ▸ hDz),
        show z ≠ y from fun e => (h.children D hD hDG).2 (e ▸ hDz)] : z ∈ S.params \ {x, y}),
    Finset.sum_pair h.ne, wt_of_mem h.unpaired_x, wt_of_mem h.unpaired_y, hx2, hy2,
    weight_of_two_le le_rfl, hS.card_pairsMeeting_insert (Finset.notMem_singleton.2 h.ne)
      (fun _ _ hxy => (mem_unpaired.1 h.unpaired_x).2 hxy.paired),
    hS.card_pairsMeeting_singleton, ite_eq_right (mem_unpaired.1 h.unpaired_x).2,
    ite_eq_right (mem_unpaired.1 h.unpaired_y).2, Finset.sum_const_zero, List.length_cons,
    List.length_nil, Finset.card_pair h.ne] at hW ⊢
  omega

/-- **Case 10** of [Mishra and Santhanam, Section 4.3][MishraSanthanam2026]: in the bottleneck
configuration with `D` affine, `D` is XOR-type since no deletion applies, and the quadratic
reparameterisation deletes `G` and `D`: `Δa = -1`, `ΔW ≤ -14`. -/
theorem Valid.step_of_bottleneck_xor {S : State n} {d : ℕ} (hS : S.Valid f)
    (hf : IsAffineDisperser f d) (ha : d < S.a) (hN : S.Normal) {G x y D z : ℕ}
    (h : S.MinimalAnd G x y) (hDiff : ∀ K ∈ S.gates, (S.gate K).Reads G ↔ K = D)
    (hD : D ∈ S.gates) (hz : z ∈ S.unpaired) (hz1 : S.deg z = 1) (hDz : (S.gate D).Reads z)
    (hDaff : IsAffineOp (S.gate D).op) : ∃ S', Step f S S' := by
  have hDG : (S.gate D).Reads G := (hDiff D hD).2 rfl
  obtain ⟨hcG, hcz⟩ := h.children_of_bottleneck hS hDiff hD hz1 hDz
  have hzp := (mem_unpaired.1 hz).1
  obtain ⟨c, hDc⟩ := exists_xor_form hDaff
    (fun hun => hN.no_deletion (deletionAvailable_of_unary hD hun)) (by
      by_contra! hconst
      exact hN.no_deletion (deletionAvailable_of_const_op hD hconst))
  obtain ⟨φ, hφ, hGφ⟩ := h.exists_op
  obtain ⟨α, β, γ, hform⟩ := exists_and_form hφ
  refine ⟨_, Valid.step_quad hS ({
    mem_x := h.mem_params_x, mem_y := h.mem_params_y, mem_z := hzp,
    unpaired_x := (mem_unpaired.1 h.unpaired_x).2, unpaired_y := (mem_unpaired.1 h.unpaired_y).2,
    unpaired_z := (mem_unpaired.1 hz).2, x_ne_y := h.ne,
    x_ne_z := fun he => (h.children D hD hDG).1 (he ▸ hDz),
    y_ne_z := fun he => (h.children D hD hDG).2 (he ▸ hDz),
    mem_G := h.mem, mem_D := hD, G_ne_D := fun he => hS.not_reads_self h.mem (he ▸ hDG),
    eval_G := fun val => by
      rw [hGφ, hform]
      cases val x <;> cases val y <;> cases α <;> cases β <;> cases γ <;> rfl
    eval_D := fun val => by
      rcases Gate.args_of_reads (h.ne_gate hS hzp) hDz hDG with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
      · rw [Gate.eval_of_args hl hr, hDc]
        cases val G <;> cases val z <;> cases c <;> rfl
    children_G := hcG, children_z := hcz, out_G := h.not_out,
    out_z := Valid.not_out_reads_param hS hf ha hzp } : S.QuadOK x y z G D α β γ c)
    (h.deg_y.trans h.deg_le) h.deg_y⟩

/-- **Section 4.3** of [Mishra and Santhanam][MishraSanthanam2026]: in a normal state with
`d < a`, eliminating the minimal AND is a step of gate elimination. -/
theorem Valid.step_of_minimalAnd {S : State n} {d : ℕ} (hS : S.Valid f)
    (hf : IsAffineDisperser f d) (ha : d < S.a) (hN : S.Normal) {G x y : ℕ}
    (h : S.MinimalAnd G x y) : ∃ S', Step f S S' := by
  classical
  exact if h7 : S.SharedSecondChild G x y then Valid.step_of_sharedSecondChild hS hN h h7
    else if hbot : S.Bottleneck G x then
      let ⟨hx2, D, z, hDiff, hD, hz, hz1, hDz⟩ := hbot
      if hDand : IsAffineOp (S.gate D).op then
        Valid.step_of_bottleneck_xor hS hf ha hN h hDiff hD hz hz1 hDz hDand
      else Valid.step_of_bottleneck_and hS hN h h7 hx2 hDiff hD hz hz1 hDz hDand
    else Valid.step_fixInput hS hN h h7 hbot

end State

end Cslib.Circuits.Boolean.AffineDisperser
