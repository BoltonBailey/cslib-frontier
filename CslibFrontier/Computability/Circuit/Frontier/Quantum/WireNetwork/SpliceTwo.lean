/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.Quantum.WireNetwork.ActiveSplit
public import CslibFrontier.Computability.Circuit.Frontier.Quantum.WireNetwork.OpenState
import CslibFrontier.Tactic.SumRing

/-!
# Two-qubit gadget splicing for degree-3 and degree-4 wire networks

2-wire multigraph gadget splice (`OpenState.spliceTwo`) and its degree-`4` (`U(4)`) and
degree-`3` (`HasBondRankTwo`) specializations (`openStateTwoDegFour`, `openStateTwoDegThree`).
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix
open scoped Finset Kronecker

private def spliceTwoGraph {V E V_add E_int W : Type} (G : Multigraph V E) (tip : W → V)
    (q₀ q₁ : W) (G_int : Multigraph V_add E_int) (v₀ v₁ : V_add) :
    Multigraph (V ⊕ V_add) (E ⊕ (Bool ⊕ E_int)) where
  src
    | .inl e₀ => .inl (G.src e₀)
    | .inr (.inl false) => .inl (tip q₀)
    | .inr (.inl true) => .inl (tip q₁)
    | .inr (.inr e_int) => .inr (G_int.src e_int)
  tgt
    | .inl e₀ => .inl (G.tgt e₀)
    | .inr (.inl false) => .inr v₀
    | .inr (.inl true) => .inr v₁
    | .inr (.inr e_int) => .inr (G_int.tgt e_int)

private def spliceTwoTip {V V_add W : Type} [DecidableEq W] (tip : W → V)
    (q₀ q₁ : W) (v₀ v₁ : V_add) (q : W) : V ⊕ V_add :=
  if q = q₀ then .inr v₀ else if q = q₁ then .inr v₁ else .inl (tip q)

private def spliceTwoOldEdge {E E_int W : Type} [DecidableEq W] (q₀ q₁ : W) :
    E ⊕ W ↪ (E ⊕ (Bool ⊕ E_int)) ⊕ W where
  toFun
    | .inl e₀ => .inl (.inl e₀)
    | .inr q =>
      if q = q₀ then .inl (.inr (.inl false))
      else if q = q₁ then .inl (.inr (.inl true))
      else .inr q
  inj' a b hab := by
    cases a with
    | inl ea =>
      cases b with
      | inl eb => exact congrArg Sum.inl (Sum.inl.inj (Sum.inl.inj hab))
      | inr qb => dsimp only at hab; split_ifs at hab <;> cases hab
    | inr qa =>
      cases b with
      | inl eb => dsimp only at hab; split_ifs at hab <;> cases hab
      | inr qb => dsimp only at hab; split_ifs at hab <;> simp_all

@[local simp]
private theorem spliceTwoOldEdge_inr {E E_int W : Type} [DecidableEq W] (q₀ q₁ : W) (q : W) :
    spliceTwoOldEdge (E := E) (E_int := E_int) q₀ q₁ (.inr q) =
      if q = q₀ then .inl (.inr (.inl false))
      else if q = q₁ then .inl (.inr (.inl true))
      else .inr q := rfl

private theorem ncard_incidence_spliceTwo_inr {V E V_add E_int W : Type} [DecidableEq W]
    [DecidableEq V_add] [Finite E_int] (G : Multigraph V E) (tip : W → V) {q₀ q₁ : W}
    (hq_ne : q₀ ≠ q₁) (G_int : Multigraph V_add E_int) (v₀ v₁ v : V_add) :
    ((capGraph (spliceTwoGraph G tip q₀ q₁ G_int v₀ v₁)
        (spliceTwoTip tip q₀ q₁ v₀ v₁)).incidenceSet (.inl (.inr v))).ncard =
      (if v = v₀ then 2 else 0) + (if v = v₁ then 2 else 0) + (G_int.incidenceSet v).ncard := by
  let S₀ : Set ((E ⊕ (Bool ⊕ E_int)) ⊕ W) :=
    if v = v₀ then {.inl (.inr (.inl false)), .inr q₀} else ∅
  let S₁ : Set ((E ⊕ (Bool ⊕ E_int)) ⊕ W) :=
    if v = v₁ then {.inl (.inr (.inl true)), .inr q₁} else ∅
  let S_int : Set ((E ⊕ (Bool ⊕ E_int)) ⊕ W) :=
    (fun e => .inl (.inr (.inr e))) '' G_int.incidenceSet v
  have hpart : (capGraph (spliceTwoGraph G tip q₀ q₁ G_int v₀ v₁)
        (spliceTwoTip tip q₀ q₁ v₀ v₁)).incidenceSet (.inl (.inr v)) =
      S₀ ∪ (S₁ ∪ S_int) := by
    ext ((e₀ | (b | e_int)) | q) <;>
      simp only [Multigraph.mem_incidenceSet, capGraph, spliceTwoGraph, spliceTwoTip, S₀, S₁, S_int,
        mem_union]
    · simp
    · cases b <;> simp [eq_comm]
    · simp [Multigraph.mem_incidenceSet]
    · split_ifs <;> simp_all [hq_ne.symm, eq_comm]
  have hfin₀ : S₀.Finite := by
    dsimp only [S₀]
    split_ifs <;> simp
  have hfin₁ : S₁.Finite := by
    dsimp only [S₁]
    split_ifs <;> simp
  have hdisj₀ : Disjoint S₀ (S₁ ∪ S_int) := by
    dsimp only [S₀, S₁, S_int]
    split_ifs <;> simp [hq_ne.symm]
  have hdisj₁ : Disjoint S₁ S_int := by
    dsimp only [S₁, S_int]
    split_ifs <;> simp
  have hcard₀ : S₀.ncard = if v = v₀ then 2 else 0 := by
    dsimp only [S₀]
    split_ifs <;> simp
  have hcard₁ : S₁.ncard = if v = v₁ then 2 else 0 := by
    dsimp only [S₁]
    split_ifs <;> simp
  rw [hpart, ncard_union_eq hdisj₀ hfin₀ (hfin₁.union ((toFinite _).image _)),
    ncard_union_eq hdisj₁ hfin₁ ((toFinite _).image _),
    ncard_image_of_injective _ fun _ _ h => Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h)),
    add_assoc, hcard₀, hcard₁]

private theorem spliceTwo_mem_incidence_iff {W V E V_add E_int : Type} [DecidableEq W]
    (G : Multigraph V E) (tip : W → V) {q₀ q₁ : W}
    (G_int : Multigraph V_add E_int) (v₀ v₁ : V_add) (u : V) (e : E ⊕ W) :
    e ∈ (capGraph G tip).incidenceSet (.inl u) ↔
      spliceTwoOldEdge (E := E) (E_int := E_int) q₀ q₁ e ∈
        (capGraph (spliceTwoGraph G tip q₀ q₁ G_int v₀ v₁)
          (spliceTwoTip tip q₀ q₁ v₀ v₁)).incidenceSet (.inl (.inl u)) := by
  rcases e with e₀ | q
  · change _ ↔ (.inl (.inl e₀) : (E ⊕ (Bool ⊕ E_int)) ⊕ W) ∈ _
    simp [Multigraph.mem_incidenceSet, capGraph, spliceTwoGraph]
  · simp only [spliceTwoOldEdge_inr]
    split_ifs <;> simp_all [Multigraph.mem_incidenceSet, capGraph, spliceTwoGraph, spliceTwoTip]

private theorem spliceTwo_surj_incidence {W V E V_add E_int : Type} [DecidableEq W]
    (G : Multigraph V E) (tip : W → V) {q₀ q₁ : W} (hq_ne : q₀ ≠ q₁)
    (G_int : Multigraph V_add E_int) (v₀ v₁ : V_add) (u : V)
    (e' : (E ⊕ (Bool ⊕ E_int)) ⊕ W)
    (he' : e' ∈ (capGraph (spliceTwoGraph G tip q₀ q₁ G_int v₀ v₁)
      (spliceTwoTip tip q₀ q₁ v₀ v₁)).incidenceSet (.inl (.inl u))) :
    ∃ e, spliceTwoOldEdge (E := E) (E_int := E_int) q₀ q₁ e = e' := by
  rcases e' with (e₀ | (b | e_int)) | q
  · exact ⟨.inl e₀, rfl⟩
  · cases b
    exacts [⟨.inr q₀, by simp⟩, ⟨.inr q₁, by simp [hq_ne.symm]⟩]
  · simp [Multigraph.mem_incidenceSet, capGraph, spliceTwoGraph] at he'
  · simp only [Multigraph.mem_incidenceSet, capGraph, spliceTwoTip] at he'
    split_ifs at he' with hq0 hq1
    exacts [by simp at he', by simp at he', ⟨.inr q, by simp [hq0, hq1]⟩]

private theorem spliceTwo_loopless {W V E V_add E_int : Type}
    {G : Multigraph V E} (hloop : G.Loopless) (tip : W → V) (q₀ q₁ : W)
    {G_int : Multigraph V_add E_int} (hloop_int : G_int.Loopless) (v₀ v₁ : V_add) :
    (spliceTwoGraph G tip q₀ q₁ G_int v₀ v₁).Loopless := by
  rintro (e₀ | (b | e_int))
  · exact (hloop e₀ <| Sum.inl.inj ·)
  · cases b <;> exact Sum.inl_ne_inr
  · exact (hloop_int e_int <| Sum.inr.inj ·)

private theorem spliceTwo_reach_tip {W V E V_add E_int : Type} [DecidableEq W]
    (G : Multigraph V E) (inVert tip : W → V) {q₀ q₁ : W}
    (G_int : Multigraph V_add E_int) (v₀ v₁ : V_add)
    (hreach : ∀ q, G.toSimpleGraph.Reachable (inVert q) (tip q)) (q : W) :
    (spliceTwoGraph G tip q₀ q₁ G_int v₀ v₁).toSimpleGraph.Reachable (.inl (inVert q))
      (spliceTwoTip tip q₀ q₁ v₀ v₁ q) := by
  let G' := spliceTwoGraph G tip q₀ q₁ G_int v₀ v₁
  have hprev := reachable_map_inl (G' := G') ⟨Sum.inl, Sum.inl_injective⟩
    (fun e₀ => ⟨.inl e₀, by simp [G', Multigraph.ends, spliceTwoGraph]⟩) (hreach q)
  simp only [spliceTwoTip]
  split_ifs with hq0 hq1
  exacts [hprev.trans (hq0.symm ▸ G'.reachable_src_tgt (.inr (.inl false))),
    hprev.trans (hq1.symm ▸ G'.reachable_src_tgt (.inr (.inl true))), hprev]

private theorem spliceTwo_card_V {d s : ℕ} {W V V_add : Type} [Fintype W] [Fintype V]
    [Fintype V_add] (hcard : (d - 2) * (Fintype.card V - Fintype.card W) = 2 * s ∧
      Fintype.card W ≤ Fintype.card V)
    (hcard_add : (d - 2) * Fintype.card V_add = 2) :
    (d - 2) * (Fintype.card (V ⊕ V_add) - Fintype.card W) = 2 * (s + 1) ∧
      Fintype.card W ≤ Fintype.card (V ⊕ V_add) := by
  rw [Fintype.card_sum]
  refine ⟨?_, by omega⟩
  rw [show Fintype.card V + Fintype.card V_add - Fintype.card W =
    (Fintype.card V - Fintype.card W) + Fintype.card V_add by omega, mul_add, hcard.1, hcard_add]
  ring

private theorem spliceTwoEdgeEquiv_left_inv {W E E_int : Type} [DecidableEq W]
    {q₀ q₁ : W} (hq_ne : q₀ ≠ q₁) (γ' : (E ⊕ (Bool ⊕ E_int)) ⊕ W → Bool) :
    (fun s => match s with
      | .inl (.inl e₀) => (γ' ∘ spliceTwoOldEdge (E := E) (E_int := E_int) q₀ q₁) (.inl e₀)
      | .inl (.inr (.inl false)) =>
        (γ' ∘ spliceTwoOldEdge (E := E) (E_int := E_int) q₀ q₁) (.inr q₀)
      | .inl (.inr (.inl true)) =>
        (γ' ∘ spliceTwoOldEdge (E := E) (E_int := E_int) q₀ q₁) (.inr q₁)
      | .inl (.inr (.inr e)) => γ' (.inl (.inr (.inr e)))
      | .inr q => if q = q₀ then γ' (.inr q₀) else if q = q₁ then γ' (.inr q₁) else
          (γ' ∘ spliceTwoOldEdge (E := E) (E_int := E_int) q₀ q₁) (.inr q)) = γ' := by
  ext ((e₀ | (b | e_int)) | q) <;> try rfl
  · cases b <;> simp [hq_ne.symm]
  · dsimp only
    split_ifs <;> simp_all

private theorem spliceTwoEdgeEquiv_right_inv {W E E_int : Type} [DecidableEq W]
    {q₀ q₁ : W} (hq_ne : q₀ ≠ q₁) (p : (E ⊕ W → Bool) × (Bool × Bool × (E_int → Bool))) :
    (let inv : (E ⊕ (Bool ⊕ E_int)) ⊕ W → Bool := fun s => match s with
      | .inl (.inl e₀) => p.1 (.inl e₀)
      | .inl (.inr (.inl false)) => p.1 (.inr q₀)
      | .inl (.inr (.inl true)) => p.1 (.inr q₁)
      | .inl (.inr (.inr e)) => p.2.2.2 e
      | .inr q => if q = q₀ then p.2.1 else if q = q₁ then p.2.2.1 else p.1 (.inr q)
     (inv ∘ spliceTwoOldEdge (E := E) (E_int := E_int) q₀ q₁,
      (inv (.inr q₀), inv (.inr q₁), fun e => inv (.inl (.inr (.inr e)))))) = p := by
  rcases p with ⟨γ, a₀, a₁, β⟩
  refine Prod.ext (funext fun s => ?_) (by simp [hq_ne.symm])
  rcases s with e₀ | q
  · rfl
  · simp only [Function.comp_apply, spliceTwoOldEdge_inr]
    split_ifs <;> simp_all

private def spliceTwoEdgeEquiv {W E E_int : Type} [DecidableEq W]
    {q₀ q₁ : W} (hq_ne : q₀ ≠ q₁) :
    ((E ⊕ (Bool ⊕ E_int)) ⊕ W → Bool) ≃ (E ⊕ W → Bool) × (Bool × Bool × (E_int → Bool)) where
  toFun γ' :=
    (γ' ∘ spliceTwoOldEdge q₀ q₁, (γ' (.inr q₀), γ' (.inr q₁), fun e => γ' (.inl (.inr (.inr e)))))
  invFun p s := match s with
    | .inl (.inl e₀) => p.1 (.inl e₀)
    | .inl (.inr (.inl false)) => p.1 (.inr q₀)
    | .inl (.inr (.inl true)) => p.1 (.inr q₁)
    | .inl (.inr (.inr e)) => p.2.2.2 e
    | .inr q => if q = q₀ then p.2.1 else if q = q₁ then p.2.2.1 else p.1 (.inr q)
  left_inv := spliceTwoEdgeEquiv_left_inv hq_ne
  right_inv := spliceTwoEdgeEquiv_right_inv hq_ne

private theorem spliceTwo_contract {d : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    {M : Matrix (W → Bool) (W → Bool) ℂ} {s : ℕ} (S : OpenState d W M s)
    (g : ActiveGate W) (h2 : g.arity.val = 2)
    {V_add E_int : Type} [Fintype V_add] [Fintype E_int] [DecidableEq E_int]
    (T_add : V_add → Bool → Bool → Bool → Bool → (E_int → Bool) → ℂ)
    (hT_contract : ∀ b₀ b₁ a₀ a₁ : Bool,
      (∑ β : E_int → Bool, ∏ v : V_add, T_add v b₀ b₁ a₀ a₁ β) =
        ∑ z₀ : Bool, ∑ z₁ : Bool,
          (g.gate : Matrix (Fin g.arity.val → Bool) (Fin g.arity.val → Bool) ℂ)
            (fun i => if i = (⟨0, by omega⟩ : Fin g.arity.val) then a₀ else a₁)
            (fun i => if i = (⟨0, by omega⟩ : Fin g.arity.val) then z₀ else z₁) *
          S.tipMat (g.wires ⟨0, by omega⟩) z₀ b₀ * S.tipMat (g.wires ⟨1, by omega⟩) z₁ b₁)
    (y x : W → Bool) :
    let q₀ : W := g.wires ⟨0, by omega⟩
    let q₁ : W := g.wires ⟨1, by omega⟩
    let oldEdge : S.E ⊕ W ↪ (S.E ⊕ (Bool ⊕ E_int)) ⊕ W := spliceTwoOldEdge q₀ q₁
    ((placeAct g : Matrix (W → Bool) (W → Bool) ℂ) * M) y x = S.scalar *
      ∑ γ' : (S.E ⊕ (Bool ⊕ E_int)) ⊕ W → Bool,
        (∏ v : S.V ⊕ V_add, (match v with
          | .inl u => S.openF u x (γ' ∘ oldEdge)
          | .inr v =>
            T_add v (γ' (.inl (.inr (.inl false)))) (γ' (.inl (.inr (.inl true))))
              (γ' (.inr q₀)) (γ' (.inr q₁)) (fun e_int => γ' (.inl (.inr (.inr e_int)))))) *
          ∏ q : W, (if q = q₀ ∨ q = q₁ then (1 : Matrix Bool Bool ℂ) else S.tipMat q)
            (y q) (γ' (.inr q)) := by
  intro q₀ q₁ oldEdge
  have hq_ne : q₀ ≠ q₁ := activeGate_wires_ne g h2
  let eqvFun := spliceTwoEdgeEquiv (E := S.E) (E_int := E_int) hq_ne
  rw [placeAct_two_mul_apply g h2 M y x, S.contract_update_two hq_ne _ y x]
  congr 1
  symm
  rw [← Fintype.sum_equiv eqvFun.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (y q₀), Finset.sum_eq_single (y q₁)]
  · have hW (β) :
        (∏ q : W, (if q = q₀ ∨ q = q₁ then (1 : Matrix Bool Bool ℂ) else S.tipMat q)
            (y q) (eqvFun.symm (γ, y q₀, y q₁, β) (.inr q))) =
          ∏ q ∈ (Finset.univ.erase q₀).erase q₁, S.tipMat q (y q) (γ (.inr q)) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₀),
        ← Finset.mul_prod_erase (Finset.univ.erase q₀) _
          (Finset.mem_erase.mpr ⟨hq_ne.symm, Finset.mem_univ q₁⟩)]
      simp only [eq_self, true_or, or_true, ↓reduceIte, eqvFun, spliceTwoEdgeEquiv,
        Equiv.coe_fn_symm_mk, hq_ne.symm, Matrix.one_apply, one_mul]
      exact Finset.prod_congr rfl fun _ hq => by
        simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1, (Finset.mem_erase.mp hq).1]
    simp only [Fintype.prod_sum_type, hW,
      show ∀ β, eqvFun.symm (γ, y q₀, y q₁, β) ∘ oldEdge = γ from fun _ =>
        congrArg Prod.fst (eqvFun.apply_symm_apply _)]
    simp only [eqvFun, spliceTwoEdgeEquiv, Equiv.coe_fn_symm_mk, ↓reduceIte, hq_ne.symm]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hT_contract]
  · exact fun a₁ _ ha₁ => Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_right _ <|
      Finset.prod_eq_zero (Finset.mem_univ q₁) <| by
        simp [eqvFun, spliceTwoEdgeEquiv, hq_ne.symm, ha₁.symm]
  · simp
  · exact fun a₀ _ ha₀ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      mul_eq_zero_of_right _ <| Finset.prod_eq_zero (Finset.mem_univ q₀) <| by
        simp [eqvFun, spliceTwoEdgeEquiv, ha₀.symm]
  · simp

private theorem spliceTwo_loc_edge {d : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    {M : Matrix (W → Bool) (W → Bool) ℂ} {s : ℕ} (S : OpenState d W M s)
    {q₀ q₁ : W} (hq_ne : q₀ ≠ q₁)
    {V_add E_int : Type} (G_int : Multigraph V_add E_int) (v₀ v₁ : V_add)
    (T_add : V_add → Bool → Bool → Bool → Bool → (E_int → Bool) → ℂ)
    (hT_loc : ∀ (v : V_add) (b₀ b₀' b₁ b₁' a₀ a₀' a₁ a₁' : Bool) (β β' : E_int → Bool),
      (v = v₀ → b₀ = b₀' ∧ a₀ = a₀') →
      (v = v₁ → b₁ = b₁' ∧ a₁ = a₁') →
      Set.EqOn β β' (G_int.incidenceSet v) →
      T_add v b₀ b₁ a₀ a₁ β = T_add v b₀' b₁' a₀' a₁' β') :
    let oldEdge : S.E ⊕ W ↪ (S.E ⊕ (Bool ⊕ E_int)) ⊕ W := spliceTwoOldEdge q₀ q₁
    ∀ (v : S.V ⊕ V_add) (x : W → Bool) (γ₁ γ₂ : (S.E ⊕ (Bool ⊕ E_int)) ⊕ W → Bool),
      Set.EqOn γ₁ γ₂ ((capGraph (spliceTwoGraph S.G S.tip q₀ q₁ G_int v₀ v₁)
        (spliceTwoTip S.tip q₀ q₁ v₀ v₁)).incidenceSet (.inl v)) →
      (match v with
        | .inl u => S.openF u x (γ₁ ∘ oldEdge)
        | .inr v =>
          T_add v (γ₁ (.inl (.inr (.inl false)))) (γ₁ (.inl (.inr (.inl true))))
            (γ₁ (.inr q₀)) (γ₁ (.inr q₁)) (fun e_int => γ₁ (.inl (.inr (.inr e_int))))) =
      (match v with
        | .inl u => S.openF u x (γ₂ ∘ oldEdge)
        | .inr v =>
          T_add v (γ₂ (.inl (.inr (.inl false)))) (γ₂ (.inl (.inr (.inl true))))
            (γ₂ (.inr q₀)) (γ₂ (.inr q₁)) (fun e_int => γ₂ (.inl (.inr (.inr e_int))))) := by
  intro oldEdge v x γ₁ γ₂ h
  rcases v with u | v
  · exact S.loc_edge u x _ _ fun e he =>
      h ((spliceTwo_mem_incidence_iff S.G S.tip G_int v₀ v₁ u e).mp he)
  · refine hT_loc v _ _ _ _ _ _ _ _ _ _
      (by rintro rfl; exact ⟨h (Or.inr rfl), h (Or.inl (by simp [capGraph, spliceTwoTip]))⟩)
      (by rintro rfl
          exact ⟨h (Or.inr rfl), h (Or.inl (by simp [capGraph, spliceTwoTip, hq_ne.symm]))⟩)
      fun _ he => h (he.imp (congrArg (Sum.inl ∘ Sum.inr)) (congrArg (Sum.inl ∘ Sum.inr)))

/-- Shared 2-wire gadget splice constructor for `OpenState d W`: attaches a finite gadget
`(V_add, E_int, G_int, v₀, v₁, T_add)` onto active wires `q₀ = g.wires 0` and `q₁ = g.wires 1`. -/
private noncomputable def OpenState.spliceTwo {d : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    {M : Matrix (W → Bool) (W → Bool) ℂ} {s : ℕ} (S : OpenState d W M s)
    (g : ActiveGate W) (h2 : g.arity.val = 2)
    (V_add E_int : Type) [Fintype V_add] [DecidableEq V_add] [Fintype E_int] [DecidableEq E_int]
    (G_int : Multigraph V_add E_int) (hloop_int : G_int.Loopless) (v₀ v₁ : V_add)
    (hcard_add : (d - 2) * Fintype.card V_add = 2)
    (hdeg_add : ∀ v : V_add,
      (if v = v₀ then 2 else 0) + (if v = v₁ then 2 else 0) + (G_int.incidenceSet v).ncard = d)
    (T_add : V_add → Bool → Bool → Bool → Bool → (E_int → Bool) → ℂ)
    (hT_contract : ∀ b₀ b₁ a₀ a₁ : Bool,
      (∑ β : E_int → Bool, ∏ v : V_add, T_add v b₀ b₁ a₀ a₁ β) =
        ∑ z₀ : Bool, ∑ z₁ : Bool,
          (g.gate : Matrix (Fin g.arity.val → Bool) (Fin g.arity.val → Bool) ℂ)
            (fun i => if i = (⟨0, by omega⟩ : Fin g.arity.val) then a₀ else a₁)
            (fun i => if i = (⟨0, by omega⟩ : Fin g.arity.val) then z₀ else z₁) *
          S.tipMat (g.wires ⟨0, by omega⟩) z₀ b₀ * S.tipMat (g.wires ⟨1, by omega⟩) z₁ b₁)
    (hT_loc : ∀ (v : V_add) (b₀ b₀' b₁ b₁' a₀ a₀' a₁ a₁' : Bool) (β β' : E_int → Bool),
      (v = v₀ → b₀ = b₀' ∧ a₀ = a₀') →
      (v = v₁ → b₁ = b₁' ∧ a₁ = a₁') →
      Set.EqOn β β' (G_int.incidenceSet v) →
      T_add v b₀ b₁ a₀ a₁ β = T_add v b₀' b₁' a₀' a₁' β') :
    OpenState d W ((placeAct g : Matrix _ _ ℂ) * M) (s + 1) :=
  let q₀ : W := g.wires ⟨0, by omega⟩
  let q₁ : W := g.wires ⟨1, by omega⟩
  have hq_ne : q₀ ≠ q₁ := activeGate_wires_ne g h2
  let G' := spliceTwoGraph S.G S.tip q₀ q₁ G_int v₀ v₁
  let tip' := spliceTwoTip S.tip q₀ q₁ v₀ v₁
  let oldEdge : S.E ⊕ W ↪ (S.E ⊕ (Bool ⊕ E_int)) ⊕ W := spliceTwoOldEdge q₀ q₁
  { V := S.V ⊕ V_add
    E := S.E ⊕ (Bool ⊕ E_int)
    instFV := inferInstance
    instDV := inferInstance
    instFE := inferInstance
    instDE := inferInstance
    G := G'
    inVert := S.inVert.trans ⟨Sum.inl, Sum.inl_injective⟩
    tip := tip'
    scalar := S.scalar
    tipMat := fun q => if q = q₀ ∨ q = q₁ then 1 else S.tipMat q
    openF := fun v x γ' => match v with
      | .inl u => S.openF u x (γ' ∘ oldEdge)
      | .inr v =>
        T_add v (γ' (.inl (.inr (.inl false)))) (γ' (.inl (.inr (.inl true))))
          (γ' (.inr q₀)) (γ' (.inr q₁)) (fun e_int => γ' (.inl (.inr (.inr e_int))))
    loopless := spliceTwo_loopless S.loopless S.tip q₀ q₁ hloop_int v₀ v₁
    deg_inVert := fun q =>
      (ncard_incidence_eq_of_bij S.G S.tip G' tip' Sum.inl oldEdge (S.inVert q)
        (spliceTwo_mem_incidence_iff S.G S.tip G_int v₀ v₁ _)
        (spliceTwo_surj_incidence S.G S.tip hq_ne G_int v₀ v₁ _)).trans (S.deg_inVert q)
    deg_gate := fun v hv => match v with
      | .inl u =>
        (ncard_incidence_eq_of_bij S.G S.tip G' tip' Sum.inl oldEdge u
          (spliceTwo_mem_incidence_iff S.G S.tip G_int v₀ v₁ u)
          (spliceTwo_surj_incidence S.G S.tip hq_ne G_int v₀ v₁ u)).trans
          (S.deg_gate u fun ⟨q, hq⟩ => hv ⟨q, congrArg Sum.inl hq⟩)
      | .inr v => (ncard_incidence_spliceTwo_inr S.G S.tip hq_ne G_int v₀ v₁ v).trans (hdeg_add v)
    reach_tip := spliceTwo_reach_tip S.G S.inVert S.tip G_int v₀ v₁ S.reach_tip
    card_V := spliceTwo_card_V S.card_V hcard_add
    contract := spliceTwo_contract S g h2 T_add hT_contract
    loc_in := fun v x₁ x₂ γ' h => match v with
      | .inl u => S.loc_in u x₁ x₂ (γ' ∘ oldEdge) fun q hq => h q (congrArg Sum.inl hq)
      | .inr _ => rfl
    loc_edge := spliceTwo_loc_edge S hq_ne G_int v₀ v₁ T_add hT_loc }

/-- Step for a general `2`-qubit gate in degree `d = 4` (adds `Unit` vertex and `Bool ⊕ Empty`
edges). -/
noncomputable def openStateTwoDegFour {W : Type} [Fintype W] [DecidableEq W]
    {M : Matrix (W → Bool) (W → Bool) ℂ} {s : ℕ} (S : OpenState 4 W M s)
    (g : ActiveGate W) (h2 : g.arity.val = 2) :
    OpenState 4 W ((placeAct g : Matrix _ _ ℂ) * M) (s + 1) :=
  let i₀ : Fin g.arity.val := ⟨0, by omega⟩
  let q₀ : W := g.wires i₀
  let q₁ : W := g.wires ⟨1, by omega⟩
  S.spliceTwo g h2 Unit Empty { src := Empty.elim, tgt := Empty.elim } (fun e => Empty.elim e)
    () () (by simp)
    (fun ⟨⟩ => by
      have hemp : ({ src := Empty.elim, tgt := Empty.elim } : Multigraph Unit Empty).incidenceSet ()
          = ∅ := by ext e; exact Empty.elim e
      rw [hemp, ncard_empty]; rfl)
    (fun _ b₀ b₁ a₀ a₁ _ =>
      ∑ z₀ : Bool, ∑ z₁ : Bool,
        (g.gate : Matrix (Fin g.arity.val → Bool) (Fin g.arity.val → Bool) ℂ)
          (fun i => if i = i₀ then a₀ else a₁)
          (fun i => if i = i₀ then z₀ else z₁) *
        S.tipMat q₀ z₀ b₀ * S.tipMat q₁ z₁ b₁)
    (fun _ _ _ _ => by simp only [Fintype.sum_unique, Fintype.prod_unique]; rfl)
    (fun ⟨⟩ _ _ _ _ _ _ _ _ _ _ h0 h1 _ => by
      obtain ⟨rfl, rfl⟩ := h0 rfl
      obtain ⟨rfl, rfl⟩ := h1 rfl
      rfl)

private theorem openStateTwoDegThree_deg (b : Bool) :
    (if b = false then 2 else 0) + (if b = true then 2 else 0) +
      (({ src := fun _ => false, tgt := fun _ => true } : Multigraph Bool Unit).incidenceSet
        b).ncard = 3 := by
  have hset :
      ({ src := fun _ => false, tgt := fun _ => true } : Multigraph Bool Unit).incidenceSet b =
        {()} := by
    ext ⟨⟩; cases b <;> simp [Multigraph.mem_incidenceSet]
  cases b <;> simp [hset]

private theorem openStateTwoDegThree_contract {W : Type} [Fintype W] [DecidableEq W]
    {M : Matrix (W → Bool) (W → Bool) ℂ} {s : ℕ} (S : OpenState 3 W M s)
    (g : ActiveGate W) (h2 : g.arity.val = 2) (hbond : HasBondRankTwo (h2 ▸ g.gate))
    (b₀ b₁ a₀ a₁ : Bool) :
    let q₀ : W := g.wires ⟨0, by omega⟩
    let q₁ : W := g.wires ⟨1, by omega⟩
    let L_ten : Bool → Bool → Bool → ℂ := Classical.choose hbond
    let R_ten : Bool → Bool → Bool → ℂ := Classical.choose (Classical.choose_spec hbond)
    (∑ β : Unit → Bool, ∏ v : Bool, (match v with
      | false => ∑ z₀ : Bool, L_ten z₀ a₀ (β ()) * S.tipMat q₀ z₀ b₀
      | true => ∑ z₁ : Bool, R_ten z₁ a₁ (β ()) * S.tipMat q₁ z₁ b₁)) =
      ∑ z₀ : Bool, ∑ z₁ : Bool,
        (g.gate : Matrix (Fin g.arity.val → Bool) (Fin g.arity.val → Bool) ℂ)
          (fun i => if i = (⟨0, by omega⟩ : Fin g.arity.val) then a₀ else a₁)
          (fun i => if i = (⟨0, by omega⟩ : Fin g.arity.val) then z₀ else z₁) *
        S.tipMat (g.wires ⟨0, by omega⟩) z₀ b₀ * S.tipMat (g.wires ⟨1, by omega⟩) z₁ b₁ := by
  intro q₀ q₁ L_ten R_ten
  have hg_eq (z₀ z₁ : Bool) :
      (g.gate : Matrix (Fin g.arity.val → Bool) (Fin g.arity.val → Bool) ℂ)
        (fun i => if i = ⟨0, by omega⟩ then a₀ else a₁)
        (fun i => if i = ⟨0, by omega⟩ then z₀ else z₁) =
        ∑ b : Bool, L_ten z₀ a₀ b * R_ten z₁ a₁ b := by
    rcases g with ⟨⟨_, _⟩, _, _⟩
    dsimp only at h2 hbond ⊢
    subst h2
    exact Classical.choose_spec (Classical.choose_spec hbond) _ _
  simp only [Fintype.prod_bool]
  refine (Fintype.sum_equiv (Equiv.funUnique Unit Bool) _ (fun b =>
    (∑ z₀ : Bool, L_ten z₀ a₀ b * S.tipMat q₀ z₀ b₀) *
      ∑ z₁ : Bool, R_ten z₁ a₁ b * S.tipMat q₁ z₁ b₁) fun _ => mul_comm _ _).trans ?_
  sum_ring [hg_eq, q₀, q₁]

private theorem openStateTwoDegThree_loc {W : Type} [Fintype W] [DecidableEq W]
    {M : Matrix (W → Bool) (W → Bool) ℂ} {s : ℕ} (S : OpenState 3 W M s)
    (q₀ q₁ : W) (L_ten R_ten : Bool → Bool → Bool → ℂ)
    (v : Bool) (b₀ b₀' b₁ b₁' a₀ a₀' a₁ a₁' : Bool) (β β' : Unit → Bool) :
    (v = false → b₀ = b₀' ∧ a₀ = a₀') → (v = true → b₁ = b₁' ∧ a₁ = a₁') →
    Set.EqOn β β'
      (({ src := fun _ => false, tgt := fun _ => true } : Multigraph Bool Unit).incidenceSet v) →
    (match v with
      | false => ∑ z₀ : Bool, L_ten z₀ a₀ (β ()) * S.tipMat q₀ z₀ b₀
      | true => ∑ z₁ : Bool, R_ten z₁ a₁ (β ()) * S.tipMat q₁ z₁ b₁) =
    (match v with
      | false => ∑ z₀ : Bool, L_ten z₀ a₀' (β' ()) * S.tipMat q₀ z₀ b₀'
      | true => ∑ z₁ : Bool, R_ten z₁ a₁' (β' ()) * S.tipMat q₁ z₁ b₁') := by
  intro h0 h1 hβ
  cases v
  · obtain ⟨rfl, rfl⟩ := h0 rfl
    rw [hβ (Or.inl rfl)]
  · obtain ⟨rfl, rfl⟩ := h1 rfl
    rw [hβ (Or.inr rfl)]

/-- Step for a bond-rank-two `2`-qubit gate in degree `d = 3` (adds `Bool` vertices and
`Bool ⊕ Unit` edges). -/
noncomputable def openStateTwoDegThree {W : Type} [Fintype W] [DecidableEq W]
    {M : Matrix (W → Bool) (W → Bool) ℂ} {s : ℕ} (S : OpenState 3 W M s)
    (g : ActiveGate W) (h2 : g.arity.val = 2) (hbond : HasBondRankTwo (h2 ▸ g.gate)) :
    OpenState 3 W ((placeAct g : Matrix _ _ ℂ) * M) (s + 1) :=
  let q₀ : W := g.wires ⟨0, by omega⟩
  let q₁ : W := g.wires ⟨1, by omega⟩
  let L_ten : Bool → Bool → Bool → ℂ := Classical.choose hbond
  let R_ten : Bool → Bool → Bool → ℂ := Classical.choose (Classical.choose_spec hbond)
  let G_int : Multigraph Bool Unit := { src := fun _ => false, tgt := fun _ => true }
  S.spliceTwo g h2 Bool Unit G_int (fun _ => Bool.false_ne_true) false true (by simp)
    openStateTwoDegThree_deg
    (fun v b₀ b₁ a₀ a₁ β => match v with
      | false => ∑ z₀ : Bool, L_ten z₀ a₀ (β ()) * S.tipMat q₀ z₀ b₀
      | true => ∑ z₁ : Bool, R_ten z₁ a₁ (β ()) * S.tipMat q₁ z₁ b₁)
    (openStateTwoDegThree_contract S g h2 hbond)
    (openStateTwoDegThree_loc S q₀ q₁ L_ten R_ten)


end Cslib.Circuits.Frontier
