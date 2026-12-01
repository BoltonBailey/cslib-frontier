/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.AffineDisperser4n.Deletion
import CslibFrontier.Tactic.LRATTauto

/-!
# Normal form and Cases 1–5a of Lemma 4.2 for `4n - 9d` gate elimination

Every valid state `S` for a `d`-affine disperser with `d < S.a` either admits a step strictly
reducing `m + s` with `ΔW ≤ 9 Δa` (via deletions, moving an affine gate into the affine system,
or eliminating a degenerate pair, shared child, pair in an equation, or AND gate reading a paired
parameter), or else satisfies `State.Normal`:

* no movable affine gate (`¬ S.Movable`);
* no deletion `(D1)`–`(D4)` (`¬ S.DeletionAvailable`);
* every paired parameter has degree `1` (`¬ S.DegeneratePair`);
* partners share no child (`¬ S.PartnersShareChild`);
* no paired parameter occurs in the affine system (`¬ S.PairInSystem`);
* no non-affine gate reads a paired parameter alongside another parameter (`¬ S.AndOnPair`).

## Main definitions

* `Cslib.Circuits.Boolean.AffineDisperser4n.State.Movable`: an affine gate reading no gates.
* `Cslib.Circuits.Boolean.AffineDisperser4n.State.freshEqn`: a fresh equation name.
* `Cslib.Circuits.Boolean.AffineDisperser4n.State.DegeneratePair`: Case 2.
* `Cslib.Circuits.Boolean.AffineDisperser4n.State.PartnersShareChild`: Case 3.
* `Cslib.Circuits.Boolean.AffineDisperser4n.State.PairInSystem`: Case 4.
* `Cslib.Circuits.Boolean.AffineDisperser4n.State.AndOnPair`: Case 5a.
* `Cslib.Circuits.Boolean.AffineDisperser4n.State.Normal`: normal form of a state.

## Main results

* `Cslib.Circuits.Boolean.AffineDisperser4n.State.Valid.preparation_moveAffine`: moving an
  affine gate is a preparatory operation reducing `gates.card`.
* `Cslib.Circuits.Boolean.AffineDisperser4n.State.Valid.child_partner_ne_of_reads`,
  `Cslib.Circuits.Boolean.AffineDisperser4n.State.Valid.andOnPair_child_ne`: side conditions of
  Case 5a (a child of a partner is not the gate `G`, and a child of `q.partner w` is not the
  reader `K` when `K` is a child of `pr.partner p`).
* `Cslib.Circuits.Boolean.AffineDisperser4n.State.Valid.step_or_normal`: Cases 1–5a either yield
  a valid step with `ΔW ≤ 9 Δa` or prove `S.Normal`.

## References

* [O. S. Mishra and R. Santhanam, *An Explicit 4n - O(log n) Size Lower Bound against General
  Boolean Circuits*][MishraSanthanam2027] (submission PDF inaccessible with HTTP 1042; cited
  labels follow issue `#4322` and are unverified against the manuscript)
-/

public section

namespace Cslib.Circuits.Boolean.AffineDisperser4n

open Finset Cslib.BitString SemiCircuit AffineDisperserCore

namespace State

open AffineDisperserCore.State

variable {n : ℕ}

/-! ### Helper lemmas on pairs -/

private theorem bias_eq_of_mem {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {pr pr' : ZeroPair} (hpr : pr ∈ S.pairs) {p : ℕ} (hp : pr.Contains p) (hpr' : pr' ∈ S.pairs)
    (hp' : pr'.Contains p) : pr.bias p = pr'.bias p := by
  rw [hS.pair_unique hpr hpr' hp hp']

private theorem bias_partner_eq_of_mem {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {pr pr' : ZeroPair} (hpr : pr ∈ S.pairs) {p : ℕ} (hp : pr.Contains p) (hpr' : pr' ∈ S.pairs)
    (hr' : pr'.Contains (pr.partner p)) : pr.partnerBias p = pr'.bias (pr.partner p) := by
  rw [hS.pair_unique hpr' hpr hr' (pr.contains_partner hp)]
  exact (ZeroPair.bias_partner (hS.pair_mem pr hpr).2.2 hp).symm

/-! ### Moving affine gates -/

/-- Whether `S` has an affine gate reading no gates, ready to be moved into the affine system. -/
@[expose] def Movable (S : State n) : Prop :=
  ∃ J ∈ S.gates, IsAffineOp (S.gate J).op ∧ ∀ i, (S.gate J).Reads i → i ∉ S.gates

/-- An equation identifier guaranteed not to belong to `S.eqns`. -/
@[expose] def freshEqn (S : State n) : ℕ :=
  if h : S.eqns.Nonempty then S.eqns.max' h + 1 else 0

/-- `S.freshEqn` is not an equation of `S`. -/
theorem freshEqn_notMem (S : State n) : S.freshEqn ∉ S.eqns := by
  unfold freshEqn
  split_ifs with h <;> intro hm
  · exact Nat.lt_irrefl _ ((Nat.lt_succ_self _).trans_le (Finset.le_max' S.eqns _ hm))
  · exact h ⟨_, hm⟩

/-- Moving an affine gate reading no gates is a preparatory operation reducing `gates.card`. -/
theorem Valid.preparation_moveAffine {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {J : ℕ} (hJ : J ∈ S.gates) (haff : IsAffineOp (S.gate J).op)
    (hin : ∀ i, (S.gate J).Reads i → i ∉ S.gates) :
    let S' := S.moveAffine J S.freshEqn
    Preparation f S S' ∧ S'.gates.card < S.gates.card := by
  have hm : S.MoveOK J S.freshEqn := ⟨hJ, freshEqn_notMem S, haff, hin⟩
  intro S'
  have hs : S'.s = S.s := moveAffine_size hm
  have h := W_add_le (S := S) (S' := S') (N := S.params) le_rfl le_rfl (fun _ => 0) (fun _ => 0)
    fun u hu => by
      unfold wt
      rw [unpaired_congr (moveAffine_params S J _) (moveAffine_pairs S J _)]
      split_ifs
      exacts [Nat.add_le_add_right (weight_mono (moveAffine_deg_le hS hm hu)) 0, le_rfl]
  have hcard : S'.gates.card + 1 = S.gates.card := moveAffine_gates_card hm
  rw [hs, show S'.q = S.q from rfl] at h
  exact ⟨⟨hS.moveAffine hm, rfl, hs, rfl, by omega⟩, by omega⟩

/-! ### Case 2: Degenerate paired parameter -/

/-- A paired parameter whose degree is `0` or at least `2` (Case 2). -/
@[expose] def DegeneratePair (S : State n) : Prop :=
  ∃ p, S.Paired p ∧ (S.deg p = 0 ∨ 2 ≤ S.deg p)

/-- When no paired parameter is degenerate, every paired parameter has degree `1`. -/
theorem Paired.deg_eq_one {S : State n} (hndeg : ¬ S.DegeneratePair) {p : ℕ}
    (hp : S.Paired p) : S.deg p = 1 := by
  by_contra h
  exact hndeg ⟨p, hp, by omega⟩

private theorem Paired.children_eq_singleton {S : State n} (hndeg : ¬ S.DegeneratePair)
    {p : ℕ} (hp : S.Paired p) {H : ℕ ⊕ ℕ} (hH : H ∈ S.children p) : S.children p = {H} :=
  AffineDisperserCore.State.children_eq_singleton (Paired.deg_eq_one hndeg hp).le hH

private theorem step_of_reduction_wt_le {S S₂ : State n} {f : BooleanFunction n}
    (hS : S.Valid f) {F : Finset ℕ} {D T : List (ℕ ⊕ ℕ)}
    (hred : Reduction f S S₂ F D T) {p : ℕ} (hp_wt : S₂.wt p = 0)
    (gain : ℕ → ℕ) {G : ℕ}
    (hpt : ∀ u ∈ S.params \ F, u ≠ p → S₂.wt u ≤ S.wt u + gain u)
    (hgain : ∑ u ∈ S.params \ F, gain u ≤ G)
    (hF : F.card ≤ (S.pairsMeeting F).card + 2) (hne : 0 < F.card + D.length)
    (hW : 9 * F.card + G ≤ D.length + 12 * (S.pairsMeeting F).card + ∑ u ∈ F, S.wt u) :
    Step f S S₂ := by
  refine hred.step hS hF hne ?_
  have hW_le := hred.W_le (fun _ => 0) gain fun u hu => by
    by_cases hup : u = p
    · subst hup; rw [hp_wt]; exact Nat.zero_le _
    · exact hpt u hu hup
  simp only [Finset.sum_const_zero] at hW_le
  rw [config_ca]
  omega

/-- A reduction freeing one paired parameter `x` with partner `y` meets one pair and satisfies
`W' + |D| + 3 ≤ W + wt' y`. -/
private theorem Reduction.W_le_of_isPartner {S S' : State n} {f : BooleanFunction n} {x y : ℕ}
    {D T : List (ℕ ⊕ ℕ)} (h : Reduction f S S' {x} D T) (hS : S.Valid f)
    (hxy : S.IsPartner x y) :
    (S.pairsMeeting {x}).card = 1 ∧ S'.W + D.length + 3 ≤ S.W + S'.wt y := by
  have hk : (S.pairsMeeting {x}).card = 1 := by
    rw [hS.card_pairsMeeting_singleton x, ite_eq_left hxy.paired]
  have hW := h.W_le (fun _ => 0) (fun u => if u = y then S'.wt y else 0) fun u hu => by
    split_ifs with huy
    · subst huy; omega
    · exact Nat.add_le_add_right (Reduction.wt_le h hS fun x' hx' hxu =>
        huy (hS.isPartner_unique (Finset.mem_singleton.1 hx' ▸ hxu) hxy)) 0
  have hsum : ∑ u ∈ S.params \ {x}, (if u = y then S'.wt y else 0) ≤ S'.wt y := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> simp
  simp only [Finset.sum_const_zero, hk] at hW
  exact ⟨hk, by omega⟩

/-- A reduction freeing one paired parameter `x` is a valid step once the new weight of its
partner `y` is at most `|D| + 3`. -/
private theorem Reduction.step_of_isPartner {S S' : State n} {f : BooleanFunction n} {x y : ℕ}
    {D T : List (ℕ ⊕ ℕ)} (h : Reduction f S S' {x} D T) (hS : S.Valid f)
    (hxy : S.IsPartner x y) (hy : S'.wt y ≤ D.length + 3) : Step f S S' := by
  obtain ⟨hk, hW⟩ := Reduction.W_le_of_isPartner h hS hxy
  refine h.step hS (by rw [Finset.card_singleton, hk]; omega) (by simp) ?_
  rw [Finset.card_singleton, hk, config_ca]
  omega

private theorem partner_properties {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {pr : ZeroPair} (hpr : pr ∈ S.pairs) {p : ℕ} (hprp : pr.Contains p) :
    pr.partner p ≠ p ∧ pr.Contains (pr.partner p) ∧ pr.partner p ∈ S.params ∧
      S.IsPartner (pr.partner p) p :=
  have hrp := pr.partner_ne (hS.pair_mem pr hpr).2.2 hprp
  have hprr := pr.contains_partner hprp
  ⟨hrp, hprr, hS.mem_params_of_contains hpr hprr, isPartner_of_contains hpr hprr hprp hrp⟩

/-- Fixing the partner of a paired parameter `p` of degree `0` to its bias gives a valid step with
`Δa = 0` and `ΔW ≤ 0` (Case 2). -/
theorem Valid.step_degeneratePair_zero {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {pr : ZeroPair} (hpr : pr ∈ S.pairs) {p : ℕ} (hprp : pr.Contains p) (hp0 : S.deg p = 0) :
    Step f S (S.fixConst (pr.partner p) (pr.partnerBias p)) := by
  obtain ⟨-, -, hrpar, hpart⟩ := partner_properties hS hpr hprp
  have hred := Valid.reduction_fixConst hS hrpar fun pr' hpr' hcr =>
    bias_partner_eq_of_mem hS hpr hprp hpr' hcr
  have h0 := hred.wt_eq_zero_of_subset (u := p) (by simp [Finset.card_eq_zero.1 hp0]) (by simp)
  exact Reduction.step_of_isPartner hred hS hpart (by omega)

/-- Fixing a paired parameter `p` to its bias and deleting two distinct children `N₁ ≠ N₂` of `p`
gives a valid step with `Δa = 0` and `ΔW ≤ 0` (Case 2). -/
theorem Valid.step_degeneratePair_two {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {pr : ZeroPair} (hpr : pr ∈ S.pairs) {p : ℕ} (hprp : pr.Contains p) {N₁ N₂ : ℕ ⊕ ℕ}
    (hN₁ : N₁ ∈ S.children p) (hN₂ : N₂ ∈ S.children p) (hN₁₂ : N₁ ≠ N₂) :
    Step f S (((S.fixConst p (pr.bias p)).deleteConstraint N₁).deleteConstraint N₂) := by
  have hred₁ := Valid.reduction_fixConst hS (hS.mem_params_of_contains hpr hprp)
    fun pr' hpr' hcp => bias_eq_of_mem hS hpr hprp hpr' hcp
  have hred₂ := hred₁.valid.reduction_deleteConstraint
    (deletable_fixConst_child hS (S.pairsAvoid p) (pr.bias p) hN₁)
  have hred₃ := hred₂.valid.reduction_deleteConstraint <| hred₂.deletable N₂
    (by simp [hN₁₂.symm]) (deletable_fixConst_child hS (S.pairsAvoid p) (pr.bias p) hN₂)
  obtain ⟨-, hprr, -, hpart⟩ := partner_properties hS hpr hprp
  have hwt := wt_le_bound (((S.fixConst p (pr.bias p)).deleteConstraint N₁).deleteConstraint N₂)
    (pr.partner p)
  exact Reduction.step_of_isPartner ((hred₁.trans_delete hred₂).trans_delete hred₃) hS hpart.symm
    (by rw [config_weightBound] at hwt; simpa using hwt.trans (by omega))

/-- Eliminating a degenerate paired parameter gives a valid step with `Δa = 0` and `ΔW ≤ 0`. -/
theorem Valid.step_of_degeneratePair {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    (hdeg : S.DegeneratePair) : ∃ S', Step f S S' := by
  obtain ⟨p, ⟨pr, hpr, hprp⟩, hp0 | hp2⟩ := hdeg
  · exact ⟨_, Valid.step_degeneratePair_zero hS hpr hprp hp0⟩
  · obtain ⟨N₁, hN₁, N₂, hN₂, hN₁₂⟩ := Finset.one_lt_card.1 hp2
    exact ⟨_, Valid.step_degeneratePair_two hS hpr hprp hN₁ hN₂ hN₁₂⟩

/-! ### Case 3: Partners sharing a child -/

/-- Two paired partners share a child (Case 3). -/
@[expose] def PartnersShareChild (S : State n) : Prop :=
  ∃ pr ∈ S.pairs, (S.children pr.fst ∩ S.children pr.snd).Nonempty

private theorem bool_triangle_aux (f00 f01 f10 f11 α β : Bool) :
    let g := fun a b : Bool => cond a (cond b f11 f10) (cond b f01 f00)
    (∀ b, g α b = g α β) ∨ (∀ a, g a β = g α β) ∨ (∀ b, g (b ^^ !(α ^^ β)) b = g α (!β)) := by
  revert f00 f01 f10 f11 α β
  decide

private theorem bool_triangle_pair (φ : Bool → Bool → Bool) (α β : Bool) :
    (∀ b, φ α b = φ α β) ∨ (∀ a, φ a β = φ α β) ∨ (∀ b, φ (b ^^ !(α ^^ β)) b = φ α (!β)) := by
  have hφ : ∀ a b, φ a b = cond a (cond b (φ true true) (φ true false))
      (cond b (φ false true) (φ false false)) := fun a b => by
    cases a <;> cases b <;> rfl
  have h := bool_triangle_aux (φ false false) (φ false true) (φ true false) (φ true true) α β
  simpa only [← hφ] using h

private theorem partnersShareChild_reduction_restrict {S : State n} {f : BooleanFunction n}
    (hS : S.Valid f) {pr : ZeroPair} (hpr : pr ∈ S.pairs)
    (hp_par : pr.fst ∈ S.params) (hr_par : pr.snd ∈ S.params) (hpr_ne : pr.fst ≠ pr.snd)
    (hsub : S.children pr.fst ⊆ S.children pr.snd) :
    Reduction f S (S.restrict pr.fst ⟨.node pr.snd, !(pr.fstBias ^^ pr.sndBias)⟩
      (S.pairsAvoid pr.fst)) {pr.fst} [] [] := by
  refine Valid.reduction_restrict hS hp_par
    (fun y hy => by cases hy; exact ⟨hr_par, hpr_ne.symm, hsub⟩) fun pr₁ hpr₁ hc val => ?_
  rw [hS.pair_unique hpr₁ hpr hc (Or.inl rfl), ZeroPair.holds_iff_and_eq_false,
    Function.update_self, Function.update_of_ne hpr_ne.symm]
  dsimp only [Lit.eval, Arg.eval_node]
  generalize val pr.snd = b
  cases pr.fstBias <;> cases pr.sndBias <;> cases b <;> decide

private theorem step_of_partnersShareChild_fix {S : State n} {f : BooleanFunction n}
    (hS : S.Valid f) {pr : ZeroPair} (hpr : pr ∈ S.pairs) {p r G : ℕ} {b c : Bool}
    (hcp : pr.Contains p) (hcr : pr.Contains r) (hpr_ne : p ≠ r) (hb : pr.bias p = b)
    (hG : G ∈ S.gates) (hcrG : S.children r = {.inl G})
    (hconst : ∀ val, (S.gate G).eval (Function.update val p b) = c) :
    Step f S ((S.fixConst p b).deleteGate G (Lit.const c)) := by
  have hp_par : p ∈ S.params := hS.mem_params_of_contains hpr hcp
  have hred₁ := Valid.reduction_fixConst hS hp_par fun pr' hpr' hc =>
    hb ▸ bias_eq_of_mem hS hpr hcp hpr' hc
  have hred := hred₁.trans_delete <| hred₁.valid.reduction_deleteConst hG fun val _ _ => by
    rw [fixConst_gate, Gate.eval_subst_const]
    exact hconst val
  exact Reduction.step_of_isPartner hred hS (isPartner_of_contains hpr hcp hcr hpr_ne)
    ((hred.wt_eq_zero_of_subset (by simp [hcrG]) nofun).trans_le (Nat.zero_le _))

private theorem eq_of_eq_false_true {g : Bool → Bool} (h : g false = g true) (a b : Bool) :
    g a = g b := by
  cases a <;> cases b <;> simp [h]

/-- The successor state of Case 3 for paired partners `pr.fst` and `pr.snd` sharing the child `H`.
For a gate `H = .inl G`, `φ` is the operation of `G` as a function of the values of `pr.fst` and
`pr.snd`. If `φ` does not depend on its second argument when the first is `pr.fstBias`, then
`pr.fst` is fixed to `pr.fstBias`; symmetrically for `pr.snd`. Otherwise `pr.fst` is restricted to
the literal of `pr.snd` that satisfies the pair, on which `G` is constant. In each case the now
constant gate `G` is deleted. For an equation `H = .inr e`, `pr.fst` is restricted to that literal
and `e` is deleted. -/
@[expose] def partnersShareChildStep (S : State n) (pr : ZeroPair) : ℕ ⊕ ℕ → State n
  | .inl G =>
    let φ : Bool → Bool → Bool := fun a b => (S.gate G).op
      (if (S.gate G).left = .node pr.fst then a else b)
      (if (S.gate G).right = .node pr.fst then a else b)
    if φ pr.fstBias false = φ pr.fstBias true then
      (S.fixConst pr.fst pr.fstBias).deleteGate G (Lit.const (φ pr.fstBias pr.sndBias))
    else if φ false pr.sndBias = φ true pr.sndBias then
      (S.fixConst pr.snd pr.sndBias).deleteGate G (Lit.const (φ pr.fstBias pr.sndBias))
    else
      (S.restrict pr.fst ⟨.node pr.snd, !(pr.fstBias ^^ pr.sndBias)⟩
        (S.pairsAvoid pr.fst)).deleteGate G (Lit.const (φ pr.fstBias (!pr.sndBias)))
  | .inr e =>
    (S.restrict pr.fst ⟨.node pr.snd, !(pr.fstBias ^^ pr.sndBias)⟩
      (S.pairsAvoid pr.fst)).deleteConstraint (.inr e)

private theorem step_partnersShareChild_inr {S : State n} {f : BooleanFunction n}
    (hS : S.Valid f) (hD3 : ∀ e ∈ S.eqns, 2 < (S.eqn e).terms.card) {pr : ZeroPair}
    (hpr : pr ∈ S.pairs) (hpr_ne : pr.fst ≠ pr.snd) {e : ℕ} (he : e ∈ S.eqns)
    (hep : pr.fst ∈ (S.eqn e).terms) (her : pr.snd ∈ (S.eqn e).terms)
    (hcpH : S.children pr.fst = {.inr e}) (hcrH : S.children pr.snd = {.inr e})
    (hred₁ : Reduction f S (S.restrict pr.fst ⟨.node pr.snd, !(pr.fstBias ^^ pr.sndBias)⟩
      (S.pairsAvoid pr.fst)) {pr.fst} [] []) :
    Step f S (S.partnersShareChildStep pr (.inr e)) := by
  let γ : Bool := !(pr.fstBias ^^ pr.sndBias)
  let ℓ : Lit := ⟨.node pr.snd, γ⟩
  let S₁ := S.restrict pr.fst ℓ (S.pairsAvoid pr.fst)
  have hsub : (S.eqn e).subst pr.fst ℓ =
      { terms := symmDiff ((S.eqn e).terms.erase pr.fst) {pr.snd},
        rhs := (S.eqn e).rhs ^^ γ } := ite_eq_left hep
  have hterms : (S₁.eqn e).terms = ((S.eqn e).terms.erase pr.fst).erase pr.snd := by
    rw [show (S₁.eqn e).terms = ((S.eqn e).subst pr.fst ℓ).terms from rfl, hsub]
    ext i
    by_cases hir : i = pr.snd <;>
      simp [Finset.mem_symmDiff, Finset.mem_erase, Finset.mem_singleton, hir, hpr_ne.symm, her]
  have hdel : S₁.Deletable (.inr e) := by
    refine ⟨he, ?_⟩
    rw [hterms, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpr_ne.symm, her⟩),
      Finset.card_erase_of_mem hep]
    have h3 := hS.wf.card_terms_le e he
    have := hD3 e he
    omega
  have hcr1 : S₁.children pr.snd = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun
    | .inl K, hK => by
      obtain ⟨hKm, hKr⟩ := (SemiCircuit.inl_mem_children _).1 hK
      rcases Gate.reads_of_reads_subst hKr with h | ⟨h, _⟩ <;>
      · have hm := (SemiCircuit.inl_mem_children S.toSemiCircuit).2 ⟨hKm, h⟩
        simp [hcrH, hcpH] at hm
    | .inr e', he' => by
      obtain ⟨he'm, he'r⟩ := (SemiCircuit.inr_mem_children _).1 he'
      by_cases hp : pr.fst ∈ (S.eqn e').terms
      · obtain rfl : e' = e := by
          simpa [hcpH] using (SemiCircuit.inr_mem_children S.toSemiCircuit).2 ⟨he'm, hp⟩
        exact Finset.notMem_erase pr.snd _ (hterms ▸ he'r)
      · have hsr : pr.snd ∈ (S.eqn e').terms := by
          simpa only [S₁, restrict_eqn, Equation.subst, ite_eq_right hp] using he'r
        obtain rfl : e' = e := by
          simpa [hcrH] using (SemiCircuit.inr_mem_children S.toSemiCircuit).2 ⟨he'm, hsr⟩
        exact hp hep
  have hred₂ := hred₁.valid.reduction_deleteConstraint hdel
  have hr_wt₁ : S₁.wt pr.snd = 0 := by
    by_cases hru : pr.snd ∈ S₁.unpaired
    · simp only [wt_of_mem hru, deg, hcr1, Finset.card_empty, weight_zero]
    · exact wt_of_notMem hru
  have hr_wt₂ : (S₁.deleteConstraint (.inr e)).wt pr.snd = 0 :=
    Nat.eq_zero_of_le_zero <| (Reduction.wt_le hred₂ hred₁.valid
      fun _ hx _ => absurd hx (Finset.notMem_empty _)).trans_eq hr_wt₁
  exact Reduction.step_of_isPartner (hred₁.trans_delete hred₂) hS
    (isPartner_of_contains hpr (Or.inl rfl) (Or.inr rfl) hpr_ne) (hr_wt₂.trans_le (Nat.zero_le _))

/-- Eliminating a shared child `H` of paired partners by `S.partnersShareChildStep pr H` gives a
valid step with `Δa = 0` and `ΔW ≤ -4`, provided every paired parameter has degree `1` and every
equation has more than two terms. -/
theorem Valid.step_partnersShareChild_of {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    (hD3 : ∀ e ∈ S.eqns, 2 < (S.eqn e).terms.card) (hndeg : ¬ S.DegeneratePair)
    {pr : ZeroPair} (hpr : pr ∈ S.pairs) {H : ℕ ⊕ ℕ} (hHp : H ∈ S.children pr.fst)
    (hHr : H ∈ S.children pr.snd) : Step f S (S.partnersShareChildStep pr H) := by
  have hp_par : pr.fst ∈ S.params := (hS.pair_mem pr hpr).1
  have hr_par : pr.snd ∈ S.params := (hS.pair_mem pr hpr).2.1
  have hpr_ne : pr.fst ≠ pr.snd := (hS.pair_mem pr hpr).2.2
  have hcpH : S.children pr.fst = {H} :=
    Paired.children_eq_singleton hndeg ⟨pr, hpr, Or.inl rfl⟩ hHp
  have hcrH : S.children pr.snd = {H} :=
    Paired.children_eq_singleton hndeg ⟨pr, hpr, Or.inr rfl⟩ hHr
  have hred₁ := partnersShareChild_reduction_restrict hS hpr hp_par hr_par hpr_ne
    (by rw [hcpH, hcrH])
  rcases H with G | e
  · obtain ⟨hG, hGp⟩ := (SemiCircuit.inl_mem_children _).1 hHp
    obtain ⟨_, hGr⟩ := (SemiCircuit.inl_mem_children _).1 hHr
    set φ : Bool → Bool → Bool := fun a b => (S.gate G).op
      (if (S.gate G).left = .node pr.fst then a else b)
      (if (S.gate G).right = .node pr.fst then a else b) with hφdef
    have hφ : ∀ val : ℕ → Bool, (S.gate G).eval val = φ (val pr.fst) (val pr.snd) := fun val => by
      rcases Gate.args_of_reads hpr_ne hGp hGr with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
        simp [hφdef, Gate.eval, hl, hr, hpr_ne.symm]
    change Step f S (if φ pr.fstBias false = φ pr.fstBias true then
        (S.fixConst pr.fst pr.fstBias).deleteGate G (Lit.const (φ pr.fstBias pr.sndBias))
      else if φ false pr.sndBias = φ true pr.sndBias then
        (S.fixConst pr.snd pr.sndBias).deleteGate G (Lit.const (φ pr.fstBias pr.sndBias))
      else
        (S.restrict pr.fst ⟨.node pr.snd, !(pr.fstBias ^^ pr.sndBias)⟩
          (S.pairsAvoid pr.fst)).deleteGate G (Lit.const (φ pr.fstBias (!pr.sndBias))))
    split_ifs with h1 h2
    · refine step_of_partnersShareChild_fix hS hpr (Or.inl rfl) (Or.inr rfl) hpr_ne
        (by simp [ZeroPair.bias]) hG hcrH fun val => ?_
      rw [hφ, Function.update_self, Function.update_of_ne hpr_ne.symm]
      exact eq_of_eq_false_true h1 _ _
    · refine step_of_partnersShareChild_fix hS hpr (Or.inr rfl) (Or.inl rfl) hpr_ne.symm
        (by simp [ZeroPair.bias, hpr_ne]) hG hcpH fun val => ?_
      rw [hφ, Function.update_self, Function.update_of_ne hpr_ne]
      exact eq_of_eq_false_true (g := fun a => φ a pr.sndBias) h2 _ _
    · have h3 : ∀ b, φ (b ^^ !(pr.fstBias ^^ pr.sndBias)) b = φ pr.fstBias (!pr.sndBias) := by
        rcases bool_triangle_pair φ pr.fstBias pr.sndBias with h | h | h
        · exact absurd (by rw [h false, h true]) h1
        · exact absurd (by rw [h false, h true]) h2
        · exact h
      have hred₂ := hred₁.valid.reduction_deleteConst hG fun val _ _ => by
        rw [restrict_gate, Gate.eval_subst_update (by simp [hpr_ne.symm]), hφ,
          Function.update_self, Function.update_of_ne hpr_ne.symm]
        exact h3 (val pr.snd)
      have hred := hred₁.trans_delete hred₂
      exact Reduction.step_of_isPartner hred hS
        (isPartner_of_contains hpr (Or.inl rfl) (Or.inr rfl) hpr_ne)
        ((hred.wt_eq_zero_of_subset (by simp [hcrH]) nofun).trans_le (Nat.zero_le _))
  · obtain ⟨he, hep⟩ := (SemiCircuit.inr_mem_children _).1 hHp
    obtain ⟨_, her⟩ := (SemiCircuit.inr_mem_children _).1 hHr
    exact step_partnersShareChild_inr hS hD3 hpr hpr_ne he hep her hcpH hcrH hred₁

/-- Eliminating a shared child of paired partners gives a valid step with `Δa = 0` and
`ΔW ≤ -4`. -/
theorem Valid.step_of_partnersShareChild {S : State n} {f : BooleanFunction n}
    (hS : S.Valid f) (hndel : ¬ S.DeletionAvailable) (hndeg : ¬ S.DegeneratePair)
    (hsh : S.PartnersShareChild) : ∃ S', Step f S S' := by
  obtain ⟨pr, hpr, H, hH⟩ := hsh
  exact ⟨_, Valid.step_partnersShareChild_of hS
    (fun e he => Nat.lt_of_not_ge fun hle => hndel (Or.inr (Or.inr (Or.inl ⟨e, he, hle⟩))))
    hndeg hpr (Finset.mem_inter.1 hH).1 (Finset.mem_inter.1 hH).2⟩

/-! ### Case 4: Paired parameter in an affine equation -/

/-- A paired parameter occurring in an affine equation (Case 4). -/
@[expose] def PairInSystem (S : State n) : Prop :=
  ∃ p, S.Paired p ∧ ∃ e ∈ S.eqns, p ∈ (S.eqn e).terms

/-- Fixing a parameter to a constant makes the output read no new name. -/
private theorem out_reads_of_fixConst {S : State n} {w : ℕ} {b : Bool} {t : ℕ}
    (h : (S.fixConst w b).out.Reads t) : S.out.Reads t :=
  (Lit.reads_of_reads_subst (show (S.out.subst w (Lit.const b)).Reads t from h)).elim id
    fun h => by simp [Lit.Reads, Lit.const] at h

/-- After deleting a deletable constraint `N`, the output reads only names that it read before or
that `N` reads. -/
private theorem out_reads_of_deleteConstraint {S : State n} {N : ℕ ⊕ ℕ} (hN : S.Deletable N)
    {t : ℕ} (h : (S.deleteConstraint N).out.Reads t) : S.out.Reads t ∨ N ∈ S.children t := by
  rcases N with J | e
  · exact (Lit.reads_of_reads_subst (show (S.out.subst J (S.gate J).lit).Reads t from h)).imp_right
      fun h => (SemiCircuit.inl_mem_children _).2 ⟨hN.1, Gate.reads_of_lit_reads h.2⟩
  · dsimp only [deleteConstraint] at h
    split_ifs at h with hA hR
    · refine (Lit.reads_of_reads_subst h).imp_right fun h => ?_
      cases h.2
      exact (SemiCircuit.inr_mem_children _).2
        ⟨hN.1, Finset.mem_of_mem_erase (Finset.min'_mem _ hR)⟩
    · exact (Lit.reads_of_reads_subst h).imp_right fun h => by simp [Lit.Reads, Lit.const] at h
    · exact Or.inl h


private theorem partnersShareChild_of_mem_children {n} {S : State n}
    {pr : ZeroPair} (hpr : pr ∈ S.pairs) {p r : ℕ} (hprp : pr.Contains p) (hprr : pr.Contains r)
    (hrp : r ≠ p) {H : ℕ ⊕ ℕ} (hHp : H ∈ S.children p) (hHr : H ∈ S.children r) :
    S.PartnersShareChild :=
  ⟨pr, hpr, H, Finset.mem_inter.2 <| by
    rcases hprp with h1 | h1 <;> rcases hprr with h2 | h2 <;>
      first | exact absurd (h1.symm.trans h2) hrp.symm | (rw [h1, h2]; exact ⟨‹_›, ‹_›⟩)⟩

private theorem child_ne_of_partner_share_child {n} {S : State n} (hnsh : ¬ S.PartnersShareChild)
    {pr : ZeroPair} (hpr : pr ∈ S.pairs) {p r : ℕ} (hprp : pr.Contains p) (hprr : pr.Contains r)
    (hrp : r ≠ p) {H Hr : ℕ ⊕ ℕ} (hp_ch : S.children p = {H}) (hHr : Hr ∈ S.children r) :
    Hr ≠ H := fun heq => by
  exact hnsh (partnersShareChild_of_mem_children hpr hprp hprr hrp (by simp [hp_ch, heq]) hHr)

/-- Case 4, concretely and without a disperser hypothesis. Let `p` be a paired parameter occurring
in the equation `e` and not read by the output, and `Hr` a child of its partner. Fixing the partner
to its pair bias and deleting `Hr` gives `S₂`, in which `p` is unpaired with children among
`{.inr e}`. If `p` has degree `0` in `S₂`, then `S₂` is a step; otherwise unit-deleting `p` with
any auxiliary variable `Q` affine in parameters containing `p` is a step. -/
theorem Valid.step_pairInSystem_of {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    (hndeg : ¬ S.DegeneratePair) (hnsh : ¬ S.PartnersShareChild) {pr : ZeroPair}
    (hpr : pr ∈ S.pairs) {p e : ℕ} (hprp : pr.Contains p) (he : e ∈ S.eqns)
    (hpe : p ∈ (S.eqn e).terms) (hout : ¬ S.out.Reads p) {Hr : ℕ ⊕ ℕ}
    (hHr : Hr ∈ S.children (pr.partner p)) :
    let S₂ := (S.fixConst (pr.partner p) (pr.partnerBias p)).deleteConstraint Hr
    S₂.Valid f ∧ p ∈ S₂.unpaired ∧ S₂.children p ⊆ {.inr e} ∧ (S₂.deg p = 0 → Step f S S₂) ∧
      (S₂.deg p ≠ 0 → ∀ Q c T, Q ∈ S₂.aux → S₂.AffineIn Q c T → p ∈ T →
        Step f S ((S₂.swap p Q c T).dropEqn e p)) := by
  intro S₂
  obtain ⟨hrp, hprr, hrpar, hpart⟩ := partner_properties hS hpr hprp
  have hp_ch : S.children p = {.inr e} := Paired.children_eq_singleton hndeg ⟨pr, hpr, hprp⟩
    ((SemiCircuit.inr_mem_children _).2 ⟨he, hpe⟩)
  have hHr_ne : Hr ≠ .inr e := child_ne_of_partner_share_child hnsh hpr hprp hprr hrp hp_ch hHr
  have hred₁ := Valid.reduction_fixConst hS hrpar fun pr' hpr' hcr =>
    bias_partner_eq_of_mem hS hpr hprp hpr' hcr
  have hdel : (S.fixConst (pr.partner p) (pr.partnerBias p)).Deletable Hr :=
    deletable_fixConst_child hS (S.pairsAvoid (pr.partner p)) (pr.partnerBias p) hHr
  have hred : Reduction f S S₂ {pr.partner p} [Hr] [Hr] :=
    hred₁.trans_delete (hred₁.valid.reduction_deleteConstraint hdel)
  have hp_unp₂ : p ∈ S₂.unpaired := (hred.mem_unpaired_iff hS).2
    ⟨hS.mem_params_of_contains hpr hprp, by simpa using hrp.symm,
      Or.inr ⟨_, Finset.mem_singleton_self _, hpart⟩⟩
  have hchp₂ : S₂.children p ⊆ {.inr e} :=
    (hred.children_subset (mem_unpaired.1 hp_unp₂).1 (by simpa [hp_ch] using hHr_ne)).trans
      (hp_ch ▸ Finset.sdiff_subset)
  have hout₂ : ¬ S₂.out.Reads p := fun h => by
    rcases out_reads_of_deleteConstraint hdel h with h | h
    · exact hout (out_reads_of_fixConst h)
    · rw [fixConst_children S _ hrp.symm, hp_ch, Finset.mem_singleton] at h
      exact hHr_ne h
  refine ⟨hred.valid, hp_unp₂, hchp₂, fun h0 => ?_, fun h0 Q c T hQ haff hpT => ?_⟩
  · exact Reduction.step_of_isPartner hred hS hpart
      (by rw [wt_of_mem hp_unp₂, h0, config_weight, weight_zero]; omega)
  · obtain ⟨hS₃, hm₃, hs₃, -, ha₃, hW₃⟩ := Valid.unitDelete hred.valid hp_unp₂
      ((Finset.card_pos.1 (Nat.pos_of_ne_zero h0)).subset_singleton_iff.1 hchp₂) hout₂ hQ haff hpT
    obtain ⟨hk, hW₂⟩ := Reduction.W_le_of_isPartner hred hS hpart
    have ha_rel := hred.a_add hS
    have hm_rel := hred.m_add
    have hs_rel := hred.s_add
    have hwt_le := S₂.wt_le_bound p
    rw [config_weightBound] at hwt_le
    simp only [hk, Finset.card_singleton, List.length_singleton] at ha_rel hm_rel hs_rel hW₂
    have ha_eq : ((S₂.swap p Q c T).dropEqn e p).a = S.a := by omega
    exact ⟨hS₃, by omega, by omega, by omega, by rw [ha_eq]; omega⟩

/-- Eliminating a paired parameter in an equation (and unit-deleting if its partner's degree
stays `1`) gives a valid step with `Δa = 0` and `ΔW ≤ 0`. -/
theorem Valid.step_of_pairInSystem {S : State n} {f : BooleanFunction n} {d : ℕ}
    (hS : S.Valid f) (hf : IsAffineDisperser f d) (ha : d < S.a)
    (hndeg : ¬ S.DegeneratePair) (hnsh : ¬ S.PartnersShareChild)
    (hsys : S.PairInSystem) : ∃ S', Step f S S' := by
  obtain ⟨p, ⟨pr, hpr, hprp⟩, e, he, hpe⟩ := hsys
  obtain ⟨Hr, hHr⟩ := Finset.card_eq_one.1
    (Paired.deg_eq_one hndeg ⟨pr, hpr, pr.contains_partner hprp⟩)
  obtain ⟨hS₂, hp₂, hch₂, h0, h1⟩ := Valid.step_pairInSystem_of hS hndeg hnsh hpr hprp he hpe
    (Valid.not_out_reads_param hS hf ha (hS.mem_params_of_contains hpr hprp))
    (hHr ▸ Finset.mem_singleton_self Hr)
  set S₂ := (S.fixConst (pr.partner p) (pr.partnerBias p)).deleteConstraint Hr
  by_cases hd : S₂.deg p = 0
  · exact ⟨_, h0 hd⟩
  · obtain ⟨N, hN⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hd)
    obtain ⟨he₂, hpe₂⟩ := (SemiCircuit.inr_mem_children _).1
      (Finset.mem_singleton.1 (hch₂ hN) ▸ hN)
    obtain ⟨Q, hQ, c, T, haff, hpT⟩ :=
      SemiCircuit.exists_affineIn_of_mem_terms hS₂.wf (mem_unpaired.1 hp₂).1 he₂ hpe₂
    exact ⟨_, h1 hd Q c T hQ haff hpT⟩

/-! ### Case 5a: Non-affine gate reading a paired parameter and another parameter -/

/-- A non-affine gate reading a paired parameter `p` and another parameter `w ≠ p` (Case 5a). -/
@[expose] def AndOnPair (S : State n) : Prop :=
  ∃ G ∈ S.gates, ¬ IsAffineOp (S.gate G).op ∧
    ∃ p w, S.Paired p ∧ w ∈ S.params ∧ p ≠ w ∧ (S.gate G).Reads p ∧ (S.gate G).Reads w

/-- When partners share no child, a child `Hr` of the partner of the paired parameter `p` is not
a gate `G` reading `p` (the side condition `Hr ≠ .inl G` of Case 5a). -/
theorem Valid.child_partner_ne_of_reads {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    (hnsh : ¬ S.PartnersShareChild) {pr : ZeroPair} (hpr : pr ∈ S.pairs) {p : ℕ}
    (hprp : pr.Contains p) {G : ℕ} (hG : G ∈ S.gates) (hGp : (S.gate G).Reads p) {Hr : ℕ ⊕ ℕ}
    (hHr : Hr ∈ S.children (pr.partner p)) : Hr ≠ .inl G := fun he => by
  obtain ⟨hrp, hprr, -, -⟩ := partner_properties hS hpr hprp
  exact hnsh <| partnersShareChild_of_mem_children hpr hprp hprr hrp
    ((SemiCircuit.inl_mem_children _).2 ⟨hG, hGp⟩) (he ▸ hHr)

/-- A gate reading the paired parameter `p` does not read the partner of `p`, when partners share
no child. -/
private theorem ne_partner_of_reads {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    (hnsh : ¬ S.PartnersShareChild) {pr : ZeroPair} (hpr : pr ∈ S.pairs) {p w : ℕ}
    (hprp : pr.Contains p) {G : ℕ} (hG : G ∈ S.gates) (hGp : (S.gate G).Reads p)
    (hGw : (S.gate G).Reads w) : w ≠ pr.partner p := fun he =>
  Valid.child_partner_ne_of_reads hS hnsh hpr hprp hG hGp (Hr := .inl G)
    ((SemiCircuit.inl_mem_children _).2
      ⟨hG, show (S.gate G).Reads (pr.partner p) from he ▸ hGw⟩) rfl

/-- The partner of a paired parameter `w` is neither `p` nor the partner of `p`, when `w` is
neither of the two. -/
private theorem partner_ne_of_andOnPair {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {pr q : ZeroPair} (hpr : pr ∈ S.pairs) (hq : q ∈ S.pairs) {p w : ℕ} (hprp : pr.Contains p)
    (hqw : q.Contains w) (hpw : p ≠ w) (hwr : w ≠ pr.partner p) :
    q.partner w ≠ pr.partner p ∧ q.partner w ≠ p := by
  obtain ⟨hrp, hprr, -, -⟩ := partner_properties hS hpr hprp
  obtain ⟨hww', hqw', -, -⟩ := partner_properties hS hq hqw
  have hpr_part : S.IsPartner p (pr.partner p) := isPartner_of_contains hpr hprp hprr hrp.symm
  have hw_part : S.IsPartner (q.partner w) w := isPartner_of_contains hq hqw' hqw hww'
  have hq_ne : q ≠ pr := fun he => by
    subst he
    rcases hqw with h | h <;> rcases hprp with h1 | h1 <;> rcases hprr with h2 | h2 <;>
      first | exact hrp (h2.symm.trans h1) | exact hpw (h1.symm.trans h) |
        exact hwr (h.symm.trans h2)
  exact ⟨fun he => hq_ne (hS.pair_unique hq hpr
      (show q.Contains (pr.partner p) from he ▸ hqw') hprr),
    fun he => hwr (hS.isPartner_unique (he ▸ hw_part) hpr_part)⟩

/-- A gate `G` reading the parameter `p` of the pair `pr` and the parameter `w ≠ p` of the pair
`q` does not read the partner of `w`, when partners share no child: a gate reads at most two
names. -/
private theorem not_reads_partner_of_andOnPair {S : State n} {f : BooleanFunction n}
    (hS : S.Valid f) (hnsh : ¬ S.PartnersShareChild) {G : ℕ} (hG : G ∈ S.gates)
    {pr q : ZeroPair} (hpr : pr ∈ S.pairs) (hq : q ∈ S.pairs) {p w : ℕ} (hprp : pr.Contains p)
    (hqw : q.Contains w) (hpw : p ≠ w) (hGp : (S.gate G).Reads p) (hGw : (S.gate G).Reads w) :
    ¬ (S.gate G).Reads (q.partner w) := fun hr =>
  (Gate.eq_or_eq_of_reads hpw hGp hGw hr).elim
    (partner_ne_of_andOnPair hS hpr hq hprp hqw hpw
      (ne_partner_of_reads hS hnsh hpr hprp hG hGp hGw)).2
    (partner_properties hS hq hqw).1

/-- The third constraint of Case 5a. Let the gate `G` read the parameter `p` of the pair `pr` and
the parameter `w ≠ p` of the pair `q`, let the gate `K` read `G`, and let `Hw'` be a child of
`q.partner w`. When partners share no child, `Hw'` is not `G`, and it is not `K` when `K` is a
child of `pr.partner p`: a gate reads at most two names. -/
theorem Valid.andOnPair_child_ne {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    (hnsh : ¬ S.PartnersShareChild) {G : ℕ} (hG : G ∈ S.gates) {pr q : ZeroPair}
    (hpr : pr ∈ S.pairs) (hq : q ∈ S.pairs) {p w : ℕ} (hprp : pr.Contains p)
    (hqw : q.Contains w) (hpw : p ≠ w) (hGp : (S.gate G).Reads p) (hGw : (S.gate G).Reads w)
    {K : ℕ} (hKr : (S.gate K).Reads G) {Hw' : ℕ ⊕ ℕ} (hHw' : Hw' ∈ S.children (q.partner w)) :
    Hw' ≠ .inl G ∧ (.inl K ∈ S.children (pr.partner p) → Hw' ≠ .inl K) := by
  obtain ⟨-, -, hrpar, -⟩ := partner_properties hS hpr hprp
  obtain ⟨-, -, hw'par, -⟩ := partner_properties hS hq hqw
  refine ⟨fun he => not_reads_partner_of_andOnPair hS hnsh hG hpr hq hprp hqw hpw hGp hGw
    ((SemiCircuit.inl_mem_children _).1 (he ▸ hHw')).2, fun hK he => ?_⟩
  have hGne {x : ℕ} (hx : x ∈ S.params) : G ≠ x := fun h =>
    hS.wf.notMem_gates_of_mem_params hx (h ▸ hG)
  exact (Gate.eq_or_eq_of_reads (hGne hrpar) hKr ((SemiCircuit.inl_mem_children _).1 hK).2
    ((SemiCircuit.inl_mem_children _).1 (he ▸ hHw')).2).elim (fun h => hGne hw'par h.symm)
    (partner_ne_of_andOnPair hS hpr hq hprp hqw hpw
      (ne_partner_of_reads hS hnsh hpr hprp hG hGp hGw)).1

private theorem deleteGateConst_and_child {S S₁ : State n} {f : BooleanFunction n}
    {F : Finset ℕ} {G : ℕ} {c : Bool} {Hr : ℕ ⊕ ℕ} {p : ℕ}
    (hred₁ : Reduction f S S₁ F [] [])
    (hG₁ : G ∈ S₁.gates) (hconst : ∀ val, (S₁.gate G).eval val = c)
    (hdel₁ : S₁.Deletable Hr) (hHr_ne : Hr ≠ .inl G) (hcpG : S.children p = {.inl G}) :
    Reduction f S ((S₁.deleteGate G (Lit.const c)).deleteConstraint Hr) F [.inl G, Hr] [Hr] ∧
      ((S₁.deleteGate G (Lit.const c)).deleteConstraint Hr).wt p = 0 := by
  have hred₂ := hred₁.valid.reduction_deleteConst hG₁ fun val _ _ => hconst val
  have hdel₂ : (S₁.deleteGate G (Lit.const c)).Deletable Hr :=
    hred₂.deletable Hr (fun h => hHr_ne (List.mem_singleton.1 h)) hdel₁
  have hred := (hred₁.trans_delete hred₂).trans_delete
    (hred₂.valid.reduction_deleteConstraint hdel₂)
  simp only [List.nil_append] at hred
  refine ⟨hred, hred.wt_eq_zero_of_subset (by simp [hcpG]) fun N hN hpN => hHr_ne ?_⟩
  simpa [List.mem_singleton.1 hN, hcpG] using hpN

/-- The successor in Case 5a. A non-affine gate `G` reads the parameter `p` of the pair `pr` and
the parameter `w`, and becomes the constant `c` once `w = b`. Fix the partner of `p` to its
partner bias.
* When `w` is unpaired (`prw = none`) or paired in `q` with matching bias `b = q.bias w`, fix
  `w := b`, delete `G` as `Lit.const c`, and delete `Hr` (the child of `pr.partner p`).
* When `w` lies in `prw = some q` with opposite bias `b ≠ q.bias w`, also fix `q.partner w` to its
  partner bias, fix `w := b`, delete `G` as `Lit.const c`, delete the gate `K` reading `G`, and
  delete `if Hr = .inl K then Hw' else Hr` (a third distinct constraint, since a binary gate `K`
  reading `G` cannot also read both `pr.partner p` and `q.partner w`). -/
@[expose] def andOnPairStep (S : State n) (G : ℕ) (pr : ZeroPair) (p w : ℕ)
    (prw : Option ZeroPair) (b c : Bool) (Hr : ℕ ⊕ ℕ) (K : ℕ) (Hw' : ℕ ⊕ ℕ) : State n :=
  let S₁ := S.fixConst (pr.partner p) (pr.partnerBias p)
  match prw with
  | some q =>
    if b = q.bias w then
      ((S₁.fixConst w b).deleteGate G (Lit.const c)).deleteConstraint Hr
    else
      let S₂ := (S₁.fixConst (q.partner w) (q.partnerBias w)).fixConst w b
      let Hstar := if Hr = .inl K then Hw' else Hr
      ((S₂.deleteGate G (Lit.const c)).deleteConstraint (.inl K)).deleteConstraint Hstar
  | none =>
    ((S₁.fixConst w b).deleteGate G (Lit.const c)).deleteConstraint Hr

private theorem andOnPair_fix_w_reduction {S S_pre : State n} {f : BooleanFunction n}
    {F_pre : Finset ℕ} (hred_pre : Reduction f S S_pre F_pre [] [])
    {G p w : ℕ} (hG : G ∈ S_pre.gates) (hcpG : S.children p = {.inl G})
    {Hr : ℕ ⊕ ℕ} (hHr_ne : Hr ≠ .inl G) {b c : Bool}
    (hdel_Hr : S_pre.Deletable Hr) (hw_par : w ∈ S_pre.params)
    (hS_preG : ∀ val, (S_pre.gate G).eval val = (S.gate G).eval val)
    (hbc : ∀ val : ℕ → Bool, val w = b → (S.gate G).eval val = c)
    (hb_w : ∀ pr' ∈ S_pre.pairs, pr'.Contains w → b = pr'.bias w) :
    Reduction f S (((S_pre.fixConst w b).deleteGate G (Lit.const c)).deleteConstraint Hr)
      (insert w F_pre) [.inl G, Hr] [Hr] ∧
      (((S_pre.fixConst w b).deleteGate G (Lit.const c)).deleteConstraint Hr).wt p = 0 := by
  have hred_w := Valid.reduction_fixConst hred_pre.valid hw_par hb_w
  have hred_fix : Reduction f S (S_pre.fixConst w b) (insert w F_pre) [] [] := by
    simpa only [Finset.union_singleton, List.nil_append] using hred_pre.trans hred_w
  have hdel_Hr' : (S_pre.fixConst w b).Deletable Hr :=
    hred_w.deletable Hr (fun h => by cases h) hdel_Hr
  have hconst : ∀ val, ((S_pre.fixConst w b).gate G).eval val = c := fun val => by
    rw [fixConst_gate, Gate.eval_subst_update (by simp [Lit.const]), hS_preG]
    exact hbc _ (by simp [Lit.eval_const])
  exact deleteGateConst_and_child hred_fix hG hconst hdel_Hr' hHr_ne hcpG

private theorem card_pairsMeeting_pair {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {p x r : ℕ} (hpx : p ≠ x) (hxr : x ≠ r) (hpr_part : S.IsPartner p r) (hpr' : S.Paired r) :
    (S.pairsMeeting {x, r}).card = 1 + if S.Paired x then 1 else 0 := by
  rw [hS.card_pairsMeeting_insert (Finset.notMem_singleton.2 hxr) (fun y hy =>
      Finset.mem_singleton.1 hy ▸ fun h => hpx (hS.isPartner_unique_right hpr_part h)),
    hS.card_pairsMeeting_singleton r, ite_eq_left hpr']

private theorem step_andOnPair_some_eq {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {G p w : ℕ} {pr pr_w : ZeroPair} (hpr : pr ∈ S.pairs) (hprp : pr.Contains p)
    (hpr_w : pr_w ∈ S.pairs) (hpr_w_c : pr_w.Contains w)
    (hG : G ∈ S.gates) (hpw : p ≠ w) (hwr : w ≠ pr.partner p)
    (hpr_part : S.IsPartner p (pr.partner p)) (hw_part : S.IsPartner (pr_w.partner w) w)
    (hcpG : S.children p = {.inl G}) {Hr : ℕ ⊕ ℕ} (hHr_ne : Hr ≠ .inl G) {b c : Bool}
    (hb_eq : b = pr_w.bias w) (hred_r : Reduction f S (S.fixConst (pr.partner p) (pr.partnerBias p))
      {pr.partner p} [] [])
    (hdel_Hr₁ : (S.fixConst (pr.partner p) (pr.partnerBias p)).Deletable Hr)
    (hw_par₁ : w ∈ (S.fixConst (pr.partner p) (pr.partnerBias p)).params)
    (hS₁G : ∀ val, ((S.fixConst (pr.partner p) (pr.partnerBias p)).gate G).eval val =
      (S.gate G).eval val)
    (hbc : ∀ val : ℕ → Bool, val w = b → (S.gate G).eval val = c) :
    Step f S ((((S.fixConst (pr.partner p) (pr.partnerBias p)).fixConst w b).deleteGate G
      (Lit.const c)).deleteConstraint Hr) := by
  let r := pr.partner p
  let w' := pr_w.partner w
  let S₁ := S.fixConst r (pr.partnerBias p)
  have hpr' : S.Paired r := ⟨pr, hpr, pr.contains_partner hprp⟩
  have hb_w : ∀ pr' ∈ S₁.pairs, pr'.Contains w → b = pr'.bias w := fun pr' hpr' hc => by
    rw [fixConst_pairs, pairsAvoid, Finset.mem_filter] at hpr'
    exact hb_eq.trans (bias_eq_of_mem hS hpr_w hpr_w_c hpr'.1 hc)
  obtain ⟨hred, hp_wt₃⟩ :=
    andOnPair_fix_w_reduction hred_r hG hcpG hHr_ne hdel_Hr₁ hw_par₁ hS₁G hbc hb_w
  have hF_card : ({w, r} : Finset ℕ).card = 2 := Finset.card_pair hwr
  have hk : (S.pairsMeeting {w, r}).card = 2 := by
    rw [card_pairsMeeting_pair hS hpw hwr hpr_part hpr', ite_eq_left ⟨pr_w, hpr_w, hpr_w_c⟩]
  let gain : ℕ → ℕ := fun u => if u = w' then 5 else 0
  have hpt : ∀ u ∈ S.params \ {w, r}, u ≠ p →
      ((((S₁.fixConst w b).deleteGate G (Lit.const c)).deleteConstraint Hr).wt u) ≤
        S.wt u + gain u := fun u hu hup => by
    by_cases huw' : u = w'
    · subst huw'; simp only [gain, ite_eq_left]; exact (wt_le_bound _ _).trans (Nat.le_add_left _ _)
    · simp only [gain, ite_eq_right huw', add_zero]
      exact Reduction.wt_le hred hS fun x hx hxu => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact huw' (hS.isPartner_unique_right (IsPartner.symm hxu) hw_part)
        · rcases Finset.mem_singleton.1 hx with rfl
          exact hup (hS.isPartner_unique_right hxu.symm hpr_part)
  have hsum_gain : ∑ u ∈ S.params \ {w, r}, gain u ≤ 5 := by
    simp only [gain, Finset.sum_ite_eq']
    split_ifs <;> omega
  exact step_of_reduction_wt_le hS hred hp_wt₃ gain hpt hsum_gain
    (by rw [hF_card, hk]; omega) (by simp) (by rw [hF_card, hk]; simp; omega)

private theorem step_andOnPair_some_ne {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    (hnsh : ¬ S.PartnersShareChild) {G p w : ℕ} {pr pr_w : ZeroPair} (hpr : pr ∈ S.pairs)
    (hprp : pr.Contains p) (hpr_w : pr_w ∈ S.pairs) (hpr_w_c : pr_w.Contains w)
    (hG : G ∈ S.gates) (hpw : p ≠ w) (hwr : w ≠ pr.partner p) (hGp : (S.gate G).Reads p)
    (hGw : (S.gate G).Reads w) (hpr_part : S.IsPartner p (pr.partner p))
    (hww' : pr_w.partner w ≠ w) (hpr_w_c' : pr_w.Contains (pr_w.partner w))
    (hrpar : pr.partner p ∈ S.params) (hwpar : w ∈ S.params)
    (hw'_par : pr_w.partner w ∈ S.params) (hw_part : S.IsPartner (pr_w.partner w) w)
    (hrw' : pr_w.partner w ≠ pr.partner p) (hpw' : pr_w.partner w ≠ p)
    (hcpG : S.children p = {.inl G}) {Hr : ℕ ⊕ ℕ} (hHr : Hr ∈ S.children (pr.partner p))
    (hHr_ne : Hr ≠ .inl G) {K : ℕ} (hK : K ∈ S.gates) (hKr : (S.gate K).Reads G)
    {Hw' : ℕ ⊕ ℕ} (hHw' : Hw' ∈ S.children (pr_w.partner w)) {b c : Bool}
    (hred_r : Reduction f S (S.fixConst (pr.partner p) (pr.partnerBias p)) {pr.partner p} [] [])
    (hdel_Hr₁ : (S.fixConst (pr.partner p) (pr.partnerBias p)).Deletable Hr)
    (hw_par₁ : w ∈ (S.fixConst (pr.partner p) (pr.partnerBias p)).params)
    (hS₁G : ∀ val, ((S.fixConst (pr.partner p) (pr.partnerBias p)).gate G).eval val =
      (S.gate G).eval val)
    (hbc : ∀ val : ℕ → Bool, val w = b → (S.gate G).eval val = c) :
    Step f S (((((S.fixConst (pr.partner p) (pr.partnerBias p)).fixConst (pr_w.partner w)
      (pr_w.partnerBias w)).fixConst w b).deleteGate G (Lit.const c)).deleteConstraint (.inl K)
      |>.deleteConstraint (if Hr = .inl K then Hw' else Hr)) := by
  let r := pr.partner p
  let w' := pr_w.partner w
  let S₁ := S.fixConst r (pr.partnerBias p)
  have hpr' : S.Paired r := ⟨pr, hpr, pr.contains_partner hprp⟩
  have hw'_par₁ : w' ∈ S₁.params := Finset.mem_erase.2 ⟨hrw', hw'_par⟩
  have hb_w' : ∀ pr' ∈ S₁.pairs, pr'.Contains w' → pr_w.partnerBias w = pr'.bias w' :=
    fun pr' hpr' hc => by
      rw [fixConst_pairs, pairsAvoid, Finset.mem_filter] at hpr'
      exact bias_partner_eq_of_mem hS hpr_w hpr_w_c hpr'.1 hc
  have hred_w' := Valid.reduction_fixConst hred_r.valid hw'_par₁ hb_w'
  let S₂ := S₁.fixConst w' (pr_w.partnerBias w)
  have hred_pre : Reduction f S S₂ {w', r} [] [] := by
    simpa only [Finset.union_singleton, List.nil_append] using hred_r.trans hred_w'
  have hw_par₂ : w ∈ S₂.params := Finset.mem_erase.2 ⟨hww'.symm, hw_par₁⟩
  have hb_w : ∀ pr' ∈ S₂.pairs, pr'.Contains w → b = pr'.bias w := fun pr' hpr' hcw => by
    simp only [S₂, S₁, fixConst_pairs, pairsAvoid, Finset.mem_filter] at hpr'
    exact absurd (hS.pair_unique hpr'.1.1 hpr_w hcw hpr_w_c ▸ hpr_w_c') hpr'.2
  have hGw'_not : ¬ (S.gate G).Reads w' :=
    not_reads_partner_of_andOnPair hS hnsh hG hpr hpr_w hprp hpr_w_c hpw hGp hGw
  have hS₂G : ∀ val, (S₂.gate G).eval val = (S.gate G).eval val := fun val => by
    rw [fixConst_gate, Gate.eval_subst_update (by simp [Lit.const]), hS₁G]
    exact Gate.eval_congr fun i hi => Function.update_of_ne (fun h => hGw'_not (by rwa [← h])) _ _
  have hred_w := Valid.reduction_fixConst hred_pre.valid hw_par₂ hb_w
  let S_fix := S₂.fixConst w b
  have hred_fix : Reduction f S S_fix {w, w', r} [] [] := by
    simpa only [Finset.union_singleton, List.nil_append] using hred_pre.trans hred_w
  have hconstG : ∀ val, (S_fix.gate G).eval val = c := fun val => by
    rw [fixConst_gate, Gate.eval_subst_update (by simp [Lit.const]), hS₂G]
    exact hbc _ (by simp [Lit.eval_const])
  have hred_G := hred_fix.valid.reduction_deleteConst hG fun val _ _ => hconstG val
  have hKG : K ≠ G := fun he => hS.not_reads_self hK (he ▸ hKr)
  have hGne {x : ℕ} (hx : x ∈ S.params) : G ≠ x := fun he =>
    Finset.disjoint_left.1 hS.wf.disjoint_params_gates (he ▸ hx) hG
  have hKr_fix : (S_fix.gate K).Reads G :=
    (Gate.reads_subst_of_ne (hGne hwpar) (by simp [Lit.const])).2 <|
      (Gate.reads_subst_of_ne (hGne hw'_par) (by simp [Lit.const])).2 <|
        (Gate.reads_subst_of_ne (hGne hrpar) (by simp [Lit.const])).2 hKr
  have hdel_K : (S_fix.deleteGate G (Lit.const c)).Deletable (.inl K) :=
    deletable_deleteGate_child c hK hKG hKr_fix
  have hred_K := hred_G.valid.reduction_deleteConstraint hdel_K
  let Hstar : ℕ ⊕ ℕ := if Hr = .inl K then Hw' else Hr
  have hdel_Hr_fix : S_fix.Deletable Hr :=
    hred_w.deletable Hr nofun (hred_w'.deletable Hr nofun hdel_Hr₁)
  have hdel_Hw'_fix : S_fix.Deletable Hw' :=
    hred_w.deletable Hw' nofun <| deletable_fixConst_child hred_r.valid (S₁.pairsAvoid w')
      (pr_w.partnerBias w) (by rwa [fixConst_children S (pr.partnerBias p) hrw'])
  have hdel_Hstar_fix : S_fix.Deletable Hstar := by
    dsimp only [Hstar]; split_ifs <;> assumption
  obtain ⟨hHw'_ne_G, hHw'_ne_K⟩ :=
    Valid.andOnPair_child_ne hS hnsh hG hpr hpr_w hprp hpr_w_c hpw hGp hGw hKr hHw'
  have hHstar_ne_G : Hstar ≠ .inl G := by
    dsimp only [Hstar]; split_ifs <;> assumption
  have hHstar_ne_K : Hstar ≠ .inl K := by
    dsimp only [Hstar]
    split_ifs with hHrK
    · exact hHw'_ne_K (hHrK ▸ hHr)
    · exact hHrK
  have hdel_Hstar₄ := hred_K.deletable Hstar (fun h => hHstar_ne_K (List.mem_singleton.1 h))
    (hred_G.deletable Hstar (fun h => hHstar_ne_G (List.mem_singleton.1 h)) hdel_Hstar_fix)
  have hred_H := hred_K.valid.reduction_deleteConstraint hdel_Hstar₄
  have hred := ((hred_fix.trans_delete hred_G).trans_delete hred_K).trans_delete hred_H
  simp only [List.nil_append, List.singleton_append] at hred
  have hp_wt : (((S_fix.deleteGate G (Lit.const c)).deleteConstraint (.inl K)).deleteConstraint
      Hstar).wt p = 0 :=
    hred.wt_eq_zero_of_subset (by simp [hcpG])
      fun N hN hpN => by
        obtain rfl : N = .inl G := Finset.mem_singleton.1 (hcpG ▸ hpN)
        exact (List.mem_cons.1 hN).elim (fun h => hKG (Sum.inl.inj h.symm))
          fun h => hHstar_ne_G (List.mem_singleton.1 h).symm
  have hF_card : ({w, w', r} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (fun h =>
        (Finset.mem_insert.1 h).elim hww'.symm (fun h2 => hwr (Finset.mem_singleton.1 h2))),
      Finset.card_pair hrw']
  have hk : (S.pairsMeeting {w, w', r}).card = 2 := by
    have hmeet : S.pairsMeeting {w, w', r} = S.pairsMeeting {w', r} := by
      refine Finset.filter_congr fun pr' hpr' => ?_
      have hw_w' (hc : pr'.Contains w) : pr'.Contains w' :=
        (hS.pair_unique hpr' hpr_w hc hpr_w_c) ▸ hpr_w_c'
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by
        rcases h with (h | h) | (h | h) <;>
          [exact (hw_w' (Or.inl h)).imp Or.inl Or.inl; exact Or.inl h;
           exact (hw_w' (Or.inr h)).imp Or.inl Or.inl; exact Or.inr h], by lrat_tauto⟩
    rw [hmeet, card_pairsMeeting_pair hS hpw'.symm hrw' hpr_part hpr',
      ite_eq_left ⟨pr_w, hpr_w, hpr_w_c'⟩]
  exact step_of_reduction_wt_le hS hred hp_wt (fun _ => 0) (G := 0) (fun u hu hup =>
    Reduction.wt_le hred hS fun x hx hxu => by
      have hu_not : u ∉ ({w, w', r} : Finset ℕ) := (Finset.mem_sdiff.1 hu).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hu_not
      rcases hx with rfl | rfl | rfl
      · exact hu_not (Or.inr (Or.inl (hS.isPartner_unique_right hxu.symm hw_part)))
      · exact hu_not (Or.inl (hS.isPartner_unique_right hxu.symm hw_part.symm))
      · exact hup (hS.isPartner_unique_right hxu.symm hpr_part))
    (by simp) (by rw [hF_card, hk]; omega) (by simp)
    (by rw [hF_card, hk]; simp)

/-- Case 5a with an explicit successor: eliminating a non-affine gate reading a paired
parameter `p` and another parameter `w` by `S.andOnPairStep` is a valid step with `ΔW ≤ 9 Δa`.
Here `prw` is the pair of `w`, if any, `G` is the constant `c` once `w = b`, `Hr` is a child of
`pr.partner p`, and in the opposite-bias paired case `K` is a gate reading `G` and `Hw'` is a
child of `q.partner w`. -/
theorem Valid.step_andOnPair_of {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    (hndeg : ¬ S.DegeneratePair) (hnsh : ¬ S.PartnersShareChild) {G : ℕ} (hG : G ∈ S.gates)
    {p w : ℕ} {pr : ZeroPair} (hpr : pr ∈ S.pairs)
    (hprp : pr.Contains p) (hwpar : w ∈ S.params) (hpw : p ≠ w) (hGp : (S.gate G).Reads p)
    (hGw : (S.gate G).Reads w) {prw : Option ZeroPair} (hprw_none : prw = none → ¬ S.Paired w)
    (hprw_some : ∀ q, prw = some q → q ∈ S.pairs ∧ q.Contains w) {b c : Bool}
    (hbc : ∀ val : ℕ → Bool, val w = b → (S.gate G).eval val = c) {Hr : ℕ ⊕ ℕ}
    (hHr : Hr ∈ S.children (pr.partner p)) {K : ℕ} {Hw' : ℕ ⊕ ℕ}
    (hK : ∀ q, prw = some q → b ≠ q.bias w → K ∈ S.gates ∧ (S.gate K).Reads G)
    (hHw' : ∀ q, prw = some q → b ≠ q.bias w → Hw' ∈ S.children (q.partner w)) :
    Step f S (S.andOnPairStep G pr p w prw b c Hr K Hw') := by
  let r := pr.partner p
  obtain ⟨hrp, hprr, hrpar, -⟩ := partner_properties hS hpr hprp
  have hpp : S.Paired p := ⟨pr, hpr, hprp⟩
  have hpr' : S.Paired r := ⟨pr, hpr, hprr⟩
  have hpr_part : S.IsPartner p r := isPartner_of_contains hpr hprp hprr hrp.symm
  have hwr : w ≠ r := ne_partner_of_reads hS hnsh hpr hprp hG hGp hGw
  have hcpG : S.children p = {.inl G} :=
    Paired.children_eq_singleton hndeg hpp ((SemiCircuit.inl_mem_children _).2 ⟨hG, hGp⟩)
  have hHr_ne : Hr ≠ .inl G := Valid.child_partner_ne_of_reads hS hnsh hpr hprp hG hGp hHr
  have hGr_not : ¬ (S.gate G).Reads r := fun hr =>
    (Gate.eq_or_eq_of_reads hpw hGp hGw hr).elim hrp hwr.symm
  have hred_r := Valid.reduction_fixConst hS hrpar
    fun pr' hpr' hcr => bias_partner_eq_of_mem hS hpr hprp hpr' hcr
  let S₁ := S.fixConst r (pr.partnerBias p)
  have hdel_Hr₁ : S₁.Deletable Hr :=
    deletable_fixConst_child hS (S.pairsAvoid r) (pr.partnerBias p) hHr
  have hw_par₁ : w ∈ S₁.params := Finset.mem_erase.2 ⟨hwr, hwpar⟩
  have hS₁G (val : ℕ → Bool) : (S₁.gate G).eval val = (S.gate G).eval val := by
    rw [fixConst_gate, Gate.eval_subst_update (by simp [Lit.const])]
    exact Gate.eval_congr fun i hi => Function.update_of_ne (fun h => hGr_not (by rwa [← h])) _ _
  rcases prw with _ | pr_w
  · have hwp := hprw_none rfl
    dsimp only [andOnPairStep]
    have hb_w : ∀ pr' ∈ S₁.pairs, pr'.Contains w → b = pr'.bias w := fun pr' hpr' hcw => by
      rw [fixConst_pairs, pairsAvoid, Finset.mem_filter] at hpr'
      exact absurd ⟨pr', hpr'.1, hcw⟩ hwp
    obtain ⟨hred, hp_wt₃⟩ :=
      andOnPair_fix_w_reduction hred_r hG hcpG hHr_ne hdel_Hr₁ hw_par₁ hS₁G hbc hb_w
    have hF_card : ({w, r} : Finset ℕ).card = 2 := Finset.card_pair hwr
    have hk : (S.pairsMeeting {w, r}).card = 1 := by
      rw [card_pairsMeeting_pair hS hpw hwr hpr_part hpr', ite_eq_right hwp]
    have hw_wt : S.wt w = 5 := by
      rw [wt_of_mem (mem_unpaired.2 ⟨hwpar, hwp⟩), deg, config_weight,
        weight_of_one_le (Finset.card_pos.2 ⟨Sum.inl G,
          (SemiCircuit.inl_mem_children _).2 ⟨hG, hGw⟩⟩)]
    refine step_of_reduction_wt_le hS hred hp_wt₃ (fun _ => 0) (G := 0) (fun u _ hup =>
      Reduction.wt_le hred hS fun x hx hxu => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hwp (IsPartner.paired hxu)
        · rcases Finset.mem_singleton.1 hx with rfl
          exact hup (hS.isPartner_unique_right hxu.symm hpr_part))
      (by simp) (by rw [hF_card, hk]; omega) (by simp)
      (by rw [hF_card, hk, Finset.sum_pair hwr, hw_wt]; simp; omega)
  · obtain ⟨hpr_w, hpr_w_c⟩ := hprw_some pr_w rfl
    dsimp only [andOnPairStep]
    let w' := pr_w.partner w
    obtain ⟨hww', hpr_w_c', hw'_par, -⟩ := partner_properties hS hpr_w hpr_w_c
    have hw_part : S.IsPartner w' w := isPartner_of_contains hpr_w hpr_w_c' hpr_w_c hww'
    obtain ⟨hrw', hpw'⟩ : w' ≠ r ∧ w' ≠ p :=
      partner_ne_of_andOnPair hS hpr hpr_w hprp hpr_w_c hpw hwr
    by_cases hb_eq : b = pr_w.bias w
    · rw [ite_eq_left hb_eq]
      exact step_andOnPair_some_eq hS hpr hprp hpr_w hpr_w_c hG hpw hwr hpr_part hw_part
        hcpG hHr_ne hb_eq hred_r hdel_Hr₁ hw_par₁ hS₁G hbc
    · rw [ite_eq_right hb_eq]
      exact step_andOnPair_some_ne hS hnsh hpr hprp hpr_w hpr_w_c hG hpw hwr hGp hGw hpr_part hww'
        hpr_w_c' hrpar hwpar hw'_par hw_part hrw' hpw' hcpG hHr hHr_ne (hK pr_w rfl hb_eq).1
        (hK pr_w rfl hb_eq).2 (hHw' pr_w rfl hb_eq) hred_r hdel_Hr₁ hw_par₁ hS₁G hbc

/-- Eliminating a non-affine gate reading a paired parameter `p` and another parameter `w` gives a
valid step with `ΔW ≤ 9 Δa`. -/
theorem Valid.step_of_andOnPair {S : State n} {f : BooleanFunction n} {d : ℕ} (hS : S.Valid f)
    (hf : IsAffineDisperser f d) (ha : d < S.a) (hndel : ¬ S.DeletionAvailable)
    (hndeg : ¬ S.DegeneratePair) (hnsh : ¬ S.PartnersShareChild) (hand : S.AndOnPair) :
    ∃ S', Step f S S' := by
  obtain ⟨G, hG, hnotaff, p, w, ⟨pr, hpr, hprp⟩, hwpar, hpw, hGp, hGw⟩ := hand
  obtain ⟨b, c, hbc⟩ := Gate.exists_const_of_not_isAffineOp hnotaff
    (Gate.args_of_reads hpw hGp hGw)
  obtain ⟨Hr, hHr⟩ := Finset.card_eq_one.1
    (Paired.deg_eq_one hndeg ⟨pr, hpr, pr.contains_partner hprp⟩)
  have hHr_mem : Hr ∈ S.children (pr.partner p) := by rw [hHr]; exact Finset.mem_singleton_self _
  have houtG : ¬ S.out.Reads G := fun hread => by
    refine Valid.false_of_fix hS hf ha hwpar b ∅ (Finset.empty_subset _) (Finset.notMem_empty _)
      (c ^^ S.out.neg) fun val hcons _ hfix => ?_
    have hread' : S.out.arg = .node G := hread
    simp only [Lit.eval, hread', Arg.eval_node, hcons.2 G hG, hbc val (by simpa using hfix)]
  obtain ⟨K, hK, hKr⟩ : ∃ K ∈ S.gates, (S.gate K).Reads G := by
    by_contra! hno
    exact hndel (Or.inr (Or.inl ⟨G, hG, hno, houtG⟩))
  by_cases hwp : S.Paired w
  · obtain ⟨q, hq, hqw⟩ := hwp
    obtain ⟨Hw', hHw'⟩ := Finset.card_eq_one.1
      (Paired.deg_eq_one hndeg ⟨q, hq, q.contains_partner hqw⟩)
    exact ⟨_, Valid.step_andOnPair_of hS hndeg hnsh hG hpr hprp hwpar hpw hGp hGw
      (prw := some q) (fun h => nomatch h) (fun _ h => Option.some_injective _ h ▸ ⟨hq, hqw⟩)
      hbc hHr_mem (K := K) (Hw' := Hw') (fun _ _ _ => ⟨hK, hKr⟩)
      (fun _ h _ => Option.some_injective _ h ▸ hHw' ▸ Finset.mem_singleton_self _)⟩
  · exact ⟨_, Valid.step_andOnPair_of hS hndeg hnsh hG hpr hprp hwpar hpw hGp hGw
      (prw := none) (fun _ => hwp) (fun _ h => nomatch h) hbc hHr_mem (K := K) (Hw' := Hr)
      (fun _ h => nomatch h) (fun _ h => nomatch h)⟩

/-! ### Normal form -/

/-- A normal state has no movable affine gate and satisfies none of Cases 1–5a. -/
structure Normal (S : State n) : Prop where
  not_movable : ¬ S.Movable
  no_deletion : ¬ S.DeletionAvailable
  no_deg_pair : ¬ S.DegeneratePair
  no_shared_child : ¬ S.PartnersShareChild
  no_pair_system : ¬ S.PairInSystem
  no_and_pair : ¬ S.AndOnPair

/-- Every parameter occurring in an affine equation of a normal state is unpaired with degree at
least `2`. -/
theorem Normal.unpaired_of_mem_terms {S : State n} (hN : S.Normal) {e x : ℕ} (he : e ∈ S.eqns)
    (hx : x ∈ (S.eqn e).terms) (hxpar : x ∈ S.params) :
    x ∈ S.unpaired ∧ 2 ≤ S.deg x := by
  have hxunp : x ∈ S.unpaired :=
    mem_unpaired.2 ⟨hxpar, fun hp => hN.no_pair_system ⟨x, hp, e, he, hx⟩⟩
  refine ⟨hxunp, Nat.le_of_not_lt fun hlt => hN.no_deletion (Or.inr (Or.inr (Or.inr
    ⟨x, hxunp, e, children_eq_singleton (by omega)
      ((SemiCircuit.inr_mem_children _).2 ⟨he, hx⟩)⟩)))⟩

/-- Any parameter read by a non-affine gate of a normal state is unpaired with degree at least
`1`. -/
theorem Normal.unpaired_of_and_reads {S : State n} (hN : S.Normal) {G p w : ℕ}
    (hG : G ∈ S.gates) (hnotaff : ¬ IsAffineOp (S.gate G).op)
    (hpw : p ≠ w) (hp_par : p ∈ S.params) (hw_par : w ∈ S.params)
    (hGp : (S.gate G).Reads p) (hGw : (S.gate G).Reads w) :
    p ∈ S.unpaired ∧ 1 ≤ S.deg p := by
  have hpu : ¬ S.Paired p := fun hp =>
    hN.no_and_pair ⟨G, hG, hnotaff, p, w, hp, hw_par, hpw, hGp, hGw⟩
  exact ⟨mem_unpaired.2 ⟨hp_par, hpu⟩, Finset.card_pos.2
    ⟨.inl G, (SemiCircuit.inl_mem_children _).2 ⟨hG, hGp⟩⟩⟩

/-- In a normal state, every gate reads two distinct inputs. -/
theorem Normal.two_reads_of_gate {S : State n} (hN : S.Normal) {G : ℕ} (hG : G ∈ S.gates) :
    ∃ a b, a ≠ b ∧ (S.gate G).Reads a ∧ (S.gate G).Reads b := by
  have hndeg : ¬ (S.gate G).Degenerate := fun hd =>
    hN.no_deletion (Or.inl ⟨G, hG, (S.gate G).lit,
      (fun t ht => Gate.reads_of_lit_reads ht), fun val _ _ => Gate.eval_lit hd val⟩)
  cases hgl : (S.gate G).left with
  | const c => exact absurd (Or.inl ⟨c, hgl⟩) hndeg
  | node a =>
    cases hgr : (S.gate G).right with
    | const c => exact absurd (Or.inr (Or.inl ⟨c, hgr⟩)) hndeg
    | node b => exact ⟨a, b, fun he => hndeg (Or.inr (Or.inr (by rw [hgl, hgr, he]))),
        Or.inl hgl, Or.inr hgr⟩

/-- Either Cases 1–5a yield a valid step strictly reducing `m + s` with `ΔW ≤ 9 Δa`, or `S` is in
normal form. -/
theorem Valid.step_or_normal {S : State n} {f : BooleanFunction n} {d : ℕ} (hS : S.Valid f)
    (hf : IsAffineDisperser f d) (ha : d < S.a) (hnmov : ¬ S.Movable) :
    (∃ S', Step f S S') ∨ S.Normal := by
  classical
  exact if hdel : S.DeletionAvailable then .inl (Valid.step_of_deletion hS hf ha hdel)
    else if hdeg : S.DegeneratePair then .inl (Valid.step_of_degeneratePair hS hdeg)
    else if hsh : S.PartnersShareChild then
      .inl (Valid.step_of_partnersShareChild hS hdel hdeg hsh)
    else if hsys : S.PairInSystem then .inl (Valid.step_of_pairInSystem hS hf ha hdeg hsh hsys)
    else if hand : S.AndOnPair then .inl (Valid.step_of_andOnPair hS hf ha hdel hdeg hsh hand)
    else .inr ⟨hnmov, hdel, hdeg, hsh, hsys, hand⟩

end State

end Cslib.Circuits.Boolean.AffineDisperser4n
