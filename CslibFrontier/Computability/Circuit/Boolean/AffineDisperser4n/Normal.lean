/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.AffineDisperser4n.Deletion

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

private theorem reduction_fixConst_bias {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {pr : ZeroPair} (hpr : pr ∈ S.pairs) {x : ℕ} (hcx : pr.Contains x) :
    Reduction f S (S.fixConst x (pr.bias x)) {x} [] [] :=
  Valid.reduction_fixConst hS (hS.mem_params_of_contains hpr hcx) fun _ hpr' hc =>
    hS.pair_unique hpr hpr' hcx hc ▸ rfl

private theorem reduction_fixConst_partner {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {pr : ZeroPair} (hpr : pr ∈ S.pairs) {p : ℕ} (hcp : pr.Contains p) :
    Reduction f S (S.fixConst (pr.partner p) (pr.partnerBias p)) {pr.partner p} [] [] :=
  ZeroPair.bias_partner (hS.pair_mem pr hpr).2.2 hcp ▸
    reduction_fixConst_bias hS hpr (pr.contains_partner hcp)

/-! ### Moving affine gates -/

/-- Whether `S` has an affine gate reading no gates, ready to be moved into the affine system. -/
@[expose] def Movable (S : State n) : Prop :=
  ∃ J ∈ S.gates, IsAffineOp (S.gate J).op ∧ ∀ i, (S.gate J).Reads i → i ∉ S.gates

/-- An equation identifier guaranteed not to belong to `S.eqns`. -/
@[expose] def freshEqn (S : State n) : ℕ :=
  if h : S.eqns.Nonempty then S.eqns.max' h + 1 else 0

/-- `S.freshEqn` is not an equation of `S`. -/
theorem freshEqn_notMem (S : State n) : S.freshEqn ∉ S.eqns := fun hm => by
  rw [freshEqn, dite_eq_left ⟨_, hm⟩] at hm
  exact (Finset.le_max' _ _ hm).not_gt (Nat.lt_succ_self _)

/-- Moving an affine gate reading no gates is a preparatory operation reducing `gates.card`. -/
theorem Valid.preparation_moveAffine {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {J : ℕ} (hJ : J ∈ S.gates) (haff : IsAffineOp (S.gate J).op)
    (hin : ∀ i, (S.gate J).Reads i → i ∉ S.gates) :
    let S' := S.moveAffine J S.freshEqn
    Preparation f S S' ∧ S'.gates.card < S.gates.card := by
  have hm : S.MoveOK J S.freshEqn := ⟨hJ, freshEqn_notMem S, haff, hin⟩
  have h := W_add_le (S := S) (S' := S.moveAffine J S.freshEqn) (N := S.params) le_rfl le_rfl
    (fun _ => 0) (fun _ => 0) fun u hu => by
      simp only [wt, unpaired_congr (moveAffine_params S J _) (moveAffine_pairs S J _), add_zero]
      split_ifs
      exacts [weight_mono (moveAffine_deg_le hS hm hu), le_rfl]
  have ⟨hs, _⟩ : (S.moveAffine J S.freshEqn).s = S.s ∧ _ :=
    ⟨moveAffine_size hm, moveAffine_gates_card hm⟩
  rw [hs, show (S.moveAffine J S.freshEqn).q = S.q from rfl] at h
  exact ⟨⟨hS.moveAffine hm, rfl, hs, rfl, by omega⟩, by omega⟩

/-! ### Case 2: Degenerate paired parameter -/

/-- A paired parameter whose degree is `0` or at least `2` (Case 2). -/
@[expose] def DegeneratePair (S : State n) : Prop :=
  ∃ p, S.Paired p ∧ (S.deg p = 0 ∨ 2 ≤ S.deg p)

/-- When no paired parameter is degenerate, every paired parameter has degree `1`. -/
theorem Paired.deg_eq_one {S : State n} (hndeg : ¬ S.DegeneratePair) {p : ℕ}
    (hp : S.Paired p) : S.deg p = 1 :=
  by_contra fun h => hndeg ⟨p, hp, by omega⟩

private theorem Paired.children_eq_singleton {S : State n} (hndeg : ¬ S.DegeneratePair)
    {p : ℕ} (hp : S.Paired p) {H : ℕ ⊕ ℕ} (hH : H ∈ S.children p) : S.children p = {H} :=
  AffineDisperserCore.State.children_eq_singleton (Paired.deg_eq_one hndeg hp).le hH

private theorem step_of_reduction_except {S S' : State n} {f : BooleanFunction n}
    (hS : S.Valid f) {F E : Finset ℕ} {D T : List (ℕ ⊕ ℕ)}
    (hred : Reduction f S S' F D T) {p : ℕ}
    (hsub : S.children p ⊆ D.toFinset) (hTp : ∀ N ∈ T, N ∉ S.children p)
    (hpart : ∀ u ∈ S.params \ F, u ≠ p → u ∉ E → ∀ x ∈ F, ¬ S.IsPartner x u)
    (hF : F.card ≤ (S.pairsMeeting F).card + 2) (hne : 0 < F.card + D.length)
    (hW : 9 * F.card + 5 * E.card ≤ D.length + 12 * (S.pairsMeeting F).card + ∑ u ∈ F, S.wt u) :
    Step f S S' := by
  refine hred.step hS hF hne ?_
  have hW_le := hred.W_le (fun _ => 0) (fun u => if u ∈ E then 5 else 0) fun u hu => by
    split_ifs with huE
    · exact (wt_le_bound _ _).trans (Nat.le_add_left _ _)
    · exact if hup : u = p then (hup ▸ hred.wt_eq_zero_of_subset hsub hTp).trans_le (Nat.zero_le _)
        else Nat.add_le_add_right (Reduction.wt_le hred hS (hpart u hu hup huE)) 0
  have hsum : ∑ u ∈ S.params \ F, (if u ∈ E then 5 else 0) ≤ 5 * E.card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left 5 (Finset.card_le_card fun _ hu => (Finset.mem_filter.1 hu).2)
  simp only [Finset.sum_const_zero] at hW_le
  rw [config_ca]
  omega

/-- A reduction freeing one paired parameter `x` with partner `y` meets one pair and satisfies
`W' + |D| + 3 ≤ W + wt' y`. -/
private theorem Reduction.W_le_of_isPartner {S S' : State n} {f : BooleanFunction n} {x y : ℕ}
    {D T : List (ℕ ⊕ ℕ)} (h : Reduction f S S' {x} D T) (hS : S.Valid f)
    (hxy : S.IsPartner x y) :
    (S.pairsMeeting {x}).card = 1 ∧ S'.W + D.length + 3 ≤ S.W + S'.wt y := by
  have hk : (S.pairsMeeting {x}).card = 1 :=
    (hS.card_pairsMeeting_singleton x).trans (ite_eq_left hxy.paired)
  have hW := h.W_le (fun _ => 0) (fun u => if u = y then S'.wt y else 0) fun u _ => by
    split_ifs with huy
    exacts [huy ▸ Nat.le_add_left _ _, Nat.add_le_add_right (Reduction.wt_le h hS fun x' hx' hxu =>
      huy (hS.isPartner_unique (Finset.mem_singleton.1 hx' ▸ hxu) hxy)) 0]
  simp only [Finset.sum_const_zero, Finset.sum_ite_eq', hk] at hW
  split_ifs at hW <;> exact ⟨hk, by omega⟩

/-- A reduction freeing one paired parameter `x` is a valid step once the new weight of its
partner `y` is at most `|D| + 3`. -/
private theorem Reduction.step_of_isPartner {S S' : State n} {f : BooleanFunction n} {x y : ℕ}
    {D T : List (ℕ ⊕ ℕ)} (h : Reduction f S S' {x} D T) (hS : S.Valid f)
    (hxy : S.IsPartner x y) (hy : S'.wt y ≤ D.length + 3) : Step f S S' := by
  obtain ⟨hk, hW⟩ := Reduction.W_le_of_isPartner h hS hxy
  refine h.step hS (by simp [hk]) (by simp) ?_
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
    Step f S (S.fixConst (pr.partner p) (pr.partnerBias p)) :=
  let hred := reduction_fixConst_partner hS hpr hprp
  Reduction.step_of_isPartner hred hS (partner_properties hS hpr hprp).2.2.2
    ((hred.wt_eq_zero_of_subset (by simp [Finset.card_eq_zero.1 hp0]) nofun).trans_le
      (Nat.zero_le _))

/-- Fixing a paired parameter `p` to its bias and deleting two distinct children `N₁ ≠ N₂` of `p`
gives a valid step with `Δa = 0` and `ΔW ≤ 0` (Case 2). -/
theorem Valid.step_degeneratePair_two {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {pr : ZeroPair} (hpr : pr ∈ S.pairs) {p : ℕ} (hprp : pr.Contains p) {N₁ N₂ : ℕ ⊕ ℕ}
    (hN₁ : N₁ ∈ S.children p) (hN₂ : N₂ ∈ S.children p) (hN₁₂ : N₁ ≠ N₂) :
    Step f S (((S.fixConst p (pr.bias p)).deleteConstraint N₁).deleteConstraint N₂) :=
  let hred₁ := reduction_fixConst_bias hS hpr hprp
  let hred₂ := hred₁.valid.reduction_deleteConstraint
    (deletable_fixConst_child hS (S.pairsAvoid p) (pr.bias p) hN₁)
  let hred₃ := hred₂.valid.reduction_deleteConstraint <| hred₂.deletable N₂
    (by simp [hN₁₂.symm]) (deletable_fixConst_child hS (S.pairsAvoid p) (pr.bias p) hN₂)
  Reduction.step_of_isPartner ((hred₁.trans_delete hred₂).trans_delete hred₃) hS
    (partner_properties hS hpr hprp).2.2.2.symm
    (by simpa [config_weightBound] using wt_le_bound _ _)

/-- Eliminating a degenerate paired parameter gives a valid step with `Δa = 0` and `ΔW ≤ 0`. -/
theorem Valid.step_of_degeneratePair {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    (hdeg : S.DegeneratePair) : ∃ S', Step f S S' :=
  let ⟨_, ⟨_, hpr, hprp⟩, hd⟩ := hdeg
  hd.elim (fun hp0 => ⟨_, Valid.step_degeneratePair_zero hS hpr hprp hp0⟩) fun hp2 =>
    let ⟨_, hN₁, _, hN₂, hN₁₂⟩ := Finset.one_lt_card.1 hp2
    ⟨_, Valid.step_degeneratePair_two hS hpr hprp hN₁ hN₂ hN₁₂⟩

/-! ### Case 3: Partners sharing a child -/

/-- Two paired partners share a child (Case 3). -/
@[expose] def PartnersShareChild (S : State n) : Prop :=
  ∃ pr ∈ S.pairs, (S.children pr.fst ∩ S.children pr.snd).Nonempty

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

/-- Eliminating a shared child `H` of paired partners by `S.partnersShareChildStep pr H` gives a
valid step with `Δa = 0` and `ΔW ≤ -4`, provided every paired parameter has degree `1` and every
equation has more than two terms. -/
theorem Valid.step_partnersShareChild_of {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    (hD3 : ∀ e ∈ S.eqns, 2 < (S.eqn e).terms.card) (hndeg : ¬ S.DegeneratePair)
    {pr : ZeroPair} (hpr : pr ∈ S.pairs) {H : ℕ ⊕ ℕ} (hHp : H ∈ S.children pr.fst)
    (hHr : H ∈ S.children pr.snd) : Step f S (S.partnersShareChildStep pr H) := by
  obtain ⟨hp_par, hr_par, hpr_ne⟩ := hS.pair_mem pr hpr
  have hcpH := Paired.children_eq_singleton hndeg ⟨pr, hpr, Or.inl rfl⟩ hHp
  have hcrH := Paired.children_eq_singleton hndeg ⟨pr, hpr, Or.inr rfl⟩ hHr
  have hred₁ := Valid.reduction_restrict hS hp_par
    (ℓ := ⟨.node pr.snd, !(pr.fstBias ^^ pr.sndBias)⟩)
    (fun _ hy => Arg.node.inj hy ▸ ⟨hr_par, hpr_ne.symm, hcrH ▸ hcpH.le⟩) fun pr₁ hpr₁ hc val => by
      rw [hS.pair_unique hpr₁ hpr hc (Or.inl rfl), ZeroPair.holds_iff_and_eq_false,
        Function.update_self, Function.update_of_ne hpr_ne.symm]
      cases pr.fstBias <;> cases pr.sndBias <;> cases hv : val pr.snd <;> simp [Lit.eval, hv]
  have hpart := isPartner_of_contains hpr (Or.inl rfl) (Or.inr rfl) hpr_ne
  rcases H with G | e
  · obtain ⟨hG, hGp⟩ := (SemiCircuit.inl_mem_children _).1 hHp
    let φ a b := (S.gate G).op (if (S.gate G).left = .node pr.fst then a else b)
      (if (S.gate G).right = .node pr.fst then a else b)
    have hφ val : (S.gate G).eval val = φ (val pr.fst) (val pr.snd) := by
      rcases Gate.args_of_reads hpr_ne hGp ((SemiCircuit.inl_mem_children _).1 hHr).2 with
        ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> simp [φ, Gate.eval, hl, hr, hpr_ne.symm]
    have mk {S₁ : State n} {x y c} (hr : Reduction f S S₁ {x} [] []) (hxy : S.IsPartner x y)
        (hG₁ : S₁.gates = S.gates) (hcy : S.children y = {.inl G})
        (hc : ∀ val, (S₁.gate G).eval val = c) :=
      let h := hr.trans_delete (hr.valid.reduction_deleteConst (hG₁ ▸ hG) fun val _ _ => hc val)
      Reduction.step_of_isPartner h hS hxy
        ((h.wt_eq_zero_of_subset (by simp [hcy]) nofun).trans_le (Nat.zero_le _))
    change Step f S (if φ pr.fstBias false = φ pr.fstBias true then _
      else if φ false pr.sndBias = φ true pr.sndBias then _ else _)
    split <;> rename_i h1
    · exact mk (by simpa [ZeroPair.bias] using reduction_fixConst_bias hS hpr (Or.inl rfl))
        hpart rfl hcrH fun val => by
          rw [fixConst_gate, Gate.eval_subst_const, hφ, Function.update_self,
            Function.update_of_ne hpr_ne.symm]
          cases val pr.snd <;> cases pr.sndBias <;> first | rfl | exact h1 | exact h1.symm
    · split <;> rename_i h2
      · exact mk (by simpa [ZeroPair.bias, hpr_ne] using
            reduction_fixConst_bias hS hpr (Or.inr rfl))
          hpart.symm rfl hcpH fun val => by
            rw [fixConst_gate, Gate.eval_subst_const, hφ, Function.update_self,
              Function.update_of_ne hpr_ne]
            cases val pr.fst <;> cases pr.fstBias <;> first | rfl | exact h2 | exact h2.symm
      · exact mk hred₁ hpart rfl hcrH fun val => by
          rw [restrict_gate, Gate.eval_subst_update (by simp [hpr_ne.symm]), hφ,
            Function.update_self, Function.update_of_ne hpr_ne.symm]
          exact (show ∀ (g : Bool → Bool → Bool) (a b x),
            g a false ≠ g a true → g false b ≠ g true b →
            g (x ^^ !(a ^^ b)) x = g a (!b) from fun _ a b x _ _ => by
            cases a <;> cases b <;> cases x <;> simp_all [← Bool.eq_not_iff]) φ _ _ _ h1 h2
  · obtain ⟨he, hep⟩ := (SemiCircuit.inr_mem_children _).1 hHp
    have her := ((SemiCircuit.inr_mem_children _).1 hHr).2
    let S₁ := S.restrict pr.fst ⟨.node pr.snd, !(pr.fstBias ^^ pr.sndBias)⟩ (S.pairsAvoid pr.fst)
    have hterms : (S₁.eqn e).terms = ((S.eqn e).terms.erase pr.fst).erase pr.snd :=
      Finset.ext fun _ => by grind [restrict_eqn, Equation.subst, Finset.mem_symmDiff]
    have hred₂ := hred₁.valid.reduction_deleteConstraint (N := .inr e) ⟨he, by
      have := And.intro (hS.wf.card_terms_le e he) (hD3 e he)
      rw [hterms, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpr_ne.symm, her⟩),
        Finset.card_erase_of_mem hep]
      omega⟩
    have hcr1 : S₁.children pr.snd = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun
      | .inl K, hK => by
        obtain ⟨hKm, hKr⟩ := (SemiCircuit.inl_mem_children _).1 hK
        rcases Gate.reads_of_reads_subst hKr with h | ⟨h, _⟩ <;>
          simpa [hcrH, hcpH] using (SemiCircuit.inl_mem_children S.toSemiCircuit).2 ⟨hKm, h⟩
      | .inr e', he' =>
        let ⟨he'm, he'r⟩ := (SemiCircuit.inr_mem_children _).1 he'
        let hmem {x} (hcx : S.children x = {.inr e}) (h : x ∈ (S.eqn e').terms) : e' = e :=
          Sum.inr.inj (Finset.mem_singleton.1
            (hcx ▸ (SemiCircuit.inr_mem_children S.toSemiCircuit).2 ⟨he'm, h⟩))
        if hp' : pr.fst ∈ (S.eqn e').terms then
          Finset.notMem_erase pr.snd _ (hterms ▸ hmem hcpH hp' ▸ he'r)
        else hp' (hmem hcrH
          (by simpa only [S₁, restrict_eqn, Equation.subst, ite_eq_right hp'] using he'r) ▸ hep)
    exact Reduction.step_of_isPartner (hred₁.trans_delete hred₂) hS hpart <|
      (Reduction.wt_le hred₂ hred₁.valid (by simp)).trans
        (show S₁.wt pr.snd ≤ _ by simp [wt, deg, hcr1, weight_zero])

/-- Eliminating a shared child of paired partners gives a valid step with `Δa = 0` and
`ΔW ≤ -4`. -/
theorem Valid.step_of_partnersShareChild {S : State n} {f : BooleanFunction n}
    (hS : S.Valid f) (hndel : ¬ S.DeletionAvailable) (hndeg : ¬ S.DegeneratePair)
    (hsh : S.PartnersShareChild) : ∃ S', Step f S S' :=
  let ⟨_, hpr, _, hH⟩ := hsh
  ⟨_, Valid.step_partnersShareChild_of hS
    (fun e he => Nat.lt_of_not_ge fun hle => hndel (Or.inr (Or.inr (Or.inl ⟨e, he, hle⟩))))
    hndeg hpr (Finset.mem_inter.1 hH).1 (Finset.mem_inter.1 hH).2⟩

/-! ### Case 4: Paired parameter in an affine equation -/

/-- A paired parameter occurring in an affine equation (Case 4). -/
@[expose] def PairInSystem (S : State n) : Prop :=
  ∃ p, S.Paired p ∧ ∃ e ∈ S.eqns, p ∈ (S.eqn e).terms

private theorem partnersShareChild_of_mem_children {n} {S : State n}
    {pr : ZeroPair} (hpr : pr ∈ S.pairs) {p r : ℕ} (hprp : pr.Contains p) (hprr : pr.Contains r)
    (hrp : r ≠ p) {H : ℕ ⊕ ℕ} (hHp : H ∈ S.children p) (hHr : H ∈ S.children r) :
    S.PartnersShareChild :=
  ⟨pr, hpr, H, Finset.mem_inter.2 <| by
    rcases hprp with h1 | h1 <;> rcases hprr with h2 | h2 <;>
      first | exact absurd (h1.symm.trans h2) hrp.symm | (rw [h1, h2]; exact ⟨‹_›, ‹_›⟩)⟩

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
  obtain ⟨hrp, hprr, -, hpart⟩ := partner_properties hS hpr hprp
  have hp_ch := Paired.children_eq_singleton hndeg ⟨pr, hpr, hprp⟩
    ((SemiCircuit.inr_mem_children _).2 ⟨he, hpe⟩)
  have hHr_ne : Hr ≠ .inr e := fun heq =>
    hnsh (partnersShareChild_of_mem_children hpr hprp hprr hrp (by simp [hp_ch, heq]) hHr)
  have hred₁ := reduction_fixConst_partner hS hpr hprp
  have hdel := deletable_fixConst_child hS (S.pairsAvoid (pr.partner p)) (pr.partnerBias p) hHr
  have hred : Reduction f S S₂ {pr.partner p} [Hr] [Hr] :=
    hred₁.trans_delete (hred₁.valid.reduction_deleteConstraint hdel)
  have hp_unp₂ : p ∈ S₂.unpaired := (hred.mem_unpaired_iff hS).2
    ⟨hS.mem_params_of_contains hpr hprp, by simpa using hrp.symm,
      Or.inr ⟨_, Finset.mem_singleton_self _, hpart⟩⟩
  have hchp₂ : S₂.children p ⊆ {.inr e} :=
    (hred.children_subset (mem_unpaired.1 hp_unp₂).1 (by simpa [hp_ch] using hHr_ne)).trans
      (hp_ch ▸ Finset.sdiff_subset)
  have hout₂ : ¬ S₂.out.Reads p := fun h => by
    have hout₁ : ¬ (S.fixConst (pr.partner p) (pr.partnerBias p)).out.Reads p := fun h =>
      hout ((Lit.reads_of_reads_subst h).resolve_right (by simp [Lit.Reads, Lit.const]))
    have hchp₁ : Hr ∉ (S.fixConst (pr.partner p) (pr.partnerBias p)).children p := by
      rwa [fixConst_children S _ hrp.symm, hp_ch, Finset.mem_singleton]
    rcases Hr with J | e'
    · exact (Lit.reads_of_reads_subst h).elim hout₁ fun h =>
        hchp₁ ((SemiCircuit.inl_mem_children _).2 ⟨hdel.1, Gate.reads_of_lit_reads h.2⟩)
    · dsimp only [S₂, deleteConstraint] at h
      split_ifs at h with hA hR
      exacts [(Lit.reads_of_reads_subst h).elim hout₁ fun h =>
          hchp₁ ((SemiCircuit.inr_mem_children _).2 ⟨hdel.1, by
            simpa only [Arg.node.inj h.2] using Finset.mem_of_mem_erase (Finset.min'_mem _ hR)⟩),
        (Lit.reads_of_reads_subst h).elim hout₁ (by simp [Lit.Reads, Lit.const]), hout₁ h]
  refine ⟨hred.valid, hp_unp₂, hchp₂, fun h0 => Reduction.step_of_isPartner hred hS hpart
      (by simpa only [wt_of_mem hp_unp₂, h0, weight_zero] using Nat.zero_le _),
    fun h0 Q c T hQ haff hpT => ?_⟩
  obtain ⟨hS₃, hm₃, hs₃, -, ha₃, hW₃⟩ := Valid.unitDelete hred.valid hp_unp₂
    ((Finset.card_pos.1 (Nat.pos_of_ne_zero h0)).subset_singleton_iff.1 hchp₂) hout₂ hQ haff hpT
  obtain ⟨hk, hW₂⟩ := Reduction.W_le_of_isPartner hred hS hpart
  have ⟨h1, h2, h3, h4⟩ := And.intro (hred.a_add hS)
    (And.intro hred.m_add (And.intro hred.s_add (S₂.wt_le_bound p)))
  simp only [hk, Finset.card_singleton, List.length_singleton] at h1 h2 h3 h4 hW₂
  refine ⟨hS₃, by omega, by omega, by omega, ?_⟩
  rw [config_ca]
  omega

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
  by_cases hd : ((S.fixConst (pr.partner p) (pr.partnerBias p)).deleteConstraint Hr).deg p = 0
  · exact ⟨_, h0 hd⟩
  · obtain ⟨he₂, hpe₂⟩ := (SemiCircuit.inr_mem_children _).1
      (((Finset.card_pos.1 (Nat.pos_of_ne_zero hd)).subset_singleton_iff.1 hch₂) ▸
        Finset.mem_singleton_self _)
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
    (hHr : Hr ∈ S.children (pr.partner p)) : Hr ≠ .inl G := fun he =>
  let ⟨hrp, hprr, _, _⟩ := partner_properties hS hpr hprp
  hnsh <| partnersShareChild_of_mem_children hpr hprp hprr hrp
    ((SemiCircuit.inl_mem_children _).2 ⟨hG, hGp⟩) (he ▸ hHr)

/-- A gate reading the paired parameter `p` does not read the partner of `p`, when partners share
no child. -/
private theorem ne_partner_of_reads {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    (hnsh : ¬ S.PartnersShareChild) {pr : ZeroPair} (hpr : pr ∈ S.pairs) {p w : ℕ}
    (hprp : pr.Contains p) {G : ℕ} (hG : G ∈ S.gates) (hGp : (S.gate G).Reads p)
    (hGw : (S.gate G).Reads w) : w ≠ pr.partner p := fun he =>
  Valid.child_partner_ne_of_reads hS hnsh hpr hprp hG hGp (Hr := .inl G)
    ((SemiCircuit.inl_mem_children _).2 ⟨hG, he ▸ hGw⟩) rfl

/-- The partner of a paired parameter `w` is neither `p` nor the partner of `p`, when `w` is
neither of the two. -/
private theorem partner_ne_of_andOnPair {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {pr q : ZeroPair} (hpr : pr ∈ S.pairs) (hq : q ∈ S.pairs) {p w : ℕ} (hprp : pr.Contains p)
    (hqw : q.Contains w) (hpw : p ≠ w) (hwr : w ≠ pr.partner p) :
    q.partner w ≠ pr.partner p ∧ q.partner w ≠ p ∧ q ≠ pr :=
  have hq_ne : q ≠ pr := fun he => by subst he; grind [ZeroPair.Contains, ZeroPair.partner]
  have hqw' := q.contains_partner hqw
  ⟨fun he => hq_ne (hS.pair_unique hq hpr (he ▸ hqw') (pr.contains_partner hprp)),
   fun he => hq_ne (hS.pair_unique hq hpr (he ▸ hqw') hprp), hq_ne⟩

/-- The third constraint of Case 5a. Let the gate `G` read the parameter `p` of the pair `pr` and
the parameter `w ≠ p` of the pair `q`, let the gate `K` read `G`, and let `Hw'` be a child of
`q.partner w`. When partners share no child, `Hw'` is not `G`, and it is not `K` when `K` is a
child of `pr.partner p`: a gate reads at most two names. -/
theorem Valid.andOnPair_child_ne {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    (hnsh : ¬ S.PartnersShareChild) {G : ℕ} (hG : G ∈ S.gates) {pr q : ZeroPair}
    (hpr : pr ∈ S.pairs) (hq : q ∈ S.pairs) {p w : ℕ} (hprp : pr.Contains p)
    (hqw : q.Contains w) (hpw : p ≠ w) (hGp : (S.gate G).Reads p) (hGw : (S.gate G).Reads w)
    {K : ℕ} (hKr : (S.gate K).Reads G) {Hw' : ℕ ⊕ ℕ} (hHw' : Hw' ∈ S.children (q.partner w)) :
    Hw' ≠ .inl G ∧ (.inl K ∈ S.children (pr.partner p) → Hw' ≠ .inl K) :=
  let hne := partner_ne_of_andOnPair hS hpr hq hprp hqw hpw
    (ne_partner_of_reads hS hnsh hpr hprp hG hGp hGw)
  let hGne {x} (hx : x ∈ S.params) (h : G = x) := hS.wf.notMem_gates_of_mem_params hx (h ▸ hG)
  ⟨fun he => (Gate.eq_or_eq_of_reads hpw hGp hGw
      ((SemiCircuit.inl_mem_children _).1 (he ▸ hHw')).2).elim hne.2.1
      (partner_properties hS hq hqw).1,
    fun hK he => (Gate.eq_or_eq_of_reads (hGne (partner_properties hS hpr hprp).2.2.1) hKr
      ((SemiCircuit.inl_mem_children _).1 hK).2
      ((SemiCircuit.inl_mem_children _).1 (he ▸ hHw')).2).elim
      (fun h => hGne (partner_properties hS hq hqw).2.2.1 h.symm) hne.1⟩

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

private theorem step_andOnPair_fix {S : State n} {f : BooleanFunction n} (hS : S.Valid f)
    {G p w : ℕ} {pr : ZeroPair} (hpr : pr ∈ S.pairs) (hprp : pr.Contains p) (hG : G ∈ S.gates)
    (hwpar : w ∈ S.params) (hpw : p ≠ w) (hwr : w ≠ pr.partner p) (hGw : (S.gate G).Reads w)
    (hcpG : S.children p = {.inl G}) {Hr : ℕ ⊕ ℕ} (hHr : Hr ∈ S.children (pr.partner p))
    (hHr_ne : Hr ≠ .inl G) {b c : Bool}
    (hbc : ∀ val : ℕ → Bool, val w = b → (S.gate G).eval val = c)
    (hb_w : ∀ pr' ∈ (S.fixConst (pr.partner p) (pr.partnerBias p)).pairs,
      pr'.Contains w → b = pr'.bias w) :
    Step f S ((((S.fixConst (pr.partner p) (pr.partnerBias p)).fixConst w b).deleteGate G
      (Lit.const c)).deleteConstraint Hr) := by
  obtain ⟨hrp, hprr, -, hpart⟩ := partner_properties hS hpr hprp
  have hred_r := reduction_fixConst_partner hS hpr hprp
  have hred_w := Valid.reduction_fixConst hred_r.valid (Finset.mem_erase.2 ⟨hwr, hwpar⟩) hb_w
  have hred_G := hred_w.valid.reduction_deleteConst hG fun val _ _ => by
    simpa [fixConst_gate, Gate.eval_subst_const] using hbc _ (by simp [hwr])
  have hred := ((hred_r.trans hred_w).trans_delete hred_G).trans_delete <|
    hred_G.valid.reduction_deleteConstraint <| hred_G.deletable Hr (by simp [hHr_ne]) <|
      hred_w.deletable Hr nofun (deletable_fixConst_child hS (S.pairsAvoid _) _ hHr)
  simp only [Finset.union_singleton, List.nil_append] at hred
  have hk : (S.pairsMeeting {w, pr.partner p}).card = 1 + if S.Paired w then 1 else 0 := by
    rw [hS.card_pairsMeeting_insert (Finset.notMem_singleton.2 hwr) (fun _ hy =>
        Finset.mem_singleton.1 hy ▸ fun h => hpw (hS.isPartner_unique_right hpart.symm h)),
      hS.card_pairsMeeting_singleton, ite_eq_left ⟨pr, hpr, hprr⟩]
  have hE : (S.params.filter (S.IsPartner w)).card ≤ if S.Paired w then 1 else 0 := by
    split_ifs with hwp
    exacts [Finset.card_le_one.2 fun _ ha _ hb =>
        hS.isPartner_unique (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2,
      (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun _ _ h => hwp h.paired)).le]
  refine step_of_reduction_except hS hred (p := p) (E := S.params.filter (S.IsPartner w))
    (by simp [hcpG]) (by simp [hcpG, hHr_ne]) (fun u hu hup huE x hx hxu =>
      (Finset.mem_insert.1 hx).elim
        (fun h => huE (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hu).1, h ▸ hxu⟩))
        (fun h => hup (hS.isPartner_unique_right (Finset.mem_singleton.1 h ▸ hxu).symm hpart.symm)))
    (by simp only [Finset.card_pair hwr, hk]; split_ifs <;> omega) (by simp) ?_
  simp only [Finset.card_pair hwr, hk, Finset.sum_pair hwr, List.length_append,
    List.length_singleton]
  split_ifs at hE ⊢ with hwp
  · omega
  · rw [wt_of_mem (mem_unpaired.2 ⟨hwpar, hwp⟩), deg, config_weight,
      weight_of_one_le (Finset.card_pos.2 ⟨.inl G, (SemiCircuit.inl_mem_children _).2 ⟨hG, hGw⟩⟩)]
    omega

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
  obtain ⟨hrp, hprr, hrpar, hpart⟩ := partner_properties hS hpr hprp
  have hwr := ne_partner_of_reads hS hnsh hpr hprp hG hGp hGw
  have hcpG := Paired.children_eq_singleton hndeg ⟨pr, hpr, hprp⟩
    ((SemiCircuit.inl_mem_children _).2 ⟨hG, hGp⟩)
  have hHr_ne := Valid.child_partner_ne_of_reads hS hnsh hpr hprp hG hGp hHr
  rcases prw with _ | pr_w
  · exact step_andOnPair_fix hS hpr hprp hG hwpar hpw hwr hGw hcpG hHr hHr_ne hbc
      fun pr' hpr' hcw => absurd ⟨pr', (Finset.mem_filter.1 hpr').1, hcw⟩ (hprw_none rfl)
  · obtain ⟨hpr_w, hpr_w_c⟩ := hprw_some pr_w rfl
    dsimp only [andOnPairStep]
    split <;> rename_i hb_eq
    · exact step_andOnPair_fix hS hpr hprp hG hwpar hpw hwr hGw hcpG hHr hHr_ne hbc
        fun _ hpr' hcw =>
          hb_eq.trans (hS.pair_unique hpr_w (Finset.mem_filter.1 hpr').1 hpr_w_c hcw ▸ rfl)
    · obtain ⟨hww', hpr_w_c', hw'_par, hw_part⟩ := partner_properties hS hpr_w hpr_w_c
      obtain ⟨hrw', -, hq_ne⟩ := partner_ne_of_andOnPair hS hpr hpr_w hprp hpr_w_c hpw hwr
      obtain ⟨hK_mem, hKr⟩ := hK pr_w rfl hb_eq
      have hred_r := reduction_fixConst_partner hS hpr hprp
      have hred_w' := reduction_fixConst_partner hred_r.valid
        (Finset.mem_filter.2 ⟨hpr_w, by grind [ZeroPair.Contains, ZeroPair.partner]⟩) hpr_w_c
      have hred_w := Valid.reduction_fixConst (b := b) hred_w'.valid
        (Finset.mem_erase.2 ⟨hww'.symm, Finset.mem_erase.2 ⟨hwr, hwpar⟩⟩) fun _ hpr' hcw =>
          absurd (hS.pair_unique (Finset.mem_filter.1 (Finset.mem_filter.1 hpr').1).1 hpr_w
            hcw hpr_w_c ▸ hpr_w_c') (Finset.mem_filter.1 hpr').2
      have hred_G := hred_w.valid.reduction_deleteConst hG fun val _ _ => by
        simpa [fixConst_gate, Gate.eval_subst_const] using hbc _ (by simp [hwr, hww'.symm])
      have hKG : K ≠ G := fun he => hS.not_reads_self hK_mem (he ▸ hKr)
      have hreads {g : Gate} {x} (hx : x ∈ S.params) (b : Bool) (h : g.Reads G) :=
        (Gate.reads_subst_of_ne (ℓ := Lit.const b)
          (fun he : G = x => hS.wf.notMem_gates_of_mem_params hx (he ▸ hG)) nofun).2 h
      have hred_K := hred_G.valid.reduction_deleteConstraint <|
        deletable_deleteGate_child c hK_mem hKG
          (hreads hwpar b (hreads hw'_par _ (hreads hrpar _ hKr)))
      obtain ⟨hHw'_ne_G, hHw'_ne_K⟩ := Valid.andOnPair_child_ne hS hnsh hG hpr hpr_w hprp hpr_w_c
        hpw hGp hGw hKr (hHw' pr_w rfl hb_eq)
      have hHs : (fun {S₃ : State n} (_ : S₃.Valid f) =>
          S₃.Deletable (if Hr = .inl K then Hw' else Hr) ∧
          (if Hr = .inl K then Hw' else Hr) ≠ .inl G ∧
          (if Hr = .inl K then Hw' else Hr) ≠ .inl K) hred_w.valid := by
        split_ifs with hHrK
        exacts [⟨hred_w.deletable Hw' nofun (deletable_fixConst_child hred_r.valid _ _
            (by simpa only [fixConst_children S _ hrw'] using hHw' pr_w rfl hb_eq)),
            hHw'_ne_G, hHw'_ne_K (hHrK ▸ hHr)⟩,
          ⟨hred_w.deletable Hr nofun (hred_w'.deletable Hr nofun
            (deletable_fixConst_child hS (S.pairsAvoid _) _ hHr)), hHr_ne, hHrK⟩]
      have hred :=
        ((((hred_r.trans hred_w').trans hred_w).trans_delete hred_G).trans_delete
          hred_K).trans_delete <| hred_K.valid.reduction_deleteConstraint <|
          hred_K.deletable _ (by simp [hHs.2.2]) (hred_G.deletable _ (by simp [hHs.2.1]) hHs.1)
      simp only [Finset.union_singleton, List.nil_append] at hred
      have hF_card : ({w, pr_w.partner w, pr.partner p} : Finset ℕ).card = 3 := by
        simp [Finset.card_insert_of_notMem, hww'.symm, hwr, hrw']
      have hk : 2 ≤ (S.pairsMeeting {w, pr_w.partner w, pr.partner p}).card :=
        (Finset.card_pair hq_ne).symm.trans_le <| Finset.card_le_card <| Finset.insert_subset_iff.2
          ⟨Finset.mem_filter.2 ⟨hpr_w, hpr_w_c.imp (by simp [·]) (by simp [·])⟩,
            Finset.singleton_subset_iff.2 <|
              Finset.mem_filter.2 ⟨hpr, hprr.imp (by simp [·]) (by simp [·])⟩⟩
      exact step_of_reduction_except hS hred (p := p) (E := ∅) (by simp [hcpG])
        (by simp [hcpG, hKG, hHs.2.1]) (fun u hu hup _ x hx hxu => by
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu hx
          rcases hx with rfl | rfl | rfl
          exacts [hu.2.2.1 (hS.isPartner_unique_right hxu.symm hw_part),
            hu.2.1 (hS.isPartner_unique_right hxu.symm hw_part.symm),
            hup (hS.isPartner_unique_right hxu.symm hpart.symm)])
        (by omega) (by simp) (by
          simp only [hF_card, Finset.card_empty, List.length_append, List.length_singleton]
          omega)

/-- Eliminating a non-affine gate reading a paired parameter `p` and another parameter `w` gives a
valid step with `ΔW ≤ 9 Δa`. -/
theorem Valid.step_of_andOnPair {S : State n} {f : BooleanFunction n} {d : ℕ} (hS : S.Valid f)
    (hf : IsAffineDisperser f d) (ha : d < S.a) (hndel : ¬ S.DeletionAvailable)
    (hndeg : ¬ S.DegeneratePair) (hnsh : ¬ S.PartnersShareChild) (hand : S.AndOnPair) :
    ∃ S', Step f S S' := by
  obtain ⟨G, hG, hnotaff, p, w, ⟨pr, hpr, hprp⟩, hwpar, hpw, hGp, hGw⟩ := hand
  obtain ⟨b, c, hbc⟩ := Gate.exists_const_of_not_isAffineOp hnotaff (Gate.args_of_reads hpw hGp hGw)
  obtain ⟨Hr, hHr⟩ := Finset.card_eq_one.1
    (Paired.deg_eq_one hndeg ⟨pr, hpr, pr.contains_partner hprp⟩)
  obtain ⟨K, hK, hKr⟩ : ∃ K ∈ S.gates, (S.gate K).Reads G := by_contra fun hno =>
    hndel (.inr (.inl ⟨G, hG, fun K hK hKr => hno ⟨K, hK, hKr⟩, fun hread =>
      Valid.false_of_fix hS hf ha hwpar b ∅ (Finset.empty_subset _) (Finset.notMem_empty _)
        (c ^^ S.out.neg) fun val hcons _ hfix => by
          simp only [Lit.eval, show S.out.arg = .node G from hread, Arg.eval_node, hcons.2 G hG,
            hbc val (by simpa using hfix)]⟩))
  by_cases hwp : S.Paired w
  · obtain ⟨q, hq, hqw⟩ := hwp
    obtain ⟨Hw', hHw'⟩ := Finset.card_eq_one.1
      (Paired.deg_eq_one hndeg ⟨q, hq, q.contains_partner hqw⟩)
    exact ⟨_, Valid.step_andOnPair_of hS hndeg hnsh hG hpr hprp hwpar hpw hGp hGw (prw := some q)
      nofun (fun _ h => Option.some.inj h ▸ ⟨hq, hqw⟩) hbc (hHr ▸ Finset.mem_singleton_self _)
      (fun _ _ _ => ⟨hK, hKr⟩)
      (fun _ h _ => Option.some.inj h ▸ hHw' ▸ Finset.mem_singleton_self _)⟩
  · exact ⟨_, Valid.step_andOnPair_of hS hndeg hnsh hG hpr hprp hwpar hpw hGp hGw (prw := none)
      (fun _ => hwp) nofun hbc (hHr ▸ Finset.mem_singleton_self _) (K := K) (Hw' := Hr) nofun nofun⟩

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
    x ∈ S.unpaired ∧ 2 ≤ S.deg x :=
  have hxunp := mem_unpaired.2 ⟨hxpar, fun hp => hN.no_pair_system ⟨x, hp, e, he, hx⟩⟩
  ⟨hxunp, Nat.le_of_not_lt fun hlt => hN.no_deletion (Or.inr (Or.inr (Or.inr
    ⟨x, hxunp, e, children_eq_singleton (by omega)
      ((SemiCircuit.inr_mem_children _).2 ⟨he, hx⟩)⟩)))⟩

/-- Any parameter read by a non-affine gate of a normal state is unpaired with degree at least
`1`. -/
theorem Normal.unpaired_of_and_reads {S : State n} (hN : S.Normal) {G p w : ℕ}
    (hG : G ∈ S.gates) (hnotaff : ¬ IsAffineOp (S.gate G).op)
    (hpw : p ≠ w) (hp_par : p ∈ S.params) (hw_par : w ∈ S.params)
    (hGp : (S.gate G).Reads p) (hGw : (S.gate G).Reads w) :
    p ∈ S.unpaired ∧ 1 ≤ S.deg p :=
  ⟨mem_unpaired.2 ⟨hp_par,
      fun hp => hN.no_and_pair ⟨G, hG, hnotaff, p, w, hp, hw_par, hpw, hGp, hGw⟩⟩,
    Finset.card_pos.2 ⟨.inl G, (SemiCircuit.inl_mem_children _).2 ⟨hG, hGp⟩⟩⟩

/-- In a normal state, every gate reads two distinct inputs. -/
theorem Normal.two_reads_of_gate {S : State n} (hN : S.Normal) {G : ℕ} (hG : G ∈ S.gates) :
    ∃ a b, a ≠ b ∧ (S.gate G).Reads a ∧ (S.gate G).Reads b := by
  have hndeg : ¬ (S.gate G).Degenerate := fun hd =>
    hN.no_deletion (Or.inl ⟨G, hG, (S.gate G).lit,
      fun _ => Gate.reads_of_lit_reads, fun val _ _ => Gate.eval_lit hd val⟩)
  rcases hgl : (S.gate G).left with c | a <;> rcases hgr : (S.gate G).right with c' | b <;>
    try grind [Gate.Degenerate]
  exact ⟨a, b, fun he => hndeg (Or.inr (Or.inr (hgl.trans (he ▸ hgr.symm)))),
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
