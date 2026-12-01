/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedAffineRep

/-!
# Packed Cases 3, 4 and 5a of the `4n - 9d` refuter

Cases 3 (partners sharing a child), 4 (a paired parameter in the affine system) and 5a (a
non-affine gate on a paired parameter) of the refuter `applyStep`
(`Cslib.Circuits.Boolean.AffineDisperser4n`) on the packed state `PackedState`. This is part of the
pure layer of the step programs of issue `#4322` (Milestone 4); no program and no running time is
claimed here.

The operation of a gate as a function of the two members of a pair is read off the truth table of
its row (`rowPhi`, `rowPhi_rowOf`). Case 4 ends with the packed unit deletion `pUnitDelete`,
whose correctness needs a well-formed state; the intermediate state is valid by
`Valid.step_pairInSystem_of`, under the hypotheses of that lemma. Case 5a is split into the
packed successor `pAndOnPairStep`, which represents `State.andOnPairStep` whenever the constraints
it deletes are constraints at that point (`Rep.andOnPairStep`), and the packed searches for its
arguments, which compute the arguments of `applyStep` (`Rep.pAndOnPair_eq`).

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.rowPhi`: the operation of a gate row as a function of the
  values of `t` and of the other argument.
* `Cslib.Algorithms.WordRAM.Refuter4n.pPartnersShareChildStep`, `pPartnersShareChild`:
  `State.partnersShareChildStep` and the `.partnersShareChild` step on the packed state.
* `Cslib.Algorithms.WordRAM.Refuter4n.pPairInSystem`: the `.pairInSystem` step on the packed
  state.
* `Cslib.Algorithms.WordRAM.Refuter4n.rowOtherArg`, `rowFixArg`: `otherArg` and `fixArg` on a
  gate row.
* `Cslib.Algorithms.WordRAM.Refuter4n.pAndOnPairStep`, `pAndOnPair`: `State.andOnPairStep` and
  the `.andOnPair` step on the packed state.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.rowPhi_rowOf`: `rowPhi` is the function `φ` of
  `State.partnersShareChildStep`.
* `Cslib.Algorithms.WordRAM.Refuter4n.Rep.applyStep_partnersShareChild`,
  `Rep.applyStep_pairInSystem`: the packed Cases 3 and 4 represent `applyStep`.
* `Cslib.Algorithms.WordRAM.Refuter4n.rowOtherArg_rowOf`, `rowFixArg_rowOf`: the row versions
  are `otherArg` and `fixArg`.
* `Cslib.Algorithms.WordRAM.Refuter4n.Rep.andOnPairStep`, `Rep.pAndOnPair_eq`: the packed Case 5a
  successor and its arguments.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.Circuits Cslib.Circuits.Boolean.AffineDisperser4n
open Cslib.Circuits.Boolean.AffineDisperserCore Cslib.Circuits.Boolean.SemiCircuit

variable {n : ℕ}

/-- The operation of the gate row `r` with every argument equal to `node t` replaced by `a` and
every other argument by `b`. -/
@[expose] def rowPhi (r : GateRow) (t : ℕ) (a b : Bool) : Bool :=
  r.tt.testBit (idx (if r.left = t + 2 then a else b) (if r.right = t + 2 then a else b))

/-- `rowPhi` of the row of a gate. -/
theorem rowPhi_rowOf (g : Gate) (t : ℕ) (a b : Bool) :
    rowPhi (rowOf g) t a b =
      g.op (if g.left = .node t then a else b) (if g.right = .node t then a else b) := by
  simp only [rowPhi, rowOf, argCode_eq_node, testBit_ttOf]

/-- `State.partnersShareChildStep` on the packed state, for the pair `pr` and the shared child
`H`. -/
@[expose] def pPartnersShareChildStep (N : ℕ) (pr : ZeroPair) (P : PackedState) :
    ℕ ⊕ ℕ → PackedState
  | .inl G =>
    let φ := rowPhi (P.gateRows.getD G ⟨0, 0, 0⟩) pr.fst
    if φ pr.fstBias false = φ pr.fstBias true then
      (P.restrictAvoid N pr.fst pr.fstBias.toNat 0).deleteGate N G
        (φ pr.fstBias pr.sndBias).toNat 0
    else if φ false pr.sndBias = φ true pr.sndBias then
      (P.restrictAvoid N pr.snd pr.sndBias.toNat 0).deleteGate N G
        (φ pr.fstBias pr.sndBias).toNat 0
    else
      (P.restrictAvoid N pr.fst (pr.snd + 2) (!(pr.fstBias ^^ pr.sndBias)).toNat).deleteGate N G
        (φ pr.fstBias (!pr.sndBias)).toNat 0
  | .inr e =>
    pDeleteConstraint N
      (P.restrictAvoid N pr.fst (pr.snd + 2) (!(pr.fstBias ^^ pr.sndBias)).toNat) (.inr e)

/-- Case 3, the first member `p` of a pair whose members share a child (`applyStep` of
`.partnersShareChild p`): the packed `partnersShareChildStep` at the pair of `p` and the first
child of `p`, if both exist. -/
@[expose] def pPartnersShareChild (N E p : ℕ) (P : PackedState) : PackedState :=
  match pFindPair N p P, pGetChildren N E p P with
  | some pr, H :: _ => pPartnersShareChildStep N pr P H
  | _, _ => P

namespace Rep

variable {N E : ℕ} {P : PackedState} {S : State n} {f : BooleanFunction n}

/-- **Case 3.** On a valid represented state, for a parameter `p` below `N`, the packed Case 3
represents `applyStep` of `.partnersShareChild p`. -/
theorem applyStep_partnersShareChild (h : Rep N E P S) (hS : S.Valid f) {p : ℕ} (hp : p < N) :
    Rep N E (pPartnersShareChild N E p P) (applyStep S (.partnersShareChild p)) := by
  have hB := h.bounded hS
  unfold pPartnersShareChild
  rw [h.pFindPair_eq, h.pGetChildren_eq hp]
  simp only [applyStep]
  rcases hf : findPair S p with _ | pr <;> rcases hc : getChildren S p with _ | ⟨H, rest⟩
  · exact h
  · exact h
  · exact h
  obtain ⟨hmem, -⟩ := findPair_spec hf
  obtain ⟨h₁, h₂⟩ := h.pairs_lt hS hmem
  have hH : H ∈ S.children p := mem_children_of_getChildren_eq_cons hc
  have hℓ : ∀ y, (⟨.node pr.snd, !(pr.fstBias ^^ pr.sndBias)⟩ : Lit).Reads y → y < N :=
    forall_reads_node (p := (· < N)) h₂ _
  rcases H with G | e
  · have hG : G ∈ S.gates := ((inl_mem_children _).1 hH).1
    have hGN := h.lt_of_mem_gates hG
    simp only [pPartnersShareChildStep,
      Cslib.Circuits.Boolean.AffineDisperser4n.State.partnersShareChildStep, h.gateRow G hG,
      rowPhi_rowOf]
    -- `split_ifs` also splits the argument tests inside `φ`; each goal is one of the three cases.
    split_ifs <;> first
      | exact (h.fixConst hB h₁ pr.fstBias).deleteGate_const (hB.fixConst _ _) hGN _
      | exact (h.fixConst hB h₂ pr.sndBias).deleteGate_const (hB.fixConst _ _) hGN _
      | exact (h.restrictAvoid hB h₁ hℓ).deleteGate_const (hB.restrict _ hℓ _) hGN _
  · have he : e ∈ S.eqns := ((inr_mem_children _).1 hH).1
    exact (h.restrictAvoid hB h₁ hℓ).pDeleteConstraint (hB.restrict _ hℓ _) (c := .inr e) he

end Rep

/-! ### Case 4 -/

/-- Case 4, a paired parameter `p` whose first child is an equation `e` (`applyStep` of
`.pairInSystem p`): fix the partner of `p` to its bias, delete the first child of the partner, and
unit-delete `p` through `e` if `p` still has a child. -/
@[expose] def pPairInSystem (N E p : ℕ) (P : PackedState) : PackedState :=
  match pFindPair N p P with
  | some pr =>
    match pGetChildren N E (pr.partner p) P, pGetChildren N E p P with
    | Hr :: _, .inr e :: _ =>
      let P₂ := pDeleteConstraint N
        (P.restrictAvoid N (pr.partner p) (pr.partnerBias p).toNat 0) Hr
      if (pGetChildren N E p P₂).length = 0 then P₂ else pUnitDelete N E p e P₂
    | _, _ => P
  | none => P

namespace Rep

variable {N E : ℕ} {P : PackedState} {S : State n} {f : BooleanFunction n}

/-- **Case 4.** On a valid represented state with no degenerate pair and no partners sharing a
child, for a parameter `p` below `N` not read by the output, the packed Case 4 represents
`applyStep` of `.pairInSystem p`. The intermediate state is valid by
`Valid.step_pairInSystem_of`, which the packed unit deletion needs. -/
theorem applyStep_pairInSystem (h : Rep N E P S) (hS : S.Valid f) (hndeg : ¬ S.DegeneratePair)
    (hnsh : ¬ S.PartnersShareChild) {p : ℕ} (hp : p < N) (hout : ¬ S.out.Reads p) :
    Rep N E (pPairInSystem N E p P) (applyStep S (.pairInSystem p)) := by
  have hB := h.bounded hS
  unfold pPairInSystem
  rw [h.pFindPair_eq]
  simp only [applyStep]
  rcases hf : findPair S p with _ | pr
  · exact h
  obtain ⟨hmem, hcont⟩ := findPair_spec hf
  have hrN : pr.partner p < N := h.partner_lt hS hmem p
  dsimp only
  rw [h.pGetChildren_eq hrN, h.pGetChildren_eq hp]
  rcases hc₁ : getChildren S (pr.partner p) with _ | ⟨Hr, l₁⟩ <;>
    rcases hc₂ : getChildren S p with _ | ⟨_ | e, l₂⟩
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  have hHr : Hr ∈ S.children (pr.partner p) := mem_children_of_getChildren_eq_cons hc₁
  have hep : (.inr e : ℕ ⊕ ℕ) ∈ S.children p := mem_children_of_getChildren_eq_cons hc₂
  obtain ⟨he, hpe⟩ := (inr_mem_children _).1 hep
  have hstep := Cslib.Circuits.Boolean.AffineDisperser4n.State.Valid.step_pairInSystem_of hS hndeg
    hnsh hmem hcont he hpe hout hHr
  obtain ⟨hS₂, -⟩ := hstep
  -- fixing a parameter keeps the gates and the equations
  have hm : Hr.elim (· ∈ (S.fixConst (pr.partner p) (pr.partnerBias p)).gates)
      (· ∈ (S.fixConst (pr.partner p) (pr.partnerBias p)).eqns) :=
    elim_mem_of_mem_children (S := S) hHr
  have h₂' := (h.fixConst hB hrN (pr.partnerBias p)).pDeleteConstraint (hB.fixConst _ _) hm
  dsimp only
  rw [h₂'.length_pGetChildren hp]
  split_ifs
  · exact h₂'
  · exact h₂'.unitDelete (h₂'.bounded hS₂) hS₂.wf hp e

end Rep

/-! ### Case 5a -/

/-- `otherArg` on a gate row: the argument other than `p` when both arguments are names, and `p`
otherwise. -/
@[expose] def rowOtherArg (r : GateRow) (p : ℕ) : ℕ :=
  if 2 ≤ r.left ∧ 2 ≤ r.right then (if r.left = p + 2 then r.right - 2 else r.left - 2) else p

/-- `rowOtherArg` is `otherArg`. -/
theorem rowOtherArg_rowOf (g : Gate) (p : ℕ) : rowOtherArg (rowOf g) p = otherArg g p := by
  obtain ⟨op, l, r⟩ := g
  have hc : ∀ b : Bool, ¬ 2 ≤ b.toNat := fun b => Nat.not_le.2 b.toNat_lt
  cases l with
  | const b => simp [rowOtherArg, otherArg, rowOf, argCode, hc]
  | node u =>
    cases r with
    | const b => simp [rowOtherArg, otherArg, rowOf, argCode, hc]
    | node v =>
      by_cases hu : u = p <;> simp [rowOtherArg, otherArg, rowOf, argCode, hu]

/-- `fixArg` on a gate row: a value of the argument `w` making the gate constant, with that
constant, read off the truth table. -/
@[expose] def rowFixArg (r : GateRow) (w : ℕ) : Bool × Bool :=
  if r.right = w + 2 then
    let b := !decide (r.tt.testBit (idx false false) = r.tt.testBit (idx true false))
    (b, r.tt.testBit (idx false b))
  else
    let b := !decide (r.tt.testBit (idx false false) = r.tt.testBit (idx false true))
    (b, r.tt.testBit (idx b false))

/-- `rowFixArg` is `fixArg`. -/
theorem rowFixArg_rowOf (g : Gate) (w : ℕ) : rowFixArg (rowOf g) w = fixArg g w := by
  simp only [rowFixArg, fixArg, rowOf, argCode_eq_node, testBit_ttOf]

/-- `State.andOnPairStep` on the packed state, with the same arguments. -/
@[expose] def pAndOnPairStep (N G : ℕ) (pr : ZeroPair) (p w : ℕ) (prw : Option ZeroPair)
    (b c : Bool) (Hr : ℕ ⊕ ℕ) (K : ℕ) (Hw' : ℕ ⊕ ℕ) (P : PackedState) : PackedState :=
  let P₁ := P.restrictAvoid N (pr.partner p) (pr.partnerBias p).toNat 0
  match prw with
  | some q =>
    if b = q.bias w then
      pDeleteConstraint N ((P₁.restrictAvoid N w b.toNat 0).deleteGate N G c.toNat 0) Hr
    else
      let P₂ := (P₁.restrictAvoid N (q.partner w) (q.partnerBias w).toNat 0).restrictAvoid N w
        b.toNat 0
      pDeleteConstraint N (pDeleteConstraint N (P₂.deleteGate N G c.toNat 0) (.inl K))
        (if Hr = .inl K then Hw' else Hr)
  | none =>
    pDeleteConstraint N ((P₁.restrictAvoid N w b.toNat 0).deleteGate N G c.toNat 0) Hr

/-- Case 5a, the non-affine gate `G` reading the paired parameter `p` (`applyStep` of
`.andOnPair G p`): `pAndOnPairStep` with the arguments of `applyStep` computed on the packed
state, if `p` is paired and its partner has a child. -/
@[expose] def pAndOnPair (N E G p : ℕ) (P : PackedState) : PackedState :=
  match pFindPair N p P with
  | some pr =>
    match pGetChildren N E (pr.partner p) P with
    | Hr :: _ =>
      let r := P.gateRows.getD G ⟨0, 0, 0⟩
      let w := rowOtherArg r p
      let prw := pFindPair N w P
      let bc := rowFixArg r w
      pAndOnPairStep N G pr p w prw bc.1 bc.2 Hr ((pFindReader N G P).getD 0)
        (match prw with
          | some q => (pGetChildren N E (q.partner w) P).headD Hr
          | none => Hr) P
    | [] => P
  | none => P

/-- A constraint other than the gate `G` survives deleting `G`. -/
private theorem elim_mem_deleteGate {S : State n} {c : ℕ ⊕ ℕ} {G : ℕ} {ℓ : Lit}
    (hne : c ≠ .inl G) (hc : c.elim (· ∈ S.gates) (· ∈ S.eqns)) :
    c.elim (· ∈ (S.deleteGate G ℓ).gates) (· ∈ (S.deleteGate G ℓ).eqns) :=
  elim_mem_deleteConstraint (c := .inl G) hne hc

namespace Rep

variable {N E : ℕ} {P : PackedState} {S : State n} {f : BooleanFunction n}

/-- **The Case 5a successor.** On a valid represented state, the packed `andOnPairStep`
represents `State.andOnPairStep` for a gate `G`, a pair `pr` of the state, a name `w` below `N`
and `prw` a pair of the state if any, when every constraint it deletes is a constraint at that
point:
`Hr` is a constraint other than `G`, and in the branch that also deletes the reader `K` of `G`,
`K` is a gate other than `G` and the last deleted constraint is neither `G` nor `K`. -/
theorem andOnPairStep (h : Rep N E P S) (hS : S.Valid f) {G : ℕ} (hG : G ∈ S.gates)
    {pr : ZeroPair} (hpr : pr ∈ S.pairs) {p w : ℕ} (hw : w < N) {prw : Option ZeroPair}
    (hprw : ∀ q, prw = some q → q ∈ S.pairs) (b c : Bool) {Hr : ℕ ⊕ ℕ}
    (hHr : Hr.elim (· ∈ S.gates) (· ∈ S.eqns)) (hHrG : Hr ≠ .inl G) {K : ℕ} {Hw' : ℕ ⊕ ℕ}
    (hK : ∀ q, prw = some q → b ≠ q.bias w → K ∈ S.gates ∧ K ≠ G ∧
      (Hr = .inl K → Hw'.elim (· ∈ S.gates) (· ∈ S.eqns) ∧ Hw' ≠ .inl G ∧ Hw' ≠ .inl K)) :
    Rep N E (pAndOnPairStep N G pr p w prw b c Hr K Hw' P)
      (S.andOnPairStep G pr p w prw b c Hr K Hw') := by
  have hB := h.bounded hS
  have hGN := h.lt_of_mem_gates hG
  have h₁ := h.fixConst hB (h.partner_lt hS hpr p) (pr.partnerBias p)
  have hB₁ := hB.fixConst (pr.partner p) (pr.partnerBias p)
  -- the successor when `w` is unpaired or its bias matches: fix `w`, delete `G`, then `Hr`
  have hfix : Rep N E
      (Refuter4n.pDeleteConstraint N
        (((P.restrictAvoid N (pr.partner p) (pr.partnerBias p).toNat 0).restrictAvoid N w
          b.toNat 0).deleteGate N G c.toNat 0) Hr)
      ((((S.fixConst (pr.partner p) (pr.partnerBias p)).fixConst w b).deleteGate G
        (Lit.const c)).deleteConstraint Hr) :=
    ((h₁.fixConst hB₁ hw b).deleteGate_const (hB₁.fixConst w b) hGN c).pDeleteConstraint
      ((hB₁.fixConst w b).deleteGate G (forall_reads_const c)) (elim_mem_deleteGate hHrG hHr)
  unfold pAndOnPairStep Cslib.Circuits.Boolean.AffineDisperser4n.State.andOnPairStep
  rcases prw with _ | q
  · exact hfix
  · have hq := hprw q rfl
    dsimp only
    by_cases hb : b = q.bias w
    · rw [ite_eq_left hb, ite_eq_left hb]
      exact hfix
    · rw [ite_eq_right hb, ite_eq_right hb]
      obtain ⟨hKm, hKG, hHw⟩ := hK q rfl hb
      have hB₂ := hB₁.fixConst (q.partner w) (q.partnerBias w)
      have hB₃ := hB₂.fixConst w b
      have hB₄ := hB₃.deleteGate G (forall_reads_const (p := (· < N)) c)
      have h₄ := ((h₁.fixConst hB₁ (h.partner_lt hS hq w) _).fixConst hB₂ hw b).deleteGate_const
        hB₃ hGN c
      set S₄ := (((S.fixConst (pr.partner p) (pr.partnerBias p)).fixConst (q.partner w)
        (q.partnerBias w)).fixConst w b).deleteGate G (Lit.const c) with hS₄
      have hKmem : (Sum.inl K : ℕ ⊕ ℕ).elim (· ∈ S₄.gates) (· ∈ S₄.eqns) :=
        elim_mem_deleteGate (c := .inl K) (fun he => hKG (Sum.inl.inj he)) hKm
      refine (h₄.pDeleteConstraint hB₄ hKmem).pDeleteConstraint (hB₄.deleteConstraint hKmem) ?_
      -- the last deleted constraint is neither `G` nor `K`
      split_ifs with hHK
      · obtain ⟨hm, hnG, hnK⟩ := hHw hHK
        exact elim_mem_deleteConstraint hnK (elim_mem_deleteGate hnG hm)
      · exact elim_mem_deleteConstraint hHK (elim_mem_deleteGate hHrG hHr)

/-- The packed Case 5a is `pAndOnPairStep` at the arguments that `applyStep` computes. -/
theorem pAndOnPair_eq (h : Rep N E P S) (hS : S.Valid f) {G : ℕ} (hG : G ∈ S.gates) (p : ℕ) :
    pAndOnPair N E G p P =
      match findPair S p with
      | some pr =>
        match getChildren S (pr.partner p) with
        | Hr :: _ =>
          pAndOnPairStep N G pr p (otherArg (S.gate G) p) (findPair S (otherArg (S.gate G) p))
            (fixArg (S.gate G) (otherArg (S.gate G) p)).1
            (fixArg (S.gate G) (otherArg (S.gate G) p)).2 Hr
            ((findReader S G).getD 0)
            (match findPair S (otherArg (S.gate G) p) with
              | some q => (getChildren S (q.partner (otherArg (S.gate G) p))).headD Hr
              | none => Hr) P
        | [] => P
      | none => P := by
  unfold pAndOnPair
  simp only [h.pFindPair_eq, h.gateRow G hG, rowOtherArg_rowOf, rowFixArg_rowOf,
    h.pFindReader_eq]
  rcases hf : findPair S p with _ | pr
  · rfl
  · obtain ⟨hmem, -⟩ := findPair_spec hf
    dsimp only
    rw [h.pGetChildren_eq (h.partner_lt hS hmem p)]
    rcases getChildren S (pr.partner p) with _ | ⟨Hr, l⟩
    · rfl
    · dsimp only
      rcases hq : findPair S (otherArg (S.gate G) p) with _ | q
      · rfl
      · obtain ⟨hqm, -⟩ := findPair_spec hq
        dsimp only
        rw [h.pGetChildren_eq (h.partner_lt hS hqm _)]

end Rep

end Cslib.Algorithms.WordRAM.Refuter4n
