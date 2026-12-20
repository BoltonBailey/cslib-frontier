/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistDecomposition.Check

/-!
# Soundness invariants established by a checked netlist decomposition

This module proves that when `Cslib.Electrical.Text.Decomposition.check N D = true`, all part
maps, branch partitions, port exclusivity invariants, and probe assignments hold
(`Cslib.Electrical.Text.Decomposition.Facts`), yielding part node-map injectivity, part
well-formedness, KCL terminal-current aggregation, branch-law equivalence, and port disjointness.

## Main definitions

* `Cslib.Electrical.Text.Decomposition.Facts`: structural, partition, port, and probe invariants
  implied by an accepted decomposition check.

## Main results

* `Cslib.Electrical.Text.Decomposition.facts`: extraction of `Facts N D` from `D.check N = true`.
* `Cslib.Electrical.Text.Decomposition.nodup_nodeMap_of_check`,
  `Cslib.Electrical.Text.Decomposition.netlist_check_of_check`: injectivity of part node maps and
  well-formedness of part netlists and input maps.
* `Cslib.Electrical.Text.Decomposition.Facts.node_range`,
  `Cslib.Electrical.Text.Decomposition.Facts.glob`,
  `Cslib.Electrical.Text.Decomposition.Facts.get_glob`,
  `Cslib.Electrical.Text.Decomposition.Facts.equiv`,
  `Cslib.Electrical.Text.Decomposition.Facts.equiv_apply`,
  `Cslib.Electrical.Text.Decomposition.Facts.restrictCur_eq`,
  `Cslib.Electrical.Text.Decomposition.Facts.kcl_sum`,
  `Cslib.Electrical.Text.Decomposition.Facts.law_iff`,
  `Cslib.Electrical.Text.Decomposition.Facts.port`: cross-module branch bijection, KCL sum,
  element-law, and port-disjointness bridges for the exact-join theorem.
-/

public section

open Finset
open Cslib.ForMathlib.List (isSortedLT isSortedLT_iff)

namespace Cslib.Electrical.Text.Decomposition

/-! ### What the checks establish -/

section Soundness

open validate

variable {N : ParsedNetlist} {D : Decomposition}

private theorem checkPart_eq_none {P : DecompositionPart} {p : ℕ} (h : checkPart N P p = none) :
    P.nodeMap.length = P.netlist.nodes ∧ P.branchMap.length = P.netlist.branches.length ∧
      P.netlist.check = true ∧ (∀ g ∈ P.nodeMap, g ≠ 0 ∧ g ≤ N.netlist.nodes) ∧
      (∀ g ∈ P.inputMap, g < N.netlist.inputs) ∧
      isSortedLT (List.sortBy (fun a b => decide (a ≤ b)) P.nodeMap) = true ∧
      ∀ k ∈ P.terminals, k ≠ 0 ∧ k ≤ P.netlist.nodes := by
  simp only [checkPart] at h
  split_ifs at h
  simp_all

private theorem checkParts_eq_none :
    ∀ {p : ℕ} {Ps : List DecompositionPart}, checkParts N p Ps = none →
      ∀ P ∈ Ps, ∃ q, checkPart N P q = none
  | _, [], _ => by simp
  | p, P :: Ps, h => by
    rw [checkParts, Option.or_eq_none_iff] at h
    exact List.forall_mem_cons.2 ⟨⟨p, h.1⟩, checkParts_eq_none h.2⟩

private theorem scanBranches_eq_none :
    ∀ {j : ℕ} {es : List (ℕ × Branch)} {bs : List Branch}, scanBranches N j es bs = none →
      es = (List.range' j bs.length).zip bs
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => by cases h
  | _, _ :: _, [], h => by
    simp only [scanBranches] at h
    split_ifs at h
  | j, e :: es, b :: bs, h => by
    simp only [scanBranches] at h
    split_ifs at h with h₁ h₂ h₃
    simp [scanBranches_eq_none h, List.range'_succ, (Prod.ext (by omega) h₃ : e = (j, b))]

/-- An accepted port scan: in order, and distinct uses of the same global node are terminals. -/
private theorem scanPorts_sound : ∀ {L : List NodeUse}, scanPorts N L = none →
    (∀ x ∈ L, ∀ y ∈ L, x ≠ y → x.global = y.global → x.terminal = true) ∧
      ∀ a, L.head? = some a → ∀ y ∈ L, a.global ≤ y.global
  | [], _ | [_], _ => by simp
  | a :: b :: l, h => by
    simp only [scanPorts] at h
    have ⟨hab, ht, hr⟩ : a.global ≤ b.global ∧
        (a.global = b.global → a.terminal = true ∧ b.terminal = true) ∧
        scanPorts N (b :: l) = none := by
      split_ifs at h <;> grind
    obtain ⟨ihp, ihh⟩ := scanPorts_sound hr
    have hb := ihh b rfl
    grind

private theorem scanProbes_eq_none {parts : List.IndexTree Indexed} :
    ∀ {j : ℕ} {as : List ProbeAssignment} {qs : List Probe}, scanProbes parts j as qs = none →
      ∀ a q, (a, q) ∈ as.zip qs → ∃ x, parts.get? a.part = some x ∧
        x.probeCheck a.probe = true ∧ renameProbe x a.probe = q
  | _, [], _, _ | _, _ :: _, [], _ => by simp
  | j, a :: as, q :: qs, h => by
    simp only [scanProbes] at h
    split at h
    · cases h
    · split_ifs at h with hc
      intro a' q' hm
      rcases List.mem_cons.1 hm with he | hm
      · cases he
        exact ⟨_, ‹_›, by simpa using hc⟩
      · exact scanProbes_eq_none h a' q' hm

/-- Each local node has a use, flagged as a terminal only if it is one. -/
private theorem mem_usesFrom (p : ℕ) : ∀ (gs ts : List ℕ) (k i : ℕ) (hi : i < gs.length),
    ∃ b, (⟨gs[i], p, k + i, b⟩ : NodeUse) ∈ usesFrom p ts k gs ∧ (b = true → k + i ∈ ts)
  | [], _, _, _, hi => absurd hi (by simp)
  | g :: gs, ts, k, 0, _ =>
    ⟨_, List.mem_cons_self, fun hb =>
      (List.dropWhile_sublist _).subset (List.mem_of_mem_head? (by simpa using hb))⟩
  | g :: gs, ts, k, i + 1, hi => by
    obtain ⟨b, hm, hb⟩ := mem_usesFrom p gs (ts.dropWhile fun t => decide (t < k)) (k + 1) i
      (by simpa using hi)
    have e : k + (i + 1) = k + 1 + i := by omega
    exact ⟨b, e ▸ List.mem_cons_of_mem _ hm, fun h => e ▸ (List.dropWhile_sublist _).subset (hb h)⟩

/-- Facts that a checked decomposition establishes. -/
structure Facts (N : ParsedNetlist) (D : Decomposition) : Prop where
  /-- Each part's node map has one entry per local node. -/
  nodeMap_length : ∀ P ∈ D.parts, P.nodeMap.length = P.netlist.nodes
  /-- Each part's branch map has one entry per local branch. -/
  branchMap_length : ∀ P ∈ D.parts, P.branchMap.length = P.netlist.branches.length
  /-- Each part's local netlist passes `Netlist.check`. -/
  netlist_check : ∀ P ∈ D.parts, P.netlist.check = true
  /-- Every node map entry is a non-ground global node of `N`. -/
  nodeMap_range : ∀ P ∈ D.parts, ∀ g ∈ P.nodeMap, g ≠ 0 ∧ g ≤ N.netlist.nodes
  /-- Every input map entry is in range of `N.netlist.inputs`. -/
  inputMap_range : ∀ P ∈ D.parts, ∀ g ∈ P.inputMap, g < N.netlist.inputs
  /-- Each part's sorted node map is strictly increasing. -/
  sorted : ∀ P ∈ D.parts, isSortedLT (List.sortBy (fun a b => decide (a ≤ b)) P.nodeMap) = true
  /-- The renamed part branches form a permutation of the indexed global branches. -/
  branches : (branchEntries D).Perm
    ((List.range N.netlist.branches.length).zip N.netlist.branches)
  /-- Distinct node uses sharing a global node must be terminals. -/
  ports : ∀ x ∈ nodeUses D, ∀ y ∈ nodeUses D, x ≠ y → x.global = y.global → x.terminal = true
  /-- Every probe assignment points to an existing well-formed local probe renaming to the
  corresponding global probe. -/
  probes : ∀ a q, (a, q) ∈ D.probes.zip N.probes → ∃ P, D.parts[a.part]? = some P ∧
    a.probe.check P.netlist = true ∧ renameProbe (Indexed.ofPart P) a.probe = q
  /-- Every terminal of each part is a non-ground local node of that part. -/
  terminals_range : ∀ P ∈ D.parts, ∀ k ∈ P.terminals, k ≠ 0 ∧ k ≤ P.netlist.nodes

/-- Extract `Facts N D` from a passing decomposition check `D.check N = true`. -/
theorem facts (h : D.check N = true) : Facts N D := by
  simp only [check, Option.isNone_iff_eq_none, validate, Option.or_eq_none_iff] at h
  obtain ⟨hp, hb, hP, hpr⟩ := h
  have hp' P hP := (checkParts_eq_none hp P hP).elim fun _ => checkPart_eq_none
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    List.range_eq_range' ▸ scanBranches_eq_none hb ▸ (List.perm_sortBy _ _).symm,
    fun x hx y hy => (scanPorts_sound hP).1 x ((List.perm_sortBy _ _).mem_iff.2 hx) y
      ((List.perm_sortBy _ _).mem_iff.2 hy),
    fun a q hq => by
      obtain ⟨_, hx, hc, hr⟩ := scanProbes_eq_none hpr a q hq
      simp only [List.IndexTree.get?_ofList, List.getElem?_map, Option.map_eq_some_iff] at hx
      obtain ⟨P, hP, rfl⟩ := hx
      exact ⟨P, hP, Indexed.probeCheck_ofPart (hp' P (List.mem_of_getElem? hP)).2.1 _ ▸ hc, hr⟩,
    ?_⟩
  all_goals exact fun P hP => by grind [hp' P hP]

/-- **The node maps of a checked decomposition are injective.** -/
theorem nodup_nodeMap_of_check (h : D.check N = true) : ∀ P ∈ D.parts, P.nodeMap.Nodup :=
  fun P hP => (List.perm_sortBy _ P.nodeMap).nodup_iff.1
    ((isSortedLT_iff _).1 ((facts h).sorted P hP)).nodup

/-- **The parts of a checked decomposition are well-formed** (`Cslib.Electrical.Netlist.check`:
their branches refer to existing local nodes and inputs and have supported values), and their
input maps send every input port to an input of the netlist. -/
theorem netlist_check_of_check (h : D.check N = true) :
    ∀ P ∈ D.parts, P.netlist.check = true ∧ ∀ g ∈ P.inputMap, g < N.netlist.inputs :=
  fun P hP => ⟨(facts h).netlist_check P hP, (facts h).inputMap_range P hP⟩

private theorem Facts.branch_eq (hF : Facts N D) (p : Fin D.parts.length)
    (l : Fin (D.part p).netlist.branches.length) :
    ∃ h : (D.parts.get p).branchMap.getD l 0 < N.netlist.branches.length,
      N.netlist.branches.get ⟨_, h⟩ =
        ((D.part p).netlist.branches.get l).rename (D.part p).node (D.part p).input := by
  have hl : (l : ℕ) < D.parts[(p : ℕ)].branchMap.length :=
    (hF.branchMap_length _ (List.getElem_mem _)).symm ▸ l.isLt
  have hm : ((D.parts.get p).branchMap.getD l 0,
      ((D.part p).netlist.branches.get l).rename (D.part p).node (D.part p).input) ∈
        branchEntries D := by
    rw [branchEntries_eq]
    refine List.mem_flatMap.2 ⟨D.parts[(p : ℕ)], List.getElem_mem _,
      List.mem_iff_getElem.2 ⟨l, by simpa [part, hl] using l.isLt, ?_⟩⟩
    simp only [part, List.get_eq_getElem, List.getElem_zip, List.getElem_map,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
    rfl
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 (hF.branches.mem_iff.1 hm)
  simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  exact ⟨by simpa using hi, by simpa using he⟩

private theorem Facts.surj (hF : Facts N D) (j : Fin N.netlist.branches.length) :
    ∃ p : Fin D.parts.length, ∃ l : Fin (D.part p).netlist.branches.length,
      (D.parts.get p).branchMap.getD l 0 = j := by
  have hm : ((j : ℕ), N.netlist.branches.get j) ∈ branchEntries D :=
    hF.branches.mem_iff.2 (List.mem_iff_getElem.2 ⟨j, by simp, by simp⟩)
  rw [branchEntries_eq] at hm
  obtain ⟨P, hP, hz⟩ := List.mem_flatMap.1 hm
  obtain ⟨l, hl, hlj⟩ := List.mem_iff_getElem.1 (List.of_mem_zip hz).1
  obtain ⟨p, rfl⟩ := List.mem_iff_get.1 hP
  exact ⟨p, ⟨l, hF.branchMap_length _ (List.get_mem _ _) ▸ hl⟩,
    by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some, hlj]⟩

private theorem Facts.card (hF : Facts N D) :
    ∑ p : Fin D.parts.length, (D.part p).netlist.branches.length =
      N.netlist.branches.length := by
  have h₁ := hF.branches.length_eq
  simp only [List.length_zip, List.length_range, min_self, branchEntries_eq,
    List.length_flatMap] at h₁
  rw [← h₁, List.map_congr_left (g := fun P => P.netlist.branches.length)
    fun P hP => by simp [hF.branchMap_length P hP], ← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) (by simp [part])

private theorem node_eq (p : Fin D.parts.length) (k : Fin (D.part p).netlist.nodes)
    (hk : (k : ℕ) < D.parts[(p : ℕ)].nodeMap.length) :
    (D.part p).node ((k : ℕ) + 1) = D.parts[(p : ℕ)].nodeMap[(k : ℕ)] := by
  rw [Part.node, ite_eq_left ⟨Nat.add_one_ne_zero _, k.isLt⟩]
  simp [part, List.getD_eq_getElem?_getD, hk]

private theorem Facts.nodeMap_length' (hF : Facts N D) (p : Fin D.parts.length)
    (k : Fin (D.part p).netlist.nodes) : (k : ℕ) < D.parts[(p : ℕ)].nodeMap.length :=
  (hF.nodeMap_length _ (List.getElem_mem _)).symm ▸ k.isLt

/-- Each non-ground local node of a part maps to a non-ground global node of `N`. -/
theorem Facts.node_range (hF : Facts N D) (p : Fin D.parts.length)
    (k : Fin (D.part p).netlist.nodes) :
    (D.part p).node ((k : ℕ) + 1) ≠ 0 ∧ (D.part p).node ((k : ℕ) + 1) ≤ N.netlist.nodes := by
  rw [node_eq p k (hF.nodeMap_length' p k)]
  exact hF.nodeMap_range _ (List.getElem_mem _) _ (List.getElem_mem _)

/-- The global position of each local branch. -/
def Facts.glob (hF : Facts N D)
    (x : Σ p : Fin D.parts.length, Fin (D.part p).netlist.branches.length) :
    Fin N.netlist.branches.length :=
  ⟨_, (hF.branch_eq x.fst x.snd).1⟩

/-- The global branch at `hF.glob x` is the renaming of the local branch `x.2` in part `x.1`. -/
theorem Facts.get_glob (hF : Facts N D)
    (x : Σ p : Fin D.parts.length, Fin (D.part p).netlist.branches.length) :
    N.netlist.branches.get (hF.glob x) = ((D.part x.1).netlist.branches.get x.2).rename
      (D.part x.1).node (D.part x.1).input :=
  (hF.branch_eq x.fst x.snd).2

/-- The local branches of the parts are in bijection with the branches of the netlist. -/
noncomputable def Facts.equiv (hF : Facts N D) :
    (Σ p : Fin D.parts.length, Fin (D.part p).netlist.branches.length) ≃
      Fin N.netlist.branches.length :=
  Equiv.ofBijective hF.glob ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun j => (hF.surj j).elim fun p ⟨l, hl⟩ => ⟨⟨p, l⟩, Fin.ext hl⟩,
      by simp [Fintype.card_sigma, hF.card]⟩)

/-- Applying `hF.equiv` agrees with `hF.glob`. -/
theorem Facts.equiv_apply (hF : Facts N D)
    (x : Σ p : Fin D.parts.length, Fin (D.part p).netlist.branches.length) :
    hF.equiv x = hF.glob x := by rfl

/-- Restriction of global branch currents reads `I` at `hF.glob ⟨p, l⟩`. -/
theorem Facts.restrictCur_eq (hF : Facts N D) {α : Type*} [Zero α]
    (I : ℝ → Fin N.netlist.branches.length → α)
    (p : Fin D.parts.length) (t : ℝ) (l : Fin (D.part p).netlist.branches.length) :
    D.restrictCur I p t l = I t (hF.glob ⟨p, l⟩) := by
  simp only [restrictCur, dite_eq_left (hF.branch_eq p l).1, glob]

/-- The KCL sum of the netlist at a non-ground node is the sum of the terminal currents of the
parts at the local nodes sent there. -/
theorem Facts.kcl_sum (hF : Facts N D) {K : Type*} [DivisionRing K] [CharZero K]
    (I : ℝ → Fin N.netlist.branches.length → K) (t : ℝ) (g : Fin N.netlist.nodes) :
    ∑ j, ((N.netlist.branches.get j).incidence ((g : ℕ) + 1) : K) * I t j =
      ∑ p, ∑ k ∈ univ.filter (fun k : Fin (D.part p).netlist.nodes =>
          (D.part p).node ((k : ℕ) + 1) = (g : ℕ) + 1),
        (D.part p).netlist.terminalCurrent (D.restrictCur I p t) ((k : ℕ) + 1) := by
  rw [← hF.equiv.sum_comp, Fintype.sum_sigma]
  refine sum_congr rfl fun p _ => ?_
  rw [← Part.sum_incidence_rename _ _ (Nat.add_one_ne_zero _)]
  simp only [hF.restrictCur_eq, hF.equiv_apply, hF.get_glob]

/-- Each global branch law is equivalent to the corresponding local branch law under
`D.restrictPot` and `D.restrictCur`. -/
theorem Facts.law_iff (hF : Facts N D) {u : ℝ → Fin N.netlist.inputs → ℝ}
    {Φ : ℝ → Fin N.netlist.nodes → ℝ}
    (I : ℝ → Fin N.netlist.branches.length → ℝ) (s : Set ℝ) (t : ℝ) (p : Fin D.parts.length)
    (l : Fin (D.part p).netlist.branches.length) :
    (N.netlist.branches.get (hF.glob ⟨p, l⟩)).elem.Law
        (fun τ => potential (Φ τ) (N.netlist.branches.get (hF.glob ⟨p, l⟩)).pos -
          potential (Φ τ) (N.netlist.branches.get (hF.glob ⟨p, l⟩)).neg)
        (fun τ => I τ (hF.glob ⟨p, l⟩)) Φ u s t ↔
      ((D.part p).netlist.branches.get l).elem.Law
        (fun τ => potential (D.restrictPot Φ p τ) ((D.part p).netlist.branches.get l).pos -
          potential (D.restrictPot Φ p τ) ((D.part p).netlist.branches.get l).neg)
        (fun τ => D.restrictCur I p τ l) (D.restrictPot Φ p) ((D.part p).inputSignal u) s t := by
  simp only [hF.restrictCur_eq, hF.get_glob]
  exact Part.law_rename_iff _ (fun _ _ => rfl) u _ _ s t

/-- Distinct local nodes of the parts have distinct images, unless both are terminals. -/
theorem Facts.port (hF : Facts N D) {p q : Fin D.parts.length}
    {k : Fin (D.part p).netlist.nodes}
    {k' : Fin (D.part q).netlist.nodes} (hk : (k : ℕ) + 1 ∉ (D.part p).terminals)
    (hne : ¬ (p = q ∧ (k : ℕ) = k')) :
    (D.part q).node ((k' : ℕ) + 1) ≠ (D.part p).node ((k : ℕ) + 1) := by
  have mem (r : Fin D.parts.length) (j : Fin (D.part r).netlist.nodes) : ∃ b,
      (⟨(D.part r).node ((j : ℕ) + 1), r, (j : ℕ) + 1, b⟩ : NodeUse) ∈ nodeUses D ∧
        (b = true → (j : ℕ) + 1 ∈ (D.part r).terminals) := by
    obtain ⟨b, hm, hb⟩ := mem_usesFrom r D.parts[(r : ℕ)].nodeMap
      (List.sortBy (fun a b => decide (a ≤ b)) D.parts[(r : ℕ)].terminals) 1 j
      (hF.nodeMap_length' r j)
    exact ⟨b, List.mem_flatMap.2 ⟨(D.parts.get r, r), by simp [List.mem_zipIdx_iff_getElem?],
        by simpa [node_eq r j (hF.nodeMap_length' r j), Nat.add_comm] using hm⟩,
      fun h => (List.perm_sortBy _ _).mem_iff.1 (Nat.add_comm 1 j ▸ hb h)⟩
  intro he
  obtain ⟨b, hmb, hb⟩ := mem p k
  obtain ⟨b', hmb', -⟩ := mem q k'
  exact hk (hb (hF.ports _ hmb _ hmb' (by grind) he.symm))

end Soundness

end Cslib.Electrical.Text.Decomposition
