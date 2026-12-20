/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.MinIsolation
import Mathlib.Data.Fintype.BigOperators

/-!
# Reinhardt–Allender double counting on layered semi-unbounded circuits

Combinatorial foundation for cslib-frontier
([ReinhardtAllender2000], Section 3; [Hoza2026NLUL]): given a finite normal-form
`LayeredSemiUnboundedCircuit` `C` and a gate weighting `w : G → ℕ` that vanishes on leaves and OR
gates (such as `C.generatedGateWeight seed`):

* `LayerSummary`: the exact count and sum of minimum proof-tree weights across all satisfied AND
  gates at AND-level `m` (odd layer `2 * m + 1`).
* `IsMinIsolatingUpTo` & `HasOrTie`: layer-bounded min-isolation and minimum-weight ties at OR
  gates. Isolation holds unconditionally through layer `1` (`isMinIsolatingUpTo_one`), advances
  from layer `2 * m + 1` to `2 * m + 3` whenever every OR gate at layer `2 * m + 2` is tie-free
  (`isMinIsolatingUpTo_succ_of_not_hasOrTie`), and characterizes global `IsMinIsolating` exactly
  (`isMinIsolating_iff_forall_not_hasOrTie`).
* `ProofTree.orChoices` & `dfsEval`: exact stack-based pre-order DFS serialization of proof trees,
  giving a bijection between `ProofTree C g` and valid DFS transcripts with exact weight recovery
  (`dfsEval_eq_some_iff`, `ProofTree.orChoices_injective`).
* `existsUnique_scan_of_summary` & `scanOrFold_eq`: assuming `IsMinIsolatingUpTo C w (2 * m + 1)`,
  there is a **unique** transcript guessing proof trees for gates at layer `2 * m + 1` whose count
  and total weight match `layerSummary C w m`. Folding over this unique transcript decides `C.Eval`,
  computes `minWeight`, and detects `HasOrTie` at every OR gate on layer `2 * m + 2`, and hence
  advances to `layerSummary C w (m + 1)` (`layerSummary_succ_eq`).

## Main definitions

* `Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit.LayerSummary`: `(count, sum)` layer summary.
* `Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit.minWeight`: minimum proof-tree weight under
  an arbitrary gate weighting `w`.
* `Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit.IsMinIsolatingUpTo`: min-isolation through
  layer `L`.
* `Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit.HasOrTie`: two distinct satisfied children
  of an OR gate attaining the minimum child weight.
* `Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit.layerSummary`: exact `(count, sum)` at
  AND-level `m`.
* `Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit.ProofTree.orChoices` & `dfsEval`:
  pre-order stack DFS serialization of proof trees.
* `Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit.ScanOrResult`, `scanOrFold`: OR-gate verdict,
  minimum weight, and tie fold over a layer-`m` transcript.

## Main results

* `Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit.isMinIsolating_iff_forall_not_hasOrTie`:
  global min-isolation equals tie-freeness at every OR gate.
* `Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit.dfsEval_eq_some_iff`: exact bijection between
  valid DFS choice streams and `ProofTree C g`.
* `Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit.existsUnique_layerTranscript_of_summary`:
  uniqueness of the `(count, sum)`-matching layer-`m` scan transcript under layer-bounded
  min-isolation.
* `Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit.scanOrFold_eq_of_summary`: exact OR-gate
  evaluation, minimum weight, and tie detection on the unique passing transcript.
* `Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit.ProofTree.weight_lt_of_bound`: normal-form
  proof-tree weight upper bound `< 2 ^ (K + 1) * B`.

## References

* [K. Reinhardt, E. Allender, *Making Nondeterminism Unambiguous*][ReinhardtAllender2000]
* [W. M. Hoza, *Nondeterministic and Unambiguous Logarithmic Space*][Hoza2026NLUL]
-/

public section

namespace Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

open Finset

/-! ### Minimum proof-tree weights under an arbitrary gate weighting -/

section MinWeight

variable {G : Type*} [Finite G] (C : LayeredSemiUnboundedCircuit G) (w : G → ℕ)

private noncomputable def treeFinset (g : G) : Finset (ProofTree C g) :=
  @Finset.univ (ProofTree C g) (Fintype.ofFinite _)

private theorem mem_treeFinset {g : G} (t : ProofTree C g) : t ∈ C.treeFinset g :=
  @Finset.mem_univ _ (Fintype.ofFinite _) t

private theorem treeFinset_nonempty {g : G} (hg : C.Eval g) : (C.treeFinset g).Nonempty := by
  obtain ⟨t⟩ := (C.eval_iff_nonempty_proofTree g).mp hg
  exact ⟨t, C.mem_treeFinset t⟩

/-- Minimum proof-tree weight of a satisfied gate `g` under an arbitrary gate weighting `w`. -/
noncomputable def minWeight {g : G} (hg : C.Eval g) : ℕ :=
  ((C.treeFinset g).image fun t => t.weight w).min' ((C.treeFinset_nonempty hg).image _)

theorem minWeight_le {g : G} (hg : C.Eval g) (t : ProofTree C g) :
    C.minWeight w hg ≤ t.weight w :=
  min'_le _ _ (mem_image_of_mem _ (C.mem_treeFinset t))

theorem minWeight_eq_of_isMinOn {g : G} (hg : C.Eval g) {t : ProofTree C g}
    (ht : IsMinOn (ProofTree.weight w) Set.univ t) :
    C.minWeight w hg = t.weight w := by
  obtain ⟨t', -, ht'⟩ := mem_image.mp (min'_mem _ ((C.treeFinset_nonempty hg).image
    fun q => q.weight w))
  exact le_antisymm (C.minWeight_le w hg t) (by
    rw [minWeight, ← ht']
    exact isMinOn_univ_iff.mp ht t')

theorem exists_isMinOn_proofTree {g : G} (hg : C.Eval g) :
    ∃ t : ProofTree C g, IsMinOn (ProofTree.weight w) Set.univ t := by
  obtain ⟨t, -, ht⟩ := mem_image.mp (min'_mem _ ((C.treeFinset_nonempty hg).image
    fun q => q.weight w))
  refine ⟨t, isMinOn_univ_iff.mpr fun q => ?_⟩
  rw [ht]
  exact C.minWeight_le w hg q

theorem isMinOn_iff_weight_eq_minWeight {g : G} (hg : C.Eval g) (t : ProofTree C g) :
    IsMinOn (ProofTree.weight w) Set.univ t ↔ t.weight w = C.minWeight w hg := by
  constructor
  · intro ht
    exact (C.minWeight_eq_of_isMinOn w hg ht).symm
  · intro h
    exact isMinOn_univ_iff.mpr fun q => h.symm ▸ C.minWeight_le w hg q

theorem minWeight_seededGateWeight {ℓ : ℕ} (code : G → Fin ℓ → Bool) (seed : Fin ℓ → Bool)
    {g : G} (hg : C.Eval g) :
    C.minWeight (C.seededGateWeight code seed) hg = C.minProofTreeWeight code seed hg := by
  obtain ⟨t, ht⟩ := C.exists_isMinOn_proofTree (C.seededGateWeight code seed) hg
  rw [C.minWeight_eq_of_isMinOn _ hg ht, C.minProofTreeWeight_eq_of_isMinOn code seed hg ht]

theorem minWeight_leaf {g : G} (hkind : C.kind g = .leaf true) (hg : C.Eval g) :
    C.minWeight w hg = w g := by
  have hmin : IsMinOn (ProofTree.weight w) Set.univ (ProofTree.leaf hkind) :=
    isMinOn_univ_iff.mpr fun q => by
      cases q with
      | leaf _ => exact le_rfl
      | _ => cases hkind.symm.trans ‹_›
  exact C.minWeight_eq_of_isMinOn w hg hmin

theorem minWeight_andUnary {g c : G} (hkind : C.kind g = .and (.unary c))
    (hg : C.Eval g) (hc : C.Eval c) :
    C.minWeight w hg = w g + C.minWeight w hc := by
  obtain ⟨tc, htc⟩ := C.exists_isMinOn_proofTree w hc
  have htg : IsMinOn (ProofTree.weight w) Set.univ (.andUnary hkind tc) :=
    (isMinOn_andUnary_iff w hkind tc).mpr htc
  rw [C.minWeight_eq_of_isMinOn w hg htg, C.minWeight_eq_of_isMinOn w hc htc]
  rfl

theorem minWeight_andBinary {g l r : G} (hkind : C.kind g = .and (.binary l r))
    (hg : C.Eval g) (hl : C.Eval l) (hr : C.Eval r) :
    C.minWeight w hg = w g + C.minWeight w hl + C.minWeight w hr := by
  obtain ⟨tl, htl⟩ := C.exists_isMinOn_proofTree w hl
  obtain ⟨tr, htr⟩ := C.exists_isMinOn_proofTree w hr
  have htg : IsMinOn (ProofTree.weight w) Set.univ (.andBinary hkind tl tr) :=
    (isMinOn_andBinary_iff w hkind tl tr).mpr ⟨htl, htr⟩
  rw [C.minWeight_eq_of_isMinOn w hg htg, C.minWeight_eq_of_isMinOn w hl htl,
    C.minWeight_eq_of_isMinOn w hr htr]
  rfl

theorem minWeight_or_le {g c : G} (hkind : C.kind g = .or) (hch : C.orChild g c)
    (hg : C.Eval g) (hc : C.Eval c) :
    C.minWeight w hg ≤ w g + C.minWeight w hc := by
  obtain ⟨tc, htc⟩ := C.exists_isMinOn_proofTree w hc
  rw [C.minWeight_eq_of_isMinOn w hc htc]
  exact C.minWeight_le w hg (.orChoice hkind hch tc)

theorem exists_orChild_minWeight {g : G} (hkind : C.kind g = .or) (hg : C.Eval g) :
    ∃ c, C.orChild g c ∧ ∃ hc : C.Eval c, C.minWeight w hg = w g + C.minWeight w hc := by
  obtain ⟨t, ht⟩ := C.exists_isMinOn_proofTree w hg
  cases t with
  | orChoice h' hch sub =>
    have hc : C.Eval _ := (C.eval_iff_nonempty_proofTree _).mpr ⟨sub⟩
    have hsub := isMinOn_orChoice_sub w h' hch ht
    refine ⟨_, hch, hc, ?_⟩
    rw [C.minWeight_eq_of_isMinOn w hg ht, C.minWeight_eq_of_isMinOn w hc hsub]
    rfl
  | _ => cases hkind.symm.trans ‹_›

end MinWeight

/-! ### Layer-bounded min-isolation and OR-gate tie characterization -/

section Isolation

variable {G : Type*} (C : LayeredSemiUnboundedCircuit G) (w : G → ℕ)

/-- Min-isolation restricted to gates at layers at most `L`. -/
@[expose] def IsMinIsolatingUpTo (L : ℕ) : Prop :=
  ∀ g : G, C.layer g ≤ L → C.Eval g → ∃! t : ProofTree C g, IsMinOn (ProofTree.weight w) Set.univ t

/-- An OR gate `g` has a minimum-weight tie under `w` when two distinct satisfied children both
attain the minimum child proof-tree weight of `g`. -/
@[expose] def HasOrTie [Finite G] (g : G) : Prop :=
  ∃ u v : G, C.orChild g u ∧ C.orChild g v ∧ u ≠ v ∧
    ∃ (hu : C.Eval u) (hv : C.Eval v),
      C.minWeight w hu = C.minWeight w hv ∧
      ∀ c, C.orChild g c → ∀ hc : C.Eval c, C.minWeight w hu ≤ C.minWeight w hc

/-- In normal form, layers `0` (leaves) and `1` (AND gates above leaves) are unconditionally
min-isolated under every weighting `w`. -/
theorem isMinIsolatingUpTo_one [Finite G] (hnorm : C.InNormalForm) :
    C.IsMinIsolatingUpTo w 1 := by
  intro g hle hg
  obtain ⟨p, hp⟩ := C.exists_isMinOn_proofTree w hg
  refine ⟨p, hp, fun q _ => ?_⟩
  have leaf_uniq : ∀ {x : G}, C.layer x = 0 → ∀ (t₁ t₂ : ProofTree C x), t₁ = t₂ := by
    intro x hx t₁ t₂
    obtain ⟨b, hb⟩ := hnorm.leaf_of_layer_zero hx
    cases t₁ with
    | leaf h₁ =>
      cases t₂ with
      | leaf h₂ => rfl
      | _ => cases h₁.symm.trans ‹_›
    | _ => cases hb.symm.trans ‹_›
  cases p with
  | leaf h₁ =>
    cases q with
    | leaf _ => rfl
    | _ => cases h₁.symm.trans ‹_›
  | @andUnary _ c₁ h₁ sub₁ =>
    cases q with
    | @andUnary _ c₂ h₂ sub₂ =>
      cases h₁.symm.trans h₂
      have hc0 : C.layer c₁ = 0 := by have := C.layer_andUnary h₁; omega
      rw [leaf_uniq hc0 sub₂ sub₁]
    | _ => cases h₁.symm.trans ‹_›
  | @andBinary _ l₁ r₁ h₁ l₁t r₁t =>
    cases q with
    | @andBinary _ l₂ r₂ h₂ l₂t r₂t =>
      cases h₁.symm.trans h₂
      have hlr := C.layer_andBinary h₁
      have hl0 : C.layer l₁ = 0 := by omega
      have hr0 : C.layer r₁ = 0 := by omega
      rw [leaf_uniq hl0 l₂t l₁t, leaf_uniq hr0 r₂t r₁t]
    | _ => cases h₁.symm.trans ‹_›
  | orChoice h₁ _ _ =>
    obtain ⟨hpos, k, hk⟩ := hnorm.pos_even_of_or h₁
    omega

/-- Tie-freeness on OR-layer `2 * m + 2` advances `IsMinIsolatingUpTo` from `2 * m + 1` to
`2 * m + 3`. -/
theorem isMinIsolatingUpTo_succ_of_not_hasOrTie [Finite G] (hnorm : C.InNormalForm) {m : ℕ}
    (hprev : C.IsMinIsolatingUpTo w (2 * m + 1))
    (hnotie : ∀ g : G, C.layer g = 2 * m + 2 → ¬C.HasOrTie w g) :
    C.IsMinIsolatingUpTo w (2 * m + 3) := by
  have horLayer : C.IsMinIsolatingUpTo w (2 * m + 2) := by
    intro g hle hg
    by_cases hlt : C.layer g ≤ 2 * m + 1
    · exact hprev g hlt hg
    · have hgl : C.layer g = 2 * m + 2 := by omega
      have hkind : C.kind g = .or := hnorm.or_of_pos_even (by omega) ⟨m + 1, by omega⟩
      obtain ⟨p, hp⟩ := C.exists_isMinOn_proofTree w hg
      refine ⟨p, hp, fun q hq => ?_⟩
      cases p with
      | @orChoice _ c₁ h₁ hc₁ sub₁ =>
        cases q with
        | @orChoice _ c₂ h₂ hc₂ sub₂ =>
          have hs₁ := isMinOn_orChoice_sub w h₁ hc₁ hp
          have hs₂ := isMinOn_orChoice_sub w h₁ hc₂ hq
          have hev₁ : C.Eval c₁ := (C.eval_iff_nonempty_proofTree c₁).mpr ⟨sub₁⟩
          have hev₂ : C.Eval c₂ := (C.eval_iff_nonempty_proofTree c₂).mpr ⟨sub₂⟩
          have hweq : C.minWeight w hev₁ = C.minWeight w hev₂ := by
            rw [C.minWeight_eq_of_isMinOn w hev₁ hs₁, C.minWeight_eq_of_isMinOn w hev₂ hs₂]
            have hle₁ := isMinOn_univ_iff.mp hp (.orChoice h₁ hc₂ sub₂)
            have hle₂ := isMinOn_univ_iff.mp hq (.orChoice h₁ hc₁ sub₁)
            simp only [ProofTree.weight] at hle₁ hle₂
            omega
          have hminChild : ∀ c, C.orChild g c → ∀ hc : C.Eval c,
              C.minWeight w hev₁ ≤ C.minWeight w hc := fun c hch hc => by
            obtain ⟨tc, htc⟩ := C.exists_isMinOn_proofTree w hc
            rw [C.minWeight_eq_of_isMinOn w hev₁ hs₁, C.minWeight_eq_of_isMinOn w hc htc]
            have := isMinOn_univ_iff.mp hp (.orChoice h₁ hch tc)
            simp only [ProofTree.weight] at this
            omega
          have hcEq : c₁ = c₂ := by
            by_contra hne
            exact hnotie g hgl ⟨c₁, c₂, hc₁, hc₂, hne, hev₁, hev₂, hweq, hminChild⟩
          subst hcEq
          have hlc : C.layer c₁ ≤ 2 * m + 1 := by have := C.layer_orChild h₁ hc₁; omega
          obtain ⟨_, _, huniq⟩ := hprev c₁ hlc hev₁
          rw [(huniq _ hs₂).trans (huniq _ hs₁).symm]
        | _ => cases h₁.symm.trans ‹_›
      | _ => cases hkind.symm.trans ‹_›
  intro g hle hg
  by_cases hlt : C.layer g ≤ 2 * m + 2
  · exact horLayer g hlt hg
  · have hgl : C.layer g = 2 * m + 3 := by omega
    obtain ⟨inp, hkind⟩ := hnorm.and_of_odd ⟨m + 1, by omega⟩
    obtain ⟨p, hp⟩ := C.exists_isMinOn_proofTree w hg
    refine ⟨p, hp, fun q hq => ?_⟩
    cases p with
    | @andUnary _ c₁ h₁ sub₁ =>
      cases q with
      | @andUnary _ c₂ h₂ sub₂ =>
        cases h₁.symm.trans h₂
        have hlc : C.layer c₁ ≤ 2 * m + 2 := by have := C.layer_andUnary h₁; omega
        obtain ⟨_, _, huniq⟩ := horLayer c₁ hlc ((C.eval_andUnary h₁).mp hg)
        rw [(huniq _ ((isMinOn_andUnary_iff w h₁ sub₂).mp hq)).trans
          (huniq _ ((isMinOn_andUnary_iff w h₁ sub₁).mp hp)).symm]
      | _ => cases h₁.symm.trans ‹_›
    | @andBinary _ l₁ r₁ h₁ tl₁ tr₁ =>
      cases q with
      | @andBinary _ l₂ r₂ h₂ tl₂ tr₂ =>
        cases h₁.symm.trans h₂
        have hlr := C.layer_andBinary h₁
        have ⟨hevl, hevr⟩ := (C.eval_andBinary h₁).mp hg
        obtain ⟨_, _, huniqL⟩ := horLayer l₁ (by omega) hevl
        obtain ⟨_, _, huniqR⟩ := horLayer r₁ (by omega) hevr
        obtain ⟨hl₁, hr₁⟩ := (isMinOn_andBinary_iff w h₁ tl₁ tr₁).mp hp
        obtain ⟨hl₂, hr₂⟩ := (isMinOn_andBinary_iff w h₁ tl₂ tr₂).mp hq
        rw [(huniqL _ hl₂).trans (huniqL _ hl₁).symm,
          (huniqR _ hr₂).trans (huniqR _ hr₁).symm]
      | _ => cases h₁.symm.trans ‹_›
    | _ => cases hkind.symm.trans ‹_›

/-- A globally min-isolated weighting has no minimum-weight tie at any OR gate. -/
theorem not_hasOrTie_of_isMinIsolating [Finite G] (hiso : C.IsMinIsolating w) {g : G}
    (hkind : C.kind g = .or) : ¬C.HasOrTie w g := by
  rintro ⟨u, v, hcu, hcv, hne, hu, hv, heq, hmin⟩
  have hg : C.Eval g := (C.eval_or hkind).mpr ⟨u, hcu, hu⟩
  obtain ⟨tu, htu⟩ := C.exists_isMinOn_proofTree w hu
  obtain ⟨tv, htv⟩ := C.exists_isMinOn_proofTree w hv
  have hminU : IsMinOn (ProofTree.weight w) Set.univ (.orChoice hkind hcu tu) :=
    isMinOn_univ_iff.mpr fun q => by
      cases q with
      | @orChoice _ c h' hch sub =>
        have hc : C.Eval c := (C.eval_iff_nonempty_proofTree c).mpr ⟨sub⟩
        have := hmin c hch hc
        have := C.minWeight_le w hc sub
        have := C.minWeight_eq_of_isMinOn w hu htu
        simp only [ProofTree.weight]
        omega
      | _ => cases hkind.symm.trans ‹_›
  have hminV : IsMinOn (ProofTree.weight w) Set.univ (.orChoice hkind hcv tv) :=
    isMinOn_univ_iff.mpr fun q => by
      have hle := isMinOn_univ_iff.mp hminU q
      have hwu := C.minWeight_eq_of_isMinOn w hu htu
      have hwv := C.minWeight_eq_of_isMinOn w hv htv
      simp only [ProofTree.weight] at hle ⊢
      omega
  obtain ⟨_, _, huniq⟩ := hiso g hg
  have htree := (huniq _ hminU).trans (huniq _ hminV).symm
  cases htree
  exact hne rfl

/-- **Exact characterization of global min-isolation**: in normal form, a weighting `w` is
min-isolating iff no OR gate has a minimum-weight tie. -/
theorem isMinIsolating_iff_forall_not_hasOrTie [Finite G] (hnorm : C.InNormalForm) :
    C.IsMinIsolating w ↔ ∀ g : G, C.kind g = .or → ¬C.HasOrTie w g := by
  refine ⟨fun hiso g hg => C.not_hasOrTie_of_isMinIsolating w hiso hg, fun hnotie => ?_⟩
  have hup : ∀ m : ℕ, C.IsMinIsolatingUpTo w (2 * m + 1) := by
    intro m
    induction m with
    | zero => exact C.isMinIsolatingUpTo_one w hnorm
    | succ m ih =>
      exact C.isMinIsolatingUpTo_succ_of_not_hasOrTie w hnorm ih fun g hgl =>
        hnotie g (hnorm.or_of_pos_even (by omega) ⟨m + 1, by omega⟩)
  intro g hg
  exact hup (C.layer g) g (by omega) hg

end Isolation

/-! ### Exact layer summaries `(count, sum)` -/

/-- Summary `(count, sum)` of satisfied AND gates and their minimum proof-tree weights at one
AND-level of a normal-form circuit. -/
structure LayerSummary where
  /-- Number of satisfied AND gates at the layer. -/
  count : ℕ
  /-- Sum of minimum proof-tree weights across all satisfied AND gates at the layer. -/
  sum : ℕ
  deriving DecidableEq

section LayerSummaryDefs

variable {G : Type*} [Fintype G] (C : LayeredSemiUnboundedCircuit G) (w : G → ℕ)

open Classical in
/-- The finite set of satisfied gates at odd layer `2 * m + 1` (AND-level `m`). -/
@[expose] noncomputable def trueAndGatesAt (m : ℕ) : Finset G :=
  Finset.univ.filter fun u => C.layer u = 2 * m + 1 ∧ C.Eval u

open Classical in
/-- Exact `(count, sum)` summary for AND-level `m` (odd layer `2 * m + 1`). -/
@[expose] noncomputable def layerSummary (m : ℕ) : LayerSummary where
  count := (C.trueAndGatesAt m).card
  sum := ∑ u : G,
    if h : C.layer u = 2 * m + 1 ∧ C.Eval u then C.minWeight w h.2 else 0

/-- At `m = 0` (layer `1`), if leaves have weight `0`, the weight of every satisfied layer-`1` AND
gate equals `w u`. -/
theorem layerSummary_zero_of_leaf_zero (hnorm : C.InNormalForm)
    (hleaf : ∀ x b, C.kind x = .leaf b → w x = 0) :
    C.layerSummary w 0 =
      ⟨(C.trueAndGatesAt 0).card,
        ∑ u ∈ C.trueAndGatesAt 0, w u⟩ := by
  classical
  have hleaf_min {x : G} (hx0 : C.layer x = 0) (hx : C.Eval x) : C.minWeight w hx = 0 := by
    obtain ⟨b, hb⟩ := hnorm.leaf_of_layer_zero hx0
    have hbt : b = true := (C.eval_leaf hb).mp hx
    subst hbt
    rw [C.minWeight_leaf w hb hx, hleaf x true hb]
  unfold layerSummary
  congr 1
  rw [trueAndGatesAt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs with h
  · have h0 : C.layer u = 1 := h.1
    obtain ⟨inp, hkind⟩ := hnorm.and_of_odd ⟨0, by omega⟩
    cases inp with
    | unary c =>
      have hc0 : C.layer c = 0 := by have := C.layer_andUnary hkind; omega
      have hc : C.Eval c := (C.eval_andUnary hkind).mp h.2
      rw [C.minWeight_andUnary w hkind h.2 hc, hleaf_min hc0 hc, add_zero]
    | binary l r =>
      have hlr := C.layer_andBinary hkind
      obtain ⟨hl, hr⟩ := (C.eval_andBinary hkind).mp h.2
      rw [C.minWeight_andBinary w hkind h.2 hl hr, hleaf_min (by omega) hl,
        hleaf_min (by omega) hr, add_zero, add_zero]
  · rfl

/-- Advancing the layer summary from OR-layer `2 * m + 2` to AND-layer `2 * m + 3`. -/
theorem layerSummary_succ_eq (hnorm : C.InNormalForm) (m : ℕ)
    (orEval : G → Bool) (orMinW : G → ℕ)
    (hEval : ∀ g, C.layer g = 2 * m + 2 → (orEval g = true ↔ C.Eval g))
    (hMinW : ∀ g, C.layer g = 2 * m + 2 → ∀ hg : C.Eval g, orMinW g = C.minWeight w hg) :
    let contrib (u : G) : Bool × ℕ :=
      if C.layer u = 2 * m + 3 then
        match C.kind u with
        | .and (.unary c) => (orEval c, w u + orMinW c)
        | .and (.binary l r) => (orEval l && orEval r, w u + orMinW l + orMinW r)
        | _ => (false, 0)
      else (false, 0)
    C.layerSummary w (m + 1) =
      ⟨(Finset.univ.filter fun u => (contrib u).1 = true).card,
        ∑ u : G, if (contrib u).1 = true then (contrib u).2 else 0⟩ := by
  classical
  intro contrib
  have hcontrib (u : G) :
      ((contrib u).1 = true ↔ C.layer u = 2 * (m + 1) + 1 ∧ C.Eval u) ∧
      ∀ h : C.layer u = 2 * (m + 1) + 1 ∧ C.Eval u, (contrib u).2 = C.minWeight w h.2 := by
    by_cases hl : C.layer u = 2 * m + 3
    · have hl' : C.layer u = 2 * (m + 1) + 1 := by omega
      obtain ⟨inp, hkind⟩ := hnorm.and_of_odd ⟨m + 1, by omega⟩
      cases inp with
      | unary c =>
        have hcL : C.layer c = 2 * m + 2 := by have := C.layer_andUnary hkind; omega
        have heq : contrib u = (orEval c, w u + orMinW c) := by simp [contrib, hl, hkind]
        rw [heq]
        refine ⟨?_, fun h => ?_⟩
        · rw [hEval c hcL, C.eval_andUnary hkind]
          simp [hl']
        · have hc : C.Eval c := (C.eval_andUnary hkind).mp h.2
          rw [hMinW c hcL hc, C.minWeight_andUnary w hkind h.2 hc]
      | binary l r =>
        have hlr := C.layer_andBinary hkind
        have hlL : C.layer l = 2 * m + 2 := by omega
        have hrL : C.layer r = 2 * m + 2 := by omega
        have heq : contrib u = (orEval l && orEval r, w u + orMinW l + orMinW r) := by
          simp [contrib, hl, hkind]
        rw [heq]
        refine ⟨?_, fun h => ?_⟩
        · simp only [Bool.and_eq_true, hEval l hlL, hEval r hrL, C.eval_andBinary hkind, hl',
            true_and]
        · obtain ⟨hevL, hevR⟩ := (C.eval_andBinary hkind).mp h.2
          rw [hMinW l hlL hevL, hMinW r hrL hevR, C.minWeight_andBinary w hkind h.2 hevL hevR]
    · have heq : contrib u = (false, 0) := by simp [contrib, hl]
      rw [heq]
      exact ⟨by simp; omega, fun h => by omega⟩
  unfold layerSummary trueAndGatesAt
  congr 1
  · congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hcontrib u).1.symm
  · refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with h₁ h₂ h₂
    · exact ((hcontrib u).2 h₁).symm
    · exact absurd ((hcontrib u).1.mpr h₁) h₂
    · exact absurd ((hcontrib u).1.mp h₂) h₁
    · rfl

end LayerSummaryDefs

/-! ### Pre-order stack DFS serialization of proof trees -/

section DFS

variable {G : Type*} (C : LayeredSemiUnboundedCircuit G) (w : G → ℕ)

/-- Pre-order sequence of OR-gate child selections of a proof tree. -/
@[expose] def ProofTree.orChoices {C : LayeredSemiUnboundedCircuit G} :
    {g : G} → ProofTree C g → List G
  | _, .leaf _ => []
  | _, .andUnary _ sub => sub.orChoices
  | _, .andBinary _ left right => left.orChoices ++ right.orChoices
  | _, .orChoice (c := c) _ _ sub => c :: sub.orChoices

/-- Strictly decreasing potential `∑ (2 ^ (layer v + 1) - 1)` for stack-based proof-tree DFS. -/
@[expose] def dfsPotential (cur : G) (stk : List G) : ℕ :=
  (2 ^ (C.layer cur + 1) - 1) + (stk.map fun v => 2 ^ (C.layer v + 1) - 1).sum

lemma dfsPotential_pos (cur : G) (stk : List G) : 0 < C.dfsPotential cur stk := by
  unfold dfsPotential
  have := Nat.one_le_two_pow (n := C.layer cur)
  rw [pow_succ]
  omega

private theorem dfsPotential_lt_of_layer_lt {c cur : G} (stk : List G)
    (h : C.layer c < C.layer cur) : C.dfsPotential c stk < C.dfsPotential cur stk := by
  simp only [dfsPotential]
  have hpow : 2 ^ (C.layer c + 1) < 2 ^ (C.layer cur + 1) :=
    Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  have := Nat.one_le_two_pow (n := C.layer c + 1)
  omega

private theorem dfsPotential_andBinary_lt {cur l r : G} (stk : List G)
    (h : C.kind cur = .and (.binary l r)) :
    C.dfsPotential l (r :: stk) < C.dfsPotential cur stk := by
  have hlr := C.layer_andBinary h
  simp only [dfsPotential, List.map_cons, List.sum_cons]
  have hl : 2 ^ (C.layer l + 1) = 2 ^ C.layer cur := by rw [hlr.1]
  have hr : 2 ^ (C.layer r + 1) = 2 ^ C.layer cur := by rw [hlr.2]
  have : 2 ^ (C.layer cur + 1) = 2 ^ C.layer cur + 2 ^ C.layer cur := by rw [pow_succ, mul_two]
  have hpos : 1 ≤ 2 ^ C.layer cur := Nat.one_le_two_pow
  omega

/-- Pure stack-based pre-order DFS proof-tree verifier consuming OR-child choices from `choices`. -/
def dfsEval [DecidableRel C.orChild] (cur : G) (stk : List G) (acc : ℕ) (choices : List G) :
    Option (ℕ × List G) :=
  match _hk : C.kind cur with
  | .leaf true =>
    match stk with
    | [] => some (acc + w cur, choices)
    | next :: rest => dfsEval next rest (acc + w cur) choices
  | .leaf false => none
  | .and (.unary c) => dfsEval c stk (acc + w cur) choices
  | .and (.binary l r) => dfsEval l (r :: stk) (acc + w cur) choices
  | .or =>
    match choices with
    | [] => none
    | c :: rest =>
      if _hch : C.orChild cur c then dfsEval c stk (acc + w cur) rest else none
termination_by C.dfsPotential cur stk
decreasing_by
  · simp only [dfsPotential, List.map_cons, List.sum_cons]
    have := Nat.one_le_two_pow (n := C.layer cur)
    rw [pow_succ]
    omega
  · exact C.dfsPotential_lt_of_layer_lt stk (by have := C.layer_andUnary _hk; omega)
  · exact C.dfsPotential_andBinary_lt stk _hk
  · exact C.dfsPotential_lt_of_layer_lt stk (by have := C.layer_orChild _hk _hch; omega)

/-- Replaying `t.orChoices ++ rest` through `dfsEval` reduces cleanly to popping `stk` with
`acc + t.weight w`. -/
theorem dfsEval_orChoices [DecidableRel C.orChild] {g : G} (t : ProofTree C g)
    (stk : List G) (acc : ℕ) (rest : List G) :
    C.dfsEval w g stk acc (t.orChoices ++ rest) =
      match stk with
      | [] => some (acc + t.weight w, rest)
      | next :: tail => C.dfsEval w next tail (acc + t.weight w) rest := by
  induction t generalizing stk acc rest with
  | leaf hkind =>
    rw [dfsEval.eq_def]
    split <;> cases hkind.symm.trans ‹_›
    cases stk <;> simp [ProofTree.orChoices, ProofTree.weight]
  | andUnary hkind sub ih =>
    rw [dfsEval.eq_def]
    split <;> simp_all [ProofTree.orChoices, ProofTree.weight, Nat.add_assoc]
  | andBinary hkind left right ihl ihr =>
    rw [dfsEval.eq_def]
    split <;> cases hkind.symm.trans ‹_›
    simp only [ProofTree.orChoices, List.append_assoc, ProofTree.weight]
    rw [ihl (_ :: stk) (acc + w _) (right.orChoices ++ rest)]
    dsimp only
    rw [ihr stk (acc + w _ + left.weight w) rest]
    simp only [Nat.add_assoc]
  | orChoice hkind hch sub ih =>
    rw [dfsEval.eq_def]
    split <;> cases hkind.symm.trans ‹_›
    simp only [ProofTree.orChoices, List.cons_append, hch, ↓reduceDIte, ProofTree.weight,
      ← Nat.add_assoc]
    exact ih stk (acc + w _) rest

/-- Any successful `dfsEval` run from `(g, stk, acc, choices)` decomposes as a valid `ProofTree C g`
followed by the continuation from `stk`. -/
theorem exists_proofTree_of_dfsEval_some [DecidableRel C.orChild] (cur : G) (stk : List G)
    (acc : ℕ) (choices : List G) {W : ℕ} {rem : List G}
    (h : C.dfsEval w cur stk acc choices = some (W, rem)) :
    ∃ (t : ProofTree C cur) (mid : List G),
      choices = t.orChoices ++ mid ∧
      (match stk with
       | [] => W = acc + t.weight w ∧ rem = mid
       | next :: tail => C.dfsEval w next tail (acc + t.weight w) mid = some (W, rem)) := by
  induction hpot : C.dfsPotential cur stk using Nat.strong_induction_on
      generalizing cur stk acc choices W rem with
  | ind P ih =>
    rw [dfsEval.eq_def] at h
    split at h
    · rename_i hkind
      refine ⟨.leaf hkind, choices, rfl, ?_⟩
      cases stk with
      | nil =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨h.1.symm, h.2.symm⟩
      | cons next tail => simpa [ProofTree.weight] using h
    · cases h
    · rename_i c hkind
      have hlt : C.dfsPotential c stk < P :=
        hpot ▸ C.dfsPotential_lt_of_layer_lt stk (by have := C.layer_andUnary hkind; omega)
      obtain ⟨sub, mid, hch, hcont⟩ := ih _ hlt c stk (acc + w cur) choices h rfl
      refine ⟨.andUnary hkind sub, mid, hch, ?_⟩
      cases stk <;> simpa [ProofTree.weight, Nat.add_assoc] using hcont
    · rename_i l r hkind
      have hltL : C.dfsPotential l (r :: stk) < P := hpot ▸ C.dfsPotential_andBinary_lt stk hkind
      obtain ⟨tl, mid₁, hch₁, hcont₁⟩ := ih _ hltL l (r :: stk) (acc + w cur) choices h rfl
      have hltR : C.dfsPotential r stk < P :=
        hpot ▸ C.dfsPotential_lt_of_layer_lt stk (by have := (C.layer_andBinary hkind).2; omega)
      obtain ⟨tr, mid₂, hch₂, hcont₂⟩ := ih _ hltR r stk (acc + w cur + tl.weight w) mid₁ hcont₁ rfl
      refine ⟨.andBinary hkind tl tr, mid₂, by simp [ProofTree.orChoices, hch₁, hch₂], ?_⟩
      cases stk <;> simpa [ProofTree.weight, Nat.add_assoc] using hcont₂
    · rename_i hkind
      cases choices with
      | nil => cases h
      | cons c rest =>
        simp only at h
        split_ifs at h with hch
        · have hlt : C.dfsPotential c stk < P :=
            hpot ▸ C.dfsPotential_lt_of_layer_lt stk (by have := C.layer_orChild hkind hch; omega)
          obtain ⟨sub, mid, hrest, hcont⟩ := ih _ hlt c stk (acc + w cur) rest h rfl
          refine ⟨.orChoice hkind hch sub, mid, by simp [ProofTree.orChoices, hrest], ?_⟩
          cases stk <;> simpa [ProofTree.weight, Nat.add_assoc] using hcont

/-- Exact characterization of complete empty-stack DFS runs from gate `g`. -/
theorem dfsEval_eq_some_iff [DecidableRel C.orChild] (g : G) (choices : List G) (W : ℕ) :
    C.dfsEval w g [] 0 choices = some (W, []) ↔
      ∃ t : ProofTree C g, choices = t.orChoices ∧ W = t.weight w := by
  constructor
  · intro h
    obtain ⟨t, mid, hch, hW, hrem⟩ := C.exists_proofTree_of_dfsEval_some w g [] 0 choices h
    subst hrem
    exact ⟨t, by simpa using hch, by simpa using hW⟩
  · rintro ⟨t, rfl, rfl⟩
    simpa using C.dfsEval_orChoices w t [] 0 []

/-- Pre-order OR-choice serialization is prefix-free (`t₁.orChoices ++ r₁ = t₂.orChoices ++ r₂`
forces `t₁ = t₂` and `r₁ = r₂`). -/
theorem ProofTree.orChoices_append_inj {C : LayeredSemiUnboundedCircuit G} {g : G}
    (t₁ t₂ : ProofTree C g) (r₁ r₂ : List G)
    (h : t₁.orChoices ++ r₁ = t₂.orChoices ++ r₂) :
    t₁ = t₂ ∧ r₁ = r₂ := by
  induction t₁ generalizing r₁ r₂ with
  | leaf h₁ =>
    cases t₂ with
    | leaf _ => exact ⟨rfl, h⟩
    | _ => cases h₁.symm.trans ‹_›
  | andUnary h₁ sub₁ ih =>
    cases t₂ with
    | andUnary h₂ sub₂ =>
      cases h₁.symm.trans h₂
      obtain ⟨rfl, rfl⟩ := ih sub₂ r₁ r₂ h
      exact ⟨rfl, rfl⟩
    | _ => cases h₁.symm.trans ‹_›
  | andBinary h₁ l₁ r₁' ihl ihr =>
    cases t₂ with
    | andBinary h₂ l₂ r₂' =>
      cases h₁.symm.trans h₂
      simp only [ProofTree.orChoices, List.append_assoc] at h
      obtain ⟨rfl, hmid⟩ := ihl l₂ (r₁'.orChoices ++ r₁) (r₂'.orChoices ++ r₂) h
      obtain ⟨rfl, rfl⟩ := ihr r₂' r₁ r₂ hmid
      exact ⟨rfl, rfl⟩
    | _ => cases h₁.symm.trans ‹_›
  | orChoice h₁ hch₁ sub₁ ih =>
    cases t₂ with
    | orChoice h₂ hch₂ sub₂ =>
      simp only [ProofTree.orChoices, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, htail⟩ := h
      obtain ⟨rfl, rfl⟩ := ih sub₂ r₁ r₂ htail
      exact ⟨rfl, rfl⟩
    | _ => cases h₁.symm.trans ‹_›

/-- `ProofTree.orChoices` is injective: distinct proof trees have distinct DFS choice streams. -/
theorem ProofTree.orChoices_injective {C : LayeredSemiUnboundedCircuit G} {g : G} :
    Function.Injective (ProofTree.orChoices (C := C) (g := g)) := fun t₁ t₂ h =>
  (ProofTree.orChoices_append_inj t₁ t₂ [] [] (by simpa using h)).1

end DFS

/-! ### Double-counting layer scan uniqueness and OR-gate evaluation -/

section DoubleCountingScan

variable {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N)) (w : Fin N → ℕ)

/-- A layer-`m` scan transcript assigns an optional proof tree to each gate at layer `2 * m + 1`
(and `none` to gates at other layers). -/
structure ScanLayerTranscript (C : LayeredSemiUnboundedCircuit (Fin N)) (m : ℕ) where
  /-- Proof tree guessed for gate `u`, or `none` if `u` is skipped. -/
  choice : (u : Fin N) → Option (ProofTree C u)
  /-- Gates outside layer `2 * m + 1` are never selected. -/
  none_of_ne : ∀ u, C.layer u ≠ 2 * m + 1 → choice u = none

@[ext]
theorem ScanLayerTranscript.ext {C : LayeredSemiUnboundedCircuit (Fin N)} {m : ℕ}
    {τ₁ τ₂ : ScanLayerTranscript C m} (h : ∀ u, τ₁.choice u = τ₂.choice u) : τ₁ = τ₂ := by
  cases τ₁; cases τ₂; congr; funext u; exact h u

/-- Count and total proof-tree weight accumulated by a layer-`m` scan transcript. -/
@[expose] def ScanLayerTranscript.summary {m : ℕ} (τ : ScanLayerTranscript C m) : LayerSummary where
  count := (Finset.univ.filter fun u : Fin N => (τ.choice u).isSome).card
  sum := ∑ u : Fin N, match τ.choice u with | none => 0 | some t => t.weight w

private noncomputable def canonicalTranscript (m : ℕ)
    (hiso : C.IsMinIsolatingUpTo w (2 * m + 1))
    [∀ u, Decidable (C.layer u = 2 * m + 1 ∧ C.Eval u)] : ScanLayerTranscript C m :=
  { choice := fun u =>
      if h : C.layer u = 2 * m + 1 ∧ C.Eval u then
        some (hiso u h.1.le h.2).choose
      else none
    none_of_ne := fun u hne => by
      simp only [show ¬(C.layer u = 2 * m + 1 ∧ C.Eval u) from fun h => hne h.1, ↓reduceDIte] }

private theorem canonicalTranscript_summary (m : ℕ)
    (hiso : C.IsMinIsolatingUpTo w (2 * m + 1))
    [∀ u, Decidable (C.layer u = 2 * m + 1 ∧ C.Eval u)] :
    (C.canonicalTranscript w m hiso).summary C w = C.layerSummary w m := by
  classical
  unfold ScanLayerTranscript.summary layerSummary trueAndGatesAt
  congr 1
  · congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, canonicalTranscript]
    split_ifs with h <;> simp [h]
  · refine Finset.sum_congr rfl fun u _ => ?_
    simp only [canonicalTranscript]
    split_ifs with h
    · exact (C.minWeight_eq_of_isMinOn w h.2 (hiso u h.1.le h.2).choose_spec.1).symm
    · rfl

/-- **Reinhardt–Allender Double-Counting Uniqueness**: under `IsMinIsolatingUpTo C w (2 * m + 1)`,
there is a **unique** layer-`m` scan transcript whose `(count, sum)` matches `layerSummary C w m`.
On that unique transcript, every satisfied gate at layer `2 * m + 1` is selected with its unique
minimum-weight proof tree, and every unsatisfied gate is skipped. -/
theorem existsUnique_layerTranscript_of_summary (m : ℕ)
    (hiso : C.IsMinIsolatingUpTo w (2 * m + 1)) :
    ∃! τ : ScanLayerTranscript C m, τ.summary C w = C.layerSummary w m := by
  classical
  refine ⟨C.canonicalTranscript w m hiso, C.canonicalTranscript_summary w m hiso, fun τ hτ => ?_⟩
  have hcount : (Finset.univ.filter fun u : Fin N => (τ.choice u).isSome).card =
      (C.trueAndGatesAt m).card := congrArg LayerSummary.count hτ
  have hsum : (∑ u : Fin N, match τ.choice u with | none => 0 | some t => t.weight w) =
      ∑ u : Fin N, if h : C.layer u = 2 * m + 1 ∧ C.Eval u then C.minWeight w h.2 else 0 :=
    congrArg LayerSummary.sum hτ
  have hsub : (Finset.univ.filter fun u : Fin N => (τ.choice u).isSome) ⊆ C.trueAndGatesAt m := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, trueAndGatesAt] at hu ⊢
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hu
    refine ⟨?_, (C.eval_iff_nonempty_proofTree u).mpr ⟨t⟩⟩
    by_contra hne
    rw [τ.none_of_ne u hne] at ht
    cases ht
  have hsetEq : (Finset.univ.filter fun u : Fin N => (τ.choice u).isSome) = C.trueAndGatesAt m :=
    Finset.eq_of_subset_of_card_le hsub hcount.ge
  have hmem_iff (u : Fin N) : (τ.choice u).isSome ↔ C.layer u = 2 * m + 1 ∧ C.Eval u := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, trueAndGatesAt] using
      Finset.ext_iff.mp hsetEq u
  have hterm_ge (u : Fin N) :
      (if h : C.layer u = 2 * m + 1 ∧ C.Eval u then C.minWeight w h.2 else 0) ≤
        match τ.choice u with | none => 0 | some t => t.weight w := by
    split_ifs with h
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ((hmem_iff u).mpr h)
      simp only [ht]
      exact C.minWeight_le w h.2 t
    · exact Nat.zero_le _
  have hterm_eq (u : Fin N) :
      (match τ.choice u with | none => 0 | some t => t.weight w) =
        if h : C.layer u = 2 * m + 1 ∧ C.Eval u then C.minWeight w h.2 else 0 := by
    by_contra hne
    have hlt := lt_of_le_of_ne (hterm_ge u) (Ne.symm hne)
    have hsumLt := Finset.sum_lt_sum (fun v _ => hterm_ge v) ⟨u, Finset.mem_univ u, hlt⟩
    omega
  apply ScanLayerTranscript.ext
  intro u
  dsimp only [canonicalTranscript]
  split_ifs with h
  · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp ((hmem_iff u).mpr h)
    rw [ht]
    have hweq : t.weight w = C.minWeight w h.2 := by
      have htu := hterm_eq u
      rw [ht] at htu
      simpa only [dite_eq_left h] using htu
    exact congrArg some ((hiso u h.1.le h.2).choose_spec.2 t
      ((C.isMinOn_iff_weight_eq_minWeight w h.2 t).mpr hweq))
  · exact Option.eq_none_iff_forall_ne_some.mpr fun t ht =>
      h ((hmem_iff u).mp (Option.isSome_iff_exists.mpr ⟨t, ht⟩))

/-- Accumulator state for evaluating one OR gate `g` during a single scan over `u = 0..N-1`. -/
structure ScanOrResult where
  /-- Whether at least one satisfied child of `g` has been seen. -/
  found : Bool
  /-- Minimum weight seen so far among satisfied children of `g` (valid when `found = true`). -/
  minW : ℕ
  /-- Whether two distinct satisfied children attained `minW`. -/
  tie : Bool
  deriving DecidableEq

/-- Update `ScanOrResult` upon seeing one satisfied child of `g` with proof-tree weight `wu`. -/
@[expose] def ScanOrResult.update (acc : ScanOrResult) (wu : ℕ) : ScanOrResult :=
  if !acc.found then ⟨true, wu, false⟩
  else if wu < acc.minW then ⟨true, wu, false⟩
  else if wu == acc.minW then ⟨true, acc.minW, true⟩
  else acc

/-- Left fold of `ScanOrResult.update` over a list of `(isChild, weight)` observations. -/
@[expose] def scanOrFold (obs : List (Option ℕ)) : ScanOrResult :=
  obs.foldl (fun acc o => match o with | none => acc | some wu => acc.update wu) ⟨false, 0, false⟩

private theorem dup_append_iff_of_ne {l : List (Option ℕ)} {x y : Option ℕ} (hxy : x ≠ y) :
    (∃ i j : Fin (l ++ [x]).length, i ≠ j ∧ (l ++ [x])[i.val] = y ∧ (l ++ [x])[j.val] = y) ↔
      (∃ i j : Fin l.length, i ≠ j ∧ l[i.val] = y ∧ l[j.val] = y) := by
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    have hlt (k : Fin (l ++ [x]).length) (hk : (l ++ [x])[k.val] = y) : k.val < l.length := by
      by_contra hge
      have hbound : k.val < l.length + 1 := by simpa using k.isLt
      have keq : k.val = l.length := by omega
      simp only [keq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at hk
      exact hxy hk
    have hiLt := hlt i hi
    have hjLt := hlt j hj
    exact ⟨⟨i.val, hiLt⟩, ⟨j.val, hjLt⟩, fun h => hij (Fin.ext (Fin.mk.inj h)),
      by simpa [List.getElem_append_left hiLt] using hi,
      by simpa [List.getElem_append_left hjLt] using hj⟩
  · rintro ⟨i, j, hij, hi, hj⟩
    exact ⟨⟨i.val, by simp⟩, ⟨j.val, by simp⟩, fun h => hij (Fin.ext (Fin.mk.inj h)),
      by simpa [List.getElem_append_left i.isLt] using hi,
      by simpa [List.getElem_append_left j.isLt] using hj⟩

private theorem not_dup_append_of_notMem {l : List (Option ℕ)} {y : Option ℕ} (hy : y ∉ l) :
    ¬ ∃ i j : Fin (l ++ [y]).length, i ≠ j ∧ (l ++ [y])[i.val] = y ∧ (l ++ [y])[j.val] = y := by
  rintro ⟨i, j, hij, hi, hj⟩
  have hpos (k : Fin (l ++ [y]).length) (hk : (l ++ [y])[k.val] = y) : k.val = l.length := by
    by_contra hne
    have hbound : k.val < l.length + 1 := by simpa using k.isLt
    have hklt : k.val < l.length := by omega
    rw [List.getElem_append_left hklt] at hk
    exact hy (hk ▸ List.getElem_mem hklt)
  exact hij (Fin.ext ((hpos i hi).trans (hpos j hj).symm))

private theorem scanOrFold_spec (obs : List (Option ℕ)) :
    let res := scanOrFold obs
    (res.found = true ↔ ∃ wu, some wu ∈ obs) ∧
    (res.found = true → some res.minW ∈ obs ∧ ∀ wu, some wu ∈ obs → res.minW ≤ wu) ∧
    (res.found = true → (res.tie = true ↔
      ∃ i j : Fin obs.length, i ≠ j ∧
        obs[i.val] = some res.minW ∧ obs[j.val] = some res.minW)) := by
  induction obs using List.reverseRecOn with
  | nil => simp [scanOrFold]
  | append_singleton l x ih =>
    obtain ⟨ihFound, ihMin, ihTie⟩ := ih
    rw [show scanOrFold (l ++ [x]) =
        match x with | none => scanOrFold l | some wu => (scanOrFold l).update wu by
      simp [scanOrFold]]
    cases x with
    | none =>
      refine ⟨by simpa using ihFound, fun hf => ?_, fun hf => ?_⟩
      · obtain ⟨hmem, hle⟩ := ihMin hf
        exact ⟨List.mem_append_left _ hmem, fun wu hwu => hle wu (by simpa using hwu)⟩
      · exact (ihTie hf).trans (dup_append_iff_of_ne (fun h => by cases h)).symm
    | some wu =>
      dsimp only [ScanOrResult.update]
      by_cases hfl : (scanOrFold l).found = false
      · simp only [hfl, Bool.not_false, ↓reduceIte]
        have hno : ∀ v, some v ∉ l := fun v hv => by
          have := ihFound.mpr ⟨v, hv⟩
          rw [hfl] at this
          cases this
        refine ⟨by simp, fun _ => ⟨by simp, fun v hv => ?_⟩, fun _ => ?_⟩
        · rcases List.mem_append.mp hv with hl | hr
          · exact (hno v hl).elim
          · simp only [List.mem_singleton, Option.some.injEq] at hr
            omega
        · simp only [Bool.false_eq_true, false_iff]
          exact not_dup_append_of_notMem (hno wu)
      · have hft : (scanOrFold l).found = true := Bool.eq_true_of_not_eq_false hfl
        obtain ⟨hmemL, hleL⟩ := ihMin hft
        simp only [hft, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : wu < (scanOrFold l).minW
        · simp only [hlt, ↓reduceIte]
          refine ⟨by simp, fun _ => ⟨by simp, fun v hv => ?_⟩, fun _ => ?_⟩
          · rcases List.mem_append.mp hv with hl | hr
            · exact hlt.le.trans (hleL v hl)
            · simp only [List.mem_singleton, Option.some.injEq] at hr
              omega
          · simp only [Bool.false_eq_true, false_iff]
            exact not_dup_append_of_notMem fun hmem => by have := hleL wu hmem; omega
        · by_cases heq : wu = (scanOrFold l).minW
          · subst heq
            simp only [lt_irrefl, ↓reduceIte, beq_self_eq_true]
            refine ⟨by simp, fun _ => ⟨by simp [hmemL], fun v hv => ?_⟩, fun _ => ?_⟩
            · rcases List.mem_append.mp hv with hl | hr
              · exact hleL v hl
              · simp only [List.mem_singleton, Option.some.injEq] at hr
                omega
            · simp only [true_iff]
              obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmemL
              exact ⟨⟨i, by simp [Nat.lt_succ_of_lt hi]⟩, ⟨l.length, by simp⟩,
                fun h => by have := Fin.val_eq_of_eq h; dsimp at this; omega,
                by simpa [List.getElem_append_left hi] using hget, by simp⟩
          · simp only [hlt, ↓reduceIte, beq_false_of_ne heq, Bool.false_eq_true]
            refine ⟨by simp [hft], fun _ => ⟨by simp [hmemL], fun v hv => ?_⟩, fun _ => ?_⟩
            · rcases List.mem_append.mp hv with hl | hr
              · exact hleL v hl
              · simp only [List.mem_singleton, Option.some.injEq] at hr
                omega
            · exact (ihTie hft).trans
                (dup_append_iff_of_ne (fun h => heq (Option.some.inj h))).symm

/-- On any `(count, sum)`-matching layer-`m` transcript under `IsMinIsolatingUpTo C w (2 * m + 1)`,
every satisfied gate at layer `2 * m + 1` is mapped to a minimum-weight proof tree and every other
gate is skipped. -/
theorem layerTranscript_choice_spec (m : ℕ) (hiso : C.IsMinIsolatingUpTo w (2 * m + 1))
    {τ : ScanLayerTranscript C m} (hτ : τ.summary C w = C.layerSummary w m) (u : Fin N) :
    (∀ h : C.layer u = 2 * m + 1 ∧ C.Eval u,
      ∃ t, τ.choice u = some t ∧ t.weight w = C.minWeight w h.2) ∧
    (¬(C.layer u = 2 * m + 1 ∧ C.Eval u) → τ.choice u = none) := by
  classical
  obtain ⟨_, _, huniq⟩ := C.existsUnique_layerTranscript_of_summary w m hiso
  have hτEq : τ = C.canonicalTranscript w m hiso :=
    (huniq τ hτ).trans (huniq _ (C.canonicalTranscript_summary w m hiso)).symm
  rw [hτEq]
  refine ⟨fun h => ⟨(hiso u h.1.le h.2).choose, ?_,
    (C.minWeight_eq_of_isMinOn w h.2 (hiso u h.1.le h.2).choose_spec.1).symm⟩, fun h => ?_⟩
  · simp only [canonicalTranscript, dite_eq_left h]
  · simp only [canonicalTranscript, dite_eq_right h]

/-- On the unique `(count, sum)`-matching layer-`m` transcript `τ`, folding `scanOrFold` over
`u = 0..N-1` for any OR gate `g` at layer `2 * m + 2` (with `w g = 0`) recovers `C.Eval g`,
`C.minWeight w hg`, and `C.HasOrTie w g` exactly. -/
theorem scanOrFold_eq_of_summary [DecidableRel C.orChild] (hnorm : C.InNormalForm) (m : ℕ)
    (hiso : C.IsMinIsolatingUpTo w (2 * m + 1)) {τ : ScanLayerTranscript C m}
    (hτ : τ.summary C w = C.layerSummary w m) {g : Fin N}
    (hgl : C.layer g = 2 * m + 2) (hwg : w g = 0) :
    let obs : List (Option ℕ) := (List.finRange N).map fun u =>
      if C.orChild g u then (τ.choice u).map (ProofTree.weight w) else none
    let res := scanOrFold obs
    (res.found = true ↔ C.Eval g) ∧
    (∀ hg : C.Eval g, res.minW = C.minWeight w hg) ∧
    (res.tie = true ↔ C.HasOrTie w g) := by
  classical
  intro obs res
  have hkind : C.kind g = .or := hnorm.or_of_pos_even (by omega) ⟨m + 1, by omega⟩
  have hobs_get (u : Fin N) :
      obs[u.val]'(by simp [obs]) =
        if h : C.orChild g u ∧ C.Eval u then some (C.minWeight w h.2) else none := by
    dsimp only [obs]
    rw [List.getElem_map]
    have hfin : (List.finRange N)[u.val]'(by simp) = u := by simp
    generalize (List.finRange N)[u.val]'(by simp) = v at hfin ⊢
    subst hfin
    split_ifs with h1 h2 h3
    · have huL : C.layer v = 2 * m + 1 := by have := C.layer_orChild hkind h1; omega
      obtain ⟨t, ht, hwt⟩ := (C.layerTranscript_choice_spec w m hiso hτ v).1 ⟨huL, h2.2⟩
      rw [ht, Option.map_some, hwt]
    · have hnone : τ.choice v = none :=
        (C.layerTranscript_choice_spec w m hiso hτ v).2 fun h => h2 ⟨h1, h.2⟩
      rw [hnone, Option.map_none]
    · exact absurd h3.1 h1
    · rfl
  have hobs_of {u : Fin N} (hch : C.orChild g u) (hu : C.Eval u) :
      obs[u.val]'(by simp [obs]) = some (C.minWeight w hu) := by
    rw [hobs_get u, dite_eq_left ⟨hch, hu⟩]
  have hobs_mem (wu : ℕ) :
      some wu ∈ obs ↔ ∃ u : Fin N, C.orChild g u ∧ ∃ hu : C.Eval u, C.minWeight w hu = wu := by
    rw [List.mem_iff_getElem]
    refine ⟨?_, fun ⟨u, hch, hu, hwu⟩ => ⟨u.val, by simp [obs], hwu ▸ hobs_of hch hu⟩⟩
    rintro ⟨i, hi, hget⟩
    let u : Fin N := ⟨i, by simpa [obs] using hi⟩
    rw [show obs[i]'hi = obs[u.val]'(by simp [obs]) from rfl, hobs_get u] at hget
    split_ifs at hget with h
    exact ⟨u, h.1, h.2, Option.some.inj hget⟩
  obtain ⟨hFound, hMin, hTie⟩ := scanOrFold_spec obs
  have hEvalIff : res.found = true ↔ C.Eval g := by
    rw [hFound, C.eval_or hkind]
    exact ⟨fun ⟨_, h⟩ => let ⟨u, hc, hu, _⟩ := (hobs_mem _).mp h; ⟨u, hc, hu⟩,
      fun ⟨u, hc, hu⟩ => ⟨_, (hobs_mem _).mpr ⟨u, hc, hu, rfl⟩⟩⟩
  have hMinEq : ∀ hg : C.Eval g, res.minW = C.minWeight w hg := by
    intro hg
    obtain ⟨hmem, hle⟩ := hMin (hEvalIff.mpr hg)
    obtain ⟨u, hcu, hu, hwu⟩ := (hobs_mem res.minW).mp hmem
    obtain ⟨c, hcc, hc, hwc⟩ := C.exists_orChild_minWeight w hkind hg
    have h1 : C.minWeight w hg ≤ res.minW := by
      have := C.minWeight_or_le w hkind hcu hg hu
      omega
    have h2 : res.minW ≤ C.minWeight w hc := hle _ ((hobs_mem _).mpr ⟨c, hcc, hc, rfl⟩)
    omega
  refine ⟨hEvalIff, hMinEq, ?_⟩
  by_cases hg : C.Eval g
  · have hft := hEvalIff.mpr hg
    rw [hTie hft]
    constructor
    · rintro ⟨i, j, hij, hi, hj⟩
      let u : Fin N := ⟨i.val, by simpa [obs] using i.isLt⟩
      let v : Fin N := ⟨j.val, by simpa [obs] using j.isLt⟩
      rw [show obs[i.val] = obs[u.val]'(by simp [obs]) from rfl, hobs_get u] at hi
      rw [show obs[j.val] = obs[v.val]'(by simp [obs]) from rfl, hobs_get v] at hj
      split_ifs at hi with hu
      split_ifs at hj with hv
      refine ⟨u, v, hu.1, hv.1, fun h => hij (Fin.ext (Fin.mk.inj h)), hu.2, hv.2,
        (Option.some.inj hi).trans (Option.some.inj hj).symm, fun c hcc hc => ?_⟩
      rw [Option.some.inj hi]
      exact (hMin hft).2 _ ((hobs_mem _).mpr ⟨c, hcc, hc, rfl⟩)
    · rintro ⟨u, v, hcu, hcv, hne, hu, hv, heq, hmin⟩
      have hwu : C.minWeight w hu = res.minW := by
        obtain ⟨hmem, hle⟩ := hMin hft
        obtain ⟨c, hcc, hc, hwc⟩ := (hobs_mem res.minW).mp hmem
        exact le_antisymm (hwc ▸ hmin c hcc hc) (hle _ ((hobs_mem _).mpr ⟨u, hcu, hu, rfl⟩))
      exact ⟨⟨u.val, by simp [obs]⟩, ⟨v.val, by simp [obs]⟩,
        fun h => hne (Fin.ext (Fin.mk.inj h)),
        (hobs_of hcu hu).trans (congrArg some hwu),
        (hobs_of hcv hv).trans (congrArg some (heq.symm.trans hwu))⟩
  · have htf : res.tie = false := by
      have hno : ∀ l : List (Option ℕ),
          (scanOrFold l).found = false → (scanOrFold l).tie = false := fun l => by
        induction l using List.reverseRecOn with
        | nil => simp [scanOrFold]
        | append_singleton l x ih =>
          cases x with
          | none => simpa [scanOrFold] using ih
          | some wu =>
            intro hbad
            simp only [scanOrFold, List.foldl_append, List.foldl_cons, List.foldl_nil,
              ScanOrResult.update] at hbad
            split_ifs at hbad with hnf
            simp_all
      exact hno obs (Bool.eq_false_iff.mpr (mt hEvalIff.mp hg))
    rw [htf]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨u, _, hcu, _, _, hu, _⟩
    exact hg ((C.eval_or hkind).mpr ⟨u, hcu, hu⟩)

end DoubleCountingScan

/-! ### Normal-form proof-tree weight upper bound -/

/-- In normal form, if leaves and OR gates have weight `0` and every AND gate at AND-level `≤ K`
has weight strictly below `B`, then every proof tree rooted at layer `≤ 2 * K + 2` has total
weight strictly below `2 ^ (K + 1) * B` (for `0 < B`). -/
theorem ProofTree.weight_lt_of_bound {G : Type*} {C : LayeredSemiUnboundedCircuit G}
    (hnorm : C.InNormalForm) {w : G → ℕ} {K B : ℕ} (hB : 0 < B)
    (hleaf : ∀ x b, C.kind x = .leaf b → w x = 0)
    (hor : ∀ x, C.kind x = .or → w x = 0)
    (hand : ∀ x, C.andLevel x ≤ K → w x < B) :
    ∀ {g : G} (t : ProofTree C g), C.layer g ≤ 2 * K + 2 →
      t.weight w < 2 ^ (K + 1) * B := by
  have leaf_zero {x : G} (hx : C.layer x = 0) (t : ProofTree C x) : t.weight w = 0 := by
    obtain ⟨b, hb⟩ := hnorm.leaf_of_layer_zero hx
    cases t with
    | leaf h' => exact hleaf _ _ h'
    | _ => cases hb.symm.trans ‹_›
  have base_bound {k : ℕ} {x : G} (hwx : w x ≤ B - 1) :
      w x ≤ (2 ^ (k + 1) - 1) * (B - 1) := by
    have h1 : 1 ≤ 2 ^ (k + 1) - 1 := by
      have := Nat.one_le_two_pow (n := k)
      rw [pow_succ]
      omega
    exact hwx.trans (by simpa only [one_mul] using Nat.mul_le_mul_right (B - 1) h1)
  have aux : ∀ {g : G} (t : ProofTree C g) (k : ℕ), C.layer g ≤ 2 * k + 2 →
      C.layer g ≤ 2 * K + 2 →
      t.weight w ≤ (2 ^ (k + 1) - 1) * (B - 1) := by
    intro g t
    induction t with
    | leaf hkind =>
      intro k _ _
      simp [ProofTree.weight, hleaf _ _ hkind]
    | @andUnary g c hkind sub ih =>
      intro k hk hK
      have hlayer := C.layer_andUnary hkind
      obtain ⟨m, hm⟩ := hnorm.odd_of_and hkind
      have hgm : C.andLevel g = m := by simp only [andLevel, hm]; omega
      have hwg : w g ≤ B - 1 := by have := hand g (by omega); omega
      cases m with
      | zero =>
        simp only [ProofTree.weight, leaf_zero (by omega) sub, add_zero]
        exact base_bound hwg
      | succ m' =>
        have hsub := ih (k - 1) (by omega) (by omega)
        have hpow : 2 ^ (k - 1 + 1) = 2 ^ k := by congr 1; omega
        rw [hpow] at hsub
        have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        calc w g + sub.weight w
            ≤ (1 + (2 ^ k - 1)) * (B - 1) := by
              rw [Nat.add_mul, one_mul]
              exact Nat.add_le_add hwg hsub
          _ ≤ (2 ^ (k + 1) - 1) * (B - 1) := Nat.mul_le_mul_right _ (by omega)
    | @andBinary g l r hkind left right ihl ihr =>
      intro k hk hK
      have hlr := C.layer_andBinary hkind
      obtain ⟨m, hm⟩ := hnorm.odd_of_and hkind
      have hgm : C.andLevel g = m := by simp only [andLevel, hm]; omega
      have hwg : w g ≤ B - 1 := by have := hand g (by omega); omega
      cases m with
      | zero =>
        simp only [ProofTree.weight, leaf_zero (by omega) left, leaf_zero (by omega) right,
          add_zero]
        exact base_bound hwg
      | succ m' =>
        have hl := ihl (k - 1) (by omega) (by omega)
        have hr := ihr (k - 1) (by omega) (by omega)
        have hpow : 2 ^ (k - 1 + 1) = 2 ^ k := by congr 1; omega
        rw [hpow] at hl hr
        have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hle : 1 + (2 ^ k - 1) + (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by omega
        calc w g + left.weight w + right.weight w
            ≤ (1 + (2 ^ k - 1) + (2 ^ k - 1)) * (B - 1) := by
              rw [Nat.add_mul, Nat.add_mul, one_mul]
              exact Nat.add_le_add (Nat.add_le_add hwg hl) hr
          _ = (2 ^ (k + 1) - 1) * (B - 1) := by rw [hle]
    | @orChoice g c hkind hch sub ih =>
      intro k hk hK
      have hlayer := C.layer_orChild hkind hch
      simp only [ProofTree.weight, hor g hkind, zero_add]
      exact ih k (by omega) (by omega)
  intro g t hK
  have h1 := aux t K hK hK
  have hpow : 1 ≤ 2 ^ (K + 1) := Nat.one_le_two_pow
  have hle : (2 ^ (K + 1) - 1) * (B - 1) ≤ (2 ^ (K + 1) - 1) * B :=
    Nat.mul_le_mul_left _ (Nat.sub_le B 1)
  have hlt : (2 ^ (K + 1) - 1) * B < 2 ^ (K + 1) * B :=
    Nat.mul_lt_mul_of_pos_right (by omega) hB
  omega

end Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
