/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.Restrictions
public import CslibFrontier.Computability.Circuit.WireNumber
import CslibFrontier.Tactic.FinsetCard

/-!
# Two-corner certificate accounting and gate classification

Tracks the demands traced backwards from the two constant truth tables (`fun _ => false` and
`fun _ => true`) inside any De Morgan circuit computing a sparse two-corner function `f`,
decomposing
the gate count into input corner demands plus request-sharing / unused-capacity slack and
classifying non-anomalous gates into dual `.or` / `.and` and pure single-corner gates.

To our knowledge, the separate-corner demand accounting (`NeedCorner`, `req`, `slack`), slack
bounds on anomalous gates (`badGates`, `badFlip`, `otherBad`, `dualOtherBad`), and clean gate
classification (`not_otherBad_decomp`, `goodDual_sideChild_cornerValue`) are original to this
development, building on `CornerCertificates` in `CslibFrontier.Computability.MCSP.Restrictions`.

## Main definitions

* `Cslib.MCSP.TwoCornerStructure.NeedCorner`, `Cslib.MCSP.TwoCornerStructure.Need`,
  `Cslib.MCSP.TwoCornerStructure.reqCorner`, `Cslib.MCSP.TwoCornerStructure.req`,
  `Cslib.MCSP.TwoCornerStructure.valSet`, `Cslib.MCSP.TwoCornerStructure.unused`,
  `Cslib.MCSP.TwoCornerStructure.allArgs`, `Cslib.MCSP.TwoCornerStructure.shared`,
  `Cslib.MCSP.TwoCornerStructure.slack`, `Cslib.MCSP.TwoCornerStructure.needInputs`:
  separate-corner demand trace, sharing, and slack accounting.
* `Cslib.MCSP.TwoCornerStructure.badGates`, `Cslib.MCSP.TwoCornerStructure.badFlip`,
  `Cslib.MCSP.TwoCornerStructure.IsDualAND`, `Cslib.MCSP.TwoCornerStructure.IsDualOR`,
  `Cslib.MCSP.TwoCornerStructure.IsPureAND1`, `Cslib.MCSP.TwoCornerStructure.IsPureOR0`,
  `Cslib.MCSP.TwoCornerStructure.IsDual`, `Cslib.MCSP.TwoCornerStructure.otherBad`,
  `Cslib.MCSP.TwoCornerStructure.goodDual`, `Cslib.MCSP.TwoCornerStructure.dualOtherBad`:
  two-corner gate classification and anomaly sets.

## Main results

* `Cslib.MCSP.TwoCornerStructure.needInputs_add_slack_eq`: exact identity
  `needInputs false + needInputs true + slack = g + 1`.
* `Cslib.MCSP.TwoCornerStructure.card_needInputs_ge_of_sparse`: sparsity lower bound on each
  constant corner's input demand set.
* `Cslib.MCSP.TwoCornerStructure.mul_card_le_of_inter_req`: edge-counting bound for
  gates with a uniform lower bound on requests into a fixed set of states.
* `Cslib.MCSP.TwoCornerStructure.card_badGates_le_slack`,
  `Cslib.MCSP.TwoCornerStructure.card_otherBad_le_slack`,
  `Cslib.MCSP.TwoCornerStructure.card_dualOtherBad_le_tight`: linear slack bounds on all
  non-dual / anomalous gate sets.
* `Cslib.MCSP.TwoCornerStructure.not_otherBad_decomp`,
  `Cslib.MCSP.TwoCornerStructure.goodDual_sideChild_cornerValue`: four-way gate classification and
  side-child behavior outside `otherBad`.
* `Cslib.MCSP.TwoCornerStructure.reqCorner_subset_req`,
  `Cslib.MCSP.TwoCornerStructure.reqCorner_mem_of_noncontrolling`,
  `Cslib.MCSP.TwoCornerStructure.req_one`,
  `Cslib.MCSP.TwoCornerStructure.needCorner_child_of_reqCorner`,
  `Cslib.MCSP.TwoCornerStructure.needCorner_parent_of_ne`,
  `Cslib.MCSP.TwoCornerStructure.dual_children_requests`,
  `Cslib.MCSP.TwoCornerStructure.dualChild_req_at`: the request laws of one corner at a single
  gate, stated once for either corner so that clients do not re-derive them.
-/

public section

namespace Cslib.MCSP.TwoCornerStructure

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MCSP.Restrictions Cslib.MCSP.Restrictions.CornerCertificates

variable {n g : ℕ}
/-- Demands traced separately from one constant-input certificate (`b = false` or `b = true`). -/
inductive NeedCorner (p : Program signature n g) (root : Wire n g) (b : Bool) :
    Wire n g × Bool → Prop where
  | output : NeedCorner p root b (root, true)
  | argument {k : Fin g} (h : NeedCorner p root b (.gate k, cornerValue p b (.gate k)))
      {key : Wire n g × Bool} (ha : key ∈ cornerArguments p k b) : NeedCorner p root b key
/-- Union of demands from both constant-input certificates. -/
@[expose] def Need (p : Program signature n g) (root : Wire n g) (key : Wire n g × Bool) : Prop :=
  NeedCorner p root false key ∨ NeedCorner p root true key
/-- States requested at gate `k` by the `b`-corner certificate. -/
@[expose] noncomputable def reqCorner (p : Program signature n g) (root : Wire n g) (b : Bool) (k :
    Fin g) :
    Finset (Wire n g × Bool) := open scoped Classical in
  if NeedCorner p root b (.gate k, cornerValue p b (.gate k)) then cornerArguments p k b else ∅
/-- Distinct states requested at gate `k` across both constant-input certificates. -/
@[expose] noncomputable def req (p : Program signature n g) (root : Wire n g) (k : Fin g) :
    Finset (Wire n g × Bool) :=
  reqCorner p root false k ∪ reqCorner p root true k
/-- Values (`false`/`true`) of gate `k` requested by either constant-input certificate. -/
noncomputable abbrev valSet (p : Program signature n g) (root : Wire n g) (k : Fin g) :
    Finset Bool :=
  open scoped Classical in Finset.univ.filter fun v => Need p root (.gate k, v)
/-- Unused capacity at gate `k` (`valSet.card + 1 - req.card`). -/
@[expose] noncomputable def unused (p : Program signature n g) (root : Wire n g) (k : Fin g) : ℕ :=
  (valSet p root k).card + 1 - (req p root k).card
/-- Union of requested argument states across all gates of `p`. -/
@[expose] noncomputable def allArgs (p : Program signature n g) (root : Wire n g) :
    Finset (Wire n g × Bool) :=
  open scoped Classical in (Finset.univ : Finset (Fin g)).biUnion (req p root)
/-- Total certificate-request sharing across gates. -/
@[expose] noncomputable def shared (p : Program signature n g) (root : Wire n g) : ℕ :=
  (∑ k : Fin g, (req p root k).card) - (allArgs p root).card
/-- Combined sharing and unused-capacity slack (`shared + ∑ k, unused`). -/
@[expose] noncomputable def slack (p : Program signature n g) (root : Wire n g) : ℕ :=
  shared p root + ∑ k : Fin g, unused p root k
/-- Input coordinates whose constant value `b` is requested from the root. -/
@[expose] noncomputable def needInputs (p : Program signature n g) (root : Wire n g) (b : Bool) :
    Finset (Fin n) := open scoped Classical in
  Finset.univ.filter fun i => NeedCorner p root b (.input i, b)

private theorem mem_reqCorner_iff {p : Program signature n g} {root : Wire n g} {b : Bool}
    {k : Fin g} {key : Wire n g × Bool} :
    key ∈ reqCorner p root b k ↔
      NeedCorner p root b (.gate k, cornerValue p b (.gate k)) ∧
        key ∈ cornerArguments p k b := by
  classical
  by_cases hg : NeedCorner p root b (.gate k, cornerValue p b (.gate k)) <;> simp [reqCorner, hg]

private theorem mem_req_iff {p : Program signature n g} {root : Wire n g}
    {k : Fin g} {key : Wire n g × Bool} :
    key ∈ req p root k ↔
      ∃ b, NeedCorner p root b (.gate k, cornerValue p b (.gate k)) ∧
        key ∈ cornerArguments p k b := by
  classical
  simp [req, mem_reqCorner_iff, Bool.exists_bool]

/-- Any wire–value pair in `NeedCorner p root b` has `key.2 = cornerValue p b key.1`. -/
theorem needCorner_eq_cornerValue {p : Program signature n g} {root : Wire n g} {b : Bool}
    (hRoot : cornerValue p b root = true) {key : Wire n g × Bool}
    (h : NeedCorner p root b key) : key.2 = cornerValue p b key.1 := by
  induction h with
  | output => exact hRoot.symm
  | argument _ ha =>
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp ha
    rfl
/-- Any input demand in `NeedCorner p root b` fixes that input to `b`. -/
private theorem needCorner_input_eq {p : Program signature n g} {root : Wire n g} {b : Bool}
    (hRoot : cornerValue p b root = true) {i : Fin n} {v : Bool}
    (h : NeedCorner p root b (.input i, v)) : v = b :=
  (needCorner_eq_cornerValue hRoot h).trans (cornerValue_input p b i)
/-- Agreeing with `b` on `needInputs p root b` forces `p.trace interpretation x root = true`. -/
private theorem agrees_on_needCorner (p : Program signature n g) (root : Wire n g) (b : Bool)
    (hRoot : cornerValue p b root = true) (x : BitString n)
    (agree : ∀ i ∈ needInputs p root b, x i = b) : p.trace interpretation x root = true := by
  classical
  have hTrace : ∀ w, NeedCorner p root b (w, cornerValue p b w) →
      p.trace interpretation x w = cornerValue p b w :=
    p.wire_induction
      (fun i hi => agree i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      (fun k ih hk => by
        rw [p.trace_gate, cornerValue_gate]
        exact agrees_of_selectedPins _ _ _ fun a ha =>
          ih a (.argument hk (Finset.mem_image.mpr ⟨a, ha, rfl⟩)))
  exact (hTrace root (hRoot.symm ▸ .output)).trans hRoot
/-- Sparsity `≤ 2 ^ B` forces at least `n - B` corner-needed inputs for each constant table. -/
theorem card_needInputs_ge_of_sparse {f : BooleanFunction n} {B : ℕ}
    (c : Circuit signature n 1) (hc : c.Computes interpretation (single f))
    (hSparse : (acceptingTables f).card ≤ 2 ^ B)
    (b : Bool) (hb : f (fun _ => b) = true) :
    n ≤ (needInputs c.program (c.outputs 0) b).card + B := by
  have hRoot : cornerValue c.program b (c.outputs 0) = true :=
    (congrFun (hc (fun _ => b)) 0).trans hb
  have hFree := card_univ_sdiff_le_of_accepts_agreeing hSparse
    (fun _ => b) (needInputs c.program (c.outputs 0) b) fun x hx =>
      (congrFun (hc x) 0).symm.trans (agrees_on_needCorner c.program (c.outputs 0) b hRoot x hx)
  finset_card [needInputs c.program (c.outputs 0) b]

private theorem card_req_le (p : Program signature n g) (root : Wire n g) (k : Fin g) :
    (req p root k).card ≤ (valSet p root k).card + 1 := by
  classical
  exact card_cornerArguments_union_le p k
    (fun b => NeedCorner p root b (.gate k, cornerValue p b (.gate k))) (valSet p root k)
    fun b hb => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by cases b <;> [exact Or.inl hb; exact Or.inr hb]⟩

private theorem argument_toNat_lt (p : Program signature n g) (k : Fin g)
    (a : Fin (signature.Arity (p.lines k).op)) :
    ((p.lines k).wires a).toNat < (Wire.gate k : Wire n g).toNat := by
  cases hWire : (p.lines k).wires a with
  | input i => simpa only [Wire.toNat_input, Wire.toNat_gate] using
      i.isLt.trans_le (Nat.le_add_right n k.val)
  | gate j => simpa only [Wire.toNat_gate] using
      Nat.add_lt_add_left (p.lt_of_lines_wires_eq_gate k a j hWire) n

private theorem cornerArgument_toNat_lt (p : Program signature n g) (k : Fin g) (b : Bool)
    {key : Wire n g × Bool} (h : key ∈ cornerArguments p k b) :
    key.1.toNat < (Wire.gate k : Wire n g).toNat := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
  exact argument_toNat_lt p k a

/-- Every wire in a corner certificate has wire number at most that of the root. -/
theorem needCorner_precedes_root {p : Program signature n g} {root : Wire n g} {b : Bool}
    {key : Wire n g × Bool} (h : NeedCorner p root b key) : key.1.toNat ≤ root.toNat := by
  induction h with
  | output => exact le_rfl
  | argument _ ha ih => exact (cornerArgument_toNat_lt p _ b ha).le.trans ih
open scoped Classical in
/-- The active demand set equals `{ (root, true) } ∪ allArgs p root`. -/
private theorem stateSet_need_eq (p : Program signature n g) (root : Wire n g) :
    Finset.univ.filter (Need p root) = insert (root, true) (allArgs p root) := by
  ext key
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, allArgs,
    Finset.mem_biUnion, mem_req_iff, Need]
  constructor
  · rintro (h | h) <;> cases h with
    | output => exact Or.inl rfl
    | argument hg ha => exact Or.inr ⟨_, _, hg, ha⟩
  · rintro (rfl | ⟨_, b, hg, ha⟩)
    · exact Or.inl .output
    · cases b <;> [exact Or.inl (.argument hg ha); exact Or.inr (.argument hg ha)]
/-- The root state `(root, true)` does not appear in `allArgs p root`. -/
theorem root_notMem_allArgs (p : Program signature n g) (root : Wire n g) :
    (root, true) ∉ allArgs p root := by
  classical
  simp only [allArgs, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_req_iff,
    not_exists, not_and]
  intro k b hg ha
  exact absurd ((cornerArgument_toNat_lt p k b ha).trans_le (needCorner_precedes_root hg))
    (lt_irrefl _)
/-- Exact corner-demand ledger: `needInputs false + needInputs true + slack = g + 1`. -/
theorem needInputs_add_slack_eq (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (needInputs p root false).card + (needInputs p root true).card + slack p root = g + 1 := by
  open scoped Classical in
  have hState := card_stateSet (Need p root)
  rw [stateSet_need_eq, Finset.card_insert_of_notMem (root_notMem_allArgs p root)] at hState
  have hIn (b : Bool) :
      (open scoped Classical in Finset.univ.filter fun i => Need p root (.input i, b)) =
        needInputs p root b :=
    Finset.filter_congr fun i _ => by
      cases b
      · exact ⟨fun h => h.resolve_right fun ht => (by cases needCorner_input_eq h1 ht), Or.inl⟩
      · exact ⟨fun h => h.resolve_left fun hf => (by cases needCorner_input_eq h0 hf), Or.inr⟩
  rw [hIn false, hIn true] at hState
  change (allArgs p root).card + 1 = (needInputs p root false).card +
    (needInputs p root true).card + ∑ k : Fin g, (valSet p root k).card at hState
  have hSumBal : (∑ k : Fin g, (req p root k).card) + (∑ k : Fin g, unused p root k) =
      (∑ k : Fin g, (valSet p root k).card) + g := by
    rw [← Finset.sum_add_distrib]
    dsimp only [unused]
    rw [Finset.sum_congr rfl fun k _ => Nat.add_sub_of_le (card_req_le p root k),
      Finset.sum_add_distrib]
    simp
  have hDistinct : (allArgs p root).card ≤ ∑ k : Fin g, (req p root k).card :=
    Finset.card_biUnion_le
  unfold slack shared
  omega
/-- Generic sharing-defect edge-counting bound for a `Finset.biUnion` over `Fin g`. -/
private theorem sum_card_inter_le_biUnion {α : Type*} [DecidableEq α]
    (f : Fin g → Finset α) (V : Finset (Fin g)) (S : Finset α) :
    ∑ k ∈ V, (f k ∩ S).card ≤
      (Finset.univ.biUnion f ∩ S).card +
        ((∑ k : Fin g, (f k).card) - (Finset.univ.biUnion f).card) := by
  classical
  have hSub := Finset.sum_le_sum_of_subset (f := fun k => (f k ∩ S).card) (Finset.subset_univ V)
  have hSumSplit : (∑ k : Fin g, (f k ∩ S).card) + (∑ k : Fin g, (f k \ S).card) =
      ∑ k : Fin g, (f k).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => Finset.card_inter_add_card_sdiff (f k) S
  have hAllSplit := Finset.card_inter_add_card_sdiff (Finset.univ.biUnion f) S
  have hDiffLe : (Finset.univ.biUnion f \ S).card ≤ ∑ k : Fin g, (f k \ S).card :=
    (Finset.card_le_card fun _ h => by
      obtain ⟨hA, hNS⟩ := Finset.mem_sdiff.mp h
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hA
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hk, hNS⟩⟩).trans
      Finset.card_biUnion_le
  have hDistinct : (Finset.univ.biUnion f).card ≤ ∑ k : Fin g, (f k).card := Finset.card_biUnion_le
  omega
/-- Convenience wrapper: if every gate in `V` requests at least `c` states inside `S`. -/
theorem mul_card_le_of_inter_req (p : Program signature n g) (root : Wire n g)
    (V : Finset (Fin g)) (S : Finset (Wire n g × Bool)) (c : ℕ)
    (hc : ∀ k ∈ V, c ≤ (req p root k ∩ S).card) :
    c * V.card ≤ S.card + shared p root := by
  classical
  calc c * V.card = ∑ _k ∈ V, c := by simp [Finset.sum_const, mul_comm]
    _ ≤ ∑ k ∈ V, (req p root k ∩ S).card := Finset.sum_le_sum hc
    _ ≤ S.card + shared p root := (sum_card_inter_le_biUnion (req p root) V S).trans
        (Nat.add_le_add_right (Finset.card_le_card Finset.inter_subset_right) _)
/-- Subset of requested states with value `b`. -/
private noncomputable def allArgsBool (p : Program signature n g) (root : Wire n g) (b : Bool) :
    Finset (Wire n g × Bool) := open scoped Classical in
  (allArgs p root).filter fun s => s.2 = b
/-- Polarity-specific edge-sharing count across requested states with value `b`. -/
noncomputable def sharedBool (p : Program signature n g) (root : Wire n g) (b : Bool) :
    ℕ :=
  open scoped Classical in
  (∑ k : Fin g, ((req p root k).filter fun s => s.2 = b).card) - (allArgsBool p root b).card
/-- Splitting `shared` into `(false)`- and `(true)`-side shared counts. -/
theorem sharedBool_add (p : Program signature n g) (root : Wire n g) :
    sharedBool p root false + sharedBool p root true = shared p root := by
  classical
  have hSplit (A : Finset (Wire n g × Bool)) :
      (A.filter fun s => s.2 = false).card + (A.filter fun s => s.2 = true).card = A.card := by
    simpa [Bool.not_eq_false] using Finset.card_filter_add_card_filter_not
      (s := A) (p := fun s : Wire n g × Bool => s.2 = false)
  have hAll := hSplit (allArgs p root)
  have hSum : (∑ k : Fin g, ((req p root k).filter fun s => s.2 = false).card) +
      (∑ k : Fin g, ((req p root k).filter fun s => s.2 = true).card) =
      ∑ k : Fin g, (req p root k).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => hSplit (req p root k)
  have hLe (b : Bool) : (allArgsBool p root b).card ≤
      ∑ k : Fin g, ((req p root k).filter fun s => s.2 = b).card := by
    rw [allArgsBool, allArgs, Finset.filter_biUnion]
    exact Finset.card_biUnion_le
  have := hLe false
  have := hLe true
  unfold shared sharedBool allArgsBool at *
  omega
/-- Sharp polarity-specific edge-counting bound against `allArgs p root ∩ S`. -/
private theorem sum_card_inter_req_le_allArgs_bool (p : Program signature n g)
    (root : Wire n g) (b : Bool)
    (V : Finset (Fin g)) (S : Finset (Wire n g × Bool)) (hS : ∀ s ∈ S, s.2 = b) :
    ∑ k ∈ V, (req p root k ∩ S).card ≤ (allArgs p root ∩ S).card + sharedBool p root b := by
  classical
  have hIF (A : Finset (Wire n g × Bool)) : A ∩ S = (A.filter fun s => s.2 = b) ∩ S := by
    ext s
    simp only [Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hS s h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
  have hBound := sum_card_inter_le_biUnion (fun k => (req p root k).filter fun s => s.2 = b) V S
  rw [← Finset.filter_biUnion] at hBound
  dsimp only [sharedBool, allArgsBool, allArgs]
  simpa only [← hIF] using hBound
/-- Polarity-specific edge-counting wrapper against `S.card`. -/
theorem sum_card_inter_req_le_bool (p : Program signature n g) (root : Wire n g) (b : Bool)
    (V : Finset (Fin g)) (S : Finset (Wire n g × Bool)) (hS : ∀ s ∈ S, s.2 = b) :
    ∑ k ∈ V, (req p root k ∩ S).card ≤ S.card + sharedBool p root b :=
  (sum_card_inter_req_le_allArgs_bool p root b V S hS).trans
    (add_le_add (Finset.card_le_card Finset.inter_subset_right) le_rfl)
/-- Gates with nonzero unused allowance. -/
@[expose] noncomputable def badGates (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  open scoped Classical in Finset.univ.filter fun k => 1 ≤ unused p root k
/-- The number of gates with unused allowance is bounded by the total unused allowance. -/
theorem card_badGates_le (p : Program signature n g) (root : Wire n g) :
    (badGates p root).card ≤ ∑ k : Fin g, unused p root k := by
  classical
  rw [Finset.card_eq_sum_ones]
  exact (Finset.sum_le_sum fun k hk => (Finset.mem_filter.mp hk).2).trans
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
/-- The number of `badGates` is bounded by `slack p root`. -/
theorem card_badGates_le_slack (p : Program signature n g) (root : Wire n g) :
    (badGates p root).card ≤ slack p root :=
  (card_badGates_le p root).trans (Nat.le_add_left _ _)
/-! ### Op-parameterized helpers (avoid dependent-type casts on `p.lines k`) -/

/-- Select the dual wire of a binary gate (`wires 0` if distinguishing, else `wires 1`). -/
private def dualWireOf (p : Program signature n g) (fallback : Wire n g) :
    (op : Op) → (Fin (signature.Arity op) → Wire n g) → Wire n g
  | .and, wires => if cornerValue p false (wires 0) = false then wires 0 else wires 1
  | .or, wires => if cornerValue p true (wires 0) = true then wires 0 else wires 1
  | .not, wires => wires 0
  | .const _, _ => fallback
/-- Select the non-dual wire of a binary gate (`wires 0` if swapped, else `wires 1`). -/
private def sideWireOf (p : Program signature n g) (fallback : Wire n g) :
    (op : Op) → (Fin (signature.Arity op) → Wire n g) → Wire n g
  | .and, wires => if cornerValue p false (wires 0) = false then wires 1 else wires 0
  | .or, wires => if cornerValue p true (wires 0) = true then wires 1 else wires 0
  | .not, wires => wires 0
  | .const _, _ => fallback
/-- Dual argument wire of gate `k` (opposite-value corner wire). -/
def dualChild (p : Program signature n g) (k : Fin g) : Wire n g :=
  dualWireOf p (.gate k) (p.lines k).op (p.lines k).wires
/-- Side argument wire of gate `k`. -/
def sideChild (p : Program signature n g) (k : Fin g) : Wire n g :=
  sideWireOf p (.gate k) (p.lines k).op (p.lines k).wires
private theorem op_const_args {op : Op} {v : Bool} (hOp : op = .const v)
    (wires : Fin (signature.Arity op) → Wire n g) (x : Fin (signature.Arity op) → Bool) :
    argumentStates op wires x = ∅ := by
  subst hOp
  simp [argumentStatesFor, selectedPins]
private theorem op_not_arg {op : Op} (hOp : op = .not)
    (wires : Fin (signature.Arity op) → Wire n g) (val : Wire n g → Bool)
    {key : Wire n g × Bool} (hKey : key ∈ argumentStates op wires fun a => val (wires a)) :
    key =
      (wires (Fin.cast (by rw [hOp]) (0 : Fin 1)),
        !(interpretation op fun a => val (wires a))) := by
  subst hOp
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hKey
  cases Subsingleton.elim a 0
  cases val (wires 0) <;> simp [interpretation]
private theorem op_bin_arg_snd {op : Op} (hOp : op = .and ∨ op = .or)
    (wires : Fin (signature.Arity op) → Wire n g) (val : Wire n g → Bool)
    {key : Wire n g × Bool} (hKey : key ∈ argumentStates op wires fun a => val (wires a)) :
    key.2 = interpretation op fun a => val (wires a) := by
  rcases hOp with rfl | rfl <;>
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hKey
    fin_cases a <;> cases h0 : val (wires 0) <;> cases h1 : val (wires 1) <;>
      simp_all [selectedPins, interpretation]
private theorem op_bin_const_eval {op : Op} (hOp : op = .and ∨ op = .or)
    (wires : Fin (signature.Arity op) → Wire n g) (val : Wire n g → Bool)
    (hSame : ∀ a0 a1 : Fin (signature.Arity op), wires a0 = wires a1)
    {key : Wire n g × Bool} (hKey : key ∈ argumentStates op wires fun a => val (wires a)) :
    key = (wires (Fin.cast (by rcases hOp with rfl | rfl <;> rfl) (0 : Fin 2)),
      interpretation op fun a => val (wires a)) := by
  refine Prod.ext ?_ (op_bin_arg_snd hOp wires val hKey)
  rcases hOp with rfl | rfl <;>
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hKey
    exact hSame a 0
private theorem op_eval_all {op : Op} {v : Bool} (hOp : op = (bif v then .and else .or))
    (wires : Fin (signature.Arity op) → Wire n g) (val : Wire n g → Bool)
    (hEval : interpretation op (fun a => val (wires a)) = v) :
    (∀ a, val (wires a) = v) ∧
      ∀ a, (wires a, v) ∈ argumentStates op wires fun s => val (wires s) := by
  suffices hv : ∀ a, val (wires a) = v by
    refine ⟨hv, fun a => Finset.mem_image.mpr ⟨a, ?_, by simp [hv]⟩⟩
    cases v <;> simp only [Bool.cond_false, Bool.cond_true] at hOp <;> subst hOp <;>
      simp [selectedPins, hv]
  cases v <;> simp only [Bool.cond_false, Bool.cond_true] at hOp <;> subst hOp <;>
    intro a <;> fin_cases a <;> cases h0 : val (wires 0) <;> cases h1 : val (wires 1) <;>
    simp_all [interpretation]
private theorem op_eq_self_one {op : Op} {v : Bool} (hOp : op = (bif v then .or else .and))
    (wires : Fin (signature.Arity op) → Wire n g) (val : Wire n g → Bool)
    (hEval : interpretation op (fun a => val (wires a)) = v) :
    ∃ a, argumentStates op wires (fun s => val (wires s)) = {(wires a, v)} ∧
      val (wires a) = v := by
  cases v <;> simp only [Bool.cond_false, Bool.cond_true] at hOp <;> subst hOp <;>
    cases h0 : val (wires 0) <;> cases h1 : val (wires 1) <;>
    simp_all [interpretation, argumentStatesFor, selectedPins]
private theorem op_arity_two {op : Op} (hOp : op = .and ∨ op = .or) :
    signature.Arity op = 2 := by
  rcases hOp with rfl | rfl <;> rfl
private theorem op_dual_is_wire {p : Program signature n g} {op : Op}
    (hOp : op = .and ∨ op = .or) (fallback : Wire n g)
    (wires : Fin (signature.Arity op) → Wire n g) :
    ∃ a, wires a = dualWireOf p fallback op wires := by
  rcases hOp with rfl | rfl <;> dsimp [dualWireOf] <;> split_ifs <;>
    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩
private theorem op_side_is_wire {p : Program signature n g} {op : Op}
    (hOp : op = .and ∨ op = .or) (fallback : Wire n g)
    (wires : Fin (signature.Arity op) → Wire n g) :
    ∃ a, wires a = sideWireOf p fallback op wires := by
  rcases hOp with rfl | rfl <;> dsimp [sideWireOf] <;> split_ifs <;>
    first | exact ⟨1, rfl⟩ | exact ⟨0, rfl⟩
private theorem op_dual_ne_side {p : Program signature n g} {op : Op}
    (hOp : op = .and ∨ op = .or) (fallback : Wire n g)
    (wires : Fin (signature.Arity op) → Wire n g)
    (hNe : ∀ a0 a1, a0 ≠ a1 → wires a0 ≠ wires a1) :
    dualWireOf p fallback op wires ≠ sideWireOf p fallback op wires := by
  rcases hOp with rfl | rfl <;> dsimp [dualWireOf, sideWireOf] <;> split_ifs <;>
    exact hNe _ _ (by decide)
private theorem op_dual_singleton {p : Program signature n g} {op : Op} {b : Bool}
    (hOp : op = (bif b then .or else .and)) (fallback : Wire n g)
    (wires : Fin (signature.Arity op) → Wire n g)
    (hEval : interpretation op (fun a => cornerValue p b (wires a)) = b) :
    argumentStates op wires (fun a => cornerValue p b (wires a)) =
      {(dualWireOf p fallback op wires, b)} := by
  cases b <;> simp only [Bool.cond_false, Bool.cond_true] at hOp <;> subst hOp
  · cases h0 : cornerValue p false (wires 0) <;> cases h1 : cornerValue p false (wires 1) <;>
      simp_all [dualWireOf, interpretation, argumentStatesFor, selectedPins]
  · cases h0 : cornerValue p true (wires 0) <;> cases h1 : cornerValue p true (wires 1) <;>
      simp_all [dualWireOf, interpretation, argumentStatesFor, selectedPins]
private theorem reqCorner_eq_of_need {p : Program signature n g} {root : Wire n g} {b v : Bool}
    (hRoot : cornerValue p b root = true) {k : Fin g} (hNeed : NeedCorner p root b (.gate k, v)) :
    reqCorner p root b k = cornerArguments p k b ∧ cornerValue p b (.gate k) = v := by
  classical
  have hVal : cornerValue p b (.gate k) = v := (needCorner_eq_cornerValue hRoot hNeed).symm
  exact ⟨by simp [reqCorner, hVal.symm ▸ hNeed], hVal⟩
private theorem mem_valSet_of_mem_reqCorner {p : Program signature n g} {root : Wire n g}
    {b : Bool} {k : Fin g} {key : Wire n g × Bool} (h : key ∈ reqCorner p root b k) :
    cornerValue p b (.gate k) ∈ valSet p root k := by
  classical
  have hg := (mem_reqCorner_iff.mp h).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by cases b <;> [exact Or.inl hg; exact Or.inr hg]⟩
private theorem card_req_eq_of_not_bad {p : Program signature n g} {root : Wire n g}
    {k : Fin g} (hk : k ∉ badGates p root) :
    (req p root k).card = (valSet p root k).card + 1 := by
  classical
  have hUn : unused p root k = 0 :=
    Classical.byContradiction fun hne =>
      hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩)
  have := card_req_le p root k
  unfold unused at hUn
  omega

private theorem req_card_gt_of_not_bad {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : k ∉ badGates p root) (w : Wire n g) (fn : Bool → Bool)
    (hMap : ∀ b (key : Wire n g × Bool), key ∈ reqCorner p root b k →
      key = (w, fn (cornerValue p b (.gate k)))) : False := by
  classical
  have hReqEq := card_req_eq_of_not_bad hk
  have hSub : req p root k ⊆ (valSet p root k).image fun v => (w, fn v) := fun key hKey => by
    rcases Finset.mem_union.mp hKey with h | h <;>
      exact Finset.mem_image.mpr ⟨_, mem_valSet_of_mem_reqCorner h, (hMap _ key h).symm⟩
  have := (Finset.card_le_card hSub).trans Finset.card_image_le
  omega
/-- Every gate outside `badGates` uses its full allowance and is a binary AND/OR on distinct
wires. -/
theorem not_bad_structure (p : Program signature n g) (root : Wire n g)
    {k : Fin g} (hk : k ∉ badGates p root) :
    ((p.lines k).op = .and ∨ (p.lines k).op = .or) ∧
      (req p root k).card = (valSet p root k).card + 1 ∧
      1 ≤ (valSet p root k).card ∧
      (∀ a0 a1 : Fin (signature.Arity (p.lines k).op), a0 ≠ a1 →
        (p.lines k).wires a0 ≠ (p.lines k).wires a1) := by
  classical
  have hReqEq := card_req_eq_of_not_bad hk
  have hValPos : 1 ≤ (valSet p root k).card := by
    obtain ⟨_, hKey⟩ := Finset.card_pos.mp (by omega : 0 < (req p root k).card)
    rcases Finset.mem_union.mp hKey with h | h <;>
      exact Finset.card_pos.mpr ⟨_, mem_valSet_of_mem_reqCorner h⟩
  have hOp : (p.lines k).op = .and ∨ (p.lines k).op = .or := by
    cases hOpK : (p.lines k).op with
    | and => exact Or.inl rfl
    | or => exact Or.inr rfl
    | const v =>
      have hSub : req p root k = ∅ := by
        simp [req, reqCorner, cornerArguments, cornerArgumentsFor, op_const_args hOpK]
      rw [hSub, Finset.card_empty] at hReqEq
      omega
    | not =>
      exact (req_card_gt_of_not_bad hk ((p.lines k).wires (Fin.cast (by rw [hOpK]) (0 : Fin 1)))
        Bool.not fun b key hKey => by
          simpa [cornerValue_gate] using op_not_arg hOpK (p.lines k).wires (cornerValue p b)
            (mem_reqCorner_iff.mp hKey).2).elim
  refine ⟨hOp, hReqEq, hValPos, fun a0 a1 hne heq => ?_⟩
  have hSame (x y : Fin (signature.Arity (p.lines k).op)) :
      (p.lines k).wires x = (p.lines k).wires y := by
    have hm := op_arity_two hOp
    have hneV := Fin.val_ne_of_ne hne
    have hTwo (a : Fin (signature.Arity (p.lines k).op)) : a = a0 ∨ a = a1 := by
      by_cases h : a.val = a0.val
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by omega))
    rcases hTwo x with rfl | rfl <;> rcases hTwo y with rfl | rfl <;>
      first | rfl | exact heq | exact heq.symm
  exact req_card_gt_of_not_bad hk
    ((p.lines k).wires (Fin.cast (by rcases hOp with h | h <;> rw [h]) (0 : Fin 2))) id
    fun b key hKey => by
      simpa [cornerValue_gate] using op_bin_const_eval hOp (p.lines k).wires (cornerValue p b)
        hSame (mem_reqCorner_iff.mp hKey).2
/-- Gates requested at `true` by the `false`-corner certificate. -/
@[expose] noncomputable def S0 (p : Program signature n g) (root : Wire n g) : Finset (Fin g) :=
  open scoped Classical in Finset.univ.filter fun k => NeedCorner p root false (.gate k, true)
/-- Gates requested at `false` by the `true`-corner certificate. -/
@[expose] noncomputable def S1 (p : Program signature n g) (root : Wire n g) : Finset (Fin g) :=
  open scoped Classical in Finset.univ.filter fun k => NeedCorner p root true (.gate k, false)
/-- Polarity-flipped gates `(S0 p root ∪ S1 p root) \ badGates p root`. -/
private noncomputable def flipGates (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  (S0 p root ∪ S1 p root) \ badGates p root
/-- Gates outside the clean two-corner gate classification. -/
noncomputable def badFlip (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  badGates p root ∪ flipGates p root
private theorem gate_of_needCorner_ne {p : Program signature n g} {root : Wire n g} {b : Bool}
    (hRoot : cornerValue p b root = true) {w : Wire n g}
    (h : NeedCorner p root b (w, !b)) : ∃ j : Fin g, w = .gate j := by
  cases w with
  | gate j => exact ⟨j, rfl⟩
  | input i =>
    have he := needCorner_input_eq hRoot h
    cases b <;> cases he

private theorem two_le_card_of_argument_mem {p : Program signature n g} {root : Wire n g}
    {v : Bool} {k : Fin g} {S : Finset (Wire n g × Bool)} (hk : k ∉ badGates p root)
    (hOp : (p.lines k).op = .and ∨ (p.lines k).op = .or)
    (hMem : ∀ a : Fin (signature.Arity (p.lines k).op),
      ((p.lines k).wires a, v) ∈ S) :
    2 ≤ S.card := by
  classical
  have hInj : Function.Injective (fun a => ((p.lines k).wires a, v)) := fun a0 a1 he =>
    Classical.byContradiction fun hne =>
      (not_bad_structure p root hk).2.2.2 a0 a1 hne (congrArg Prod.fst he)
  have hSub : Finset.univ.image (fun a => ((p.lines k).wires a, v)) ⊆ S :=
    Finset.image_subset_iff.mpr fun a _ => hMem a
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin,
    op_arity_two hOp] at hCard
  exact hCard
/-- Requests from either corner are included in the union of both corners' requests. -/
theorem reqCorner_subset_req {p : Program signature n g} {root : Wire n g}
    {b : Bool} {k : Fin g} : reqCorner p root b k ⊆ req p root k := by
  cases b
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

/-- At the noncontrolling value of a binary AND or OR, the corner requests both inputs. -/
theorem reqCorner_mem_of_noncontrolling {p : Program signature n g} {root : Wire n g}
    {b v : Bool} (hRoot : cornerValue p b root = true) {k : Fin g}
    (hOp : (p.lines k).op = (bif v then .and else .or))
    (hNeed : NeedCorner p root b (.gate k, v))
    (a : Fin (signature.Arity (p.lines k).op)) :
    ((p.lines k).wires a, v) ∈ reqCorner p root b k := by
  obtain ⟨hReq, hVal⟩ := reqCorner_eq_of_need hRoot hNeed
  rw [cornerValue_gate] at hVal
  rw [hReq]
  exact (op_eval_all (v := v) hOp (p.lines k).wires (cornerValue p b) hVal).2 a

/-- A controlling value at an AND or OR selects exactly one argument state. -/
theorem req_one {p : Program signature n g} {root : Wire n g} {b v : Bool}
    (hRoot : cornerValue p b root = true) {k : Fin g}
    (hOp : (p.lines k).op = (bif v then .or else .and))
    (hNeed : NeedCorner p root b (.gate k, v)) :
    ∃ a, reqCorner p root b k = {((p.lines k).wires a, v)} ∧
      cornerValue p b ((p.lines k).wires a) = v := by
  classical
  obtain ⟨hReq, hVal⟩ := reqCorner_eq_of_need hRoot hNeed
  rw [cornerValue_gate] at hVal
  rw [hReq]
  exact op_eq_self_one hOp (p.lines k).wires (cornerValue p b) hVal
/-- Every requested wire and value belongs to the corresponding corner demand. -/
theorem needCorner_child_of_reqCorner {p : Program signature n g} {root : Wire n g}
    {b : Bool} {k : Fin g} {key : Wire n g × Bool}
    (hMem : key ∈ reqCorner p root b k) : NeedCorner p root b key :=
  let ⟨hg, ha⟩ := mem_reqCorner_iff.mp hMem
  NeedCorner.argument hg ha
/-- A demand other than the output demand comes from a gate requesting that state. -/
theorem needCorner_parent_of_ne {p : Program signature n g} {root : Wire n g} {b : Bool}
    {key : Wire n g × Bool} (h : NeedCorner p root b key) (hNe : key ≠ (root, true)) :
    ∃ k : Fin g, NeedCorner p root b (.gate k, cornerValue p b (.gate k)) ∧
      key ∈ reqCorner p root b k := by
  cases h with
  | output => exact (hNe rfl).elim
  | argument hg ha => exact ⟨_, hg, mem_reqCorner_iff.mpr ⟨hg, ha⟩⟩
private noncomputable def flipS (p : Program signature n g) (root : Wire n g) (b : Bool) :
    Finset (Fin g) :=
  open scoped Classical in Finset.univ.filter fun k => NeedCorner p root b (.gate k, !b)
private noncomputable def flipMany (p : Program signature n g) (root : Wire n g) (b : Bool) :
    Finset (Fin g) :=
  open scoped Classical in (flipS p root b \ badGates p root).filter fun k =>
    (p.lines k).op = (bif !b then .and else .or)
private noncomputable def flipOne (p : Program signature n g) (root : Wire n g) (b : Bool) :
    Finset (Fin g) :=
  open scoped Classical in (flipS p root b \ badGates p root).filter fun k =>
    (p.lines k).op = (bif b then .and else .or)
private noncomputable def flipT (p : Program signature n g) (root : Wire n g) (b : Bool) :
    Finset (Fin g) :=
  open scoped Classical in (flipOne p root b).filter fun k => cornerValue p (!b) (.gate k) = !b
private theorem flip_s_part (p : Program signature n g) (root : Wire n g) (b : Bool) :
    flipS p root b \ badGates p root = flipMany p root b ∪ flipOne p root b := by
  classical
  ext k
  simp only [flipMany, flipOne, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
  exact ⟨fun ⟨hs, hnb⟩ => by
      rcases (not_bad_structure p root hnb).1 with h | h <;> cases b <;> simp_all,
    fun h => h.elim And.left And.left⟩
private theorem flip_disj (p : Program signature n g) (root : Wire n g) (b : Bool) :
    Disjoint (flipMany p root b) (flipOne p root b) := by
  classical
  refine Finset.disjoint_left.mpr fun k ha hb => ?_
  have := (Finset.mem_filter.mp ha).2
  have := (Finset.mem_filter.mp hb).2
  cases b <;> simp_all
private theorem flip_many_req (p : Program signature n g) (root : Wire n g) {b : Bool}
    (hb : cornerValue p b root = true) {k : Fin g} (hk : k ∈ flipMany p root b) :
    reqCorner p root b k ⊆
        req p root k ∩ ((flipS p root b).image fun j : Fin g => ((.gate j : Wire n g), !b)) ∧
      2 ≤ (reqCorner p root b k).card := by
  classical
  obtain ⟨hk0, hOp⟩ := Finset.mem_filter.mp hk
  obtain ⟨hs0, hnb⟩ := Finset.mem_sdiff.mp hk0
  have hMem := reqCorner_mem_of_noncontrolling hb hOp (Finset.mem_filter.mp hs0).2
  have hBin : (p.lines k).op = .and ∨ (p.lines k).op = .or := by
    cases b <;> [exact Or.inl hOp; exact Or.inr hOp]
  refine ⟨fun key hKey => Finset.mem_inter.mpr ⟨reqCorner_subset_req hKey, ?_⟩,
    two_le_card_of_argument_mem hnb hBin hMem⟩
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (mem_reqCorner_iff.mp hKey).2
  have hChild := needCorner_child_of_reqCorner (hMem a)
  obtain ⟨j, hj⟩ := gate_of_needCorner_ne hb hChild
  have hv := (needCorner_eq_cornerValue hb hChild).symm
  exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj ▸ hChild⟩,
    Prod.ext hj.symm hv.symm⟩
private theorem flipOne_spec {p : Program signature n g} {root : Wire n g} {b : Bool}
    (hb : cornerValue p b root = true) {k : Fin g} (hk : k ∈ flipOne p root b) :
    k ∉ badGates p root ∧ (p.lines k).op = (bif b then .and else .or) ∧
      ∃ a, reqCorner p root b k = {((p.lines k).wires a, !b)} := by
  classical
  obtain ⟨hk0, hOp⟩ := Finset.mem_filter.mp hk
  obtain ⟨hs0, hnb⟩ := Finset.mem_sdiff.mp hk0
  obtain ⟨a, hEq, _⟩ := req_one (v := !b) hb (by cases b <;> simpa using hOp)
    (Finset.mem_filter.mp hs0).2
  exact ⟨hnb, hOp, a, hEq⟩
private theorem flip_one_req (p : Program signature n g) (root : Wire n g) {b : Bool}
    (hb : cornerValue p b root = true) {k : Fin g} (hk : k ∈ flipOne p root b) :
    1 ≤ (reqCorner p root b k ∩
        ((flipS p root b).image fun j : Fin g => ((.gate j : Wire n g), !b))).card := by
  classical
  obtain ⟨_, _, a, hEq⟩ := flipOne_spec hb hk
  have hMem : ((p.lines k).wires a, !b) ∈ reqCorner p root b k := hEq ▸ Finset.mem_singleton_self _
  have hChild := needCorner_child_of_reqCorner hMem
  obtain ⟨j, hj⟩ := gate_of_needCorner_ne hb hChild
  exact Finset.card_pos.mpr ⟨(.gate j, !b), Finset.mem_inter.mpr ⟨hj ▸ hMem,
    Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj ▸ hChild⟩, rfl⟩⟩⟩
private theorem needCorner_other_of_reqCorner_card_le_one {p : Program signature n g}
    {root : Wire n g} {k : Fin g} {b : Bool} (hk : k ∉ badGates p root)
    (hsmall : (reqCorner p root b k).card ≤ 1) :
    NeedCorner p root (!b) (.gate k, cornerValue p (!b) (.gate k)) := by
  classical
  by_contra hn
  have hreq : req p root k = reqCorner p root b k ∪ reqCorner p root (!b) k := by
    cases b <;> simp [req, Finset.union_comm]
  have he : reqCorner p root (!b) k = ∅ := by simp [reqCorner, hn]
  obtain ⟨_, hcard, hpos, _⟩ := not_bad_structure p root hk
  rw [hreq, he, Finset.union_empty] at hcard
  omega
private theorem flip_one_sub (p : Program signature n g) (root : Wire n g) {b : Bool}
    (hb : cornerValue p b root = true) :
    flipOne p root b ⊆ flipMany p root (!b) ∪ flipT p root b := by
  classical
  intro k hk
  by_cases hT : cornerValue p (!b) (.gate k) = !b
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, hT⟩)
  · obtain ⟨hnb, hOp, _, hEq0⟩ := flipOne_spec hb hk
    have hF : cornerValue p (!b) (.gate k) = !(!b) := by
      cases h' : cornerValue p (!b) (.gate k) <;> cases b <;> simp_all
    have hNeed1 := hF ▸ needCorner_other_of_reqCorner_card_le_one (b := b) hnb
      (by rw [hEq0, Finset.card_singleton])
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNeed1⟩, hnb⟩,
        by simpa using hOp⟩)
private theorem flip_t_prop (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {b : Bool} {k : Fin g} (hk : k ∈ flipT p root b) :
    NeedCorner p root (!b) (.gate k, !b) ∧
      ∃ u v : Wire n g, u ≠ v ∧ reqCorner p root b k = {(u, !b)} ∧
        reqCorner p root (!b) k = {(v, !b)} := by
  classical
  obtain ⟨hkB, hV⟩ := Finset.mem_filter.mp hk
  have hRootB : cornerValue p b root = true := by cases b <;> assumption
  have hRootNB : cornerValue p (!b) root = true := by cases b <;> assumption
  obtain ⟨hnb, hOp, a0, hEq0⟩ := flipOne_spec hRootB hkB
  have hNeed1 : NeedCorner p root (!b) (.gate k, !b) := by
    simpa only [hV] using
      needCorner_other_of_reqCorner_card_le_one (b := b) hnb (by rw [hEq0, Finset.card_singleton])
  obtain ⟨a1, hEq1, _⟩ := req_one (v := !b) hRootNB (by cases b <;> simpa using hOp) hNeed1
  refine ⟨hNeed1, (p.lines k).wires a0, (p.lines k).wires a1, fun heq => ?_, hEq0, hEq1⟩
  have hUnion : req p root k = reqCorner p root b k ∪ reqCorner p root (!b) k := by
    cases b <;> simp [req, Finset.union_comm]
  obtain ⟨_, hcard, hpos, _⟩ := not_bad_structure p root hnb
  rw [hUnion, hEq0, hEq1, heq, Finset.union_self, Finset.card_singleton] at hcard
  omega
private theorem flip_gates_sub (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    flipGates p root ⊆
      flipMany p root false ∪ flipMany p root true ∪ flipT p root false ∪ flipT p root true := by
  classical
  have hSide (b : Bool) (hb : cornerValue p b root = true) :
      flipS p root b \ badGates p root ⊆
        flipMany p root false ∪ flipMany p root true ∪ flipT p root false ∪ flipT p root true := by
    rw [flip_s_part]
    refine Finset.union_subset ?_ ((flip_one_sub p root hb).trans ?_) <;>
    · intro k hk
      cases b <;> simp only [Finset.mem_union, Bool.not_false, Bool.not_true] at hk ⊢ <;> tauto
  rw [flipGates, Finset.union_sdiff_distrib]
  exact Finset.union_subset (hSide false h0) (hSide true h1)
/-- Clean gate classified as a dual `.and` gate. -/
@[expose] def IsDualAND (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  (p.lines k).op = .and ∧ NeedCorner p root false (.gate k, false) ∧
    NeedCorner p root true (.gate k, true)
/-- Clean gate classified as a dual `.or` gate. -/
@[expose] def IsDualOR (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  (p.lines k).op = .or ∧ NeedCorner p root false (.gate k, false) ∧
    NeedCorner p root true (.gate k, true)
/-- Clean gate classified as a pure `true`-only `.and` gate. -/
@[expose] def IsPureAND1 (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  (p.lines k).op = .and ∧ ¬NeedCorner p root false (.gate k, false) ∧
    NeedCorner p root true (.gate k, true)
/-- Clean gate classified as a pure `false`-only `.or` gate. -/
@[expose] def IsPureOR0 (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  (p.lines k).op = .or ∧ NeedCorner p root false (.gate k, false) ∧
    ¬NeedCorner p root true (.gate k, true)
/-- Clean dual gate (`IsDualOR` or `IsDualAND`). -/
@[expose] def IsDual (p : Program signature n g) (root : Wire n g) (k : Fin g) : Prop :=
  IsDualAND p root k ∨ IsDualOR p root k
/-- A gate outside `badFlip` is neither in `badGates`, `S0`, nor `S1`. -/
theorem not_s0_s1_of_not_badFlip {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : k ∉ badFlip p root) :
    k ∉ badGates p root ∧ ¬NeedCorner p root false (.gate k, true) ∧
      ¬NeedCorner p root true (.gate k, false) := by
  classical
  have hnb : k ∉ badGates p root := fun h => hk (Finset.mem_union_left _ h)
  have hnf : k ∉ flipGates p root := fun h => hk (Finset.mem_union_right _ h)
  have hnu : k ∉ S0 p root ∪ S1 p root := fun h => hnf (Finset.mem_sdiff.mpr ⟨h, hnb⟩)
  exact ⟨hnb, fun h => hnu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)),
    fun h => hnu (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))⟩
/-- Every gate outside `badFlip` is `IsDualOR`, `IsDualAND`, `IsPureAND1`, or `IsPureOR0`. -/
theorem four_way_of_not_badFlip {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : k ∉ badFlip p root) :
    IsDualAND p root k ∨ IsDualOR p root k ∨ IsPureAND1 p root k ∨ IsPureOR0 p root k := by
  classical
  obtain ⟨hnb, hns0, hns1⟩ := not_s0_s1_of_not_badFlip hk
  obtain ⟨hOp, _, hValPos, _⟩ := not_bad_structure p root hnb
  have hns (b : Bool) : ¬ NeedCorner p root b (.gate k, !b) := by cases b <;> assumption
  have hNeed :
      NeedCorner p root false (.gate k, false) ∨ NeedCorner p root true (.gate k, true) := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hValPos
    rcases (Finset.mem_filter.mp hv).2 with hf | ht <;> cases v <;>
      first | exact Or.inl hf | exact Or.inr ht | exact (hns _ hf).elim | exact (hns _ ht).elim
  have hOther (b : Bool) (hOpB : (p.lines k).op = (bif b then .or else .and))
      (hNb : NeedCorner p root b (.gate k, b)) : NeedCorner p root (!b) (.gate k, !b) := by
    obtain ⟨_, hEq, _⟩ := req_one (v := b) (by cases b <;> assumption) hOpB hNb
    have h := needCorner_other_of_reqCorner_card_le_one (b := b) hnb
      (by rw [hEq, Finset.card_singleton])
    cases hv : cornerValue p (!b) (.gate k) <;> cases b <;> simp_all
  rcases hOp with hAnd | hOr
  · by_cases hn0 : NeedCorner p root false (.gate k, false)
    · exact Or.inl ⟨hAnd, hn0, hOther false hAnd hn0⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hAnd, hn0, hNeed.resolve_left hn0⟩))
  · by_cases hn1 : NeedCorner p root true (.gate k, true)
    · exact Or.inr (Or.inl ⟨hOr, hOther true hOr hn1, hn1⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hOr, hNeed.resolve_right hn1, hn1⟩))
/-- Corner values and requested arguments of a `IsPureAND1` gate. -/
theorem pureAND1_children {p : Program signature n g} {root : Wire n g}
    (h1 : cornerValue p true root = true) {k : Fin g}
    (hPure : IsPureAND1 p root k) :
    ∀ a : Fin (signature.Arity (p.lines k).op),
      ((p.lines k).wires a, true) ∈ reqCorner p root true k ∧
      NeedCorner p root true ((p.lines k).wires a, true) := fun a =>
  let hMem := reqCorner_mem_of_noncontrolling (v := true) h1 hPure.1 hPure.2.2 a
  ⟨hMem, needCorner_child_of_reqCorner hMem⟩
/-- Corner values and requested arguments of a `IsPureOR0` gate. -/
theorem pureOR0_children {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) {k : Fin g}
    (hPure : IsPureOR0 p root k) :
    ∀ a : Fin (signature.Arity (p.lines k).op),
      ((p.lines k).wires a, false) ∈ reqCorner p root false k ∧
      NeedCorner p root false ((p.lines k).wires a, false) := fun a =>
  let hMem := reqCorner_mem_of_noncontrolling (v := false) h0 hPure.1 hPure.2.1 a
  ⟨hMem, needCorner_child_of_reqCorner hMem⟩
/-- The `dualChild` of a dual gate is one of its two input wires. -/
private theorem dualChild_is_wire {p : Program signature n g} {k : Fin g}
    (hOp : (p.lines k).op = .and ∨ (p.lines k).op = .or) :
    ∃ a : Fin (signature.Arity (p.lines k).op), (p.lines k).wires a = dualChild p k :=
  op_dual_is_wire hOp (.gate k) (p.lines k).wires
/-- The `sideChild` of a dual gate is one of its two input wires. -/
theorem sideChild_is_wire {p : Program signature n g} {k : Fin g}
    (hOp : (p.lines k).op = .and ∨ (p.lines k).op = .or) :
    ∃ a : Fin (signature.Arity (p.lines k).op), (p.lines k).wires a = sideChild p k :=
  op_side_is_wire hOp (.gate k) (p.lines k).wires
/-- On a dual gate, `dualChild` and `sideChild` are distinct wires. -/
theorem dualChild_ne_sideChild {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hnb : k ∉ badGates p root) : dualChild p k ≠ sideChild p k :=
  have hS := not_bad_structure p root hnb
  op_dual_ne_side hS.1 (.gate k) (p.lines k).wires hS.2.2.2
/-- `dualChild` of a dual gate strictly precedes `.gate k` in wire number. -/
theorem dualChild_precedes {p : Program signature n g} {k : Fin g}
    (hOp : (p.lines k).op = .and ∨ (p.lines k).op = .or) :
    (dualChild p k).toNat < (Wire.gate k : Wire n g).toNat := by
  obtain ⟨a, ha⟩ := dualChild_is_wire hOp
  exact ha ▸ argument_toNat_lt p k a
/-- At its noncontrolling corner a dual gate requests its dual child. -/
private theorem dualChild_mem_reqCorner_of_noncontrolling {p : Program signature n g}
    {root : Wire n g} {b : Bool} (hb : cornerValue p b root = true) {k : Fin g}
    (hOp : (p.lines k).op = (bif b then .and else .or))
    (hN : NeedCorner p root b (.gate k, b)) : (dualChild p k, b) ∈ reqCorner p root b k := by
  obtain ⟨a, ha⟩ := dualChild_is_wire
    (by cases b <;> [exact Or.inr hOp; exact Or.inl hOp] : _ ∨ _)
  exact ha ▸ reqCorner_mem_of_noncontrolling hb hOp hN a

/-- At its noncontrolling corner a dual gate requests its side child. -/
private theorem sideChild_mem_reqCorner_of_noncontrolling {p : Program signature n g}
    {root : Wire n g} {b : Bool} (hb : cornerValue p b root = true) {k : Fin g}
    (hOp : (p.lines k).op = (bif b then .and else .or))
    (hN : NeedCorner p root b (.gate k, b)) : (sideChild p k, b) ∈ reqCorner p root b k := by
  obtain ⟨a, ha⟩ := sideChild_is_wire
    (by cases b <;> [exact Or.inr hOp; exact Or.inl hOp] : _ ∨ _)
  exact ha ▸ reqCorner_mem_of_noncontrolling hb hOp hN a

/-- At its controlling corner a dual gate requests exactly its dual child. -/
private theorem reqCorner_eq_dualChild {p : Program signature n g} {root : Wire n g} {b : Bool}
    (hb : cornerValue p b root = true) {k : Fin g}
    (hOp : (p.lines k).op = (bif b then .or else .and))
    (hN : NeedCorner p root b (.gate k, b)) : reqCorner p root b k = {(dualChild p k, b)} := by
  obtain ⟨hReq, hVal⟩ := reqCorner_eq_of_need hb hN
  rw [cornerValue_gate] at hVal
  rw [hReq, cornerArguments]
  exact op_dual_singleton hOp (.gate k) (p.lines k).wires hVal

/-- A dual gate requests the dual child at both corners and the side child at
its noncontrolling corner. At the controlling corner the request is a singleton. -/
theorem dual_children_requests {p : Program signature n g} {root : Wire n g} {v : Bool}
    (hv : cornerValue p v root = true) (hdv : cornerValue p (!v) root = true)
    {k : Fin g} (hOp : (p.lines k).op = (bif v then .and else .or))
    (hNv : NeedCorner p root v (.gate k, v)) (hNdv : NeedCorner p root (!v) (.gate k, !v)) :
    reqCorner p root (!v) k = {(dualChild p k, !v)} ∧
      (dualChild p k, !v) ∈ reqCorner p root (!v) k ∧
      (dualChild p k, v) ∈ reqCorner p root v k ∧
      (sideChild p k, v) ∈ reqCorner p root v k := by
  have hEqDV : reqCorner p root (!v) k = {(dualChild p k, !v)} :=
    reqCorner_eq_dualChild hdv (by cases v <;> simpa using hOp) hNdv
  exact ⟨hEqDV, hEqDV ▸ Finset.mem_singleton_self _,
    dualChild_mem_reqCorner_of_noncontrolling hv hOp hNv,
    sideChild_mem_reqCorner_of_noncontrolling hv hOp hNv⟩

private theorem dual_children_aux {p : Program signature n g} {root : Wire n g} {v : Bool}
    (hv : cornerValue p v root = true) (hdv : cornerValue p (!v) root = true)
    {k : Fin g} (hnb : k ∉ badGates p root)
    (hOp : (p.lines k).op = (bif v then .and else .or))
    (hNv : NeedCorner p root v (.gate k, v)) (hNdv : NeedCorner p root (!v) (.gate k, !v)) :
    dualChild p k ≠ sideChild p k ∧
      reqCorner p root (!v) k = {(dualChild p k, !v)} ∧
      (dualChild p k, !v) ∈ req p root k ∧
      (dualChild p k, v) ∈ req p root k ∧
      (sideChild p k, v) ∈ req p root k ∧
      NeedCorner p root (!v) (dualChild p k, !v) ∧
      NeedCorner p root v (dualChild p k, v) ∧
      NeedCorner p root v (sideChild p k, v) ∧
      cornerValue p (!v) (dualChild p k) = !v ∧
      cornerValue p v (dualChild p k) = v ∧
      cornerValue p v (sideChild p k) = v := by
  obtain ⟨hEqDV, hMemD, hMemDV, hMemSV⟩ := dual_children_requests hv hdv hOp hNv hNdv
  have hnD := needCorner_child_of_reqCorner hMemD
  have hnDV := needCorner_child_of_reqCorner hMemDV
  have hnSV := needCorner_child_of_reqCorner hMemSV
  exact ⟨dualChild_ne_sideChild hnb, hEqDV, reqCorner_subset_req hMemD,
    reqCorner_subset_req hMemDV, reqCorner_subset_req hMemSV, hnD, hnDV, hnSV,
    (needCorner_eq_cornerValue hdv hnD).symm, (needCorner_eq_cornerValue hv hnDV).symm,
    (needCorner_eq_cornerValue hv hnSV).symm⟩
/-- Corner values and requested argument structure at an `IsDualAND` gate. -/
theorem dualAND_children {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hnb : k ∉ badGates p root) (hDual : IsDualAND p root k) :
    dualChild p k ≠ sideChild p k ∧
      reqCorner p root false k = {(dualChild p k, false)} ∧
      (dualChild p k, false) ∈ req p root k ∧
      (dualChild p k, true) ∈ req p root k ∧
      (sideChild p k, true) ∈ req p root k ∧
      NeedCorner p root false (dualChild p k, false) ∧
      NeedCorner p root true (dualChild p k, true) ∧
      NeedCorner p root true (sideChild p k, true) ∧
      cornerValue p false (dualChild p k) = false ∧
      cornerValue p true (dualChild p k) = true ∧
      cornerValue p true (sideChild p k) = true :=
  dual_children_aux (v := true) h1 h0 hnb hDual.1 hDual.2.2 hDual.2.1
/-- Corner values and requested argument structure at an `IsDualOR` gate. -/
theorem dualOR_children {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hnb : k ∉ badGates p root) (hDual : IsDualOR p root k) :
    dualChild p k ≠ sideChild p k ∧
      reqCorner p root true k = {(dualChild p k, true)} ∧
      (dualChild p k, true) ∈ req p root k ∧
      (dualChild p k, false) ∈ req p root k ∧
      (sideChild p k, false) ∈ req p root k ∧
      NeedCorner p root true (dualChild p k, true) ∧
      NeedCorner p root false (dualChild p k, false) ∧
      NeedCorner p root false (sideChild p k, false) ∧
      cornerValue p true (dualChild p k) = true ∧
      cornerValue p false (dualChild p k) = false ∧
      cornerValue p false (sideChild p k) = false :=
  dual_children_aux (v := false) h0 h1 hnb hDual.1 hDual.2.1 hDual.2.2
/-- Gates requested at `false` by the false corner and evaluating to `false` at the true corner. -/
@[expose] noncomputable def Z1 (p : Program signature n g) (root : Wire n g) : Finset (Fin g) :=
  open scoped Classical in Finset.univ.filter fun k =>
    NeedCorner p root false (.gate k, false) ∧ cornerValue p true (.gate k) = false
/-- Gates requested at `true` by the true corner and evaluating to `true` at the false corner. -/
@[expose] noncomputable def Z0 (p : Program signature n g) (root : Wire n g) : Finset (Fin g) :=
  open scoped Classical in Finset.univ.filter fun k =>
    NeedCorner p root true (.gate k, true) ∧ cornerValue p false (.gate k) = true
/-- Dual `.or` gates whose side child is `false` on the `true`-corner. -/
private noncomputable def badSideOR (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  open scoped Classical in Finset.univ.filter fun k =>
    IsDualOR p root k ∧ k ∉ badFlip p root ∧ cornerValue p true (sideChild p k) = false
/-- Dual `.and` gates whose side child is `true` on the `false`-corner. -/
private noncomputable def badSideAND (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  open scoped Classical in Finset.univ.filter fun k =>
    IsDualAND p root k ∧ k ∉ badFlip p root ∧ cornerValue p false (sideChild p k) = true
/-- Union of `badFlip`, `badSideOR`, and `badSideAND`. -/
noncomputable def otherBad (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  badFlip p root ∪ badSideOR p root ∪ badSideAND p root
/-- Dual gates outside `otherBad`. -/
@[expose] noncomputable def goodDual (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  open scoped Classical in (Finset.univ.filter (IsDual p root)) \ otherBad p root
/-- Anomaly gates in `otherBad` preserving standard `(false, true)` corner values. -/
@[expose] noncomputable def dualOtherBad (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  open scoped Classical in (otherBad p root).filter fun j =>
    cornerValue p false (.gate j) = false ∧ cornerValue p true (.gate j) = true
private noncomputable def badDual (p : Program signature n g) (root : Wire n g) :
    Finset (Fin g) :=
  open scoped Classical in (badGates p root).filter fun j =>
    cornerValue p false (.gate j) = false ∧ cornerValue p true (.gate j) = true

private def gateState (v : Bool) (k : Fin g) : Wire n g × Bool := (.gate k, v)

private theorem gateState_injective (v : Bool) :
    Function.Injective (gateState (n := n) (g := g) v) :=
  fun _ _ h => Wire.gate.inj (congrArg Prod.fst h)

private theorem card_children_le_of_requests (p : Program signature n g) (root : Wire n g)
    (b v : Bool) (children parents : Finset (Fin g))
    (h : ∀ j ∈ children, ∃ k ∈ parents, gateState v j ∈ reqCorner p root b k) :
    children.card ≤ 2 * parents.card := by
  classical
  have hsub : children.image (gateState v) ⊆ parents.biUnion (reqCorner p root b) :=
    Finset.image_subset_iff.mpr fun j hj =>
      let ⟨k, hk, hreq⟩ := h j hj
      Finset.mem_biUnion.mpr ⟨k, hk, hreq⟩
  calc children.card = (children.image (gateState (n := n) v)).card :=
      (Finset.card_image_of_injective _ (gateState_injective v)).symm
    _ ≤ ∑ k ∈ parents, (reqCorner p root b k).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ 2 * parents.card :=
      (Finset.sum_le_sum fun k _ => by
        unfold reqCorner
        split_ifs
        · exact card_argumentStates_le ..
        · simp).trans_eq (by simp [mul_comm])

/-- Add one opposite-corner request for each extra gate whose chosen edge is fresh. -/
private theorem sum_requests_add_card_le (p : Program signature n g) (root : Wire n g)
    (b : Bool) (V U : Finset (Fin g)) (S : Finset (Wire n g × Bool))
    (hU : ∀ j ∈ U, gateState (!b) j ∈ S ∧ ∃ k : Fin g,
      gateState (!b) j ∈ reqCorner p root (!b) k ∧
        (k ∈ V → gateState (!b) j ∉ reqCorner p root b k)) :
    (∑ k ∈ V, (reqCorner p root b k ∩ S).card) + U.card ≤
      ∑ k : Fin g, (req p root k ∩ S).card := by
  classical
  choose parent hp hsep using fun j hj => (hU j hj).2
  let E := V.sigma fun k => reqCorner p root b k ∩ S
  let extra : U → Σ _ : Fin g, Wire n g × Bool := fun ⟨j, hj⟩ =>
    ⟨parent j hj, gateState (!b) j⟩
  have hE : E ⊆ Finset.univ.sigma fun k => req p root k ∩ S := fun ⟨_, _⟩ hq => by
    simp only [E, Finset.mem_sigma, Finset.mem_inter, Finset.mem_univ, true_and] at hq ⊢
    exact ⟨reqCorner_subset_req hq.2.1, hq.2.2⟩
  have hE' : U.attach.image extra ⊆ Finset.univ.sigma fun k => req p root k ∩ S :=
    Finset.image_subset_iff.mpr fun ⟨j, hj⟩ _ => Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_inter.mpr ⟨reqCorner_subset_req (hp j hj), (hU j hj).1⟩⟩
  have hdis : Disjoint E (U.attach.image extra) := Finset.disjoint_left.mpr fun _ hq hq' => by
    obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp hq'
    obtain ⟨hV, hreq⟩ := Finset.mem_sigma.mp hq
    exact hsep j hj hV (Finset.mem_inter.mp hreq).1
  have hinj : Function.Injective extra := fun _ _ h =>
    Subtype.ext (gateState_injective (!b) (congrArg Sigma.snd h))
  have hcard := (Finset.card_union_of_disjoint hdis).symm.trans_le
    (Finset.card_le_card (Finset.union_subset hE hE'))
  simpa only [E, Finset.card_sigma, Finset.card_image_of_injective _ hinj,
    Finset.card_attach] using hcard

private theorem card_flip_charge (p : Program signature n g) (root : Wire n g)
    (b : Bool) (S A B T Z : Finset (Fin g)) (hPart : S \ badGates p root = A ∪ B)
    (hDisj : Disjoint A B) (hTS : T ⊆ S)
    (hTNeed : ∀ j ∈ T, NeedCorner p root (!b) (gateState (!b) j))
    (hA : ∀ k ∈ A, 2 ≤ (reqCorner p root b k ∩ S.image (gateState (!b))).card)
    (hB : ∀ k ∈ B, 1 ≤ (reqCorner p root b k ∩ S.image (gateState (!b))).card)
    (hNo : ∀ k ∈ B, ∀ {j : Fin g}, gateState (!b) j ∈ reqCorner p root (!b) k →
      gateState (!b) j ∉ reqCorner p root b k)
    (hZ : ∀ k ∈ A, ∀ {j : Fin g}, gateState (!b) j ∈ reqCorner p root (!b) k → k ∈ Z) :
    A.card ≤ (S ∩ badGates p root).card + sharedBool p root (!b) ∧
      A.card + T.card ≤ (S ∩ badGates p root).card + sharedBool p root (!b) +
        2 * (A ∩ Z).card := by
  classical
  let stamp := gateState (n := n) (g := g) (!b)
  let states := S.image stamp
  let R := T.filter fun j => stamp j = (root, true)
  let chosen := T.filter fun j => ∃ k ∈ A, stamp j ∈ reqCorner p root (!b) k
  let U := (T \ R) \ chosen
  have hTU : T.card ≤ U.card + chosen.card + R.card := by finset_card [T, R, chosen]
  have hEdge := sum_requests_add_card_le p root b (S \ badGates p root) U states fun j hj => by
    obtain ⟨hjR, hjC⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hjT, hjNotRoot⟩ := Finset.mem_sdiff.mp hjR
    obtain ⟨k, _, hk⟩ := needCorner_parent_of_ne (hTNeed j hjT) fun he =>
      hjNotRoot (Finset.mem_filter.mpr ⟨hjT, he⟩)
    refine ⟨Finset.mem_image.mpr ⟨j, hTS hjT, rfl⟩, k, hk, fun hkV => ?_⟩
    rw [hPart] at hkV
    rcases Finset.mem_union.mp hkV with hkA | hkB
    · exact (hjC (Finset.mem_filter.mpr ⟨hjT, k, hkA, hk⟩)).elim
    · exact hNo k hkB hk
  have hLower : 2 * A.card + B.card ≤
      ∑ k ∈ S \ badGates p root, (reqCorner p root b k ∩ states).card := by
    rw [hPart, Finset.sum_union hDisj]
    calc _ = (∑ _k ∈ A, 2) + ∑ _k ∈ B, 1 := by simp [mul_comm]
      _ ≤ _ := Nat.add_le_add (Finset.sum_le_sum hA) (Finset.sum_le_sum hB)
  have hBudget := sum_card_inter_req_le_allArgs_bool p root (!b) Finset.univ states
    fun _ hq => (Finset.mem_image.mp hq).elim fun _ h => h.2 ▸ rfl
  have hRoot : R.image stamp ⊆ states \ allArgs p root :=
    Finset.image_subset_iff.mpr fun j hj =>
      let ⟨hjT, he⟩ := Finset.mem_filter.mp hj
      Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨j, hTS hjT, rfl⟩,
        he.symm ▸ root_notMem_allArgs p root⟩
  have hRS : R.card + (allArgs p root ∩ states).card ≤ S.card := by
    finset_card [R.image stamp, states, allArgs p root, gateState_injective (!b)]
  have hClean : A.card + B.card + (S ∩ badGates p root).card = S.card := by
    finset_card [S, badGates p root, A, B]
  have hChosen : chosen.card ≤ 2 * (A ∩ Z).card :=
    card_children_le_of_requests p root (!b) (!b) chosen _ fun j hj =>
      let ⟨_, k, hk, hReq⟩ := Finset.mem_filter.mp hj
      ⟨k, Finset.mem_inter.mpr ⟨hk, hZ k hk hReq⟩, hReq⟩
  exact ⟨by omega, by omega⟩

private noncomputable def zSet (p : Program signature n g) (root : Wire n g) (v : Bool) :
    Finset (Fin g) :=
  open scoped Classical in Finset.univ.filter fun k =>
    NeedCorner p root v (.gate k, v) ∧ cornerValue p (!v) (.gate k) = v
private noncomputable def badSide (p : Program signature n g) (root : Wire n g) (v : Bool) :
    Finset (Fin g) :=
  open scoped Classical in Finset.univ.filter fun k =>
    (p.lines k).op = (bif v then .and else .or) ∧
      NeedCorner p root false (.gate k, false) ∧ NeedCorner p root true (.gate k, true) ∧
      k ∉ badFlip p root ∧ cornerValue p (!v) (sideChild p k) = v
private theorem badSide_eq (p : Program signature n g) (root : Wire n g) :
    badSide p root true = badSideAND p root ∧ badSide p root false = badSideOR p root := by
  classical
  constructor <;>
  · ext k
    simp only [badSide, badSideAND, badSideOR, IsDualAND, IsDualOR, Finset.mem_filter,
      Finset.mem_univ, true_and, Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false,
      and_assoc]
private theorem card_flipMany_and_flipT_tight (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) (b : Bool) :
    (flipMany p root b).card ≤ (flipS p root b ∩ badGates p root).card + sharedBool p root (!b) ∧
      (flipMany p root b).card + (flipT p root b).card ≤
        (flipS p root b ∩ badGates p root).card + sharedBool p root (!b) +
          2 * (flipMany p root b ∩ zSet p root (!b)).card := by
  classical
  have hRootB : cornerValue p b root = true := by cases b <;> assumption
  refine card_flip_charge p root b (flipS p root b) (flipMany p root b) (flipOne p root b)
    (flipT p root b) (zSet p root (!b)) (flip_s_part p root b) (flip_disj p root b)
    (fun _ hj => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).1)
    (fun _ hj => (flip_t_prop p root h0 h1 hj).1)
    (fun k hk => by
      obtain ⟨hsub, hcard⟩ := flip_many_req p root hRootB hk
      change 2 ≤
        (reqCorner p root b k ∩ (flipS p root b).image fun j => ((.gate j : Wire n g), !b)).card
      rwa [Finset.inter_eq_left.mpr (hsub.trans Finset.inter_subset_right)])
    (fun _ hk => flip_one_req p root hRootB hk)
    (fun k hk j hMemNB hMemB => by
      have hOp : (p.lines k).op = .and ∨ (p.lines k).op = .or := by
        have := (Finset.mem_filter.mp hk).2
        cases b <;> [exact Or.inr this; exact Or.inl this]
      have hVal : cornerValue p (!b) (.gate k) = !b :=
        (cornerValue_gate ..).trans (op_bin_arg_snd hOp _ _ (mem_reqCorner_iff.mp hMemNB).2).symm
      obtain ⟨_, u, v, huv, hEqB, hEqNB⟩ :=
        flip_t_prop p root h0 h1 (Finset.mem_filter.mpr ⟨hk, hVal⟩)
      rw [hEqB, Finset.mem_singleton] at hMemB
      rw [hEqNB, Finset.mem_singleton] at hMemNB
      exact huv ((congrArg Prod.fst hMemB).symm.trans (congrArg Prod.fst hMemNB)))
    (fun k hk j hm => by
      have hkNeed := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hk).1).1).2
      have hOp : (p.lines k).op = .and ∨ (p.lines k).op = .or := by
        have := (Finset.mem_filter.mp hk).2
        cases b <;> [exact Or.inl this; exact Or.inr this]
      have hvNB : cornerValue p (!b) (.gate k) = !b :=
        (cornerValue_gate ..).trans (op_bin_arg_snd hOp _ _ (mem_reqCorner_iff.mp hm).2).symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa only [hvNB] using (mem_reqCorner_iff.mp hm).1,
        by simpa using (needCorner_eq_cornerValue hRootB hkNeed).symm⟩)
private theorem card_flipMany_add_flipT_le (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) (b : Bool) :
    (flipMany p root b).card + (flipT p root b).card ≤
      3 * (flipS p root b ∩ badGates p root).card + 3 * sharedBool p root (!b) := by
  obtain ⟨hM, hMT⟩ := card_flipMany_and_flipT_tight p root h0 h1 b
  finset_card [flipMany p root b, zSet p root (!b)]
private theorem card_side_charge (p : Program signature n g) (root : Wire n g) (v : Bool)
    (S A T Z Side : Finset (Fin g))
    (hAT : A.card + T.card ≤ (S ∩ badGates p root).card + sharedBool p root v + 2 * (A ∩ Z).card)
    (hZ : ∀ k ∈ Z \ (badGates p root ∪ T),
      2 ≤ (req p root k ∩ Z.image (gateState v)).card)
    (hSide : ∀ k ∈ Side, 1 ≤ (req p root k ∩ Z.image (gateState v)).card)
    (hDisj : Disjoint (Z \ (badGates p root ∪ T)) Side)
    (hAZ : A ∩ Z ⊆ Z \ (badGates p root ∪ T)) (hT : T ⊆ flipGates p root) :
    Side.card ≤ (Z ∩ badGates p root).card + (S ∩ badGates p root).card +
      2 * sharedBool p root v ∧
      Z.card ≤ 2 * (badFlip p root).card + shared p root := by
  let D := Z \ (badGates p root ∪ T)
  have hCover : Z.card ≤ D.card + T.card + (Z ∩ badGates p root).card := by
    finset_card [Z, badGates p root, T]
  have hBad : (Z ∩ badGates p root).card + T.card ≤ (badFlip p root).card := by
    finset_card [badFlip, flipGates, Z, badGates p root, T, S0 p root ∪ S1 p root]
  let ledger := Z.image (gateState (n := n) v)
  have hc : ledger.card = Z.card := Finset.card_image_of_injective _ (gateState_injective v)
  have hBudget := sum_card_inter_req_le_bool p root v (D ∪ Side) ledger
    fun _ hs => (Finset.mem_image.mp hs).elim fun _ h => h.2 ▸ rfl
  have hLower : 2 * D.card + Side.card ≤ ∑ k ∈ D ∪ Side, (req p root k ∩ ledger).card := by
    rw [Finset.sum_union hDisj]
    calc _ = (∑ _k ∈ D, 2) + ∑ _k ∈ Side, 1 := by simp [mul_comm]
      _ ≤ _ := Nat.add_le_add (Finset.sum_le_sum hZ) (Finset.sum_le_sum hSide)
  have hShared : sharedBool p root v ≤ shared p root := by
    have := sharedBool_add p root
    cases v <;> omega
  finset_card [A, Z, D]
private theorem side_z_diff_req (p : Program signature n g) (root : Wire n g) {b : Bool}
    (hnbRoot : cornerValue p (!b) root = true)
    {k : Fin g} (hk : k ∈ zSet p root (!b) \ (badGates p root ∪ flipT p root b)) :
    2 ≤ (req p root k ∩ (zSet p root (!b)).image (gateState (n := n) (!b))).card := by
  classical
  obtain ⟨hkZ, hkN⟩ := Finset.mem_sdiff.mp hk
  obtain ⟨hN, hVb⟩ := (Finset.mem_filter.mp hkZ).2
  have hnb : k ∉ badGates p root := fun h => hkN (Finset.mem_union_left _ h)
  have hBin := (not_bad_structure p root hnb).1
  have hOp : (p.lines k).op = (bif (!b) then .and else .or) := by
    by_contra hNe
    have hOpBad : (p.lines k).op = (bif b then .and else .or) := by
      rcases hBin with h | h <;> cases b <;> simp_all
    obtain ⟨_, hEq, _⟩ := req_one (v := !b) hnbRoot (by cases b <;> simpa using hOpBad) hN
    have hN' : NeedCorner p root b (.gate k, !b) := by
      have h := needCorner_other_of_reqCorner_card_le_one (b := !b) hnb
        (by rw [hEq, Finset.card_singleton])
      simp only [Bool.not_not] at h hVb
      rwa [hVb] at h
    exact hkN (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN'⟩, hnb⟩, hOpBad⟩,
        (needCorner_eq_cornerValue hnbRoot hN).symm⟩))
  have hMem := reqCorner_mem_of_noncontrolling hnbRoot hOp hN
  have hVbInputs := (op_eval_all (v := !b) hOp (p.lines k).wires (cornerValue p b)
    ((cornerValue_gate ..).symm.trans (by simpa only [Bool.not_not] using hVb))).1
  refine two_le_card_of_argument_mem (v := !b) hnb hBin fun a =>
    Finset.mem_inter.mpr ⟨reqCorner_subset_req (hMem a), ?_⟩
  have hVba := hVbInputs a
  cases hw : (p.lines k).wires a with
  | input i =>
    rw [hw, cornerValue_input] at hVba
    cases b <;> cases hVba
  | gate j =>
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hw ▸ needCorner_child_of_reqCorner (hMem a), by simpa [hw] using hVba⟩, rfl⟩

private theorem side_bad_req (p : Program signature n g) (root : Wire n g) {b : Bool}
    (hnbRoot : cornerValue p (!b) root = true)
    {k : Fin g} (hk : k ∈ badSide p root (!b)) :
    1 ≤ (req p root k ∩ (zSet p root (!b)).image (gateState (n := n) (!b))).card := by
  classical
  obtain ⟨hOp, hN0, hN1, _, hVs⟩ := (Finset.mem_filter.mp hk).2
  have hNeedSide : NeedCorner p root (!b) (.gate k, !b) := by cases b <;> assumption
  have hMemC := sideChild_mem_reqCorner_of_noncontrolling hnbRoot hOp hNeedSide
  cases hs : sideChild p k with
  | input i =>
    rw [hs, cornerValue_input] at hVs
    cases b <;> cases hVs
  | gate j =>
    exact Finset.card_pos.mpr ⟨gateState (!b) j, Finset.mem_inter.mpr
      ⟨reqCorner_subset_req (hs ▸ hMemC), Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hs ▸ needCorner_child_of_reqCorner hMemC,
          by simpa [hs] using hVs⟩, rfl⟩⟩⟩

private theorem side_charge_bounds (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) (b : Bool) :
    (badSide p root (!b)).card ≤
      (zSet p root (!b) ∩ badGates p root).card + (flipS p root b ∩ badGates p root).card +
        2 * sharedBool p root (!b) ∧
      (zSet p root (!b)).card ≤ 2 * (badFlip p root).card + shared p root := by
  classical
  have hRootB : cornerValue p b root = true := by cases b <;> assumption
  have hRootNB : cornerValue p (!b) root = true := by cases b <;> assumption
  refine card_side_charge p root (!b) (flipS p root b) (flipMany p root b) (flipT p root b)
    (zSet p root (!b)) (badSide p root (!b)) (card_flipMany_and_flipT_tight p root h0 h1 b).2
    (fun _ hk => side_z_diff_req p root hRootNB hk) (fun _ hk => side_bad_req p root hRootNB hk)
    (Finset.disjoint_left.mpr fun k hk1 hk2 => ?_) (fun k hk => ?_) (fun j hj => ?_)
  · have hVF : cornerValue p b (.gate k) = !b := by
      simpa using (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk1).1).2.2
    obtain ⟨_, hN0, hN1, _, _⟩ := (Finset.mem_filter.mp hk2).2
    have hNB : NeedCorner p root b (.gate k, b) := by cases b <;> assumption
    have hVT := (needCorner_eq_cornerValue hRootB hNB).symm
    cases b <;> simp_all
  · obtain ⟨hkM, hkZ⟩ := Finset.mem_inter.mp hk
    refine Finset.mem_sdiff.mpr ⟨hkZ, fun hU => ?_⟩
    rcases Finset.mem_union.mp hU with hB | hT
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hkM).1).2 hB
    · have := (Finset.mem_filter.mp hkM).2
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
      cases b <;> simp_all
  · obtain ⟨hs, hnb⟩ := Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
    refine Finset.mem_sdiff.mpr ⟨?_, hnb⟩
    cases b <;> [exact Finset.mem_union_left _ hs; exact Finset.mem_union_right _ hs]

/-- Bound on `Z0` in terms of flipped gates and shared requests. -/
theorem card_Z0_le (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (Z0 p root).card ≤ 2 * (badFlip p root).card + shared p root :=
  (side_charge_bounds p root h0 h1 false).2

/-- Bound on `Z1` in terms of flipped gates and shared requests. -/
theorem card_Z1_le (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (Z1 p root).card ≤ 2 * (badFlip p root).card + shared p root :=
  (side_charge_bounds p root h0 h1 true).2

private theorem card_badDual_add_badSide_le (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (badDual p root).card + (badSideOR p root).card + (badSideAND p root).card ≤
      2 * (badGates p root).card + 2 * shared p root := by
  classical
  have hAND := (badSide_eq p root).1 ▸ (side_charge_bounds p root h0 h1 false).1
  have hOR := (badSide_eq p root).2 ▸ (side_charge_bounds p root h0 h1 true).1
  simp only [Bool.not_false, Bool.not_true] at hAND hOR
  change (badSideAND p root).card ≤
      (Z0 p root ∩ badGates p root).card + (S0 p root ∩ badGates p root).card +
        2 * sharedBool p root true at hAND
  change (badSideOR p root).card ≤
      (Z1 p root ∩ badGates p root).card + (S1 p root ∩ badGates p root).card +
        2 * sharedBool p root false at hOR
  have hDisj0 : Disjoint (badDual p root) (Z1 p root ∩ badGates p root) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 => by
      have := (Finset.mem_filter.mp hj1).2.2
      have := (Finset.mem_filter.mp (Finset.mem_inter.mp hj2).1).2.2
      simp_all
  have hDisj1 : Disjoint (badDual p root ∪ (Z1 p root ∩ badGates p root))
      (S0 p root ∩ badGates p root) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 => by
      have :=
        (needCorner_eq_cornerValue h0 (Finset.mem_filter.mp (Finset.mem_inter.mp hj2).1).2).symm
      rcases Finset.mem_union.mp hj1 with hd | hz
      · have := (Finset.mem_filter.mp hd).2.1
        simp_all
      · have :=
          (needCorner_eq_cornerValue h0 (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2.1).symm
        simp_all
  have hDisj2 : Disjoint (Z0 p root ∩ badGates p root) (S1 p root ∩ badGates p root) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 => by
      have :=
        (needCorner_eq_cornerValue h1 (Finset.mem_filter.mp (Finset.mem_inter.mp hk1).1).2.1).symm
      have :=
        (needCorner_eq_cornerValue h1 (Finset.mem_filter.mp (Finset.mem_inter.mp hk2).1).2).symm
      simp_all
  have hSub0 : badDual p root ⊆ badGates p root := Finset.filter_subset _ _
  have hPack0 : (badDual p root).card + (Z1 p root ∩ badGates p root).card +
      (S0 p root ∩ badGates p root).card ≤ (badGates p root).card := by
    finset_card [badDual p root, Z1 p root, S0 p root, badGates p root]
  have hPack1 : (Z0 p root ∩ badGates p root).card + (S1 p root ∩ badGates p root).card ≤
      (badGates p root).card := by
    finset_card [Z0 p root, S1 p root, badGates p root]
  have := sharedBool_add p root
  omega

private theorem card_otherBad_sdiff_flipS_le (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) (b : Bool) :
    (otherBad p root \ flipS p root b).card ≤
      (badGates p root \ flipS p root b).card +
        (flipMany p root (!b)).card + (flipT p root (!b)).card +
        (badSideOR p root).card + (badSideAND p root).card := by
  have hSub : otherBad p root \ flipS p root b ⊆
      (badGates p root \ flipS p root b) ∪ (flipMany p root (!b) ∪ flipT p root (!b)) ∪
        (badSideOR p root ∪ badSideAND p root) := by
    intro k hk
    obtain ⟨hOB, hNot⟩ := Finset.mem_sdiff.mp hk
    have hNotM : k ∉ flipMany p root b := fun h =>
      hNot (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
    have hNotT : k ∉ flipT p root b := fun h =>
      hNot (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1
    have hFG : k ∈ flipGates p root → k ∈ flipMany p root (!b) ∨ k ∈ flipT p root (!b) :=
      fun hF => by
      have := flip_gates_sub p root h0 h1 hF
      simp only [Finset.mem_union] at this
      cases b <;> simp_all
    simp only [otherBad, badFlip, Finset.mem_union, Finset.mem_sdiff] at hOB ⊢
    tauto
  finset_card [otherBad p root \ flipS p root b, badGates p root \ flipS p root b,
    flipMany p root (!b) ∪ flipT p root (!b), badSideOR p root ∪ badSideAND p root,
    Finset.card_union_le (flipMany p root (!b)) (flipT p root (!b)),
    Finset.card_union_le (badSideOR p root) (badSideAND p root)]

/-- Tight bound `(otherBad p root).card ≤ 9 * badGates.card + 5 * shared`. -/
theorem card_otherBad_le_tight (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (otherBad p root).card ≤ 9 * (badGates p root).card + 5 * shared p root := by
  have hSide (b : Bool) : (flipMany p root b).card + (flipT p root b).card ≤
      3 * (badGates p root).card + 3 * sharedBool p root (!b) :=
    (card_flipMany_add_flipT_le p root h0 h1 b).trans <|
      Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Finset.card_le_card Finset.inter_subset_right)) _
  have hFlip : (flipGates p root).card ≤ (flipMany p root false).card + (flipT p root false).card +
      (flipMany p root true).card + (flipT p root true).card := by
    finset_card [flip_gates_sub p root h0 h1, flipGates p root,
      flipMany p root false, flipT p root false, flipMany p root true, flipT p root true]
  have hF := hSide false
  have hT := hSide true
  simp only [Bool.not_false, Bool.not_true] at hF hT
  have hBF : (badFlip p root).card ≤ 7 * (badGates p root).card + 3 * shared p root := by
    have := sharedBool_add p root
    finset_card [badFlip, badGates p root, flipGates p root]
  have := card_badDual_add_badSide_le p root h0 h1
  finset_card [otherBad, badFlip p root, badSideOR p root, badSideAND p root]

/-- Gates outside the clean decomposition are bounded by nine times the total slack. -/
theorem card_otherBad_le_slack (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (otherBad p root).card ≤ 9 * slack p root := by
  have := card_otherBad_le_tight p root h0 h1
  have := card_badGates_le p root
  unfold slack
  omega

/-- Tight bound on `(otherBad p root \ S0 p root).card + (otherBad p root \ S1 p root).card`. -/
theorem card_otherBad_sdiff_S0_add_S1_le_tight (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (otherBad p root \ S0 p root).card + (otherBad p root \ S1 p root).card ≤
      10 * (badGates p root).card + 7 * shared p root := by
  classical
  have hS0 := card_otherBad_sdiff_flipS_le p root h0 h1 false
  have hS1 := card_otherBad_sdiff_flipS_le p root h0 h1 true
  have hAT0 := card_flipMany_add_flipT_le p root h0 h1 false
  have hBT1 := card_flipMany_add_flipT_le p root h0 h1 true
  simp only [Bool.not_false, Bool.not_true] at hS0 hS1 hAT0 hBT1
  change (otherBad p root \ flipS p root false).card + (otherBad p root \ flipS p root true).card ≤
    10 * (badGates p root).card + 7 * shared p root
  have := card_badDual_add_badSide_le p root h0 h1
  have := sharedBool_add p root
  finset_card [badGates p root, flipS p root false, flipS p root true]

/-- Tight bound `(dualOtherBad p root).card ≤ 2 * badGates.card + 2 * shared`. -/
theorem card_dualOtherBad_le_tight (p : Program signature n g) (root : Wire n g)
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true) :
    (dualOtherBad p root).card ≤ 2 * (badGates p root).card + 2 * shared p root := by
  classical
  have := card_badDual_add_badSide_le p root h0 h1
  have hSub : dualOtherBad p root ⊆ badDual p root ∪ badSideOR p root ∪ badSideAND p root := by
    intro k hk
    obtain ⟨hkOB, hkV0, hkV1⟩ := Finset.mem_filter.mp hk
    have hnf : k ∉ flipGates p root := fun hF => by
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hF).1 with h | h
      · have := (needCorner_eq_cornerValue h0 (Finset.mem_filter.mp h).2).symm
        simp_all
      · have := (needCorner_eq_cornerValue h1 (Finset.mem_filter.mp h).2).symm
        simp_all
    simp only [otherBad, badFlip, badDual, Finset.mem_union, Finset.mem_filter] at hkOB ⊢
    tauto
  finset_card [dualOtherBad p root, badDual p root, badSideOR p root, badSideAND p root]
/-- Any gate outside `otherBad` is also outside `badFlip`. -/
theorem not_badFlip_of_not_otherBad {p : Program signature n g} {root : Wire n g} {k : Fin g}
    (hk : k ∉ otherBad p root) : k ∉ badFlip p root :=
  fun h => hk (Finset.mem_union_left _ (Finset.mem_union_left _ h))
/-- Characterization of `k ∈ goodDual p root`. -/
theorem goodDual_iff {p : Program signature n g} {root : Wire n g} {k : Fin g} :
    k ∈ goodDual p root ↔ IsDual p root k ∧ k ∉ otherBad p root := by
  classical
  simp [goodDual]
/-- Four-way decomposition for gates outside `otherBad`. -/
theorem not_otherBad_decomp {p : Program signature n g} {root : Wire n g}
    (h0 : cornerValue p false root = true) (h1 : cornerValue p true root = true)
    {k : Fin g} (hk : k ∉ otherBad p root) :
    (IsDual p root k ∧ k ∈ goodDual p root) ∨ IsPureAND1 p root k ∨ IsPureOR0 p root k := by
  rcases four_way_of_not_badFlip h0 h1 (not_badFlip_of_not_otherBad hk) with hD | hD | hP | hP
  · exact Or.inl ⟨Or.inl hD, goodDual_iff.mpr ⟨Or.inl hD, hk⟩⟩
  · exact Or.inl ⟨Or.inr hD, goodDual_iff.mpr ⟨Or.inr hD, hk⟩⟩
  · exact Or.inr (Or.inl hP)
  · exact Or.inr (Or.inr hP)
/-- A clean dual gate is demanded with the corner value at each corner. -/
theorem goodDual_needed {p : Program signature n g} {root : Wire n g} {b : Bool}
    {k : Fin g} (hk : k ∈ goodDual p root) : NeedCorner p root b (.gate k, b) := by
  rcases (goodDual_iff.mp hk).1 with h | h <;> cases b <;> first | exact h.2.1 | exact h.2.2

/-- The side child of a clean dual gate carries the usual value at each corner. -/
theorem goodDual_sideChild_cornerValue {p : Program signature n g} {root : Wire n g}
    {b : Bool} (hb : cornerValue p b root = true) {k : Fin g} (hk : k ∈ goodDual p root) :
    cornerValue p b (sideChild p k) = b := by
  classical
  obtain ⟨hDual, hno⟩ := goodDual_iff.mp hk
  have hnbF := not_badFlip_of_not_otherBad hno
  have hN : NeedCorner p root b (.gate k, b) := goodDual_needed hk
  rcases hDual with hAnd | hOr <;> cases b
  · exact Bool.eq_false_iff.mpr fun hT => hno (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAnd, hnbF, hT⟩))
  · exact (needCorner_eq_cornerValue hb (needCorner_child_of_reqCorner
      (sideChild_mem_reqCorner_of_noncontrolling hb hAnd.1 hN))).symm
  · exact (needCorner_eq_cornerValue hb (needCorner_child_of_reqCorner
      (sideChild_mem_reqCorner_of_noncontrolling hb hOr.1 hN))).symm
  · exact Bool.eq_true_of_not_eq_false fun hF => hno (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOr, hnbF, hF⟩)))

/-- A clean dual gate requests its selected dual child at each corner. -/
theorem dualChild_req_at {p : Program signature n g} {root : Wire n g} {b : Bool}
    (hb : cornerValue p b root = true) {k : Fin g} (hk : k ∈ goodDual p root) :
    (dualChild p k, b) ∈ reqCorner p root b k := by
  have hN : NeedCorner p root b (.gate k, b) := goodDual_needed hk
  rcases (goodDual_iff.mp hk).1 with hAnd | hOr <;> cases b
  · exact (reqCorner_eq_dualChild hb hAnd.1 hN).symm ▸ Finset.mem_singleton_self _
  · exact dualChild_mem_reqCorner_of_noncontrolling hb hAnd.1 hN
  · exact dualChild_mem_reqCorner_of_noncontrolling hb hOr.1 hN
  · exact (reqCorner_eq_dualChild hb hOr.1 hN).symm ▸ Finset.mem_singleton_self _

end Cslib.MCSP.TwoCornerStructure
