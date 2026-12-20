/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.DeMorgan
public import CslibFrontier.Computability.Circuit.Frontier.Basis.PairAtlas
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Cubic
public import CslibFrontier.Computability.Circuit.Frontier.Nondeterministic
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Foundations.Data.Nat.Card
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LRATTauto

/-!
# `U₂` circuit interpretations and clean-block saturated compressions

Defines `Cslib.Circuits.Interpretation.IsU2` (fan-in at most two without `XOR`/`XNOR`, covering both
`Boolean.DeMorgan` and `Boolean`) and constructs a budget-`3` saturated edge-contraction compression
`exists_u2_saturated` of `Compiler.graph c` that tracks clean `3`-pin blocks (`CleanBlock3`,
realizing polarized `COPY` junctions or `AND`-type gates) alongside exact read-input and dirty-block
deficiency bounds.

## Main definitions

* `Cslib.Circuits.Interpretation.IsU2`: Boolean interpretations of arity `≤ 2` whose binary gates
  are polarized `AND`-type.
* `Cslib.Circuits.Frontier.Compiler.IsCleanVertex`,
  `Cslib.Circuits.Frontier.Compiler.GateSatisfies`,
  `Cslib.Circuits.Frontier.Compiler.CleanBlock3`: input/output-free vertices, local gate
  satisfaction, and clean `3`-pin blocks realizing `U2OutRel` / `U2InRel`.

## Main results

* `Cslib.Circuits.Boolean.DeMorgan.isU2`, `Cslib.Circuits.Boolean.isU2`: `IsU2` instances for the
  De Morgan and Boolean bases.
* `Cslib.Circuits.Frontier.Compiler.exists_u2_saturated`: saturated budget-`3` compression with
  `CleanBlock3` outside `dirty` and exact `|Q.blocks| + 2 R ≤ 2 s` and
  `|Q.blocks| + 2 |dirty| ≤ 2 s + 2` counts.
-/

public section

namespace Cslib.Circuits

/-! ### `U₂` interpretations and standard bases -/

/-- A Boolean circuit interpretation belongs to **`U₂`** (fan-in at most two without `XOR`/`XNOR`)
when every operation has arity at most `2` and every binary operation is an `AND`-type gate up to
input/output polarities (`AND`, `OR`, `NAND`, `NOR`, `IMP`, `NIMP`, etc.). Constants (arity `0`)
and arbitrary unary gates (arity `1`: `id`, `NOT`, or constants) are permitted. -/
structure Interpretation.IsU2 {σ : Signature} (I : Interpretation σ Bool) : Prop where
  /-- Every operation has fan-in at most `2`. -/
  arity_le_two : ∀ op : σ.Op, σ.Arity op ≤ 2
  /-- Every binary operation is an `AND`-type gate `((x₀ ^^ nx) && (x₁ ^^ ny)) ^^ nz`. -/
  binary_andType : ∀ (op : σ.Op) (h : σ.Arity op = 2), ∃ nx ny nz : Bool,
    ∀ x : Fin 2 → Bool, I op (x ∘ Fin.cast h) = (((x 0 ^^ nx) && (x 1 ^^ ny)) ^^ nz)

theorem Interpretation.IsU2.fanInAtMost_two {σ : Signature} {I : Interpretation σ Bool}
    (hI : I.IsU2) {n m : ℕ} (c : Circuit σ n m) : c.FanInAtMost 2 :=
  Program.fanInAtMost_iff.mpr fun _ => hI.arity_le_two _

/-- The constant-free De Morgan basis `Boolean.DeMorgan.interpretation` is a `U₂` basis. -/
theorem Boolean.DeMorgan.isU2 : Boolean.DeMorgan.interpretation.IsU2 where
  arity_le_two := Boolean.DeMorgan.arity_le_two
  binary_andType op h := by
    cases op with
    | not => cases h
    | and => exact ⟨false, false, false, fun x => by simp [Boolean.DeMorgan.interpretation]⟩
    | or =>
      refine ⟨true, true, true, fun x => ?_⟩
      simp only [Boolean.DeMorgan.interpretation, Fin.cast_refl, Function.comp_id]
      cases x 0 <;> cases x 1 <;> rfl

/-- cslib's Boolean basis `Boolean.interpretation` (De Morgan with constants) is a `U₂` basis. -/
theorem Boolean.isU2 : Boolean.interpretation.IsU2 where
  arity_le_two op := by cases op <;> simp
  binary_andType op h := by
    cases op with
    | const _ => cases h
    | not => cases h
    | and => exact ⟨false, false, false, fun x => by simp [Boolean.interpretation]⟩
    | or =>
      refine ⟨true, true, true, fun x => ?_⟩
      simp only [Boolean.interpretation, Fin.cast_refl, Function.comp_id]
      cases x 0 <;> cases x 1 <;> rfl

end Cslib.Circuits

namespace Cslib.Circuits.Frontier.Compiler

open Set Cslib.Circuits.Frontier.Basis
open Cslib.ForMathlib.Nat (card_subtype_eq_add_of_equiv_sum)

section CleanCompression

variable {σ : Signature} {m_in m_out : ℕ}

/-! ### Clean vertices, gate satisfaction, and block predicates -/

/-- Edges of `graph c` with both endpoints inside `S`. -/
@[expose]
def internalEdges (c : Circuit σ m_in m_out) (S : Set (Vertex c)) : Set (Edge c) :=
  {e | src e ∈ S ∧ tgt e ∈ S}

/-- Vertices that carry neither inputs nor circuit outputs: junctions and reachable gates. -/
@[expose]
def IsCleanVertex {c : Circuit σ m_in m_out} (v : Vertex c) : Prop :=
  (∀ (i : Fin m_in) (hi : Reach c (.input i)), v ≠ .signal ⟨.input i, hi⟩) ∧
    ∀ o : Fin m_out, v ≠ .output o

/-- Input- and output-independent local gate/junction satisfaction on `S`. -/
@[expose]
def GateSatisfies {c : Circuit σ m_in m_out} (I : Interpretation σ Bool) (S : Set (Vertex c))
    (α : Edge c → Bool) : Prop :=
  ∀ v ∈ S, Constraint I (fun _ => univ) v (fun _ => false) α

/-- At an input/output-free vertex, `Constraint` is independent of `Acc` and the input `x`. -/
theorem constraint_iff_of_isCleanVertex {c : Circuit σ m_in m_out}
    (I : Interpretation σ Bool) (Acc : Fin m_out → Set Bool) {v : Vertex c} (hv : IsCleanVertex v)
    (x : Fin m_in → Bool) (α : Edge c → Bool) :
    Constraint I Acc v x α ↔ Constraint I (fun _ => univ) v (fun _ => false) α := by
  cases v with
  | signal w =>
    rcases w with ⟨i | g, hw⟩
    · exact (hv.1 i hw rfl).elim
    · rfl
  | junction _ => rfl
  | output o => exact (hv.2 o rfl).elim

/-- An input/output-free vertex reads no circuit input coordinates. -/
theorem readAt_eq_empty_of_isCleanVertex {c : Circuit σ m_in m_out}
    (I : Interpretation σ Bool) (Acc : Fin m_out → Set Bool) {v : Vertex c}
    (hv : IsCleanVertex v) : ((network c I Acc).readAt v) = ∅ := by
  ext i
  simp only [Network.readAt, network_site, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro hsite
  obtain ⟨hi, rfl⟩ := site_eq_some hsite
  exact hv.1 i hi rfl

/-- At an input/output-free vertex, `hiddenNetwork` has the same local gate constraint. -/
theorem hidden_constraint_iff_of_isCleanVertex {n k : ℕ} {c : Circuit σ (n + k) m_out}
    (I : Interpretation σ Bool) (Acc : Fin m_out → Set Bool) {v : Vertex c}
    (hv : IsCleanVertex v) (x : Fin n → Bool) (α : Edge c → Bool) :
    (hiddenNetwork c I Acc).Constraint v x α ↔
      Constraint I (fun _ => univ) v (fun _ => false) α := by
  change (∃ y : Fin k → Bool, Constraint I Acc v _ α) ↔ _
  simp only [constraint_iff_of_isCleanVertex I Acc hv _ α, exists_const]

/-- An input/output-free vertex reads no visible coordinates in `hiddenNetwork`. -/
theorem readAt_hidden_eq_empty_of_isCleanVertex {n k : ℕ} {c : Circuit σ (n + k) m_out}
    (I : Interpretation σ Bool) (Acc : Fin m_out → Set Bool) {v : Vertex c}
    (hv : IsCleanVertex v) :
    ((hiddenNetwork c I Acc).readAt v) = ∅ := by
  ext i
  simp only [hiddenNetwork, Network.readAt, Network.hide, Network.reindex, network_site,
    mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro hsite
  obtain ⟨hi, rfl⟩ := site_eq_some hsite
  exact hv.1 _ hi rfl

/-- `GateSatisfies` depends only on edges touching `S`. -/
theorem gateSatisfies_congr {c : Circuit σ m_in m_out} {I : Interpretation σ Bool}
    {S : Set (Vertex c)} {α β : Edge c → Bool}
    (h : EqOn α β ((graph c).touching S)) (hα : GateSatisfies I S α) :
    GateSatisfies I S β := by
  intro v hv
  refine (network c I fun _ => univ).constraint_congr v (fun _ => false) (fun _ => false) α β
    (fun _ _ => rfl) (fun e he => ?_) (hα v hv)
  exact h (he.imp (fun hs => by change (graph c).src e = v at hs; rw [hs]; exact hv)
    (fun ht => by change (graph c).tgt e = v at ht; rw [ht]; exact hv))

/-- A clean `2`-pin block acting as an oriented Boolean wire `α e_out = (α e_in ^^ neg)`. -/
private def CleanWire {c : Circuit σ m_in m_out} (I : Interpretation σ Bool)
    (S : Set (Vertex c)) : Prop :=
  ∃ (e_in e_out : Edge c) (neg : Bool),
    (∀ v ∈ S, IsCleanVertex v) ∧
    e_in ≠ e_out ∧
    (graph c).edgeCut S = {e_in, e_out} ∧
    tgt e_in ∈ S ∧ src e_out ∈ S ∧
    (∀ α, GateSatisfies I S α → α e_out = (α e_in ^^ neg)) ∧
    (∀ α, α e_out = (α e_in ^^ neg) →
      ∃ β, EqOn β α (internalEdges c S)ᶜ ∧ GateSatisfies I S β)

/-- A clean `3`-pin block whose every outgoing boundary edge realizes a `U2OutRel` and whose every
incoming boundary edge realizes a `U2InRel`. -/
@[expose]
def CleanBlock3 {c : Circuit σ m_in m_out} (I : Interpretation σ Bool) (S : Set (Vertex c)) :
    Prop :=
  (∀ v ∈ S, IsCleanVertex v) ∧
  ((graph c).edgeCut S).ncard = 3 ∧
  ∀ (p q e : Edge c), p ≠ q → (graph c).edgeCut S \ {e} = {p, q} → e ∈ (graph c).edgeCut S →
    (src e ∈ S → ∃ rel : Bool → Bool → Bool → Bool, U2OutRel rel ∧
      (∀ α, GateSatisfies I S α → rel (α p) (α q) (α e) = true) ∧
      (∀ α, rel (α p) (α q) (α e) = true →
        ∃ β, EqOn β α (internalEdges c S)ᶜ ∧ GateSatisfies I S β)) ∧
    (tgt e ∈ S → ∃ rel : Bool → Bool → Bool → Bool, U2InRel rel ∧
      (∀ α, GateSatisfies I S α → rel (α p) (α q) (α e) = true) ∧
      (∀ α, rel (α p) (α q) (α e) = true →
        ∃ β, EqOn β α (internalEdges c S)ᶜ ∧ GateSatisfies I S β))

/-! ### Gluing and wire-absorption merges -/

/-- Edge-cut and internal-edge decomposition across two disjoint sets sharing one cut edge. -/
theorem edgeCut_union_of_inter_singleton {V E : Type*} {G : Multigraph V E}
    {S₁ S₂ : Set V} (hd : Disjoint S₁ S₂) {f : E}
    (hint : G.edgeCut S₁ ∩ G.edgeCut S₂ = {f}) :
    G.edgeCut (S₁ ∪ S₂) = (G.edgeCut S₁ \ {f}) ∪ (G.edgeCut S₂ \ {f}) ∧
      {e | G.src e ∈ S₁ ∪ S₂ ∧ G.tgt e ∈ S₁ ∪ S₂} =
        {e | G.src e ∈ S₁ ∧ G.tgt e ∈ S₁} ∪ {e | G.src e ∈ S₂ ∧ G.tgt e ∈ S₂} ∪ {f} := by
  have hmem_f (e : E) : e = f ↔ e ∈ G.edgeCut S₁ ∧ e ∈ G.edgeCut S₂ := by
    rw [← mem_singleton_iff, ← hint, mem_inter_iff]
  have hdv (v : V) : v ∈ S₁ → v ∉ S₂ := fun hv => disjoint_left.mp hd hv
  constructor
  · ext e
    simp only [mem_union, mem_sdiff, mem_singleton_iff, hmem_f, Multigraph.mem_edgeCut]
    lrat_tauto [hdv (G.src e), hdv (G.tgt e)]
  · ext e
    simp only [mem_union, mem_singleton_iff, hmem_f, Multigraph.mem_edgeCut, mem_ofPred_eq]
    lrat_tauto [hdv (G.src e), hdv (G.tgt e)]

/-- Glue local wire-patching witnesses across two disjoint vertex sets joined by `f`. -/
theorem patch_union {c : Circuit σ m_in m_out} {I : Interpretation σ Bool}
    {S₁ S₂ : Set (Vertex c)} (hd : Disjoint S₁ S₂) {f : Edge c}
    (hint : (graph c).edgeCut S₁ ∩ (graph c).edgeCut S₂ = {f})
    (α α₀ : Edge c → Bool) (hα₀ : ∀ e ≠ f, α₀ e = α e)
    (h₁ : ∃ β₁, EqOn β₁ α₀ (internalEdges c S₁)ᶜ ∧ GateSatisfies I S₁ β₁)
    (h₂ : ∀ β₁, EqOn β₁ α₀ ((graph c).edgeCut S₂) →
      ∃ β₂, EqOn β₂ β₁ (internalEdges c S₂)ᶜ ∧ GateSatisfies I S₂ β₂) :
    ∃ β, EqOn β α (internalEdges c (S₁ ∪ S₂))ᶜ ∧ GateSatisfies I (S₁ ∪ S₂) β := by
  obtain ⟨β₁, hβ₁_eq, hβ₁_sat⟩ := h₁
  obtain ⟨β₂, hβ₂_eq, hβ₂_sat⟩ := h₂ β₁ fun e he => hβ₁_eq fun hin =>
    he (iff_of_false (disjoint_left.mp hd hin.1) (disjoint_left.mp hd hin.2))
  have hint_eq : internalEdges c (S₁ ∪ S₂) = internalEdges c S₁ ∪ internalEdges c S₂ ∪ {f} :=
    (edgeCut_union_of_inter_singleton hd hint).2
  refine ⟨β₂, fun e he => ?_, fun v hv => ?_⟩
  · have hmem : (e ∉ internalEdges c S₁ ∧ e ∉ internalEdges c S₂) ∧ e ≠ f := by
      simpa only [mem_compl_iff, hint_eq, mem_union, mem_singleton_iff, not_or] using he
    rw [hβ₂_eq hmem.1.2, hβ₁_eq hmem.1.1, hα₀ e hmem.2]
  · rcases hv with hv₁ | hv₂
    · refine gateSatisfies_congr (fun e he => (hβ₂_eq fun hin => ?_).symm) hβ₁_sat v hv₁
      exact he.elim (fun hs => disjoint_left.mp hd hs hin.1)
        (fun ht => disjoint_left.mp hd ht hin.2)
    · exact hβ₂_sat v hv₂

/-- An edge in the cut of `S₁` but not in the cut of a disjoint set `S₂` has neither endpoint in
`S₂`. -/
private theorem notMem_of_edgeCut_of_not_edgeCut {V E : Type*} {G : Multigraph V E}
    {S₁ S₂ : Set V} (hd : Disjoint S₁ S₂) {e : E}
    (h₁ : e ∈ G.edgeCut S₁) (h₂ : e ∉ G.edgeCut S₂) :
    G.src e ∉ S₂ ∧ G.tgt e ∉ S₂ := by
  simp only [Multigraph.mem_edgeCut, not_not] at h₁ h₂
  have hs : G.src e ∈ S₁ → G.src e ∉ S₂ := fun h => disjoint_left.mp hd h
  have ht : G.tgt e ∈ S₁ → G.tgt e ∉ S₂ := fun h => disjoint_left.mp hd h
  tauto

/-- Given one cut edge `f` of a `CleanWire`, extract the opposite cut edge `w`, orientation
transport, and wire relation `α f = α w ^^ neg`. -/
private theorem CleanWire.exists_other {c : Circuit σ m_in m_out} {I : Interpretation σ Bool}
    {S : Set (Vertex c)} (hw : CleanWire I S) {f : Edge c} (hf : f ∈ (graph c).edgeCut S) :
    ∃ (w : Edge c) (neg : Bool),
      (∀ v ∈ S, IsCleanVertex v) ∧ w ≠ f ∧ (graph c).edgeCut S \ {f} = {w} ∧
      (src w ∈ S ↔ tgt f ∈ S) ∧ (tgt w ∈ S ↔ src f ∈ S) ∧
      (∀ α, GateSatisfies I S α → α f = (α w ^^ neg)) ∧
      (∀ α, α f = (α w ^^ neg) →
        ∃ β, EqOn β α (internalEdges c S)ᶜ ∧ GateSatisfies I S β) := by
  obtain ⟨a, b, neg, hcl, hne, hcut, htgt, hsrc, hsd, hrl⟩ := hw
  have ha_cut : a ∈ (graph c).edgeCut S := by rw [hcut]; simp
  have hb_cut : b ∈ (graph c).edgeCut S := by rw [hcut]; simp
  simp only [Multigraph.mem_edgeCut, graph_src, graph_tgt] at ha_cut hb_cut
  have hxor (x y : Bool) : (x = (y ^^ neg)) ↔ (y = (x ^^ neg)) := by
    cases x <;> cases y <;> cases neg <;> decide
  rcases (show f = a ∨ f = b by simpa [hcut] using hf) with rfl | rfl
  · refine ⟨b, neg, hcl, hne.symm, ?_, by tauto, by tauto,
      fun α h => (hxor _ _).mp (hsd α h), fun α h => hrl α ((hxor _ _).mpr h)⟩
    ext e; simp only [hcut, mem_sdiff, mem_insert_iff, mem_singleton_iff]; grind
  · refine ⟨a, neg, hcl, hne, ?_, by tauto, by tauto, hsd, hrl⟩
    ext e; simp only [hcut, mem_sdiff, mem_insert_iff, mem_singleton_iff]; grind

private theorem cleanWire_merge_wire {c : Circuit σ m_in m_out} {I : Interpretation σ Bool}
    {S₁ S₂ : Set (Vertex c)} (hd : Disjoint S₁ S₂)
    (hw₁ : CleanWire I S₁) (hw₂ : CleanWire I S₂)
    (h1 : ((graph c).edgeCut S₁ ∩ (graph c).edgeCut S₂).ncard = 1) :
    CleanWire I (S₁ ∪ S₂) := by
  classical
  obtain ⟨f, hint⟩ := ncard_eq_one.mp h1
  have hf₁ : f ∈ (graph c).edgeCut S₁ := (hint.symm ▸ mem_singleton f).1
  have hf₂ : f ∈ (graph c).edgeCut S₂ := (hint.symm ▸ mem_singleton f).2
  wlog htgt₁ : tgt f ∈ S₁ generalizing S₁ S₂ with h
  · rw [union_comm]
    refine h hd.symm hw₂ hw₁ (by rwa [inter_comm]) (by rwa [inter_comm]) hf₂ hf₁ ?_
    have hsrc₁ : src f ∈ S₁ := by_contra fun hn => hf₁ (iff_of_false hn htgt₁)
    exact by_contra fun hn => hf₂ (iff_of_false (disjoint_left.mp hd hsrc₁) hn)
  have hsrc₂ : src f ∈ S₂ :=
    by_contra fun hn => hf₂ (iff_of_false hn (disjoint_left.mp hd htgt₁))
  obtain ⟨w₁, neg₁, hcl₁, hne₁, hs₁, hsrc₁, -, hsd₁, hrl₁⟩ := hw₁.exists_other hf₁
  obtain ⟨w₂, neg₂, hcl₂, hne₂, hs₂, -, htgt₂, hsd₂, hrl₂⟩ := hw₂.exists_other hf₂
  have hw₂_cut₂ : w₂ ∈ (graph c).edgeCut S₂ := (hs₂.symm ▸ mem_singleton w₂).1
  have hne : w₂ ≠ w₁ := fun heq => hne₂ <|
    mem_singleton_iff.mp (hint ▸ (⟨heq ▸ (hs₁.symm ▸ mem_singleton w₁).1, hw₂_cut₂⟩ :
      w₂ ∈ (graph c).edgeCut S₁ ∩ (graph c).edgeCut S₂))
  have hcut_u : (graph c).edgeCut (S₁ ∪ S₂) = {w₂, w₁} := by
    rw [(edgeCut_union_of_inter_singleton hd hint).1, hs₁, hs₂]
    ext e; simp [or_comm]
  refine ⟨w₂, w₁, neg₂ ^^ neg₁, fun v hv => hv.elim (hcl₁ v) (hcl₂ v), hne, hcut_u,
    Or.inr (htgt₂.mpr hsrc₂), Or.inl (hsrc₁.mpr htgt₁), fun α hsat => ?_, fun α hα => ?_⟩
  · have h1' := hsd₁ α fun v hv => hsat v (Or.inl hv)
    have h2' := hsd₂ α fun v hv => hsat v (Or.inr hv)
    exact (by decide : ∀ x y n₁ n₂ : Bool, (x ^^ n₁) = (y ^^ n₂) → x = (y ^^ (n₂ ^^ n₁)))
      _ _ _ _ (h1'.symm.trans h2')
  · let α₀ : Edge c → Bool := Function.update α f (α w₂ ^^ neg₂)
    refine patch_union hd hint α α₀ (fun _ h => Function.update_of_ne h _ _) (hrl₁ α₀ ?_)
      fun β₁ hβ₁ => hrl₂ β₁ ?_
    · simp only [α₀, Function.update_self, Function.update_of_ne hne₁, hα]
      cases α w₂ <;> cases neg₁ <;> cases neg₂ <;> decide
    · rw [hβ₁ hf₂, hβ₁ hw₂_cut₂]
      simp [α₀, Function.update_of_ne hne₂]

private theorem cleanWire_merge_block3 {c : Circuit σ m_in m_out} {I : Interpretation σ Bool}
    {S₁ S₂ : Set (Vertex c)} (hd : Disjoint S₁ S₂)
    (hw₁ : CleanWire I S₁) (hb₂ : CleanBlock3 I S₂)
    (h1 : ((graph c).edgeCut S₁ ∩ (graph c).edgeCut S₂).ncard = 1) :
    CleanBlock3 I (S₁ ∪ S₂) := by
  classical
  obtain ⟨f, hint⟩ := ncard_eq_one.mp h1
  have hf₁ : f ∈ (graph c).edgeCut S₁ := (hint.symm ▸ mem_singleton f).1
  have hf_cut₂ : f ∈ (graph c).edgeCut S₂ := (hint.symm ▸ mem_singleton f).2
  obtain ⟨w', neg, hcl₁, hw'_ne_f, hs₁, hsrc₁, htgt₁, hwire_sd, hwire_rl'⟩ := hw₁.exists_other hf₁
  obtain ⟨hcl₂, hnc₂, hpin₂⟩ := hb₂
  have hw'_cut₁ : w' ∈ (graph c).edgeCut S₁ := (hs₁.symm ▸ mem_singleton w').1
  have hw'_not_cut₂ : w' ∉ (graph c).edgeCut S₂ := fun hm =>
    hw'_ne_f (mem_singleton_iff.mp
      (hint ▸ (⟨hw'_cut₁, hm⟩ : w' ∈ (graph c).edgeCut S₁ ∩ (graph c).edgeCut S₂)))
  have hcut_u : (graph c).edgeCut (S₁ ∪ S₂) = insert w' ((graph c).edgeCut S₂ \ {f}) := by
    rw [(edgeCut_union_of_inter_singleton hd hint).1, hs₁, singleton_union]
  have hnc_u : ((graph c).edgeCut (S₁ ∪ S₂)).ncard = 3 := by
    have hnot : w' ∉ (graph c).edgeCut S₂ \ {f} := fun hm => hw'_not_cut₂ hm.1
    rw [hcut_u, ncard_insert_of_notMem hnot]
    have := ncard_sdiff_singleton_add_one hf_cut₂ (s := (graph c).edgeCut S₂)
    omega
  have hw'_not_s₂ := notMem_of_edgeCut_of_not_edgeCut hd hw'_cut₁ hw'_not_cut₂
  let α₀ (α : Edge c → Bool) : Edge c → Bool := Function.update α f (α w' ^^ neg)
  have hwire_rl (α : Edge c → Bool) :=
    hwire_rl' (α₀ α) (by simp [α₀, Function.update_of_ne hw'_ne_f])
  refine ⟨fun v hv => hv.elim (hcl₁ v) (hcl₂ v), hnc_u, ?_⟩
  -- Each pin `g` of `S₁ ∪ S₂` is the pin `r g` of `S₂` (`w' ↦ f`), up to the polarity `t g`.
  let r (g : Edge c) : Edge c := if g = w' then f else g
  let t (g : Edge c) : Bool := decide (g = w') && neg
  have hpin {g : Edge c} (hg_u : g ∈ (graph c).edgeCut (S₁ ∪ S₂)) :
      r g ∈ (graph c).edgeCut S₂ ∧
        (src g ∈ S₁ ∪ S₂ → src (r g) ∈ S₂) ∧ (tgt g ∈ S₁ ∪ S₂ → tgt (r g) ∈ S₂) ∧
        (∀ α, GateSatisfies I S₁ α → α (r g) = (α g ^^ t g)) ∧
        ∀ α, α₀ α (r g) = (α g ^^ t g) := by
    by_cases hg_ne : g = w'
    · subst hg_ne
      simp only [r, t, ↓reduceIte, decide_true, Bool.true_and, α₀, Function.update_self]
      refine ⟨hf_cut₂, fun h => by_contra fun hn =>
          hf_cut₂ (iff_of_false hn (disjoint_left.mp hd (hsrc₁.mp (h.resolve_right hw'_not_s₂.1)))),
        fun h => by_contra fun hn =>
          hf_cut₂ (iff_of_false (disjoint_left.mp hd (htgt₁.mp (h.resolve_right hw'_not_s₂.2))) hn),
        hwire_sd, fun _ => trivial⟩
    · have hg₂ : g ∈ (graph c).edgeCut S₂ \ {f} := (hcut_u ▸ hg_u).resolve_left hg_ne
      have hg_not_s₁ := notMem_of_edgeCut_of_not_edgeCut hd.symm hg₂.1 fun hm =>
        hg_ne (mem_singleton_iff.mp (hs₁ ▸ (⟨hm, hg₂.2⟩ : g ∈ (graph c).edgeCut S₁ \ {f})))
      simp only [r, t, hg_ne, ↓reduceIte, decide_false, Bool.false_and, Bool.xor_false, α₀,
        Function.update_of_ne hg₂.2]
      exact ⟨hg₂.1, fun h => h.resolve_left hg_not_s₁.1, fun h => h.resolve_left hg_not_s₁.2,
        fun _ _ => trivial, fun _ => trivial⟩
  -- A pin relation of `S₂` on `(r p, r q, r e)` transfers to `S₁ ∪ S₂` on `(p, q, e)`.
  intro p q e hpq hrem he_u
  have hmem_u (g : Edge c) :
      g ∈ (graph c).edgeCut (S₁ ∪ S₂) ↔ g = w' ∨ g ∈ (graph c).edgeCut S₂ ∧ g ≠ f := by
    rw [hcut_u]; rfl
  have hmem_rem (g : Edge c) : g ∈ (graph c).edgeCut (S₁ ∪ S₂) ∧ g ≠ e ↔ g = p ∨ g = q :=
    Set.ext_iff.mp hrem g
  have hp_u := ((hmem_rem p).mpr (Or.inl rfl)).1
  have hq_u := ((hmem_rem q).mpr (Or.inr rfl)).1
  obtain ⟨hp₂, -, -, hp_sd, hp_rl⟩ := hpin hp_u
  obtain ⟨hq₂, -, -, hq_sd, hq_rl⟩ := hpin hq_u
  obtain ⟨he₂, he_src, he_tgt, he_sd, he_rl⟩ := hpin he_u
  have hrem₂ : (graph c).edgeCut S₂ \ {r e} = {r p, r q} := by
    ext g
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, r]
    clear * - hmem_u hmem_rem hw'_not_cut₂ hw'_ne_f hf_cut₂ he_u hpq
    grind [hmem_u g, hmem_u p, hmem_u q, hmem_u e, hmem_rem g, hmem_rem p, hmem_rem q]
  have hpq₂ : r p ≠ r q := by
    simp only [r]
    clear * - hmem_u hmem_rem hpq hw'_not_cut₂ hw'_ne_f hf_cut₂ hp_u hq_u
    grind [hmem_u p, hmem_u q]
  have transfer {P : (Bool → Bool → Bool → Bool) → Prop}
      (hflip : ∀ rel, P rel → P fun a b x => rel (a ^^ t p) (b ^^ t q) (x ^^ t e))
      (h : ∃ rel, P rel ∧
        (∀ α, GateSatisfies I S₂ α → rel (α (r p)) (α (r q)) (α (r e)) = true) ∧
        ∀ α, rel (α (r p)) (α (r q)) (α (r e)) = true →
          ∃ β, EqOn β α (internalEdges c S₂)ᶜ ∧ GateSatisfies I S₂ β) :
      ∃ rel, P rel ∧ (∀ α, GateSatisfies I (S₁ ∪ S₂) α → rel (α p) (α q) (α e) = true) ∧
        ∀ α, rel (α p) (α q) (α e) = true →
          ∃ β, EqOn β α (internalEdges c (S₁ ∪ S₂))ᶜ ∧ GateSatisfies I (S₁ ∪ S₂) β := by
    obtain ⟨rel₀, hP, hsd₀, hrl₀⟩ := h
    refine ⟨fun a b x => rel₀ (a ^^ t p) (b ^^ t q) (x ^^ t e), hflip rel₀ hP,
      fun α hsat => ?_, fun α hrel => ?_⟩
    · have h₁ : GateSatisfies I S₁ α := fun v hv => hsat v (Or.inl hv)
      dsimp only
      rw [← hp_sd α h₁, ← hq_sd α h₁, ← he_sd α h₁]
      exact hsd₀ α fun v hv => hsat v (Or.inr hv)
    · refine patch_union hd hint α (α₀ α) (fun _ h => Function.update_of_ne h _ _) (hwire_rl α)
        fun β₁ hβ₁ => hrl₀ β₁ ?_
      rwa [hβ₁ hp₂, hβ₁ hq₂, hβ₁ he₂, hp_rl, hq_rl, he_rl]
  obtain ⟨h₂_out, h₂_in⟩ := hpin₂ (r p) (r q) (r e) hpq₂ hrem₂ he₂
  exact ⟨fun hs => transfer (fun _ h => h.flip _ _ _) (h₂_out (he_src hs)),
    fun ht => transfer (fun _ h => h.flip _ _ _) (h₂_in (he_tgt ht))⟩

/-! ### Singleton block classification -/

private theorem internalEdges_singleton_empty (c : Circuit σ m_in m_out) (v : Vertex c) :
    internalEdges c {v} = ∅ := by
  ext e
  simp only [internalEdges, mem_ofPred_eq, mem_singleton_iff, mem_empty_iff_false, iff_false]
  rintro ⟨hs, ht⟩
  exact loopless e (hs.trans ht.symm)

/-- Build `CleanBlock3` for a clean singleton `{v}` with cut `{e0, e1, e2}` from one canonical pin
order per distinguished boundary edge, closing swapped pin orders by `swap`. -/
private theorem cleanBlock3_singleton {c : Circuit σ m_in m_out} {I : Interpretation σ Bool}
    {v : Vertex c} {e0 e1 e2 : Edge c} (hcl : IsCleanVertex v)
    (hcut : (graph c).edgeCut {v} = {e0, e1, e2})
    (h01 : e0 ≠ e1) (h02 : e0 ≠ e2) (h12 : e1 ≠ e2)
    {R : (Edge c → Bool) → Prop} (hsat : ∀ α, GateSatisfies I {v} α ↔ R α)
    (he0 : (src e0 = v → ∃ rel, U2OutRel rel ∧ ∀ α, R α ↔ rel (α e2) (α e1) (α e0) = true) ∧
           (tgt e0 = v → ∃ rel, U2InRel rel ∧ ∀ α, R α ↔ rel (α e2) (α e1) (α e0) = true))
    (he1 : (src e1 = v → ∃ rel, U2OutRel rel ∧ ∀ α, R α ↔ rel (α e0) (α e2) (α e1) = true) ∧
           (tgt e1 = v → ∃ rel, U2InRel rel ∧ ∀ α, R α ↔ rel (α e0) (α e2) (α e1) = true))
    (he2 : (src e2 = v → ∃ rel, U2OutRel rel ∧ ∀ α, R α ↔ rel (α e0) (α e1) (α e2) = true) ∧
           (tgt e2 = v → ∃ rel, U2InRel rel ∧ ∀ α, R α ↔ rel (α e0) (α e1) (α e2) = true)) :
    CleanBlock3 I {v} := by
  have hnc : ((graph c).edgeCut {v}).ncard = 3 := by
    rw [hcut, ncard_insert_of_notMem (by simp [h01, h02]), ncard_pair h12]
  have hint0 : (internalEdges c {v})ᶜ = univ := by
    rw [internalEdges_singleton_empty, compl_empty]
  refine ⟨by simpa using hcl, hnc, fun p q e hpq hrem he => ?_⟩
  have hpair {a b : Edge c} (hdiff : ({e0, e1, e2} : Set (Edge c)) \ {e} = {a, b}) :
      (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
    rw [hcut, hdiff] at hrem
    have hp : p ∈ ({a, b} : Set (Edge c)) := hrem.symm ▸ mem_insert p {q}
    have hq : q ∈ ({a, b} : Set (Edge c)) := hrem.symm ▸ mem_insert_of_mem p (mem_singleton q)
    simp only [mem_insert_iff, mem_singleton_iff] at hp hq
    grind
  have mk {P : (Bool → Bool → Bool → Bool) → Prop}
      (hswap : ∀ {rel}, P rel → P fun x y z => rel y x z) {a b : Edge c}
      (hpq_eq : (p = a ∧ q = b) ∨ (p = b ∧ q = a))
      (h : ∃ rel, P rel ∧ ∀ α, R α ↔ rel (α a) (α b) (α e) = true) :
      ∃ rel, P rel ∧ (∀ α, GateSatisfies I {v} α → rel (α p) (α q) (α e) = true) ∧
        ∀ α, rel (α p) (α q) (α e) = true →
          ∃ β, EqOn β α (internalEdges c {v})ᶜ ∧ GateSatisfies I {v} β := by
    obtain ⟨rel, hP, hiff⟩ := h
    rcases hpq_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rel, hP, fun α h => (hiff α).mp ((hsat α).mp h),
        fun α h => ⟨α, by rw [hint0]; exact eqOn_refl _ _, (hsat α).mpr ((hiff α).mpr h)⟩⟩
    · exact ⟨fun x y z => rel y x z, hswap hP, fun α h => (hiff α).mp ((hsat α).mp h),
        fun α h => ⟨α, by rw [hint0]; exact eqOn_refl _ _, (hsat α).mpr ((hiff α).mpr h)⟩⟩
  rcases (show e = e0 ∨ e = e1 ∨ e = e2 by simpa [hcut] using he) with rfl | rfl | rfl
  · have h := hpair (a := e2) (b := e1) (by
      ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; grind)
    exact ⟨fun hs => mk U2OutRel.swap h (he0.1 hs), fun ht => mk U2InRel.swap h (he0.2 ht)⟩
  · have h := hpair (a := e0) (b := e2) (by
      ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; grind)
    exact ⟨fun hs => mk U2OutRel.swap h (he1.1 hs), fun ht => mk U2InRel.swap h (he1.2 ht)⟩
  · have h := hpair (a := e0) (b := e1) (by
      ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; grind)
    exact ⟨fun hs => mk U2OutRel.swap h (he2.1 hs), fun ht => mk U2InRel.swap h (he2.2 ht)⟩

/-- Every edge leaving the junction `⟨w, idx⟩` is its delivery edge or the next junction's feed. -/
private theorem eq_of_src_eq_junction {c : Circuit σ m_in m_out} {w : Signal c} {idx : ℕ}
    {hidx : idx < fanout c w} {e : Edge c} (hs : src e = .junction ⟨w, ⟨idx, hidx⟩⟩) :
    e = .deliver ⟨w, ⟨idx, hidx⟩⟩ ∨ ∃ h : idx + 1 < fanout c w, e = .feed ⟨w, ⟨idx + 1, h⟩⟩ := by
  rcases e with ⟨w', ⟨_ | k, hk⟩⟩ | j'
  · cases hs
  · obtain ⟨rfl, hfin⟩ := Sigma.mk.inj_iff.mp (Vertex.junction.inj hs)
    obtain rfl : k = idx := Fin.mk.inj_iff.mp (eq_of_heq hfin)
    exact Or.inr ⟨hk, rfl⟩
  · cases hs; exact Or.inl rfl

/-- The only edge entering a junction is its feed. -/
private theorem eq_feed_of_tgt_eq_junction {c : Circuit σ m_in m_out} {j : Junction c}
    {e : Edge c} (ht : tgt e = .junction j) : e = .feed j := by
  rcases e with j' | j'
  · cases ht; rfl
  · change owner (junctionEquiv c j') = _ at ht
    generalize junctionEquiv c j' = t at ht
    rcases t with a | o <;> cases ht

/-- The cut edges of a gate vertex are its head edge and its argument delivery edges. -/
private theorem mem_edgeCut_gate_singleton {c : Circuit σ m_in m_out} {g : Fin c.size}
    (hg : Reach c (.gate g)) (e : Edge c) :
    e ∈ (graph c).edgeCut {.signal ⟨.gate g, hg⟩} ↔
      e = head ⟨.gate g, hg⟩ ∨ ∃ a, e = argEdge hg a := by
  rw [Multigraph.edgeCut_singleton _ loopless]
  simp only [Multigraph.mem_incidenceSet, graph_src, graph_tgt]
  constructor
  · rintro (hs | ht)
    · exact Or.inl (eq_head_of_src_eq_signal hs)
    · obtain ⟨⟨⟨g', a⟩, _⟩, hwg, rfl⟩ := exists_slot_of_tgt_eq_signal ht
      obtain rfl : g' = g := Wire.gate.inj hwg
      exact Or.inr ⟨a, rfl⟩
  · rintro (rfl | ⟨a, rfl⟩)
    exacts [Or.inl rfl, Or.inr (tgt_deliverEdge _)]

private theorem clean_junction_singleton {c : Circuit σ m_in m_out} (I : Interpretation σ Bool)
    (j : Junction c) :
    CleanWire I {.junction j} ∨ CleanBlock3 I {.junction j} := by
  rcases j with ⟨w, ⟨idx, hidx⟩⟩
  set j : Junction c := ⟨w, ⟨idx, hidx⟩⟩
  have hcl : IsCleanVertex (.junction j) := ⟨fun _ _ => nofun, fun _ => nofun⟩
  have hmem_cut (e : Edge c) : e ∈ (graph c).edgeCut {.junction j} ↔
      e = .feed j ∨ e = .deliver j ∨ ∃ h : idx + 1 < fanout c w, e = .feed ⟨w, ⟨idx + 1, h⟩⟩ := by
    rw [Multigraph.edgeCut_singleton _ loopless]
    simp only [Multigraph.mem_incidenceSet, graph_src, graph_tgt]
    constructor
    · rintro (hs | ht)
      · exact Or.inr (eq_of_src_eq_junction hs)
      · exact Or.inl (eq_feed_of_tgt_eq_junction ht)
    · rintro (rfl | rfl | ⟨_, rfl⟩)
      exacts [Or.inr rfl, Or.inl rfl, Or.inl rfl]
  by_cases hnext : idx + 1 < fanout c w
  · -- Non-last junction: `CleanBlock3` (`copyRel`)
    right
    set e_in : Edge c := .feed j
    set e_d : Edge c := .deliver j
    set e_f : Edge c := .feed ⟨w, ⟨idx + 1, hnext⟩⟩
    have h02 : e_in ≠ e_f := fun h => by
      have := congrArg (fun x : Junction c => (x.2 : ℕ)) (Edge.feed.inj h)
      dsimp [j] at this; omega
    have hcut : (graph c).edgeCut {.junction j} = {e_in, e_d, e_f} := by
      ext e
      exact (hmem_cut e).trans (or_congr_right (or_congr_right ⟨fun ⟨_, h⟩ => h, (⟨hnext, ·⟩)⟩))
    have hsat_iff (α : Edge c → Bool) :
        GateSatisfies I {.junction j} α ↔ α e_d = α e_in ∧ α e_f = α e_in := by
      simp only [GateSatisfies, mem_singleton_iff, forall_eq, Constraint]
      exact ⟨fun h => ⟨h e_d rfl, h e_f rfl⟩, fun ⟨hd, hf⟩ e hs =>
        (eq_of_src_eq_junction hs).elim (fun h => h ▸ hd) fun ⟨_, h⟩ => h ▸ hf⟩
    have hmk {x y z : Edge c} (h : ∀ α : Edge c → Bool,
        (α e_d = α e_in ∧ α e_f = α e_in) ↔ copyPolarRel false false (α x) (α y) (α z) = true) :
        (src z = .junction j → ∃ rel : Bool → Bool → Bool → Bool, U2OutRel rel ∧
          ∀ α : Edge c → Bool, (α e_d = α e_in ∧ α e_f = α e_in) ↔
            rel (α x) (α y) (α z) = true) ∧
        (tgt z = .junction j → ∃ rel : Bool → Bool → Bool → Bool, U2InRel rel ∧
          ∀ α : Edge c → Bool, (α e_d = α e_in ∧ α e_f = α e_in) ↔
            rel (α x) (α y) (α z) = true) :=
      ⟨fun _ => ⟨_, .copy false false, h⟩, fun _ => ⟨_, .copy false false, h⟩⟩
    exact cleanBlock3_singleton hcl hcut (fun h => nomatch h) h02 (fun h => nomatch h) hsat_iff
      (hmk fun α => by cases α e_in <;> cases α e_d <;> cases α e_f <;> decide)
      (hmk fun α => by cases α e_in <;> cases α e_d <;> cases α e_f <;> decide)
      (hmk fun α => by cases α e_in <;> cases α e_d <;> cases α e_f <;> decide)
  · -- Last junction: `CleanWire` (`neg = false`)
    left
    have hcut : (graph c).edgeCut {.junction j} = {.feed j, .deliver j} := by
      ext e
      exact (hmem_cut e).trans (or_congr_right (or_iff_left fun ⟨h, _⟩ => hnext h))
    refine ⟨.feed j, .deliver j, false, by simpa using hcl, (fun h => nomatch h), hcut, rfl, rfl,
      fun α hsat => by simpa [Bool.xor_false] using hsat (.junction j) rfl (.deliver j) rfl,
      fun α hα => ⟨α, by rw [internalEdges_singleton_empty, compl_empty]; exact eqOn_refl _ _, ?_⟩⟩
    simp only [Bool.xor_false] at hα
    simp only [GateSatisfies, mem_singleton_iff, forall_eq, Constraint]
    intro e hs
    rcases eq_of_src_eq_junction hs with rfl | ⟨h, rfl⟩
    exacts [hα, absurd h hnext]

private theorem clean_unary_gate_singleton {c : Circuit σ m_in m_out} {I : Interpretation σ Bool}
    {g : Fin c.size} (hg : Reach c (.gate g)) (h1 : σ.Arity (c.program.lines g).op = 1)
    (hnonconst : ¬∃ b : Bool, ∀ x, I (c.program.lines g).op x = b) :
    CleanWire I {.signal ⟨.gate g, hg⟩} := by
  set v : Vertex c := .signal ⟨.gate g, hg⟩
  set a0 : Fin (σ.Arity (c.program.lines g).op) := ⟨0, by omega⟩
  set e_in : Edge c := argEdge hg a0
  set e_out : Edge c := head ⟨.gate g, hg⟩
  let neg : Bool := I (c.program.lines g).op (fun _ => false)
  have ha_eq (a : Fin (σ.Arity (c.program.lines g).op)) : a = a0 := Fin.ext (by omega)
  have hcut : (graph c).edgeCut {v} = {e_in, e_out} := by
    ext e
    rw [mem_edgeCut_gate_singleton hg]
    simp only [mem_insert_iff, mem_singleton_iff]
    exact ⟨fun h => h.elim Or.inr fun ⟨a, ha⟩ => Or.inl (ha.trans (by rw [ha_eq a])),
      fun h => h.elim (fun h => Or.inr ⟨a0, h⟩) Or.inl⟩
  have hf_eq (b : Bool) : I (c.program.lines g).op (fun _ => b) = (b ^^ neg) := by
    have hdiff : I (c.program.lines g).op (fun _ => true) ≠ neg := fun heq =>
      hnonconst ⟨neg, fun x => by
        rw [show x = fun _ => x a0 from funext fun idx => congrArg x (ha_eq idx)]
        cases x a0 <;> [rfl; exact heq]⟩
    cases b
    · simp [neg]
    · dsimp only [neg] at hdiff ⊢
      cases hval : I (c.program.lines g).op (fun _ => false) <;>
        cases hval1 : I (c.program.lines g).op (fun _ => true) <;> simp_all
  have harg_eq (α : Edge c → Bool) : (fun a => α (argEdge hg a)) = fun _ => α e_in :=
    funext fun a => by rw [ha_eq a]
  refine ⟨e_in, e_out, neg, by simp [IsCleanVertex, v], (fun h => nomatch h), hcut,
    tgt_deliverEdge _, rfl, fun α hsat => ?_, fun α hα =>
      ⟨α, by rw [internalEdges_singleton_empty, compl_empty]; exact eqOn_refl _ _, ?_⟩⟩
  · have h : α e_out = I (c.program.lines g).op (fun a => α (argEdge hg a)) := hsat v rfl
    rw [h, harg_eq, hf_eq]
  · simp only [GateSatisfies, mem_singleton_iff, forall_eq]
    change α e_out = I (c.program.lines g).op (fun a => α (argEdge hg a))
    rw [harg_eq, hf_eq, hα]

private theorem clean_binary_gate_singleton {c : Circuit σ m_in m_out} {I : Interpretation σ Bool}
    (hU2 : I.IsU2) {g : Fin c.size} (hg : Reach c (.gate g))
    (h2 : σ.Arity (c.program.lines g).op = 2) :
    CleanBlock3 I {.signal ⟨.gate g, hg⟩} := by
  obtain ⟨nx, ny, nz, hand⟩ := hU2.binary_andType (c.program.lines g).op h2
  set v : Vertex c := .signal ⟨.gate g, hg⟩
  set a0 : Fin (σ.Arity (c.program.lines g).op) := ⟨0, by omega⟩
  set a1 : Fin (σ.Arity (c.program.lines g).op) := ⟨1, by omega⟩
  set e0 : Edge c := argEdge hg a0
  set e1 : Edge c := argEdge hg a1
  set e_out : Edge c := head ⟨.gate g, hg⟩
  have h01 : e0 ≠ e1 := fun h => by
    have hfin : (a0 : ℕ) = (a1 : ℕ) :=
      congrArg (fun s : Slot c => (s.val.2 : ℕ))
        (Sum.inl.inj ((junctionEquiv c).symm.injective (Edge.deliver.inj h)))
    dsimp [a0, a1] at hfin; omega
  have hcut : (graph c).edgeCut {v} = {e0, e1, e_out} := by
    ext e
    rw [mem_edgeCut_gate_singleton hg]
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨a, rfl⟩)
      · exact Or.inr (Or.inr rfl)
      · rcases (show (a : ℕ) = 0 ∨ (a : ℕ) = 1 by omega) with hz | ho
        · exact Or.inl (by rw [show a = a0 from Fin.ext hz])
        · exact Or.inr (Or.inl (by rw [show a = a1 from Fin.ext ho]))
    · rintro (rfl | rfl | rfl)
      exacts [Or.inr ⟨a0, rfl⟩, Or.inr ⟨a1, rfl⟩, Or.inl rfl]
  have hsat_iff (α : Edge c → Bool) :
      GateSatisfies I {v} α ↔ andTypeRel nx ny nz 2 (α e0) (α e1) (α e_out) = true := by
    simp only [GateSatisfies, mem_singleton_iff, forall_eq]
    change (α e_out = I (c.program.lines g).op (fun a => α (argEdge hg a))) ↔ _
    have hx2 : (fun a => α (argEdge hg a)) = ![α e0, α e1] ∘ Fin.cast h2 := by
      funext a
      rcases (show (a : ℕ) = 0 ∨ (a : ℕ) = 1 by omega) with hz | ho
      · rw [show a = a0 from Fin.ext hz]; rfl
      · rw [show a = a1 from Fin.ext ho]; rfl
    rw [hx2, hand ![α e0, α e1]]
    dsimp only [andTypeRel]
    rw [beq_iff_eq, eq_comm]
    rfl
  have hsrc_arg (a) : src (argEdge hg a) ≠ v := fun h =>
    loopless (argEdge hg a) (h.trans (tgt_deliverEdge (.inl ⟨⟨g, a⟩, hg⟩)).symm)
  have htgt_out : tgt e_out ≠ v := fun h => loopless e_out h.symm
  exact cleanBlock3_singleton ⟨fun _ _ => by simp [v], fun _ => nofun⟩
    hcut h01 (fun h => nomatch h) (fun h => nomatch h) hsat_iff
    ⟨fun h => (hsrc_arg a0 h).elim, fun _ => ⟨_, .gate nx ny nz 0, fun _ => Iff.rfl⟩⟩
    ⟨fun h => (hsrc_arg a1 h).elim, fun _ => ⟨_, .gate nx ny nz 1, fun _ => Iff.rfl⟩⟩
    ⟨fun _ => ⟨_, .gate nx ny nz, fun _ => Iff.rfl⟩, fun h => (htgt_out h).elim⟩

/-! ### Dirty singletons and saturated compression -/

private def IsDirtySingleton (c : Circuit σ m_in m_out) (I : Interpretation σ Bool) :
    Vertex c → Prop
  | .signal ⟨.input _, _⟩ => True
  | .signal ⟨.gate g, _⟩ => σ.Arity (c.program.lines g).op = 0 ∨
      (σ.Arity (c.program.lines g).op = 1 ∧ ∃ b : Bool, ∀ x, I (c.program.lines g).op x = b)
  | .junction _ => False
  | .output _ => True

private structure U2CompressState {n k : ℕ} (c : Circuit σ (n + k) 1) (I : Interpretation σ Bool)
    (d₀ : ℕ) where
  cmp : (graph c).Compression 3
  dirty : Finset (List (Vertex c))
  dirty_sub : dirty ⊆ cmp.blocks
  clean : ∀ B ∈ cmp.blocks, B ∉ dirty → CleanWire I {v | v ∈ B} ∨ CleanBlock3 I {v | v ∈ B}
  count : dirty.card + Nat.card (Vertex c) ≤ d₀ + cmp.blocks.card +
    {e | ∃ B ∈ cmp.blocks, src e ∈ B ∧ tgt e ∈ B}.ncard

/-- Contracting two distinct blocks `B, B'` joined by at least one edge whose union has cut size at
most `3` yields a `U2CompressState` with strictly fewer blocks. -/
private theorem U2CompressState.exists_merge {n k d₀ : ℕ} {c : Circuit σ (n + k) 1}
    {I : Interpretation σ Bool} (st : U2CompressState c I d₀) {B B' : List (Vertex c)}
    (hB : B ∈ st.cmp.blocks) (hB' : B' ∈ st.cmp.blocks) (hne : B ≠ B')
    (hjoin : ((graph c).edgeCut {v | v ∈ B} ∩ (graph c).edgeCut {v | v ∈ B'}).Nonempty)
    (hcut : ((graph c).edgeCut ({v | v ∈ B} ∪ {v | v ∈ B'})).ncard ≤ 3) :
    ∃ st' : U2CompressState c I d₀, st'.cmp.blocks.card < st.cmp.blocks.card := by
  classical
  wlog hlen : B'.length ≤ B.length generalizing B B' with h
  · exact h hB' hB hne.symm (by rwa [inter_comm]) (by rwa [union_comm]) (by omega)
  have hd_set : Disjoint {v : Vertex c | v ∈ B} {v : Vertex c | v ∈ B'} :=
    disjoint_left.mpr fun v hv hv' => hne (st.cmp.eq_of_mem B hB B' hB' v hv hv')
  let cmp' : (graph c).Compression 3 := st.cmp.merge hB hB' hne hlen hjoin hcut
  have hblocks' : cmp'.blocks = insert (B ++ B') ((st.cmp.blocks.erase B).erase B') :=
    st.cmp.blocks_merge hB hB' hne hlen hjoin hcut
  have hcard : cmp'.blocks.card + 1 = st.cmp.blocks.card := by
    rw [hblocks']; exact st.cmp.card_insert_append_erase_add_one hB hB' hne
  set E_join : Set (Edge c) := (graph c).edgeCut {v | v ∈ B} ∩ (graph c).edgeCut {v | v ∈ B'}
  have hE_inc : {e | ∃ D ∈ st.cmp.blocks, src e ∈ D ∧ tgt e ∈ D}.ncard + E_join.ncard ≤
      {e | ∃ D ∈ cmp'.blocks, src e ∈ D ∧ tgt e ∈ D}.ncard := by
    rw [hblocks']; exact st.cmp.ncard_internal_add_join_le hB hB' hne
  have hm_pos : 1 ≤ E_join.ncard := hjoin.ncard_pos
  let rest := (st.dirty.erase B).erase B'
  have hrest_sub : rest ⊆ (st.cmp.blocks.erase B).erase B' :=
    Finset.erase_subset_erase _ (Finset.erase_subset_erase _ st.dirty_sub)
  have hstep (dirty' : Finset (List (Vertex c))) (hsub : dirty' ⊆ insert (B ++ B') rest)
      (hrest : rest ⊆ dirty') (hcard_d : dirty'.card + 1 ≤ st.dirty.card + E_join.ncard)
      (hnew : B ++ B' ∉ dirty' →
        CleanWire I {v | v ∈ B ++ B'} ∨ CleanBlock3 I {v | v ∈ B ++ B'}) :
      ∃ st' : U2CompressState c I d₀, st'.cmp.blocks.card < st.cmp.blocks.card := by
    refine ⟨⟨cmp', dirty',
      hblocks' ▸ hsub.trans (Finset.insert_subset_insert _ hrest_sub),
      fun C hC hnotC => ?_, by have := st.count; omega⟩, Nat.lt_of_succ_le hcard.le⟩
    rw [hblocks'] at hC
    simp only [Finset.mem_insert, Finset.mem_erase] at hC
    rcases hC with rfl | ⟨h1, h2, hCo⟩
    · exact hnew hnotC
    · exact st.clean C hCo fun hCd =>
        hnotC (hrest (Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h2, hCd⟩⟩))
  by_cases hmark : (B ∈ st.dirty ∨ B' ∈ st.dirty) ∨ 2 ≤ E_join.ncard
  · refine hstep (insert (B ++ B') rest) Subset.rfl (Finset.subset_insert _ _) ?_
      (fun h => (h (Finset.mem_insert_self _ _)).elim)
    rcases hmark with (hdirty | hdirty) | hm2 <;> finset_card [st.dirty, {B}, {B'}, {B ++ B'}]
  · push Not at hmark
    obtain ⟨⟨hBn, hB'n⟩, hm_lt⟩ := hmark
    have hm1 : E_join.ncard = 1 := by omega
    refine hstep rest (Finset.subset_insert _ _) Subset.rfl
      (by finset_card [st.dirty, {B}, {B'}]) fun _ => ?_
    rw [show {v : Vertex c | v ∈ B ++ B'} = {v | v ∈ B} ∪ {v | v ∈ B'} from
      Set.ext fun _ => List.mem_append]
    rcases st.clean B hB hBn with hwB | hbB <;> rcases st.clean B' hB' hB'n with hwB' | hbB'
    · exact Or.inl (cleanWire_merge_wire hd_set hwB hwB' hm1)
    · exact Or.inr (cleanWire_merge_block3 hd_set hwB hbB' hm1)
    · rw [union_comm]
      exact Or.inr (cleanWire_merge_block3 hd_set.symm hwB' hbB (by rwa [inter_comm]))
    · have hadd : ((graph c).edgeCut ({v | v ∈ B} ∪ {v | v ∈ B'})).ncard + 2 * E_join.ncard =
          ((graph c).edgeCut {v | v ∈ B}).ncard + ((graph c).edgeCut {v | v ∈ B'}).ncard :=
        (graph c).ncard_edgeCut_union_add hd_set
      have h3B := hbB.2.1; have h3B' := hbB'.2.1; omega

/-- Pointwise signal accounting for a `U₂` circuit: each signal satisfies
`arity + dirty ≤ 1 + [arity > 0]`, giving `|Slot c| + |DirtySignals| ≤ |Signal c| + c.innerSize`. -/
private theorem card_slot_add_card_dirty_signal_le {c : Circuit σ m_in m_out}
    {I : Interpretation σ Bool} (hU2 : I.IsU2) :
    Nat.card (Slot c) + Nat.card {w : Signal c // IsDirtySingleton c I (.signal w)} ≤
      Nat.card (Signal c) + c.innerSize := by
  classical
  have := Fintype.ofFinite (Signal c)
  let sigArity (w : Signal c) : ℕ :=
    match w.val with | .input _ => 0 | .gate g => σ.Arity (c.program.lines g).op
  have hslot_sum : Nat.card (Slot c) = ∑ w : Signal c, sigArity w := by
    let e : Slot c ≃ Σ w : Signal c, Fin (sigArity w) :=
      { toFun := fun ⟨⟨g, a⟩, hg⟩ => ⟨⟨.gate g, hg⟩, a⟩
        invFun := fun | ⟨⟨.input _, _⟩, a⟩ => Fin.elim0 a | ⟨⟨.gate g, hg⟩, a⟩ => ⟨⟨g, a⟩, hg⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun | ⟨⟨.input _, _⟩, a⟩ => Fin.elim0 a | ⟨⟨.gate _, _⟩, _⟩ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fin]
  have hinner_le : (∑ w : Signal c, if 0 < sigArity w then 1 else 0) ≤ c.innerSize := by
    rw [← Finset.card_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine (Nat.card_le_card_of_injective (fun w : {w : Signal c // 0 < sigArity w} =>
      match w with
      | ⟨⟨.input _, _⟩, h⟩ => (Nat.not_lt_zero 0 h).elim
      | ⟨⟨.gate g, hg⟩, h⟩ => (⟨g, hg, Nat.pos_iff_ne_zero.mp h⟩ : InnerGate c)) ?_).trans
      card_innerGate_le
    rintro ⟨⟨_ | _, _⟩, h₁⟩ ⟨⟨_ | _, _⟩, h₂⟩ h <;>
      first | cases h₁ | cases h₂ |
        exact Subtype.ext (Subtype.ext (congrArg (fun x : InnerGate c => Wire.gate x.val) h))
  have hpt (w : Signal c) :
      sigArity w + (if IsDirtySingleton c I (.signal w) then 1 else 0) ≤
        1 + if 0 < sigArity w then 1 else 0 := by
    rcases w with ⟨i | g, hw⟩
    · simp [sigArity, IsDirtySingleton]
    · have hle := hU2.arity_le_two (c.program.lines g).op
      dsimp only [sigArity]
      split_ifs with hd hpos <;> try omega
      rcases hd with h0 | ⟨h1, _⟩ <;> omega
  have hsum_le := Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset (Signal c))) => hpt w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, ← hslot_sum, ← Finset.card_filter,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at hsum_le
  exact hsum_le.trans (Nat.add_le_add_left hinner_le _)

/-- **Saturated `U₂` compression.** Every circuit `c : Circuit σ (n + k) 1` over a `U₂` basis `I`
has a saturated budget-`3` compression `Q` of `Compiler.graph c` together with a dirty block set
`dirty ⊆ Q.blocks` such that, whenever `1 < Nat.card Q.blocks`:
* every block `B ∉ dirty` is a `CleanBlock3 I {v | v ∈ B}`;
* `Nat.card Q.blocks + 2 * (hiddenNetwork c I Acc).read.ncard ≤ 2 * c.innerSize`; and
* `Nat.card Q.blocks + 2 * dirty.card ≤ 2 * c.innerSize + 2`. -/
theorem exists_u2_saturated {n k : ℕ} (c : Circuit σ (n + k) 1) {I : Interpretation σ Bool}
    (hU2 : I.IsU2) (Acc : Fin 1 → Set Bool) :
    ∃ (Q : (graph c).Compression 3) (dirty : Finset (List (Vertex c))),
      Q.Saturated ∧ dirty ⊆ Q.blocks ∧
      (1 < Nat.card Q.blocks →
        (∀ B ∈ Q.blocks, B ∉ dirty → CleanBlock3 I {v | v ∈ B}) ∧
        Nat.card Q.blocks + 2 * (hiddenNetwork c I Acc).read.ncard ≤ 2 * c.innerSize ∧
        Nat.card Q.blocks + 2 * dirty.card ≤ 2 * c.innerSize + 2) := by
  classical
  have := Fintype.ofFinite (Vertex c)
  have hdeg : (graph c).MaxDegreeLE 3 := maxDegreeLE le_rfl (hU2.fanInAtMost_two c)
  let Dfin : Finset (Vertex c) := Finset.univ.filter (IsDirtySingleton c I)
  set d₀ : ℕ := Dfin.card
  let initCmp : (graph c).Compression 3 := Multigraph.Compression.singletons hdeg
  have hblocks : initCmp.blocks = Finset.univ.image (fun v => [v]) :=
    Multigraph.Compression.blocks_singletons hdeg
  have hinit : U2CompressState c I d₀ :=
    { cmp := initCmp
      dirty := Dfin.image fun v => [v]
      dirty_sub := by rw [hblocks]; exact Finset.image_subset_image (Finset.filter_subset _ _)
      clean := by
        intro B hB hnot
        rw [hblocks] at hB
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hB
        have hnotD : ¬IsDirtySingleton c I v := fun hd =>
          hnot (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hd⟩))
        rw [show ({u : Vertex c | u ∈ [v]} : Set (Vertex c)) = {v} by ext u; simp]
        cases v with
        | signal w =>
          rcases w with ⟨i | g, hw⟩
          · exact (hnotD trivial).elim
          · match h : σ.Arity (c.program.lines g).op with
            | 0 => exact (hnotD (Or.inl h)).elim
            | 1 => exact Or.inl (clean_unary_gate_singleton hw h fun hc => hnotD (Or.inr ⟨h, hc⟩))
            | 2 => exact Or.inr (clean_binary_gate_singleton hU2 hw h)
            | _ + 3 => have := hU2.arity_le_two (c.program.lines g).op; omega
        | junction j => exact clean_junction_singleton I j
        | output _ => exact (hnotD trivial).elim
      count := by
        rw [Finset.card_image_of_injective _ List.singleton_injective, hblocks,
          Finset.card_image_of_injective _ List.singleton_injective, Finset.card_univ,
          Nat.card_eq_fintype_card]
        exact Nat.le_add_right _ _ }
  -- Take a minimal-block state; saturation follows immediately from `exists_merge`.
  obtain ⟨st, -, hmin⟩ :=
    (measure fun s : U2CompressState c I d₀ => s.cmp.blocks.card).wf.has_min univ ⟨hinit, trivial⟩
  have hsat : st.cmp.Saturated := fun B hB B' hB' hne hjoin => by
    by_contra! hcut
    obtain ⟨st', hlt⟩ := st.exists_merge hB hB' hne hjoin hcut
    exact hmin st' trivial hlt
  refine ⟨st.cmp, st.dirty, hsat, st.dirty_sub, fun htwo => ?_⟩
  have hconn : (graph c).toSimpleGraph.Connected := connected c
  have h3_each (B : st.cmp.blocks) : ((graph c).edgeCut {v | v ∈ B.val}).ncard = 3 := by
    rw [← st.cmp.ncard_incidenceSet_quotient B]
    exact hsat.ncard_incidenceSet_quotient hconn htwo B
  have hclean3 : ∀ B ∈ st.cmp.blocks, B ∉ st.dirty → CleanBlock3 I {v | v ∈ B} := fun B hB hnot =>
    (st.clean B hB hnot).elim (fun ⟨_, _, _, _, hne12, hcut2, _⟩ => by
      have := h3_each ⟨B, hB⟩; rw [hcut2, ncard_pair hne12] at this; omega) id
  have hsum_ext : 3 * Nat.card st.cmp.blocks = 2 * Nat.card st.cmp.external := by
    have hsum := st.cmp.sum_ncard_edgeCut
    simp only [h3_each, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, mul_comm _ 3] at hsum
    exact hsum
  set E_int : Set (Edge c) := {e | ∃ B ∈ st.cmp.blocks, src e ∈ B ∧ tgt e ∈ B}
  have hcompl_ext : st.cmp.externalᶜ = E_int := st.cmp.compl_external
  have hE_part : Nat.card st.cmp.external + E_int.ncard = Nat.card (Edge c) := by
    rw [Nat.card_coe_set_eq, ← hcompl_ext, ncard_add_ncard_compl]
  have hd₀_eq : d₀ = Nat.card {w : Signal c // IsDirtySingleton c I (.signal w)} + 1 := by
    have hD : d₀ = Nat.card {v : Vertex c // IsDirtySingleton c I v} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hD, card_subtype_eq_add_of_equiv_sum Vertex.equiv,
      card_subtype_eq_add_of_equiv_sum (Equiv.refl _)]
    simp only [Vertex.equiv, Equiv.coe_fn_symm_mk, Equiv.refl_symm, Equiv.refl_apply,
      IsDirtySingleton, Nat.card_eq_fintype_card, Fintype.card_eq_zero, Fintype.card_subtype_true,
      Fintype.card_fin, zero_add]
  have hread_le : (hiddenNetwork c I Acc).read.ncard ≤
      Nat.card {w : Signal c // IsDirtySingleton c I (.signal w)} := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_le_card_of_injective (fun i =>
      ⟨⟨.input (finSumFinEquiv (.inl i.val)), by
        obtain ⟨v, _, hsite⟩ := i.property
        change site c (finSumFinEquiv (.inl i.val)) = some v at hsite
        exact (site_eq_some hsite).1⟩, trivial⟩)
      fun i₁ i₂ h => Subtype.ext (Sum.inl.inj (finSumFinEquiv.injective
        (Wire.input.inj (congrArg (fun x => x.val.val) h))))
  have hsig_ineq := card_slot_add_card_dirty_signal_le (c := c) hU2
  have hcard_cons : Nat.card (Consumer c) = Nat.card (Slot c) + 1 := by
    rw [Nat.card_sum, Nat.card_fin]
  have hcard_V : Nat.card (Vertex c) = Nat.card (Signal c) + Nat.card (Consumer c) + 1 := by
    rw [Nat.card_congr Vertex.equiv, Nat.card_sum, Nat.card_sum,
      Nat.card_congr (junctionEquiv c), Nat.card_fin, add_assoc]
  have hcard_E : Nat.card (Edge c) = 2 * Nat.card (Consumer c) := card_edge
  have hblk_card : st.cmp.blocks.card = Nat.card st.cmp.blocks :=
    (Nat.card_eq_finsetCard st.cmp.blocks).symm
  have hcmp_le : Nat.card (Vertex c) ≤ st.cmp.blocks.card + E_int.ncard := st.cmp.card_le
  have hcnt : st.dirty.card + Nat.card (Vertex c) ≤ d₀ + st.cmp.blocks.card + E_int.ncard :=
    st.count
  refine ⟨hclean3, ?_, ?_⟩ <;> omega

end CleanCompression

end Cslib.Circuits.Frontier.Compiler
