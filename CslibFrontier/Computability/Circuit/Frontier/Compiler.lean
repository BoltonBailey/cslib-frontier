/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.Compiler.Network
public import CslibFrontier.Computability.Circuit.InnerSize
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Foundations.Data.Nat.Card

/-!
# Structural properties and cycle-rank bounds for compiled circuit networks

`CslibFrontier/Computability/Circuit/Frontier/Compiler/Network.lean` compiles a circuit `c` with `m`
outputs into a multigraph
(`Compiler.graph c`) and a constraint network (`Compiler.network c I Acc`), proves exactness and
uniqueness of satisfying assignments, and establishes the cut-splicing lemma `Compiler.eval_splice`.

This file proves the graph-theoretic and counting properties of `Compiler.graph c`:

* **Shape and connectivity.** The graph is loopless (`loopless`), has maximum degree at most `r + 1`
  when gates have fan-in at most `r ≥ 2` (`maxDegreeLE`), and is connected whenever the circuit has
  one output (`connected`). Cutting along the connected component of an output vertex shows that an
  output depending on an input is joined to the vertex of that input
  (`exists_reachable_of_eval_ne`).
* **Counting.** With `C` consumers, `W` signals and `m` outputs, the graph has `2 C` edges and
  `W + C + m` vertices. When connected, its cycle rank is therefore `C + 1 - (W + m)`. Each
  reachable gate of arity `k` contributes `k - 1` to the edge count minus the vertex count, and
  each reachable input contributes `-1`. For fan-in at most `r`, the cycle rank plus the number
  of inputs read is at most `(r - 1) s + 1` for `s` multiary gates (`Circuit.multiarySize`, hence
  also for `Circuit.innerSize`).
* **Closed sets.** The same bound holds for a closed vertex set `W` with `|W| ≤ |E(W)| + 1`,
  using `connectedRankOn W = |E(W)| + 1 - |W|` and counting only inputs read in `W`. The
  inequality prevents truncation. Such a set may contain several components, in which case
  its cycle rank counts each component separately.

## Main definitions

* `Cslib.Circuits.Frontier.Compiler.InnerGate`, `Cslib.Circuits.Frontier.Compiler.InnerGateIn`:
  reachable inner gates (positive arity), globally and within a vertex set `W`.

## Main results

* `Cslib.Circuits.Frontier.Compiler.loopless`, `Cslib.Circuits.Frontier.Compiler.connected`: the
  graph is loopless, and connected when the circuit has one output.
* `Cslib.Circuits.Frontier.Compiler.connected_of_reachable`,
  `Cslib.Circuits.Frontier.Compiler.exists_reachable_of_eval_ne`: connectivity from a common
  vertex; an output depending on an input is joined to its vertex.
* `Cslib.Circuits.Frontier.Compiler.maxDegreeLE`: for fan-in at most `r ≥ 2`, the degrees are at
  most `r + 1`; for fan-in two the graph is subcubic.
* `Cslib.Circuits.Frontier.Compiler.ncard_touching_add_ncard_readIn_le_multiarySize`,
  `Cslib.Circuits.Frontier.Compiler.connectedRankOn_add_ncard_readIn_le_multiarySize`,
  `Cslib.Circuits.Frontier.Compiler.ncard_touching_add_ncard_readIn_le`,
  `Cslib.Circuits.Frontier.Compiler.connectedRankOn_add_ncard_readIn_le`: bounds on the edge count
  and the connected rank expression inside a closed set of vertices.
* `Cslib.Circuits.Frontier.Compiler.cycleRank_add_ncard_read_le_multiarySize`,
  `Cslib.Circuits.Frontier.Compiler.cycleRank_add_ncard_read_le`: for a connected graph the cycle
  rank and number of inputs read sum to at most `(r - 1) s + 1` for `s` multiary (or inner) gates.
* `Cslib.Circuits.Frontier.Compiler.card_signal_le_innerSize`,
  `Cslib.Circuits.Frontier.Compiler.card_signal_le`: there are at most `r s + m` (hence at most
  `r * c.size + m`) reachable signals.
* `Cslib.Circuits.Frontier.Compiler.card_vertex_le` and
  `Cslib.Circuits.Frontier.Compiler.card_edge_le` bound the vertex count by `2 r s + 3 m`
  and the edge count by `2 (r s + m)`.

## References

* [R. Ryan Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Chapter 14][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.Compiler

open Set
open Cslib.ForMathlib.Nat (card_subtype_eq_add_of_equiv_sum)

variable {σ : Signature} {n m : ℕ} {c : Circuit σ n m}

/-! ### The shape of the graph -/

private theorem owner_ne_junction (t : Consumer c) (j : Junction c) : owner t ≠ .junction j := by
  cases t <;> simp [owner]

/-- The graph has no loops. -/
theorem loopless : (graph c).Loopless
  | .feed j, h => feeder_ne_junction j h
  | .deliver j, h => owner_ne_junction (junctionEquiv c j) j h.symm

/-- The vertex reading an exterior input has at most one internal edge. -/
theorem ncard_incidenceSet_site_le_one {i : Fin n} {v : Vertex c} (hsite : site c i = some v) :
    ((graph c).incidenceSet v).ncard ≤ 1 := by
  obtain ⟨hi, rfl⟩ := site_eq_some hsite
  refine (ncard_le_ncard (t := {head ⟨.input i, hi⟩}) ?_ (toFinite _)).trans (by simp)
  rintro e (hs | ht)
  · exact eq_head_of_src_eq_signal hs
  · rcases exists_slot_of_tgt_eq_signal ht with ⟨_, ⟨⟩, -⟩

/-- A gate has at most `r` argument slots when the fan-in is at most `r`. -/
private theorem ncard_slot_le {r : ℕ} (hfan : c.FanInAtMost r) (w : Wire n c.size) :
    {a : Slot c | Wire.gate a.val.1 = w}.ncard ≤ r := by
  refine (ncard_le_ncard_of_injOn (t := (univ : Set (Fin r)))
    (fun a => ⟨a.val.2.val, a.val.2.isLt.trans_le (Program.fanInAtMost_iff.mp hfan _)⟩)
    (fun _ _ => mem_univ _) ?_ (toFinite _)).trans_eq (by simp)
  rintro ⟨⟨g, a⟩, _⟩ hw ⟨⟨g', a'⟩, _⟩ hw' h
  obtain rfl := Wire.gate.inj (hw.trans hw'.symm)
  obtain rfl : a = a' := Fin.ext (Fin.mk.inj h)
  rfl

/-- **The degrees are bounded.** When the gates have fan-in at most `r ≥ 2`, every vertex has
degree at most `r + 1`: a gate vertex has its argument edges and one outgoing edge, a junction
has three edges, and input vertices and output vertices have one. For fan-in two the graph is
subcubic. -/
theorem maxDegreeLE {r : ℕ} (hr : 2 ≤ r) (hfan : c.FanInAtMost r) :
    (graph c).MaxDegreeLE (r + 1) := by
  rintro (w | j | o)
  · -- The first edge of the signal, and the edges delivering the slots of its gate.
    refine (ncard_le_ncard (t := insert (head w) ((fun a => deliverEdge (.inl a)) ''
        {a : Slot c | Wire.gate a.val.1 = w.val})) ?_ (toFinite _)).trans
      ((ncard_insert_le _ _).trans (Nat.add_le_add_right
        ((ncard_image_le (toFinite _)).trans (ncard_slot_le hfan w.val)) 1))
    rintro e (he | he)
    · exact Or.inl (eq_head_of_src_eq_signal he)
    · obtain ⟨a, ha, rfl⟩ := exists_slot_of_tgt_eq_signal he
      exact Or.inr ⟨a, ha, rfl⟩
  · -- Its feed and deliver edges, and the feed edge of the next junction.
    have hsub : (graph c).incidenceSet (.junction j) ⊆ insert (.feed j) (insert (.deliver j)
        {e | ∃ j', feeder j' = .junction j ∧ e = .feed j'}) := by
      rintro (j' | j') (he | he)
      · exact Or.inr (Or.inr ⟨j', he, rfl⟩)
      · cases he
        exact Or.inl rfl
      · cases he
        exact Or.inr (Or.inl rfl)
      · exact absurd he (owner_ne_junction _ _)
    have he_inj : Function.Injective (Sum.elim (Vertex.signal (c := c)) Vertex.junction) :=
      Sum.elim_injective.mpr ⟨fun _ _ => Vertex.signal.inj, fun _ _ => Vertex.junction.inj,
        fun _ _ h => nomatch h⟩
    have h1 : {e : Edge c | ∃ j', feeder j' = .junction j ∧ e = .feed j'}.ncard ≤ 1 := by
      refine (ncard_le_one (toFinite _)).mpr ?_
      rintro _ ⟨j₁, h₁, rfl⟩ _ ⟨j₂, h₂, rfl⟩
      exact congrArg Edge.feed
        ((he_inj.comp (fiberPredecessor_injective consumed)) (h₁.trans h₂.symm))
    have hle := (ncard_le_ncard hsub (toFinite _)).trans
      ((ncard_insert_le _ _).trans (Nat.add_le_add_right (ncard_insert_le _ _) 1))
    omega
  · -- Only the edge delivering the output.
    refine (ncard_le_ncard (t := {outEdge c o}) ?_ (toFinite _)).trans (by simp)
    rintro e (he | he)
    · rcases e with ⟨_, ⟨_ | _, _⟩⟩ | _ <;> cases he
    · exact eq_outEdge_of_tgt_eq_output he

/-! ### Connectivity -/

/-- The junctions of a signal are joined to its vertex along their chain. -/
private theorem reachable_junction_signal (w : Signal c) :
    ∀ (k : ℕ) (hk : k < fanout c w),
      (graph c).toSimpleGraph.Reachable (.junction ⟨w, ⟨k, hk⟩⟩) (.signal w)
  | 0, hk => ((graph c).reachable_src_tgt (.feed ⟨w, ⟨0, hk⟩⟩)).symm
  | k + 1, hk => ((graph c).reachable_src_tgt (.feed ⟨w, ⟨k + 1, hk⟩⟩)).symm.trans
      (reachable_junction_signal w k (by omega))

/-- Every junction is joined to the vertex of its signal. -/
private theorem reachable_junction (j : Junction c) :
    (graph c).toSimpleGraph.Reachable (.junction j) (.signal j.1) :=
  reachable_junction_signal j.1 j.2 j.2.isLt

/-- The vertex of a signal is joined to each of its consumers. -/
private theorem reachable_owner (t : Consumer c) :
    (graph c).toSimpleGraph.Reachable (.signal (consumed t)) (owner t) := by
  have h := (graph c).reachable_src_tgt (deliverEdge t)
  rw [graph_tgt, tgt_deliverEdge] at h
  exact (fst_junctionEquiv_symm t ▸ reachable_junction ((junctionEquiv c).symm t)).symm.trans h

/-- The vertex of every signal is joined to the vertex of some output. -/
private theorem exists_reachable_signal_output (w : Signal c) :
    ∃ o, (graph c).toSimpleGraph.Reachable (.signal w) (.output o) := by
  obtain ⟨w, hw⟩ := w
  induction hw with
  | output o => exact ⟨o, reachable_owner (.inr o)⟩
  | arg a hg ih =>
    obtain ⟨o, ho⟩ := ih
    exact ⟨o, (reachable_owner (.inl ⟨⟨_, a⟩, hg⟩)).trans ho⟩

/-- Every vertex is joined to the vertex of some output. -/
private theorem exists_reachable_output :
    ∀ v : Vertex c, ∃ o, (graph c).toSimpleGraph.Reachable v (.output o)
  | .signal w => exists_reachable_signal_output w
  | .junction j =>
    let ⟨o, ho⟩ := exists_reachable_signal_output j.1
    ⟨o, (reachable_junction j).trans ho⟩
  | .output o => ⟨o, .refl _⟩

/-- **The graph is connected** when some vertex is joined to every output vertex. -/
theorem connected_of_reachable {v₀ : Vertex c}
    (h : ∀ o, (graph c).toSimpleGraph.Reachable v₀ (.output o)) :
    (graph c).toSimpleGraph.Connected :=
  (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨v₀, fun v =>
    let ⟨o, ho⟩ := exists_reachable_output v
    (h o).trans ho.symm⟩

/-- **The graph of a circuit with one output is connected.** -/
theorem connected (c : Circuit σ n 1) : (graph c).toSimpleGraph.Connected :=
  connected_of_reachable (v₀ := .output 0) fun o => Subsingleton.elim (0 : Fin 1) o ▸ .refl _

variable {U : Type*} {I : Interpretation σ U}

/-- **An output depending on an input is joined to it.** If changing only the input `i` changes
the output `o` of a circuit, then the input `i` is read by its network, and its vertex is joined
to the vertex of the output `o`. -/
theorem exists_reachable_of_eval_ne {o : Fin m} {i : Fin n} {x y : Fin n → U}
    (hxy : ∀ k, k ≠ i → x k = y k) (hne : c.eval I x o ≠ c.eval I y o) :
    ∃ hi : Reach c (.input i),
      (graph c).toSimpleGraph.Reachable (.signal ⟨.input i, hi⟩) (.output o) := by
  -- Cut along the connected component of the output vertex: its edge cut is empty.
  set P : Set (Vertex c) := {v | (graph c).toSimpleGraph.Reachable v (.output o)}
  by_contra! h
  have hcut : ∀ e ∈ (graph c).edgeCut P,
      c.program.trace I x e.signal.val = c.program.trace I y e.signal.val := fun e he =>
    absurd ⟨fun hs => ((graph c).reachable_src_tgt e).symm.trans hs,
      fun ht => ((graph c).reachable_src_tgt e).trans ht⟩ he
  have hi : i ∉ (network c I fun _ => univ).readIn P := fun ⟨v, hv, hiv⟩ =>
    let ⟨hi, hveq⟩ := site_eq_some hiv
    h hi (hveq ▸ hv)
  exact hne (eval_splice hcut (z := y) (fun k hk => (hxy k fun hki => hi (hki ▸ hk)).symm)
    (fun _ _ => rfl) o |>.1 (.refl _)).symm

/-! ### Counting -/

variable (I) (Acc : Fin m → Set U)

/-- The inputs read by the network are the reachable inputs. -/
theorem read_network : (network c I Acc).read = {i | Reach c (.input i)} := by
  ext i
  simp only [Network.read, Network.readIn, mem_univ, true_and, mem_ofPred_eq, network_site]
  exact ⟨fun ⟨_, hv⟩ => (site_eq_some hv).1, fun hi => ⟨_, site_of_reach hi⟩⟩

/-- Each vertex reads at most one input. -/
theorem ncard_readAt_le (v : Vertex c) : ((network c I Acc).readAt v).ncard ≤ 1 := by
  refine (ncard_le_one (toFinite _)).mpr fun i hi i' hi' => ?_
  obtain ⟨_, rfl⟩ := site_eq_some hi
  obtain ⟨_, h⟩ := site_eq_some hi'
  exact Wire.input.inj (congrArg Subtype.val (Vertex.signal.inj h))

/-- For fan-in at most `r ≥ 2`, a layout step needs at most `r + 2` edge values and input
values beyond the first frontier: at most `r + 1` incident edges and one input. -/
theorem ncard_frontier_union_add_ncard_readAt_le {r : ℕ} (hr : 2 ≤ r) (hfan : c.FanInAtMost r)
    (π : Layout (Vertex c)) {t : ℕ} (ht : t < Nat.card (Vertex c)) :
    ((graph c).frontier π t ∪ (graph c).frontier π (t + 1)).ncard +
        ((network c I Acc).readAt (π.symm ⟨t, ht⟩)).ncard ≤
      ((graph c).frontier π t).ncard + (r + 2) :=
  (Nat.add_le_add ((graph c).ncard_frontier_union_succ_le π ht (maxDegreeLE hr hfan _))
    (ncard_readAt_le I Acc _)).trans_eq (Nat.add_assoc _ (r + 1) 1)

/-- The inputs read in a set of vertices are the reachable inputs whose vertex lies in it. -/
private theorem readIn_network (W : Set (Vertex c)) :
    (network c I Acc).readIn W = {i | ∃ hi : Reach c (.input i), .signal ⟨.input i, hi⟩ ∈ W} :=
  Set.ext fun _ =>
    ⟨fun ⟨_, hv, hi⟩ =>
        let ⟨hr, hveq⟩ := site_eq_some hi
        ⟨hr, hveq ▸ hv⟩,
      fun ⟨hi, hv⟩ => ⟨_, hv, site_of_reach hi⟩⟩

/-- Signals are reachable inputs and reachable gates. -/
private def signalEquiv :
    Signal c ≃ {i : Fin n // Reach c (.input i)} ⊕ {g : Fin c.size // Reach c (.gate g)} where
  toFun
    | ⟨.input i, h⟩ => .inl ⟨i, h⟩
    | ⟨.gate g, h⟩ => .inr ⟨g, h⟩
  invFun
    | .inl i => ⟨.input i.val, i.property⟩
    | .inr g => ⟨.gate g.val, g.property⟩
  left_inv w := by rcases w with ⟨w | w, h⟩ <;> rfl
  right_inv w := by rcases w with w | w <;> rfl

variable (c) in
/-- The reachable inner gates: the reachable gates of positive arity. -/
abbrev InnerGate : Type :=
  {g : Fin c.size // Reach c (.gate g) ∧ σ.Arity (c.program.lines g).op ≠ 0}

variable (c) in
/-- The reachable inner gates whose vertex lies in `W`. -/
abbrev InnerGateIn (W : Set (Vertex c)) : Type :=
  {g : InnerGate c // Vertex.signal ⟨.gate g.val, g.property.1⟩ ∈ W}

/-- The reachable inner gates are inner gates. -/
theorem card_innerGate_le : Nat.card (InnerGate c) ≤ c.innerSize := by
  rw [Circuit.innerSize, ← Nat.card_eq_finsetCard]
  exact Nat.card_le_card_of_injective (fun g => ⟨g.val, Program.mem_innerGates.mpr g.property.2⟩)
    fun _ _ h => Subtype.ext (congrArg Subtype.val h :)

/-- There are at least as many reachable gates as reachable inner gates. -/
theorem card_innerGate_le_card_gate :
    Nat.card (InnerGate c) ≤ Nat.card {g : Fin c.size // Reach c (.gate g)} :=
  Nat.card_le_card_of_injective (fun g => ⟨g.val, g.property.1⟩) fun _ _ h =>
    Subtype.ext (congrArg Subtype.val h :)

/-- The reachable inner gate in `W` that owns a slot in `W`. -/
private def slotGateIn {W : Set (Vertex c)} :
    {t : Slot c // owner (.inl t) ∈ W} → InnerGateIn c W
  | ⟨⟨⟨g, a⟩, hg⟩, hgW⟩ =>
    ⟨⟨g, hg, Nat.pos_iff_ne_zero.mp (Nat.zero_lt_of_lt a.isLt)⟩, hgW⟩

/-- Slots in `W` whose owning gate satisfies `P` number at most `r` times the gates in `W`
satisfying `P`. -/
private theorem card_slot_subtype_le {r : ℕ} (hfan : c.FanInAtMost r) (W : Set (Vertex c))
    (P : InnerGateIn c W → Prop) :
    Nat.card {t : {t : Slot c // owner (.inl t) ∈ W} // P (slotGateIn t)} ≤
      r * Nat.card {g : InnerGateIn c W // P g} := by
  refine (Nat.card_le_card_of_injective
    (f := fun ⟨t, ht⟩ => ((⟨slotGateIn t, ht⟩ : {g : InnerGateIn c W // P g}),
      (⟨t.val.val.2.val, t.val.val.2.isLt.trans_le (Program.fanInAtMost_iff.mp hfan _)⟩ : Fin r)))
    ?_).trans_eq (by simp [Nat.card_prod, mul_comm])
  rintro ⟨⟨⟨⟨g, a⟩, _⟩, _⟩, _⟩ ⟨⟨⟨⟨g', a'⟩, _⟩, _⟩, _⟩ h
  obtain ⟨hg, ha⟩ := Prod.mk.inj h
  obtain rfl : g = g' := congrArg (fun x : {g : InnerGateIn c W // P g} => x.val.val.val) hg
  obtain rfl : a = a' := Fin.ext (Fin.mk.inj ha)
  rfl

/-- There are two edges per consumer. -/
theorem card_edge : Nat.card (Edge c) = 2 * Nat.card (Consumer c) := by
  rw [Nat.card_congr Edge.equiv, Nat.card_sum, Nat.card_congr (junctionEquiv c), two_mul]

/-- The consumers are the argument slots of reachable gates and the outputs. -/
private theorem card_consumer : Nat.card (Consumer c) = Nat.card (Slot c) + m := by
  simp [Nat.card_sum]

/-- Every signal has a consumer, so there are at least as many consumers as signals. -/
private theorem card_signal_le_card_consumer : Nat.card (Signal c) ≤ Nat.card (Consumer c) := by
  rw [← Nat.card_congr (junctionEquiv c)]
  exact Nat.card_le_card_of_injective (fun w => ⟨w, ⟨0, fanout_pos w⟩⟩) fun _ _ =>
    congrArg Sigma.fst

/-- There are at most `r` slots per inner gate. -/
private theorem card_slot_le_innerSize {r : ℕ} (hfan : c.FanInAtMost r) :
    Nat.card (Slot c) ≤ r * c.innerSize := by
  have h := card_slot_subtype_le hfan univ fun _ => True
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial),
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial),
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => mem_univ _)] at h
  exact h.trans (Nat.mul_le_mul_left r ((Finite.card_subtype_le _).trans card_innerGate_le))

/-- **The number of signals** is at most `r s + m` for fan-in at most `r`, where `s` counts the
inner gates and `m` the outputs. -/
theorem card_signal_le_innerSize {r : ℕ} (hfan : c.FanInAtMost r) :
    Nat.card (Signal c) ≤ r * c.innerSize + m :=
  card_signal_le_card_consumer.trans
    (card_consumer ▸ Nat.add_le_add_right (card_slot_le_innerSize hfan) m)

/-- **The number of signals** is at most `r * c.size + m` for fan-in at most `r`. -/
theorem card_signal_le {r : ℕ} (hfan : c.FanInAtMost r) :
    Nat.card (Signal c) ≤ r * c.size + m :=
  (card_signal_le_innerSize hfan).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left r c.innerSize_le_size) m)

/-! ### Counting inside a closed set of vertices

Let `W` be a closed set of vertices, one with no edge leaving it. The edges at `W` are the feed
and deliver edges of the junctions in `W`; the junctions in `W` are those of the consumers whose
owner is in `W`, that is, the slots of the gates in `W` and the outputs in `W`; and the vertices
of `W` are its signals, junctions, and outputs. A circuit with several outputs may have a
disconnected graph, and the count applies to each component. -/

/-- The vertices of `W` are its signals, its junctions, and its outputs. -/
private theorem ncard_eq_add (W : Set (Vertex c)) :
    W.ncard = Nat.card {w // Vertex.signal w ∈ W} + Nat.card {j // Vertex.junction j ∈ W} +
      Nat.card {o // Vertex.output o ∈ W} := by
  rw [← Nat.card_coe_set_eq, add_assoc]
  exact (card_subtype_eq_add_of_equiv_sum Vertex.equiv _).trans
    (congrArg _ (card_subtype_eq_add_of_equiv_sum (Equiv.refl _) _))

/-- The edges at a closed set `W` are the feed and deliver edges of the junctions in `W`. -/
private theorem ncard_touching_eq {W : Set (Vertex c)} (hW : (graph c).edgeCut W = ∅) :
    ((graph c).touching W).ncard = 2 * Nat.card {j // Vertex.junction j ∈ W} := by
  have hW := (graph c).edgeCut_eq_empty_iff.1 hW
  rw [← Nat.card_coe_set_eq, card_subtype_eq_add_of_equiv_sum Edge.equiv, two_mul]
  congr 1 <;> refine Nat.card_congr (Equiv.subtypeEquivRight fun j => ?_)
  · -- The feed edge of `j` ends at `j`.
    exact or_iff_right_of_imp (hW (.feed j)).1
  · -- The deliver edge of `j` starts at `j`.
    exact or_iff_left_of_imp (hW (.deliver j)).2

/-- The junctions in a closed set `W` are those of the consumers whose owner is in `W`: the
slots of the gates in `W` and the outputs in `W`. -/
private theorem card_junction_eq {W : Set (Vertex c)} (hW : (graph c).edgeCut W = ∅) :
    Nat.card {j // Vertex.junction j ∈ W} =
      Nat.card {t : Slot c // owner (.inl t) ∈ W} + Nat.card {o // Vertex.output o ∈ W} := by
  -- The deliver edge of a junction joins it to the owner of its consumer.
  have hJ (j : Junction c) : Vertex.junction j ∈ W ↔ owner (junctionEquiv c j) ∈ W :=
    (graph c).edgeCut_eq_empty_iff.1 hW (.deliver j)
  rw [Nat.card_congr ((junctionEquiv c).subtypeEquiv (q := fun t => owner t ∈ W) hJ)]
  exact card_subtype_eq_add_of_equiv_sum (Equiv.refl _) _

/-- The signals in `W` include the inputs read in `W` and the reachable inner gates in `W`. -/
private theorem ncard_readIn_add_card_le (W : Set (Vertex c)) :
    ((network c I Acc).readIn W).ncard + Nat.card (InnerGateIn c W) ≤
      Nat.card {w // Vertex.signal w ∈ W} := by
  have hread : ((network c I Acc).readIn W).ncard =
      Nat.card {i : {i // Reach c (.input i)} // Vertex.signal ⟨.input i.val, i.property⟩ ∈ W} := by
    rw [readIn_network, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeExists _
      fun i : {i // Reach c (.input i)} => Vertex.signal ⟨.input i.val, i.property⟩ ∈ W).symm
  rw [card_subtype_eq_add_of_equiv_sum signalEquiv, hread]
  refine Nat.add_le_add le_rfl ?_
  exact Nat.card_le_card_of_injective (fun g => ⟨⟨g.val.val, g.val.property.1⟩, g.property⟩)
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun g => g.val.val) h))

/-- Whether a reachable inner gate in `W` has syntactic arity `1`. -/
private def IsUnaryGateIn {W : Set (Vertex c)} : InnerGateIn c W → Prop
  | ⟨⟨g, _, _⟩, _⟩ => σ.Arity (c.program.lines g).op = 1

/-- Each unary gate in `W` has one slot, and each multiary gate in `W` has at most `r` slots. -/
private theorem card_slot_le_unary_add_multiary {r : ℕ} (hfan : c.FanInAtMost r)
    (W : Set (Vertex c)) :
    Nat.card {t : Slot c // owner (.inl t) ∈ W} ≤
      Nat.card {g : InnerGateIn c W // IsUnaryGateIn g} +
        r * Nat.card {g : InnerGateIn c W // ¬ IsUnaryGateIn g} := by
  classical
  let Q : {t : Slot c // owner (.inl t) ∈ W} → Prop := fun t => IsUnaryGateIn (slotGateIn t)
  rw [(Nat.card_congr (Equiv.sumCompl Q).symm).trans Nat.card_sum]
  refine Nat.add_le_add ?_ (card_slot_subtype_le hfan W fun g => ¬ IsUnaryGateIn g)
  refine Nat.card_le_card_of_injective (fun ⟨t, ht⟩ => ⟨slotGateIn t, ht⟩) ?_
  rintro ⟨⟨⟨⟨g, a⟩, _⟩, _⟩, h1⟩ ⟨⟨⟨⟨g', a'⟩, _⟩, _⟩, _⟩ h
  obtain rfl : g = g' := congrArg (fun x : {g // IsUnaryGateIn g} => x.val.val.val) h
  obtain rfl : a = a' := Fin.ext (by
    have := a.isLt
    have := a'.isLt
    dsimp [Q, IsUnaryGateIn, slotGateIn] at h1
    omega)
  rfl

private theorem card_multiaryGateIn_le (W : Set (Vertex c)) :
    Nat.card {g : InnerGateIn c W // ¬ IsUnaryGateIn g} ≤ c.multiarySize := by
  rw [Circuit.multiarySize, ← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective
    (fun ⟨⟨⟨g, _, hpos⟩, _⟩, hne1⟩ =>
      ⟨g, Program.mem_multiaryGates.mpr (by dsimp [IsUnaryGateIn] at hne1; omega)⟩) ?_
  rintro ⟨⟨⟨_, _, _⟩, _⟩, _⟩ ⟨⟨⟨_, _, _⟩, _⟩, _⟩ h
  cases Subtype.mk.inj h
  rfl

/-- **The count inside a closed set, charging only multiary gates.** For fan-in at most `r`, the
edges at a closed set of vertices `W` and the inputs read in `W` number at most `(r - 1) s` more
than the vertices of `W`, where `s` counts the multiary gates (`arity ≥ 2`); constant and unary
gates are free. -/
theorem ncard_touching_add_ncard_readIn_le_multiarySize {r : ℕ} (hfan : c.FanInAtMost r)
    {W : Set (Vertex c)} (hW : (graph c).edgeCut W = ∅) :
    ((graph c).touching W).ncard + ((network c I Acc).readIn W).ncard ≤
      W.ncard + (r - 1) * c.multiarySize := by
  classical
  have hP : Nat.card (InnerGateIn c W) =
      Nat.card {g : InnerGateIn c W // IsUnaryGateIn g} +
        Nat.card {g : InnerGateIn c W // ¬ IsUnaryGateIn g} :=
    (Nat.card_congr (Equiv.sumCompl IsUnaryGateIn).symm).trans Nat.card_sum
  have hE := ncard_touching_eq hW
  have hJ := card_junction_eq hW
  have hV := ncard_eq_add W
  have hslot := card_slot_le_unary_add_multiary hfan W
  have hsig := ncard_readIn_add_card_le I Acc W
  have hM := Nat.mul_le_mul_left (r - 1) (card_multiaryGateIn_le (c := c) W)
  have hr : r * Nat.card {g : InnerGateIn c W // ¬ IsUnaryGateIn g} ≤
      (r - 1) * Nat.card {g : InnerGateIn c W // ¬ IsUnaryGateIn g} +
        Nat.card {g : InnerGateIn c W // ¬ IsUnaryGateIn g} := by
    rcases r with _ | r <;> simp [add_mul]
  omega

/-- **The count inside a closed set.** For fan-in at most `r`, the edges at a closed set of
vertices `W` and the inputs read in `W` number at most `(r - 1) s` more than the vertices of `W`,
where `s` counts the inner gates. -/
theorem ncard_touching_add_ncard_readIn_le {r : ℕ} (hfan : c.FanInAtMost r)
    {W : Set (Vertex c)} (hW : (graph c).edgeCut W = ∅) :
    ((graph c).touching W).ncard + ((network c I Acc).readIn W).ncard ≤
      W.ncard + (r - 1) * c.innerSize :=
  (ncard_touching_add_ncard_readIn_le_multiarySize I Acc hfan hW).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ c.multiarySize_le_innerSize) _)

/-- For fan-in at most `r` and a closed set `W` with `|W| ≤ |E(W)| + 1`, the sum of
`|E(W)| + 1 - |W|` and the number of inputs read in `W` is at most `(r - 1) s + 1`, where
`s` counts the multiary gates. -/
theorem connectedRankOn_add_ncard_readIn_le_multiarySize {r : ℕ} (hfan : c.FanInAtMost r)
    {W : Set (Vertex c)} (hW : (graph c).edgeCut W = ∅)
    (hcard : W.ncard ≤ ((graph c).touching W).ncard + 1) :
    (graph c).connectedRankOn W + ((network c I Acc).readIn W).ncard ≤
      (r - 1) * c.multiarySize + 1 := by
  have := ncard_touching_add_ncard_readIn_le_multiarySize I Acc hfan hW
  unfold Multigraph.connectedRankOn
  omega

/-- For fan-in at most `r` and a closed set `W` with `|W| ≤ |E(W)| + 1`, the sum of
`connectedRankOn W` and the number of inputs read in `W` is at most `(r - 1) s + 1`, where
`s` counts the inner gates. In particular this bounds the cycle rank plus inputs read for
any single component. -/
theorem connectedRankOn_add_ncard_readIn_le {r : ℕ} (hfan : c.FanInAtMost r)
    {W : Set (Vertex c)} (hW : (graph c).edgeCut W = ∅)
    (hcard : W.ncard ≤ ((graph c).touching W).ncard + 1) :
    (graph c).connectedRankOn W + ((network c I Acc).readIn W).ncard ≤ (r - 1) * c.innerSize + 1 :=
  (connectedRankOn_add_ncard_readIn_le_multiarySize I Acc hfan hW hcard).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ c.multiarySize_le_innerSize) 1)

/-! ### Counting in the whole graph -/

/-- **The cycle rank, charging only multiary gates.** For fan-in at most `r`, if the graph is
connected (as it is for one output), its cycle rank and the number of inputs read by the network
add up to at most `(r - 1) s + 1`, where `s` counts the multiary gates (`arity ≥ 2`). -/
theorem cycleRank_add_ncard_read_le_multiarySize {r : ℕ} (hfan : c.FanInAtMost r)
    (hconn : (graph c).toSimpleGraph.Connected) :
    (graph c).cycleRank + (network c I Acc).read.ncard ≤ (r - 1) * c.multiarySize + 1 := by
  have h := ncard_touching_add_ncard_readIn_le_multiarySize I Acc hfan (graph c).edgeCut_univ
  have htouch : (graph c).touching univ = univ := eq_univ_of_forall fun _ => Or.inl (mem_univ _)
  rw [htouch, ncard_univ, ncard_univ] at h
  have hV := (graph c).card_le_card_add_one_of_connected hconn
  rw [(graph c).cycleRank_eq_card_add_one_sub hconn, Network.read]
  omega

/-- **The cycle rank.** For fan-in at most `r`, if the graph is connected (as it is for one
output), its cycle rank and the number of inputs read by the network add up to at most
`(r - 1) s + 1`, where `s` counts the inner gates. -/
theorem cycleRank_add_ncard_read_le {r : ℕ} (hfan : c.FanInAtMost r)
    (hconn : (graph c).toSimpleGraph.Connected) :
    (graph c).cycleRank + (network c I Acc).read.ncard ≤ (r - 1) * c.innerSize + 1 :=
  (cycleRank_add_ncard_read_le_multiarySize I Acc hfan hconn).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ c.multiarySize_le_innerSize) 1)

/-- Two edges serve each consumer. There are at most `r` consumers per inner gate, plus one
per output. -/
theorem card_edge_le {r : ℕ} (hfan : c.FanInAtMost r) :
    Nat.card (Edge c) ≤ 2 * (r * c.innerSize + m) := by
  rw [card_edge, card_consumer]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (card_slot_le_innerSize hfan) _)

/-- **The number of vertices** is at most `2 r s + 3 m` for fan-in at most `r`, where `s` counts
the inner gates and `m` the outputs. -/
theorem card_vertex_le {r : ℕ} (hfan : c.FanInAtMost r) :
    Nat.card (Vertex c) ≤ 2 * r * c.innerSize + 3 * m := by
  have hcons := card_consumer (c := c)
  have hslot := card_slot_le_innerSize hfan
  have := card_signal_le_card_consumer (c := c)
  rw [Nat.card_congr Vertex.equiv, Nat.card_sum, Nat.card_sum, Nat.card_congr (junctionEquiv c),
    Nat.card_fin, mul_assoc]
  omega

end Cslib.Circuits.Frontier.Compiler
