/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockEnergy
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySelectionDecoder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.CompressorEnergyPath
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftIterationTape
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WidthOnlyRefresh

/-!
# Weighted shrinking and refresh blocks for fixed widths, and their iteration

One block of a fixed `BlockTables` shrinks a numbered level and then refreshes its ports.
`weighted_block_widthOnly` composes the width-only shrinking history
`weighted_history_widthOnly` with the width-only port refresh
`Level.refresh_networks_widthOnly`. The input widths alone fix the summand index, the output
levels, the placements, the decoder of the two private tapes and the output widths. Every input
network with those widths expands over this same index, and each summand retains at most a
quarter of the input energy plus a multiple of the squared position count.

Since a block fixes its output widths before it sees any tensor, blocks can be iterated.
`exists_widthIteration_selects` chooses one plan for any number of blocks. Each history of the
plan carries the block decisions, the private words with their fixed-grid certificates and an
`EnergyPath` from the input energy to the terminal energy.

## Main definitions

* `SelectionDecoder.unit`: the decoder of the empty tape, for an iteration of no blocks.
* `BlockTables.portFieldFactor` and `BlockTables.fieldGrowth`: the factor bounding refreshed port
  widths, and the growth of widths plus one over one block.
* `BlockTables.BlockSelection`: the shrinking guesses and indexed refresh choice that produce one
  summand of a block, with `BlockTables.BlockSelection.words` and
  `BlockTables.BlockSelection.FollowsFixedGrid`.
* `BlockTables.BlockDecision`: the decision tree of a block, a shrinking decision tree followed by
  a raw refresh index at every branch.
* `BlockTables.VertexIteration.MatchesAnnotatedWords`: an iterated history consumes the given
  private words, with a fixed-grid certificate for every block when a given proposition holds.
  `BlockTables.VertexIteration.MatchesGridWords` and `BlockTables.VertexIteration.MatchesWords`
  are its instances with and without the certificates, and
  `BlockTables.VertexIteration.MatchesAnnotatedWords.matchesWords` forgets them.
* `BlockTables.IterationDecision`: the decision tree of an iteration.
* `BlockTables.WidthIteration` and `BlockTables.WidthIteration.Selects`: the data of an iterated
  expansion fixed by the input widths, and the statement that it expands every input network
  with these widths.

## Main results

* `BlockTables.weighted_block_widthOnly`: one block expands every network of given widths over a
  common index, with one quarter of the energy and an additive position charge.
* `BlockTables.IterationDecision.width_le`: widths plus one grow by at most
  `BlockTables.fieldGrowth` per block.
* `BlockTables.exists_widthIteration_selects`: any number of blocks can be planned from the input
  widths alone.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

/-- The single empty tape is the only accepted tape, and it decodes to the single index. -/
def SelectionDecoder.unit : SelectionDecoder Unit Unit :=
  ⟨id, some, fun _ _ => by simp⟩

end Cslib.Circuits.Frontier.ShrinkPacking

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

open RotationMap SixPartyLayout Finset Compressor

/-- Successive bounds on widths plus one compose by multiplying their growth factors. -/
private theorem succ_le_mul_mul {E : Type} {w : E → ℕ} {x W f g : ℕ}
    (hf : 0 < f) (first : ∀ e, w e + 1 ≤ f * (W + 1))
    (later : ∀ R, (∀ e, w e ≤ R) → x + 1 ≤ g * (R + 1)) :
    x + 1 ≤ g * f * (W + 1) := by
  obtain ⟨R, h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hf (Nat.succ_pos W)).ne'
  rw [Nat.mul_assoc, h]
  exact later R fun e => Nat.le_of_succ_le_succ ((first e).trans_eq h)

/-- A bound `(W + 1) * f` on a width gives the bound `(f + 1) * (W + 1)` on the width plus one. -/
private theorem succ_le_succ_mul {w W f : ℕ} (h : w ≤ (W + 1) * f) :
    w + 1 ≤ (f + 1) * (W + 1) := by
  rw [Nat.mul_comm, Nat.mul_succ]
  exact Nat.add_le_add h (Nat.succ_pos W)

section Growth

variable {K D : Type} [Fintype D] (B : BlockTables K D)

/-- The factor bounding every refreshed port width, including the external bundle, in units of
the incoming maximum width plus one. -/
def portFieldFactor : ℕ := max (2 ^ B.port) (B.power + univ.sup (fun z => (B.table z).bound))

/-- Amplification of the maximum width plus one over the shrinking steps and the refresh of
one block. -/
def fieldGrowth : ℕ := (B.portFieldFactor + 1) * (B.grid.fieldFactor + 1) ^ B.degrees.length

end Growth

section Plan

variable {K D : Type} [Fintype D] (B : BlockTables K D)

/-- The data of an iterated weighted expansion that is fixed by the input widths: the summand
index, the terminal level, the selected history and the terminal widths of every summand, and
the decoder of the private tapes. -/
structure WidthIteration (r t : ℕ) {n : ℕ}
    (L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)) where
  /-- The summand index. -/
  Index : Type
  /-- The summand index is finite. -/
  fintype : Fintype Index
  /-- The terminal level of each summand. -/
  final : Index → Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r
  /-- The selected graph and layout history of each summand. -/
  paths : (i : Index) → VertexIteration B r t L (final i)
  /-- The decoder of the private tapes of all visited blocks. -/
  decoder : SelectionDecoder (B.IterationTape r t n) Index
  /-- The terminal widths of each summand. -/
  finalWidth : Index → Arc (B.outputBases t n) (2 ^ B.degrees.headD B.port) r → ℕ

attribute [instance] WidthIteration.fintype

end Plan

variable {K D : Type} [CommSemiring K] [Fintype D] [DecidableEq D] (B : BlockTables K D)

/-- The raw shrinking guesses and the indexed refresh choice of one summand of a block. -/
structure BlockSelection (v : B.Valid) {n r : ℕ}
    {L : Level n (2 ^ B.degrees.headD B.port) (laneBits B.port r B.degrees)}
    {F : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) r}
    (place : BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L F)
    (N : L.Network K) (M : F.Network K) where
  /-- The network after shrinking, just before the refresh. -/
  middle : place.middle.Network K
  /-- The shrinking guesses. -/
  tape : PayloadTape (guessRows B.port r B.degrees n)
  /-- The guesses select the shrinking history that produces `middle`. -/
  matched : MatchesGuessTape B.grid place.shrinking N middle tape
  /-- The selected refresh term. -/
  term : (RefreshNumbering.plan place.middle middle).PortTerm (G := B.graph) (K := K)
  /-- The admitted indices of the refresh term. -/
  indexed : term.IndexedPayload (2 ^ B.degrees.headD B.port) B.resolution B.power B.portRate
    B.portCharge
  /-- The summand is the network of the selected refresh term. -/
  output : HEq M
    (RefreshNumbering.termNetwork place.middle middle v.portOrder v.loopless B.slots term)
  /-- Widths plus one grow by at most `fieldGrowth`. -/
  growth : ∀ W, (∀ a, N.width a ≤ W) → ∀ a, M.width a + 1 ≤ B.fieldGrowth * (W + 1)

/-- The shrinking guesses and the refresh indices of a selection, as the two private tapes of
the block. -/
def BlockSelection.words {v : B.Valid} {n r : ℕ}
    {L : Level n (2 ^ B.degrees.headD B.port) (laneBits B.port r B.degrees)}
    {F : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) r}
    {place : BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L F}
    {N : L.Network K} {M : F.Network K} (sel : B.BlockSelection v place N M) :
    B.SelectionTape n r :=
  (sel.tape, fun x e => ((sel.indexed.indices x).val e).val)

/-- The selected refresh term uses the fixed port tables, at the grid directions of the widths
before the refresh. -/
def BlockSelection.FollowsFixedGrid {v : B.Valid} {n r : ℕ}
    {L : Level n (2 ^ B.degrees.headD B.port) (laneBits B.port r B.degrees)}
    {F : Level (B.nextBases n) (2 ^ B.degrees.headD B.port) r}
    {place : BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L F}
    {N : L.Network K} {M : F.Network K} (sel : B.BlockSelection v place N M) : Prop :=
  let plan := RefreshNumbering.plan place.middle sel.middle
  ∃ dir : _ → RefreshTie (Fin (2 ^ B.port)) → Fin (B.resolution + 1),
    (∀ x a, (dir x a).val = WireEnergyGrid.direction (plan.blockWidth x a)
      (univ.sup (plan.blockWidth x)) B.resolution B.power) ∧
    sel.term.FollowsGrid B.slot₀ B.table dir

/-- The decision tree of a block: a shrinking decision tree, followed at each of its branches by
a raw refresh index whose rows are the indices of the selected refresh terms. -/
inductive BlockDecision (v : B.Valid) {n r : ℕ}
    {L : Level n (2 ^ B.degrees.headD B.port) (laneBits B.port r B.degrees)}
    (N : L.Network K) : (I : Type) →
    (F : I → Level (B.nextBases n) (2 ^ B.degrees.headD B.port) r) →
    ((i : I) → (F i).Network K) →
    ((i : I) → BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L (F i)) →
    SelectionDecoder (B.SelectionTape n r) I → Prop where
  /-- Pair the shrinking decoder with the refresh decoder of each branch. -/
  | pair {I : Type} {J : I → Type}
      {F : I → Level (beforeRefresh B.degrees n) (2 ^ B.port) (B.port + r)}
      {M : (i : I) → (F i).Network K}
      {paths : (i : I) → ShrinkVertexHistory B.port r B.degrees L (F i)}
      {codec : PayloadCodec (guessRows B.port r B.degrees n) I}
      (decision : ShrinkDecisionTree B.grid B.port r B.degrees L N I F M paths codec)
      (raw : ∀ i, (RefreshNumbering.plan (F i) (M i)).RawIndex B.table
        (2 ^ B.degrees.headD B.port) B.portRate B.portCharge (J i))
      {out : (i : I) → J i → ((F i).refresh B.graph v.portOrder v.loopless B.slots).Network K}
      (selected : (i : I) → J i →
        (RefreshNumbering.plan (F i) (M i)).PortTerm (G := B.graph) (K := K))
      (agrees : ∀ i k, out i k =
        RefreshNumbering.termNetwork (F i) (M i) v.portOrder v.loopless B.slots (selected i k))
      (indexed : ∀ i k, (selected i k).IndexedPayload (2 ^ B.degrees.headD B.port)
        B.resolution B.power B.portRate B.portCharge)
      (readback : ∀ i k x e, (((indexed i k).indices x).val e).val = ((raw i).rows k x).val e)
      (growth : ∀ W, (∀ e, N.width e ≤ W) → ∀ (a : Sigma J) e,
        (out a.1 a.2).width e + 1 ≤ B.fieldGrowth * (W + 1)) :
      BlockDecision v N (Sigma J) (fun a => (F a.1).refresh B.graph v.portOrder v.loopless B.slots)
        (fun a => out a.1 a.2) (fun a => ⟨F a.1, paths a.1, rfl⟩)
        (codec.pair fun i => SelectionDecoder.refresh (raw i))

variable {B} in
/-- Across a block decision, widths plus one grow by at most `fieldGrowth`. -/
theorem BlockDecision.width_le {v : B.Valid} {n r : ℕ}
    {L : Level n (2 ^ B.degrees.headD B.port) (laneBits B.port r B.degrees)} {N : L.Network K}
    {I : Type} {F : I → Level (B.nextBases n) (2 ^ B.degrees.headD B.port) r}
    {M : (i : I) → (F i).Network K}
    {placement : (i : I) →
      BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L (F i)}
    {decoder : SelectionDecoder (B.SelectionTape n r) I}
    (decision : B.BlockDecision v N I F M placement decoder) :
    ∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e + 1 ≤ B.fieldGrowth * (W + 1) := by
  cases decision with
  | pair _ _ _ _ _ _ growth => exact growth

/-- The block index, output levels, placements, decoder and output widths depend only on the
input widths `w`. Each network with those widths expands over this same index; each summand
retains at most a quarter of the input energy plus `charge` times the squared position count. -/
theorem weighted_block_widthOnly [Nontrivial K] (v : B.Valid) {n r : ℕ}
    (L : Level n (2 ^ B.degrees.headD B.port) (laneBits B.port r B.degrees))
    (w : Arc n (2 ^ B.degrees.headD B.port) (laneBits B.port r B.degrees) → ℕ) :
    let P := n * 2 ^ laneBits B.port r B.degrees
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.nextBases n) (2 ^ B.degrees.headD B.port) r)
      (placement : (i : I) →
        BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L (F i))
      (decoder : SelectionDecoder (B.SelectionTape n r) I)
      (cw : I → Arc (B.nextBases n) (2 ^ B.degrees.headD B.port) r → ℕ),
      Nonempty I ∧
      ∀ N : L.Network K, N.width = w →
      ∃ M : (i : I) → (F i).Network K,
        (∀ i, (M i).width = cw i) ∧
        B.BlockDecision v N I F M placement decoder ∧
        (∀ i, ∃ sel : B.BlockSelection v (placement i) N (M i),
          sel.words B = decoder.write i ∧ sel.FollowsFixedGrid B) ∧
        N.value = ∑ i, (M i).value ∧
        ∀ i, (M i).energy ≤ N.energy / 4 + B.charge * (P : ℝ) ^ 2 := by
  classical
  have tree := hasRoutingTree supplyOrder B.graph v.portOrder v.loopless B.slots B.degrees L
  obtain ⟨I, fi, F, histories, codec, cw, _, ⟨first⟩, spec⟩ :=
    weighted_history_widthOnly B.grid v.shrinking v.shrinkNonneg v.shrinkLt.le v.chargeNonneg
      B.degrees v.admissible L w tree
  choose m dec cw' positive later using fun i => (F i).refresh_networks_widthOnly (cw i) B.graph
    v.portOrder v.loopless B.slots B.slot₀ B.table v.refresh
  let next (i : I) := (F i).refresh B.graph v.portOrder v.loopless B.slots
  let history (i : I) : BlockVertexHistory B.graph v.portOrder v.loopless B.slots
      B.degrees L (next i) := ⟨F i, histories i, rfl⟩
  let decoder := codec.pair dec
  refine ⟨(i : I) × Fin (m i), inferInstance, fun k => next k.1, fun k => history k.1, decoder,
    fun k => cw' k.1 k.2, ⟨⟨first, ⟨0, positive first⟩⟩⟩, ?_⟩
  intro N hN
  obtain ⟨M, hM, decision, sum, _, _, energy⟩ := spec N hN
  choose out raw hraw hout eq _ en terms width using fun i => later i (M i) (hM i)
  choose selected agrees grid indexed readback using fun i k => terms i k
  have growth (W : ℕ) (hw : ∀ e, N.width e ≤ W) (k : (i : I) × Fin (m i)) (e) :
      (out k.1 k.2).width e + 1 ≤ B.fieldGrowth * (W + 1) := by
    unfold fieldGrowth
    exact succ_le_mul_mul (by positivity) ((decision.matches_write k.1).width_le hw)
      fun R hr => succ_le_succ_mul (width k.1 R hr k.2 e)
  have block : B.BlockDecision v N ((i : I) × Fin (m i)) (fun k => next k.1)
      (fun k => out k.1 k.2) (fun k => history k.1) decoder := by
    change B.BlockDecision v N _ _ _ _ (codec.pair dec)
    rw [← funext hraw]
    exact BlockDecision.pair decision raw selected agrees indexed readback growth
  refine ⟨fun k => out k.1 k.2, fun k => hout k.1 k.2, block, ?_, ?_, ?_⟩
  · rintro ⟨i, k⟩
    refine ⟨⟨M i, codec.write i, decision.matches_write i, selected i k, indexed i k,
      heq_of_eq (agrees i k), fun W hw => growth W hw ⟨i, k⟩⟩, Prod.ext rfl ?_,
      (raw i).direction, (raw i).direction_eq, grid i k⟩
    change _ = (dec i).write k
    rw [← hraw i]
    exact funext fun x => funext fun e => readback i k x e
  · apply sum.trans
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => eq i
  · rintro ⟨i, t⟩
    exact B.block_energy v.refreshNonneg v.quarter
      (by unfold WidthNetwork.energy; positivity) (energy i) (en i t)

/-- The private words of every block, each with a fixed-grid certificate when `requireGrid`
holds. -/
def VertexIteration.MatchesAnnotatedWords (requireGrid : Prop) (v : B.Valid) {r t n : ℕ}
    {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
    (history : VertexIteration B r t L F) : L.Network K → F.Network K → B.IterationTape r t n →
      Prop :=
  match history with
  | .nil _ => fun N M _ => N = M
  | .cons block rest => fun N M w => ∃ middle, ∃ sel : B.BlockSelection v block N middle,
    sel.words B = w.1 ∧ (requireGrid → sel.FollowsFixedGrid B) ∧
      rest.MatchesAnnotatedWords requireGrid v middle M w.2

/-- The private words of every block, each with a fixed-grid certificate. -/
abbrev VertexIteration.MatchesGridWords := VertexIteration.MatchesAnnotatedWords B True

/-- Every block of the iteration consumes the private words supplied at its visit. -/
abbrev VertexIteration.MatchesWords := VertexIteration.MatchesAnnotatedWords B False

/-- Annotated words are in particular words: the fixed-grid certificates can be forgotten. -/
theorem VertexIteration.MatchesAnnotatedWords.matchesWords {requireGrid : Prop}
    {v : B.Valid} {r t n : ℕ}
    {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
    {history : VertexIteration B r t L F} {N : L.Network K} {M : F.Network K}
    {w : B.IterationTape r t n} (h : history.MatchesAnnotatedWords B requireGrid v N M w) :
    history.MatchesWords B v N M w := by
  induction history with
  | nil => exact h
  | cons _ _ ih =>
    obtain ⟨middle, selection, words, _, tail⟩ := h
    exact ⟨middle, selection, words, False.elim, ih tail⟩

/-- The decision tree of an iteration: a block decision, followed at each of its branches by the
decision tree of the remaining blocks. -/
inductive IterationDecision (v : B.Valid) (r : ℕ) : (t : ℕ) → {n : ℕ} →
    (L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)) → L.Network K → (I : Type) →
    (F : I → Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r) →
    ((i : I) → (F i).Network K) → ((i : I) → VertexIteration B r t L (F i)) →
    SelectionDecoder (B.IterationTape r t n) I → Prop where
  /-- Without blocks the input network is the single summand. -/
  | nil {n : ℕ} (L : Level n (2 ^ B.degrees.headD B.port) r) (N : L.Network K) :
      IterationDecision v r 0 L N Unit (fun _ => L) (fun _ => N) (fun _ => .nil L)
        SelectionDecoder.unit
  /-- Decide the first block, then the remaining blocks at each of its summands. -/
  | cons {t n : ℕ} {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r (t + 1))}
      {N : L.Network K} {I : Type}
      {A : I → Level (B.nextBases n) (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
      {H : (i : I) → (A i).Network K}
      {block : (i : I) → BlockVertexHistory B.graph v.portOrder v.loopless B.slots
        B.degrees L (A i)}
      {first : SelectionDecoder (B.SelectionTape n (B.inputLanes r t)) I}
      (decision : B.BlockDecision v N I A H block first)
      {J : I → Type}
      {F : (i : I) → J i → Level (B.outputBases t (B.nextBases n))
        (2 ^ B.degrees.headD B.port) r}
      {M : (i : I) → (j : J i) → (F i j).Network K}
      {rest : (i : I) → (j : J i) → VertexIteration B r t (A i) (F i j)}
      {remaining : (i : I) → SelectionDecoder (B.IterationTape r t (B.nextBases n)) (J i)}
      (subtrees : ∀ i, IterationDecision v r t (A i) (H i) (J i) (F i) (M i)
        (rest i) (remaining i)) :
      IterationDecision v r (t + 1) L N (Sigma J) (fun k => F k.1 k.2) (fun k => M k.1 k.2)
        (fun k => .cons (block k.1) (rest k.1 k.2)) (first.pair remaining)

variable {B} in
/-- Across `t` blocks, widths plus one grow by at most `fieldGrowth ^ t`. -/
theorem IterationDecision.width_le {v : B.Valid} {r t n : ℕ}
    {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)} {N : L.Network K} {I : Type}
    {F : I → Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
    {M : (i : I) → (F i).Network K} {paths : (i : I) → VertexIteration B r t L (F i)}
    {decoder : SelectionDecoder (B.IterationTape r t n) I}
    (decision : B.IterationDecision v r t L N I F M paths decoder) :
    ∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e + 1 ≤ B.fieldGrowth ^ t * (W + 1) := by
  induction decision with
  | nil L N =>
    intro W hw _ e
    simpa only [pow_zero, Nat.one_mul] using Nat.add_le_add_right (hw e) 1
  | cons first _ ih =>
    rintro W hw ⟨i, j⟩ e
    rw [pow_succ]
    exact succ_le_mul_mul (by unfold fieldGrowth; positivity) (first.width_le W hw i)
      fun R hr => ih i R hr j e

variable {B} in
/-- The width-level data select the weighted expansion of every input network with the widths
`w`, with fixed-grid certificates for the private words of every summand. -/
structure WidthIteration.Selects (v : B.Valid) {r t n : ℕ}
    {L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
    (plan : B.WidthIteration r t L)
    (w : Arc n (2 ^ B.degrees.headD B.port) (B.inputLanes r t) → ℕ) : Prop where
  /-- Some summand exists. -/
  nonempty : Nonempty plan.Index
  /-- Every input network with the widths `w` expands through the same data. -/
  expand : ∀ N : L.Network K, N.width = w →
    ∃ M : (i : plan.Index) → (plan.final i).Network K,
      (∀ i, (M i).width = plan.finalWidth i) ∧
      B.IterationDecision v r t L N plan.Index plan.final M plan.paths plan.decoder ∧
      (∀ i, (plan.paths i).MatchesGridWords B v N (M i) (plan.decoder.write i)) ∧
      N.value = ∑ i, (M i).value ∧
      ∀ i, EnergyPath (divisor B.degrees) B.charge t (n * 2 ^ B.inputLanes r t : ℕ)
        N.energy (B.outputBases t n * 2 ^ r : ℕ) (M i).energy

/-- Choose one expansion plan for all networks with the given input widths. Iteration is
possible because a block fixes its output widths before it sees the input tensors. -/
theorem exists_widthIteration_selects [Nontrivial K] (v : B.Valid) (r t : ℕ) {n : ℕ}
    (L : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t))
    (w : Arc n (2 ^ B.degrees.headD B.port) (B.inputLanes r t) → ℕ) :
    ∃ plan : B.WidthIteration r t L, plan.Selects v w := by
  classical
  induction t generalizing n with
  | zero =>
    refine ⟨⟨Unit, inferInstance, fun _ => L, fun _ => .nil L, SelectionDecoder.unit,
      fun _ => w⟩, ⟨()⟩, fun N hN => ⟨fun _ => N, fun _ => hN, .nil L N, fun _ => rfl,
        (Fintype.sum_unique (fun _ : Unit => N.value)).symm, fun _ => .nil (Nat.cast_nonneg _)
          (by unfold WidthNetwork.energy; positivity)⟩⟩
  | succ t ih =>
    obtain ⟨J, fj, A, block, first, cw, ⟨origin⟩, spec⟩ := B.weighted_block_widthOnly v L w
    choose later selects using fun j => ih (A j) (cw j)
    let joined (k : (j : J) × (later j).Index) :=
      VertexIteration.cons (block k.1) ((later k.1).paths k.2)
    refine ⟨⟨(j : J) × (later j).Index, inferInstance, fun k => (later k.1).final k.2, joined,
      first.pair fun j => (later j).decoder, fun k => (later k.1).finalWidth k.2⟩,
      ⟨⟨origin, Classical.choice (selects origin).nonempty⟩⟩, ?_⟩
    intro N hN
    obtain ⟨H, hH, decision, choices, value, energy⟩ := spec N hN
    choose M hM decisions chosen vals paths using fun j => (selects j).expand (H j) (hH j)
    refine ⟨fun k => M k.1 k.2, fun k => hM k.1 k.2, .cons decision decisions, ?_, ?_, ?_⟩
    · rintro ⟨i, j⟩
      obtain ⟨sel, words, grid⟩ := choices i
      exact ⟨H i, sel, words, fun _ => grid, chosen i j⟩
    · apply value.trans
      rw [Fintype.sum_sigma]
      exact sum_congr rfl fun j _ => vals j
    · rintro ⟨j, k⟩
      have hd : (0 : ℝ) < divisor B.degrees := by exact_mod_cast divisor_pos B.degrees
      refine .cons (Nat.cast_nonneg _) (by unfold WidthNetwork.energy; positivity)
        ((le_div_iff₀ hd).2 ?_) (energy j) (paths j k)
      exact_mod_cast (B.positions_eq n (B.inputLanes r t)).symm.le

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
