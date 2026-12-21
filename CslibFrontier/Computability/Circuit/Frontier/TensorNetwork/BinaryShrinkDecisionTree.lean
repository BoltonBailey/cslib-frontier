/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMatchedWidths

/-!
# Branches of the shrinking tape decoder

A node retains a source placement even if its weighted family is empty. Each admitted
physical prefix selects a child network with its own decoder for the remaining rows.
`ShrinkDecisionTree.matches_write` certifies every branch against the physical tape,
including all selected payloads and the final network.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open BitString (zmodEquivFin)
open Geometry SixPartyLayout ShrinkVertexStep

/-- A certificate for reading a weighted history one physical prefix at a time. -/
inductive ShrinkDecisionTree {K : Type*} [CommSemiring K] (S : ShrinkGrid K) (port suffix : ℕ) :
    (js : List ℕ) → {n : ℕ} → (A : Level n (2 ^ js.headD port) (laneBits port suffix js)) →
    A.Network K → (I : Type) → (F : I → Level (beforeRefresh js n) (2 ^ port) (port + suffix)) →
    ((i : I) → (F i).Network K) → ((i : I) → ShrinkVertexHistory port suffix js A (F i)) →
    PayloadCodec (guessRows port suffix js n) I → Prop where
  | nil {n : ℕ} (A : Level n (2 ^ port) (port + suffix)) (N : A.Network K) :
      ShrinkDecisionTree S port suffix [] A N Unit (fun _ => A) (fun _ => N)
        (fun _ => .nil A) PayloadCodec.empty
  | cons {j n : ℕ} {js : List ℕ} {A : Level n (2 ^ j) (laneBits port suffix (j :: js))}
      {N : A.Network K} {I : Type}
      {B : I → Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
      {M : (i : I) → (B i).Network K} (place : (i : I) → ShrinkVertexStep A (B i))
      (idx : S.GuessIndex (bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j))) I)
      {B₀ : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
      (source : ShrinkVertexStep A B₀)
      (demands : ∀ t, idx.demand t = (relativeBundleOrder source.geometry).demandAt
        (source.inputNetwork N).width (source.motifAt t))
      (terms : ∀ i, ∃ term : (place i).geometry.PackedTerm ((place i).inputNetwork N)
          (place i).layout (2 ^ js.headD port) (cyclicTag (zmodEquivFin (tagBits (2 ^ j)))),
        M i = (place i).outputNumbering.network term.network ∧
          term.order = relativeBundleOrder (place i).geometry ∧
          (place i).layout = cheaperLayout term.width ∧
          ∃ grid : S.SelectedGridTerm ((place i).inputNetwork N) term, ∀ t,
            let m := (place i).motifAt t
            term.order.demandAt ((place i).inputNetwork N).width m = idx.demand t ∧
              ∀ e, ((grid.choice m).val e).val =
                (idx.rows i t).val (supplyOrder.symm e))
      {J : I → Type}
      {F : (i : I) → J i → Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j)))
        (2 ^ port) (port + suffix)}
      {H : (i : I) → (v : J i) → (F i v).Network K}
      {paths : (i : I) → (v : J i) → ShrinkVertexHistory port suffix js (B i) (F i v)}
      {codecs : (i : I) → PayloadCodec (guessRows port suffix js (n * 2 ^ tagBits (2 ^ j))) (J i)}
      (branches : ∀ i, ShrinkDecisionTree S port suffix js (B i) (M i) (J i)
        (F i) (H i) (paths i) (codecs i)) :
      ShrinkDecisionTree S port suffix (j :: js) A N (Sigma J) (fun v => F v.1 v.2)
        (fun v => H v.1 v.2) (fun v => .cons (place v.1) (paths v.1 v.2))
        ((PayloadCodec.ofIndex idx).append codecs)

namespace ShrinkDecisionTree

/-- After all levels have been consumed the empty suffix always decodes and leaves the
numbered network and its routing table intact. -/
theorem empty_output {K : Type*} [CommSemiring K] {S : ShrinkGrid K} {port suffix n : ℕ}
    {A : Level n (2 ^ port) (port + suffix)} {N : A.Network K} {I : Type}
    {F : I → Level n (2 ^ port) (port + suffix)} {H : (i : I) → (F i).Network K}
    {paths : (i : I) → ShrinkVertexHistory port suffix [] A (F i)} {codec : PayloadCodec 0 I}
    (tree : ShrinkDecisionTree S port suffix [] A N I F H paths codec) (t : PayloadTape 0) :
    (codec.read t).isSome ∧ ∀ i, (∀ e, (H i).width e = N.width e) ∧
      ∀ e, (F i).route e = A.route e := by
  cases tree with
  | nil => exact ⟨rfl, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩

/-- Writing a branch records the selected payload at each motif and continues at
the network produced by that very selection. -/
theorem matches_write {K : Type*} [CommSemiring K] {S : ShrinkGrid K} {port suffix n : ℕ}
    {js : List ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {N : A.Network K} {I : Type}
    {F : I → Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    {H : (i : I) → (F i).Network K}
    {paths : (i : I) → ShrinkVertexHistory port suffix js A (F i)}
    {codec : PayloadCodec (guessRows port suffix js n) I}
    (tree : ShrinkDecisionTree S port suffix js A N I F H paths codec) (i : I) :
    MatchesGuessTape S (paths i) N (H i) (codec.write i) := by
  induction tree with
  | nil => rfl
  | @cons j n js A N I B M place idx _ _ _ terms J F H paths codecs _ ih =>
    obtain ⟨i, t⟩ := i
    obtain ⟨term, same, ord, lay, grid, rows⟩ := terms i
    refine ⟨term, ord, lay, grid, ?_, ?_⟩
    · intro k e
      exact ((rows k).2 e).trans (congrFun (Fin.append_left
        ((PayloadCodec.ofIndex idx).write i) ((codecs i).write t) k).symm _)
    · change MatchesGuessTape S (paths i t) ((place i).outputNumbering.network term.network)
        (H i t) (Fin.append ((PayloadCodec.ofIndex idx).write i) ((codecs i).write t) ∘ _)
      rw [← same]
      exact (congrArg (MatchesGuessTape S (paths i t) (M i) (H i t))
        (funext fun k => Fin.append_right ..)).mpr (ih i t)

end ShrinkDecisionTree

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
