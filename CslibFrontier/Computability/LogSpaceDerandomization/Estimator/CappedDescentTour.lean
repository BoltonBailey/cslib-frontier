/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedDescent

/-!
# The capped move of the descent tour of a row

The descent of the final positions of a row (`cappedDescent`), with its starts at the ports below
the column cap `K` (`capDescent`), is a tour that meets the facts used by the search of its
predecessors (`Turing.CounterProgram.WithCalls.Tour.Hyp`): its numbers are bounded by the budget
of the root row. With the start test of the exposed ports of a row (`capAdmits`), the starts in
the tree of the end of the root row at `y` are the exposed ports `(x, i)` whose final position is
`y`, and their number is the count of `cappedPos`. So for a row of correction kind, the capped
move of the tour (`Turing.CounterProgram.WithCalls.Tour.capMove`) with cap `K` lands exactly at
`cappedPos`. By induction on the budget, the capped moves of the rows (`capLow`), each taking the
capped moves of the rows of smaller budget along its lines, are valid and are the positions read
by self-answering reads.

## Main definitions

* `capDescent`: the descent of the final positions with the starts below `K`.
* `capCut`, `capExposed`, `capAdmits`: the cut, the exposure test and the start test of
  `cappedPos`.
* `capLow`: the capped moves of the rows, by recursion on the budget.

## Main results

* `capDescent_budgeted`: the digits of the descent are paid by the budgets.
* `capDescent_valid`: the descent is valid on the cursors below `P`.
* `capDescent_hyp`: the tour of the descent meets `Tour.Hyp`.
* `mem_expTour_marks_iff`: the starts in the tree of the end at `y` are the exposed ports with
  final position `y`.
* `expTour_marks_length`: their number is the count of exposed ports of `cappedPos`.
* `capMove_up_iff_cappedPos`: the capped move of the tour of a row of correction kind is
  `cappedPos`.
* `capLow_spec`: the capped moves of the rows are valid, and the reads of the positions of rows
  of correction kind follow them.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Matrix Finset Cslib Cslib.RowCompression
open NormalizedMoments Cslib.LogSpaceDerandomization.FourthRootHierarchyParams
open Turing.CounterProgram.WithCalls

variable {P : ℕ} [Fact P.Prime]

section Tour

variable (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin : ℕ) (base : Move ℕ) (low : RowCallData concreteParams.m → Move ℕ)
  (M₀ tokens : ℕ) (admits : ℕ → ℕ → Bool) (K : ℕ)

/-- The descent of the final positions with its starts at the ports below `K`. -/
noncomputable def capDescent : PositionDescent (DescentRow P) ℕ :=
  { cappedDescent read p N ζBits ηBits c margin base low M₀ tokens admits with ports := K }

variable {read p N ζBits ηBits c margin base low M₀ tokens admits K}

/-- The starts do not change the steps of the descent. -/
private theorem capDescent_stepN (root : DescentRow P) (n : ℕ) (z : ℕ × PositionDescent.Node) :
    ((capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).tour root).stepN n z =
      ((cappedDescent read p N ζBits ηBits c margin base low M₀ tokens admits).tour root).stepN
        n z := by
  have hrow : (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).row root =
      (cappedDescent read p N ζBits ηBits c margin base low M₀ tokens admits).row root := by
    funext rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [PositionDescent.row, ih]
      rfl
  have hstep : (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).step root =
      (cappedDescent read p N ζBits ηBits c margin base low M₀ tokens admits).step root := by
    funext z
    obtain ⟨x, k⟩ := z
    cases k <;> simp only [PositionDescent.step, PositionDescent.close, PositionDescent.lineAt,
      hrow] <;> rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Tour.stepN, ih]
    exact congrArg _ hstep

/-- **The digits of the descent with its starts below `K` are paid by the budgets**, with the
factor `descentDigits p.walk N tokens` of `cappedDescent_budgeted`: the starts do not change the
rows, the records or the terms. -/
theorem capDescent_budgeted :
    (capDescent (P := P) read p N ζBits ηBits c margin base low M₀ tokens admits K).Budgeted
      DescentRow.budget DescentRow.slack (descentDigits p.walk N tokens) :=
  have h := cappedDescent_budgeted (P := P) (read := read) (p := p) (N := N) (ζBits := ζBits)
    (ηBits := ηBits) (c := c) (margin := margin)
    base low M₀ tokens admits
  ⟨h.child_le, h.record_le, h.walk_le, h.term_le, h.pop_le⟩

/-- The rows replayed from a root are bounded by its budget: their group counts, their numbers of
terms and the number of records. -/
private theorem capDescent_bounded (root : DescentRow P) :
    (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).Bounded root
      (groups root.budget) (descCount concreteParams.m p.walk N (root.budget + 1))
      root.budget := by
  have hB := capDescent_budgeted (P := P) (read := read) (p := p) (N := N) (ζBits := ζBits)
    (ηBits := ηBits) (c := c) (margin := margin) (base := base) (low := low) (M₀ := M₀)
    (tokens := tokens) (admits := admits) (K := K)
  have hle {rs : List PositionDescent.Record} {w : DescentRow P}
      (hw : (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).row root rs =
        some w) : rs.length + w.budget ≤ root.budget :=
    PositionDescent.length_add_budget_le (I := fun _ => True) (fun _ => trivial)
      (fun _ _ hl hc => lt_of_lt_of_le (Nat.lt_add_of_pos_right (DescentRow.slack_pos _ _))
        (hB.child_le hl hc)) trivial hw
  refine ⟨fun hw => ?_, fun hw => ?_, fun hw => ?_⟩
  · have := hle hw
    exact Nat.succ_le_succ (Nat.log_mono_right (by omega))
  · have := hle hw
    exact descCount_mono ((dyadicSlack_groups_le _ _).trans (by omega))
  · have := hle hw
    omega

/-- The descent with its starts below `K` is valid on the cursors below `P`: the starts do not
change the routes, the lines or the start test. -/
theorem capDescent_valid (hbaseV : base.Valid tokens (· < P))
    (hlowV : ∀ R, (low R).Valid tokens (· < P)) (hN : N ≤ tokens)
    (hadm : ∀ x i, admits x i = true → i < compatibleCapacity concreteParams.K 1 0)
    (root : DescentRow P) :
    (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K).Valid root
      (· < P) :=
  have h := cappedDescent_valid (read := read) (p := p) (N := N) (ζBits := ζBits)
    (ηBits := ηBits) (c := c) (margin := margin)
    base low M₀ tokens admits hbaseV hlowV hN hadm root
  ⟨h.route_back, h.route_inl, h.route_inr, h.down_up, h.child_up, h.postBack_post, h.admits,
    h.cursor_up, h.cursor_post⟩

/-- **The tour of the descent meets the facts used by the search of its predecessors**, with
cursors below `P`, starts at the ports below `K` and the end of the root row as the sink. -/
theorem capDescent_hyp (hbaseV : base.Valid tokens (· < P))
    (hlowV : ∀ R, (low R).Valid tokens (· < P)) (hN : N ≤ tokens)
    (hadm : ∀ x i, admits x i = true → i < compatibleCapacity concreteParams.K 1 0)
    (root : DescentRow P) :
    let D := capDescent read p N ζBits ηBits c margin base low M₀ tokens admits K
    (D.tour root).Hyp (D.Legal root (· < P)) (· < P) .start (.done []) PositionDescent.port K 5
      (D.height (groups root.budget) (descCount concreteParams.m p.walk N (root.budget + 1))
        root.budget) :=
  PositionDescent.hyp (capDescent_valid hbaseV hlowV hN hadm root) (capDescent_bounded root)

end Tour

section Exposure

variable (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin precision : ℕ)

open Classical in
/-- The cut of `cappedPos`: the final position of a port of a row, at a source in the mask and a
port below the capacity of the first group. -/
noncomputable def capCut (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3)
    (x : ZMod P) (i : Fin N) : Option (ZMod P) :=
  if τ.frame.X (copyBase P concreteParams) σ x ∧
      i.val < compatibleCapacity concreteParams.K 1 0 then
    encodedPos read p N ζBits ηBits c margin τ M σ x i.val
  else none

/-- The exposure test of `cappedPos`, with the entry and rank approximations computed from the
reads. -/
def capExposed (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3) (x y : ZMod P) :
    Prop :=
  PortSystem.Exposed τ σ (encodedEntry read p N ζBits ηBits c margin precision τ M σ)
    (encodedRank read p N ζBits ηBits c margin precision τ M σ) x y

open Classical in
/-- The start test of the exposed ports of a row: the port is below `N`, and its cut is defined
and exposed. -/
noncomputable def capAdmits (r : DescentRow P) (x i : ℕ) : Bool :=
  decide (∃ hi : i < N, ∃ y, capCut read p N ζBits ηBits c margin r.task r.budget r.env x
    ⟨i, hi⟩ = some y ∧ capExposed read p N ζBits ηBits c margin precision r.task r.budget r.env x y)

open Classical in
/-- `cappedPos` cuts the final positions, and for a row of correction kind keeps the exposed ports
into columns with at most `K` exposed ports. -/
private theorem cappedPos_eq (K : ℕ) (τ : RowTask P concreteParams) (M : ℕ) (σ : Environment P 3)
    (x : ZMod P) (i : Fin N) :
    cappedPos read p N ζBits ηBits c margin precision K τ M σ x i =
      if τ.kind.isCorrection = true then
        (capCut read p N ζBits ηBits c margin τ M σ x i).filter fun y =>
          decide (capExposed read p N ζBits ηBits c margin precision τ M σ x y ∧
            #{q : ZMod P × Fin N | capCut read p N ζBits ηBits c margin τ M σ q.1 q.2 = some y ∧
              capExposed read p N ζBits ηBits c margin precision τ M σ q.1 y} ≤ K)
      else capCut read p N ζBits ηBits c margin τ M σ x i :=
  rfl

end Exposure

section Marks

variable {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
  {N ζBits ηBits c margin precision K : ℕ} {base : Move ℕ}
  {low : RowCallData concreteParams.m → Move ℕ} {M₀ tokens : ℕ}
  (hfix : ∀ q, read.position q = cappedPositionRead P read p N ζBits ηBits c margin precision K q)
  (hbase : ∀ x q, read.basePort x q = (base.up q x).map Prod.snd)
  (hlow : ∀ r : RowCallData concreteParams.m, r.clock < M₀ → r.task.kind.isCorrection = true →
    ∀ x < P, read.position r x = ((low r).up r.port x).map Prod.snd)
  (hbaseV : base.Valid tokens (· < P)) (hlowV : ∀ R, (low R).Valid tokens (· < P))
  (hN : N ≤ tokens)

/-- The descent of the exposed ports of the row `root` with the starts below `K`. -/
noncomputable abbrev expDescent (root : DescentRow P) : PositionDescent (DescentRow P) ℕ :=
  capDescent read p N ζBits ηBits c margin base low M₀ tokens
    (capAdmits read p N ζBits ηBits c margin precision root) K

/-- The start test admits only ports of the first group. -/
theorem capAdmits_lt {root : DescentRow P} {x i : ℕ}
    (h : capAdmits read p N ζBits ηBits c margin precision root x i = true) :
    i < compatibleCapacity concreteParams.K 1 0 := by
  simp only [capAdmits, decide_eq_true_eq] at h
  obtain ⟨hi, y, hy, -⟩ := h
  unfold capCut at hy
  split_ifs at hy with hc
  exact hc.2

include hfix hbase hlow hbaseV hN in
/-- The run from a start reaches the end of the root row at `y` exactly when the start test
admits it and `y` is its final position. -/
theorem expDescent_reaches_iff {root : DescentRow P} (hroot : root.budget ≤ M₀)
    {x y i : ℕ} :
    (∃ n, ((expDescent (precision := precision) (K := K) (read := read) (p := p) (N := N)
        (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base) (low := low)
        (M₀ := M₀) (tokens := tokens) root).tour root).stepN n (x, .start i) =
          some (y, .done [])) ↔
      capAdmits read p N ζBits ηBits c margin precision root x i = true ∧ x < P ∧
        (encodedPos read p N ζBits ηBits c margin root.task root.budget root.env x i).map
          ZMod.val = some y := by
  simp only [expDescent, capDescent_stepN]
  exact cappedDescent_reaches_iff tokens (capAdmits read p N ζBits ηBits c margin precision root)
    hfix hbase hlow hbaseV hN hroot

/-- The tour of the exposed ports of the row `root`. -/
noncomputable abbrev expTour (root : DescentRow P) : Tour ℕ PositionDescent.Node :=
  (expDescent (precision := precision) (K := K) (read := read) (p := p) (N := N)
    (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base) (low := low)
    (M₀ := M₀) (tokens := tokens) root).tour root

/-- The height bound of the tour of the exposed ports of the row `root`. -/
noncomputable abbrev expHeight (root : DescentRow P) : ℕ :=
  (expDescent (precision := precision) (K := K) (read := read) (p := p) (N := N)
    (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base) (low := low)
    (M₀ := M₀) (tokens := tokens) root).height (groups root.budget)
    (descCount concreteParams.m p.walk N (root.budget + 1)) root.budget

include hbaseV hlowV hN in
/-- The tour of the exposed ports of a row meets `Tour.Hyp`. -/
theorem expTour_hyp (root : DescentRow P) :
    (expTour (precision := precision) (K := K) (read := read) (p := p) (N := N)
      (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base) (low := low)
      (M₀ := M₀) (tokens := tokens) root).Hyp
      ((expDescent (precision := precision) (K := K) (read := read) (p := p) (N := N)
        (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base) (low := low)
        (M₀ := M₀) (tokens := tokens) root).Legal root (· < P)) (· < P) .start (.done [])
      PositionDescent.port K 5
      (expHeight (precision := precision) (K := K) (read := read) (p := p) (N := N)
        (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base) (low := low)
        (M₀ := M₀) (tokens := tokens) root) :=
  capDescent_hyp hbaseV hlowV hN (fun _ _ => capAdmits_lt) root

/-- A defined cut is at a port of the first group and is the final position. -/
private theorem capCut_eq_some {τ : RowTask P concreteParams} {M : ℕ} {σ : Environment P 3}
    {x y : ZMod P} {i : Fin N}
    (h : capCut read p N ζBits ηBits c margin τ M σ x i = some y) :
    i.val < compatibleCapacity concreteParams.K 1 0 ∧
      encodedPos read p N ζBits ηBits c margin τ M σ x i.val = some y := by
  unfold capCut at h
  split_ifs at h with hc
  exact ⟨hc.2, h⟩

include hfix hbase hlow hbaseV hlowV hN in
/-- **The starts in the tree of the end at `y` are the exposed ports with final position `y`.** -/
theorem mem_expTour_marks_iff {root : DescentRow P} (hroot : root.budget ≤ M₀)
    (hK : compatibleCapacity concreteParams.K 1 0 ≤ K) {y : ZMod P}
    {z : ℕ × PositionDescent.Node} :
    z ∈ (expTour (precision := precision) (K := K) (read := read) (p := p) (N := N)
      (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base) (low := low)
      (M₀ := M₀) (tokens := tokens) root).marks true
      (expHeight (precision := precision) (K := K) (read := read) (p := p) (N := N)
        (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base) (low := low)
        (M₀ := M₀) (tokens := tokens) root) (y.val, .done []) ↔
      ∃ (x : ZMod P) (i : Fin N), z = (x.val, .start i.val) ∧
        capCut read p N ζBits ηBits c margin root.task root.budget root.env x i = some y ∧
        capExposed read p N ζBits ηBits c margin precision root.task root.budget root.env x y := by
  have hH := expTour_hyp (precision := precision) (K := K) (read := read) (p := p)
    (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (M₀ := M₀) hbaseV hlowV hN root
  have hy : y.val < P := ZMod.val_lt y
  constructor
  · intro hm
    obtain ⟨hmark, hL, n, -, hn⟩ := hH.sound.mem_marks (hH.sink_legal hy) hm
    obtain ⟨x, k⟩ := z
    cases k with
    | start i =>
      obtain ⟨ha, hx, hpos⟩ :=
        (expDescent_reaches_iff hfix hbase hlow hbaseV hN hroot).mp ⟨n, hn⟩
      simp only [capAdmits, decide_eq_true_eq] at ha
      obtain ⟨hi, y', hcut, hexp⟩ := ha
      rw [(capCut_eq_some hcut).2, Option.map_some, Option.some.injEq] at hpos
      obtain rfl : y' = y := ZMod.val_injective P hpos
      refine ⟨(x : ZMod P), ⟨i, hi⟩, ?_, hcut, hexp⟩
      rw [ZMod.val_natCast_of_lt hx]
    | _ => cases hmark
  · rintro ⟨x, i, rfl, hcut, hexp⟩
    have hi := (capCut_eq_some hcut).1
    have hx : x.val < P := ZMod.val_lt x
    have ha : capAdmits read p N ζBits ηBits c margin precision root x.val i.val = true := by
      simp only [capAdmits, decide_eq_true_eq, ZMod.natCast_zmod_val]
      exact ⟨i.isLt, y, hcut, hexp⟩
    obtain ⟨n, hn⟩ := (expDescent_reaches_iff hfix hbase hlow hbaseV hN hroot).mpr
      ⟨ha, hx, by rw [ZMod.natCast_zmod_val, (capCut_eq_some hcut).2]; rfl⟩
    exact hH.sound.mem_marks_of_stepN true (hH.start_legal hx (by omega)) rfl hn
      (hH.below (hH.sink_legal hy) (hH.sink_step hy))

open Classical in
include hfix hbase hlow hbaseV hlowV hN in
/-- **The number of starts in the tree of the end at `y` is the count of exposed ports of
`cappedPos`.** -/
theorem expTour_marks_length {root : DescentRow P} (hroot : root.budget ≤ M₀)
    (hK : compatibleCapacity concreteParams.K 1 0 ≤ K) (y : ZMod P) :
    ((expTour (precision := precision) (K := K) (read := read) (p := p) (N := N)
      (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base) (low := low)
      (M₀ := M₀) (tokens := tokens) root).marks true
      (expHeight (precision := precision) (K := K) (read := read) (p := p) (N := N)
        (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base) (low := low)
        (M₀ := M₀) (tokens := tokens) root) (y.val, .done [])).length =
      #{q : ZMod P × Fin N |
        capCut read p N ζBits ηBits c margin root.task root.budget root.env q.1 q.2 = some y ∧
          capExposed read p N ζBits ηBits c margin precision root.task root.budget root.env
            q.1 y} := by
  have hH := expTour_hyp (precision := precision) (K := K) (read := read) (p := p)
    (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (M₀ := M₀) hbaseV hlowV hN root
  have hy : y.val < P := ZMod.val_lt y
  have hnd := hH.sound.nodup_marks true (hH.sink_legal hy) (hH.below (hH.sink_legal hy)
    (hH.sink_step hy))
  let f : ZMod P × Fin N ↪ ℕ × PositionDescent.Node :=
    ⟨fun q => (q.1.val, .start q.2.val), fun q q' h => by
      simp only [Prod.mk.injEq, PositionDescent.Node.start.injEq] at h
      exact Prod.ext (ZMod.val_injective P h.1) (Fin.ext h.2)⟩
  rw [← List.toFinset_card_of_nodup hnd, ← card_map f]
  congr 1
  ext z
  rw [List.mem_toFinset, mem_expTour_marks_iff hfix hbase hlow hbaseV hlowV hN hroot hK]
  simp only [mem_map, mem_filter, mem_univ, true_and, f, Prod.exists]
  constructor
  · rintro ⟨x, i, rfl, h⟩
    exact ⟨x, i, h, rfl⟩
  · rintro ⟨x, i, h, rfl⟩
    exact ⟨x, i, rfl, h⟩

open Classical in
include hfix hbase hlow hbaseV hlowV hN in
/-- **The capped move of the tour of a row of correction kind is `cappedPos`**: the port `i`
moves the source `x` to `y` with some token exactly when `cappedPos` of the row is `y`. -/
theorem capMove_up_iff_cappedPos {root : DescentRow P} (hroot : root.budget ≤ M₀)
    (hK : compatibleCapacity concreteParams.K 1 0 ≤ K)
    (hcorr : root.task.kind.isCorrection = true) {x y : ZMod P} {i : Fin N} :
    (∃ q, ((expTour (precision := precision) (K := K) (read := read) (p := p) (N := N)
      (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base) (low := low)
      (M₀ := M₀) (tokens := tokens) root).capMove
      (expHeight (precision := precision) (K := K) (read := read) (p := p) (N := N)
        (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base) (low := low)
        (M₀ := M₀) (tokens := tokens) root) K .start (.done [])).up i.val x.val =
          some (q, y.val)) ↔
      cappedPos read p N ζBits ηBits c margin precision K root.task root.budget root.env x i =
        some y := by
  have hH := expTour_hyp (precision := precision) (K := K) (read := read) (p := p)
    (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (M₀ := M₀) hbaseV hlowV hN root
  have hmem := fun {z} => mem_expTour_marks_iff (z := z) (y := y) hfix hbase hlow hbaseV hlowV hN
    hroot hK
  have hlen := expTour_marks_length hfix hbase hlow hbaseV hlowV hN hroot hK y
  rw [cappedPos_eq]
  simp only [hcorr, ↓reduceIte, Option.filter_eq_some_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨q, hu⟩
    simp only [Tour.capMove] at hu
    split at hu
    · next hex =>
      have hs := hex.choose_spec
      rw [Option.some_injective _ hu] at hs
      obtain ⟨-, -, -, u, v, hl, -, hK'⟩ := hs
      obtain ⟨x', i', he, hcut, hexp⟩ := hmem.mp (hl ▸ List.mem_append_right u List.mem_cons_self)
      simp only [Prod.mk.injEq, PositionDescent.Node.start.injEq] at he
      obtain rfl : x' = x := ZMod.val_injective P he.1.symm
      obtain rfl : i' = i := Fin.ext he.2.symm
      refine ⟨hcut, hexp, ?_⟩
      rw [← hlen, hl]
      simp only [List.length_append, List.length_cons]
      omega
    · cases hu
  · rintro ⟨hcut, hexp, hcount⟩
    have hm := hmem.mpr ⟨x, i, rfl, hcut, hexp⟩
    obtain ⟨u, v, hl⟩ := List.append_of_mem hm
    obtain ⟨-, -, n, -, hn⟩ := hH.sound.mem_marks (hH.sink_legal (ZMod.val_lt y)) hm
    refine ⟨v.length, Tour.capMove_up_of hH (ZMod.val_lt x)
      (lt_of_lt_of_le (capCut_eq_some hcut).1 hK)
      ⟨⟨n, hn⟩, hH.sink_step (ZMod.val_lt y), hH.sink_final, u, v, hl, rfl, ?_⟩⟩
    have := hl ▸ hlen
    simp only [List.length_append, List.length_cons] at this
    omega

/-- A step of the capped move of the tour of the exposed ports of a row is along an admitted port,
and is a run from the walk at that port to the end of the root row. -/
private theorem expTour_capMove_up {root : DescentRow P} {p' x q y : ℕ}
    (hu : ((expTour (precision := precision) (K := K) (read := read) (p := p) (N := N)
      (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base) (low := low)
      (M₀ := M₀) (tokens := tokens) root).capMove
      (expHeight (precision := precision) (K := K) (read := read) (p := p) (N := N)
        (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base) (low := low)
        (M₀ := M₀) (tokens := tokens) root) K .start (.done [])).up p' x = some (q, y)) :
    capAdmits read p N ζBits ηBits c margin precision root x p' = true ∧
      (∃ m, (expTour (precision := precision) (K := K) (read := read) (p := p) (N := N)
        (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base) (low := low)
        (M₀ := M₀) (tokens := tokens) root).stepN m
        (x, .walk [] 0 p') = some (y, .done [])) ∧
      (expTour (precision := precision) (K := K) (read := read) (p := p) (N := N)
        (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base) (low := low)
        (M₀ := M₀) (tokens := tokens) root).Up
        (expHeight (precision := precision) (K := K) (read := read) (p := p) (N := N)
          (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base) (low := low)
          (M₀ := M₀) (tokens := tokens) root) K
        (x, .start p') (y, .done []) q := by
  simp only [Tour.capMove] at hu
  split at hu
  · next hex =>
    have hs := hex.choose_spec
    rw [Option.some_injective _ hu] at hs
    obtain ⟨n, hn⟩ := hs.1
    cases n with
    | zero => cases hn
    | succ m =>
      rw [Tour.stepN_succ'] at hn
      simp only [PositionDescent.tour, PositionDescent.step] at hn
      split_ifs at hn with ha
      · exact ⟨ha, ⟨m, hn⟩, hs⟩
      · cases hn
  · cases hu

include hbaseV hlowV hN in
/-- **The capped move of the tour of a row is valid** for every token bound above `K`: its steps
use only the ports and tokens below `K`. -/
theorem expTour_capMove_valid {root : DescentRow P} {K' : ℕ} (hK' : K ≤ K') :
    ((expTour (precision := precision) (K := K) (read := read) (p := p) (N := N)
      (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base) (low := low)
      (M₀ := M₀) (tokens := tokens) root).capMove
      (expHeight (precision := precision) (K := K) (read := read) (p := p) (N := N)
        (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base) (low := low)
        (M₀ := M₀) (tokens := tokens) root) K .start (.done [])).Valid K' (· < P) := by
  have hH := expTour_hyp (precision := precision) (K := K) (read := read) (p := p)
    (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (M₀ := M₀) hbaseV hlowV hN root
  have hv := Tour.capMove_valid hH
  refine ⟨fun {p' q x y} _ hx hu => ?_, fun {p' q x y} _ hy hd => ?_⟩
  · obtain ⟨ha, ⟨m, hm⟩, -, -, -, u, v, hl, -, -⟩ := expTour_capMove_up hu
    have hy : y < P := (hH.sound.legal_stepN (⟨hx, trivial, root, rfl,
      Nat.succ_pos _,
      (DescentRow.cap_group_zero root ▸ capAdmits_lt ha : p' < root.cap (root.group 0))⟩ :
        (expDescent (precision := precision) (K := K) (read := read) (p := p) (N := N)
          (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base)
          (low := low) (M₀ := M₀) (tokens := tokens) root).Legal root (· < P)
            (x, .walk [] 0 p')) hm).1
    have hmem := List.mem_append_right u
      (List.mem_cons_self (a := ((x, .start p') : ℕ × PositionDescent.Node)) (l := v))
    rw [← hl] at hmem
    obtain ⟨-, hL, -⟩ := hH.sound.mem_marks (hH.sink_legal hy) hmem
    obtain ⟨hq, hy, hd⟩ := hv.up_eq hL.2 hx hu
    exact ⟨lt_of_lt_of_le hq hK', hy, hd⟩
  · have hd' := hd
    simp only [Tour.capMove] at hd'
    split at hd'
    · next hex =>
      obtain ⟨-, u, v, -, hv', hK⟩ := hex.choose_spec
      obtain ⟨hp, hx, hu⟩ := hv.down_eq (by omega) hy hd
      exact ⟨lt_of_lt_of_le hp hK', hx, hu⟩
    · cases hd'

end Marks

section Recursion

/-- The move without steps. -/
def stuckMove : Move ℕ := ⟨fun _ _ => none, fun _ _ => none⟩

/-- The move without steps is valid. -/
theorem stuckMove_valid (K : ℕ) (Q : ℕ → Prop) : stuckMove.Valid K Q :=
  ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩

variable (read : DescriptorRead concreteParams.m) (p : EstimatorParams)
  (N ζBits ηBits c margin precision K : ℕ) (base : Move ℕ) (tokens : ℕ)

/-- **The capped moves of the rows**, by recursion on the budget: the capped move of the tour of
the exposed ports of a row, whose lines take the capped moves of the rows of smaller budget. -/
noncomputable def capLow (R : RowCallData concreteParams.m) : Move ℕ :=
  if h : R.task.frame.source ≠ R.task.frame.terminal ∧ R.task.frame.a ≤ R.task.frame.t then
    let low (R' : RowCallData concreteParams.m) : Move ℕ :=
      if R'.clock < R.clock then capLow R' else stuckMove
    let root : DescentRow P := ⟨R.task.toTask h.1 h.2, R.clock, toEnv P R.environment⟩
    (expTour (precision := precision) (K := K) (read := read) (p := p) (N := N)
      (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base) (low := low)
      (M₀ := R.clock) (tokens := tokens) root).capMove
      (expHeight (precision := precision) (K := K) (read := read) (p := p) (N := N)
        (ζBits := ζBits) (ηBits := ηBits) (c := c) (margin := margin) (base := base) (low := low)
        (M₀ := R.clock) (tokens := tokens) root) K .start (.done [])
  else stuckMove
termination_by R.clock

variable {read p N ζBits ηBits c margin precision K base tokens}

/-- **The capped moves of the rows are valid and are the positions read**: by induction on the
budget, the capped move of a row is valid on cursors below `P`, and for a row of correction kind
the reads of its positions follow it. -/
theorem capLow_spec
    (hfix : ∀ q, read.position q = cappedPositionRead P read p N ζBits ηBits c margin precision K q)
    (hbase : ∀ x q, read.basePort x q = (base.up q x).map Prod.snd)
    (hbaseV : base.Valid tokens (· < P)) (hN : N ≤ tokens)
    (hK : compatibleCapacity concreteParams.K 1 0 ≤ K) (hKt : K ≤ tokens)
    (R : RowCallData concreteParams.m) :
      (capLow (P := P) read p N ζBits ηBits c margin precision K base tokens R).Valid tokens
        (· < P) ∧
      (R.task.kind.isCorrection = true → ∀ x < P, read.position R x =
        ((capLow (P := P) read p N ζBits ηBits c margin precision K base tokens R).up R.port
          x).map Prod.snd) := by
  induction hR : R.clock using Nat.strong_induction_on generalizing R with
  | _ M ih =>
  set low : RowCallData concreteParams.m → Move ℕ := fun R' =>
    if R'.clock < R.clock then
      capLow (P := P) read p N ζBits ηBits c margin precision K base tokens R'
    else stuckMove with hlowdef
  have hlowV : ∀ R', (low R').Valid tokens (· < P) := by
    intro R'
    simp only [hlowdef]
    split_ifs with h'
    · exact (ih R'.clock (hR ▸ h') R' rfl).1
    · exact stuckMove_valid _ _
  have hlow : ∀ r : RowCallData concreteParams.m, r.clock < R.clock →
      r.task.kind.isCorrection = true →
        ∀ x < P, read.position r x = ((low r).up r.port x).map Prod.snd := by
    intro r hr hc x hx
    simp only [hlowdef, hr, ↓reduceIte]
    exact (ih r.clock (hR ▸ hr) r rfl).2 hc x hx
  rw [capLow]
  by_cases hf : R.task.frame.source ≠ R.task.frame.terminal ∧ R.task.frame.a ≤ R.task.frame.t
  · simp only [hf, ne_eq, not_false_eq_true, and_self, dite_true]
    set root : DescentRow P := ⟨R.task.toTask hf.1 hf.2, R.clock, toEnv P R.environment⟩
    have hroot : root.budget ≤ R.clock := le_rfl
    have hv := expTour_capMove_valid (read := read) (p := p) (ζBits := ζBits) (ηBits := ηBits)
      (c := c) (margin := margin) (precision := precision) (M₀ := R.clock) (root := root) hbaseV
      hlowV hN hKt
    refine ⟨hv, fun hc x hx => ?_⟩
    have hcorr : root.task.kind.isCorrection = true := hc
    rw [hfix, cappedPositionRead]
    by_cases hport : R.port < N
    · rw [dite_eq_left_of_eq_true (eq_true ⟨hf.1, hf.2, hport⟩)]
      have hiff := fun y => capMove_up_iff_cappedPos (x := (x : ZMod P)) (y := y)
        (i := ⟨R.port, hport⟩) hfix hbase hlow hbaseV hlowV hN hroot hK hcorr
      simp only [ZMod.val_natCast_of_lt hx] at hiff
      rcases hcp : cappedPos read p N ζBits ηBits c margin precision K root.task root.budget
        root.env (x : ZMod P) ⟨R.port, hport⟩ with _ | y
      · rcases hu : (Tour.capMove _ _ K _ _).up R.port x with _ | ⟨q, y'⟩
        · rfl
        · have hy' : y' < P := (hv.up_eq (lt_of_lt_of_le hport hN) hx hu).2.1
          have := (hiff (y' : ZMod P)).mp ⟨q, by rw [ZMod.val_natCast_of_lt hy']; exact hu⟩
          rw [hcp] at this
          cases this
      · obtain ⟨q, hq⟩ := (hiff y).mpr hcp
        rw [hq]
        rfl
    · rw [dite_eq_right_of_eq_false (eq_false (fun h => hport h.2.2))]
      rcases hu : (Tour.capMove _ _ K _ _).up R.port x with _ | ⟨q, y'⟩
      · rfl
      · have ha := (expTour_capMove_up hu).1
        simp only [capAdmits, decide_eq_true_eq] at ha
        exact absurd ha.1 hport
  · simp only [hf, dite_false]
    refine ⟨stuckMove_valid _ _, fun _ x _ => ?_⟩
    rw [hfix, cappedPositionRead, dite_eq_right_of_eq_false (eq_false (fun h => hf ⟨h.1, h.2.1⟩))]
    rfl

end Recursion

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
