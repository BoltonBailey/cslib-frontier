/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescentTour
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size

/-!
# Heights and sizes of the descent tour

The descent of a position (`PositionDescent`) moves forward through a fixed order of phases in
each row, and enters a child row only between choosing a term and closing it. When the rows
replayed from the root have a bounded number of group codes, bounded terms and a bounded number
of records, every forward step raises a numeric potential that is bounded on legal states. So
every legal state has a tree of predecessors of bounded height, and every forward run ends: the
descent meets all the facts that the search of its predecessors uses (`Tour.Hyp`).

The size of a node, in binary digits, is bounded by the budgets of the rows. If each row has a
budget that exceeds the budget of an entered child row by the slack of the group of the record,
and a record, a walk number, a term or a residual of a group costs at most `α` times the slack
of that group, then the records of a legal node cost at most `α` times the budget spent since
the root, and the node at most `α` times the slack of its own group more.

## Main definitions

* `PositionDescent.Bounded`: bounds on the group codes, terms and records of the replayed rows.
* `PositionDescent.height`: the bound on the heights of the trees of predecessors.
* `PositionDescent.Node.bits`: the binary digits of a node.
* `PositionDescent.Budgeted`: budgets of rows that pay for records with slack.

## Main results

* `PositionDescent.hyp`: the descent meets the facts used by the search, with at most five
  candidates per node, trees of predecessors of bounded height and ending forward runs.
* `PositionDescent.length_add_budget_le`: the number of records is at most the budget spent.
* `PositionDescent.bits_le`: the size of a legal node, by the budget spent and the slack of its
  group.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram.WithCalls

namespace PositionDescent

variable {ρ σ : Type*} (D : PositionDescent ρ σ) (root : ρ)

/-- Bounds on the rows replayed from the root row: at most `G` group codes, terms at most `T`,
and at most `H` records. -/
structure Bounded (G T H : ℕ) : Prop where
  groups_le {rs : List Record} {c : ρ} : D.row root rs = some c → D.groups c ≤ G
  terms_le {rs : List Record} {c : ρ} {ℓ : ℕ} : D.row root rs = some c → D.terms c ℓ ≤ T
  length_le {rs : List Record} {c : ρ} : D.row root rs = some c → rs.length ≤ H

/-- The number of phases of one row, without its child rows: the walk, the choice, the arrival,
the forgotten digits and group codes of a record, and the end. -/
def span (G T : ℕ) : ℕ := 2 * G + Nat.log 2 (Nat.pair T D.tokens + 1) + 5

/-- A bound on the heights of the trees of predecessors. -/
def height (G T H : ℕ) : ℕ := (G + 2) * H + (H + 2) * D.span G T

/-- The records of a node. -/
def Node.records : Node → List Record
  | .start _ => []
  | .walk rs _ _ | .chosen rs _ _ | .arrived rs _ | .done rs | .pop rs _ _ => rs

/-- The phase of a node in its row, with `w` phases reserved for its child rows. -/
private def phase (G L w : ℕ) : Node → ℕ
  | .start _ => 0
  | .walk _ ℓ _ => 1 + ℓ
  | .chosen .. => G + 1
  | .arrived .. => G + 2 + w
  | .pop _ ℓ n => G + 3 + (L - Nat.log 2 n) + (G - ℓ) + w
  | .done _ => 2 * G + L + 4 + w

/-- The potential of a node: the phases before it, in its row and in the rows that entered it. -/
private def potential (G T H : ℕ) (k : Node) : ℕ :=
  (G + 2) * k.records.length + phase G (Nat.log 2 (Nat.pair T D.tokens + 1))
    ((H - k.records.length) * D.span G T) k

variable {D root} {Lb : σ → Prop} {G T H : ℕ}

/-- The records of a legal node replay to a row. -/
theorem row_records {k : Node} (h : D.NodeLegal root k) :
    ∃ c, D.row root k.records = some c := by
  cases k with
  | start => exact ⟨root, rfl⟩
  | walk rs ℓ o => obtain ⟨-, c, hc, -⟩ := h; exact ⟨c, hc⟩
  | chosen rs ℓ e => obtain ⟨-, c, hc, -⟩ := h; exact ⟨c, hc⟩
  | arrived rs r => obtain ⟨-, c, hc, -⟩ := h; exact ⟨c, hc⟩
  | done rs => exact Option.isSome_iff_exists.mp h.2
  | pop rs ℓ n => obtain ⟨-, c, hc, -⟩ := h; exact ⟨c, hc⟩

/-- The records of a legal node form a legal list. -/
theorem stack_records {k : Node} (h : D.NodeLegal root k) : D.Stack root k.records := by
  cases k with
  | start => trivial
  | _ => exact h.1

private theorem log_le {c : ρ} {ℓ n : ℕ} (hb : D.Bounded root G T H) {rs : List Record}
    (hc : D.row root rs = some c) (hn : n ≤ Nat.pair (D.terms c ℓ) D.tokens + 1) :
    Nat.log 2 n ≤ Nat.log 2 (Nat.pair T D.tokens + 1) := by
  refine Nat.log_mono_right (hn.trans (Nat.succ_le_succ ?_))
  rcases (hb.terms_le hc (ℓ := ℓ)).lt_or_eq with h | h
  · exact (Nat.pair_lt_pair_left _ h).le
  · rw [h]

private theorem potential_lt_height (hb : D.Bounded root G T H) {k : Node}
    (hk : D.NodeLegal root k) : D.potential G T H k < D.height G T H := by
  obtain ⟨c, hc⟩ := row_records hk
  have hd := hb.length_le hc
  have hw : (H - k.records.length) * D.span G T ≤ H * D.span G T :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hd' : (G + 2) * k.records.length ≤ (G + 2) * H := Nat.mul_le_mul_left _ hd
  unfold potential height
  generalize (H - k.records.length) * D.span G T = w at hw ⊢
  generalize (G + 2) * k.records.length = a at hd' ⊢
  have hs : (H + 2) * D.span G T = H * D.span G T + 2 * D.span G T := Nat.add_mul _ _ _
  rw [hs]
  have hG := hb.groups_le hc
  unfold span at *
  generalize Nat.log 2 (Nat.pair T D.tokens + 1) = L at *
  cases k with
  | walk rs ℓ o =>
    obtain ⟨-, c', hc', hℓ, -⟩ := hk
    simp only [Node.records] at hc
    rw [hc] at hc'; cases hc'
    simp only [phase]; omega
  | pop rs ℓ n =>
    obtain ⟨-, c', hc', hℓ, -⟩ := hk
    simp only [Node.records] at hc
    rw [hc] at hc'; cases hc'
    simp only [phase]; omega
  | _ => simp only [phase]; omega

/-- **A forward step raises the potential.** -/
private theorem potential_lt_step (hb : D.Bounded root G T H)
    {x y : σ × Node} (hx : D.NodeLegal root x.2) (h : D.step root x = some y) :
    D.potential G T H x.2 < D.potential G T H y.2 := by
  refine step_cases (Q := fun x y => D.NodeLegal root x.2 →
      D.potential G T H x.2 < D.potential G T H y.2) h
    (fun _ _ _ _ => by simp [potential, phase, Node.records])
    (fun _ _ _ _ _ _ _ _ ⟨_, c, hc, hℓ, _⟩ => ?_) (fun _ _ _ _ _ _ _ _ ⟨_, c, hc, hℓ, _⟩ => ?_)
    (fun _ _ _ _ _ _ _ _ _ _ _ => ?_) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_)
    (fun _ y' rs r k _ hk _ _ _ hx => ?_) (fun _ _ ℓ n h2 ⟨_, c, hc, hℓ, _, hn⟩ => ?_)
    (fun _ _ n h2 _ => ?_) (fun _ _ ℓ n h2 ⟨_, c, hc, hℓ, _⟩ => ?_) hx
  rotate_left 4
  · -- Closing a record of a row lands above every phase of that row before the close.
    have hclose : (G + 2) * rs.length + (G + 2 + (H - rs.length) * D.span G T) <
        D.potential G T H (.pop rs r.code r.pack) := by
      simp only [potential, phase, Node.records]
      omega
    rcases hk with rfl | rfl
    · simpa only [potential, phase, Node.records] using hclose
    refine lt_of_le_of_lt ?_ hclose
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hx.2
    have hd : rs.length + 1 ≤ H := hb.length_le hc'
    have h₁ : (H - rs.length) * D.span G T = (H - (rs.length + 1)) * D.span G T + D.span G T := by
      rw [show H - rs.length = H - (rs.length + 1) + 1 by omega, Nat.succ_mul]
    have h₂ : (G + 2) * (rs.length + 1) = (G + 2) * rs.length + (G + 2) := Nat.mul_succ _ _
    simp only [potential, Node.records, phase, List.length_cons, span] at h₁ ⊢
    omega
  · have hL := log_le hb hc hn
    have hlog : Nat.log 2 (n / 2) + 1 = Nat.log 2 n := by
      rw [Nat.log_div_base]
      have := Nat.log_pos (b := 2) (by omega) h2
      omega
    simp only [potential, phase, Node.records]
    omega
  · simp only [potential, phase, Node.records, Nat.log_of_lt h2]
    omega
  · have hG := hb.groups_le hc
    simp only [potential, phase, Node.records, Nat.log_of_lt h2, Nat.log_one_right]
    omega
  all_goals
    try have hG := hb.groups_le hc
    simp only [potential, phase, Node.records, List.length_cons, Nat.mul_succ]
    omega

/-- **Every legal state has a tree of predecessors of height below `height`.** -/
private theorem below (hv : D.Valid root Lb) (hb : D.Bounded root G T H) {y : σ × Node}
    (hy : D.Legal root Lb y) : (D.tour root).Below (D.height G T H) y := by
  suffices ∀ m, ∀ y : σ × Node, D.Legal root Lb y → D.potential G T H y.2 < m →
      (D.tour root).Below m y from
    this _ y hy (potential_lt_height hb hy.2)
  intro m
  induction m with
  | zero => intro y _ h; omega
  | succ m ih =>
    intro y hy hm
    refine Or.inr fun i _ x hx => ih x ((sound hv).pre_legal hy ‹_› hx) ?_
    obtain ⟨hs, -⟩ := (sound hv).step_eq hy ‹_› hx
    have := potential_lt_step hb ((sound hv).pre_legal hy ‹_› hx).2 hs
    omega

/-- **Every forward run from a legal state ends.** -/
private theorem ends (hv : D.Valid root Lb) (hb : D.Bounded root G T H) {x : σ × Node}
    (hx : D.Legal root Lb x) :
    ∃ n y, (D.tour root).stepN n x = some y ∧ (D.tour root).step y = none := by
  suffices ∀ m, ∀ x : σ × Node, D.Legal root Lb x →
      D.height G T H - D.potential G T H x.2 ≤ m →
      ∃ n y, (D.tour root).stepN n x = some y ∧ (D.tour root).step y = none from
    this _ x hx le_rfl
  intro m
  induction m with
  | zero =>
    intro x hx hm
    have := potential_lt_height hb hx.2
    omega
  | succ m ih =>
    intro x hx hm
    rcases hs : D.step root x with _ | y
    · exact ⟨0, x, rfl, hs⟩
    · have hy := (sound hv).step_legal hx hs
      have hlt := potential_lt_step hb hx.2 hs
      have hyh := potential_lt_height hb hy.2
      obtain ⟨n, z, hn, hz⟩ := ih y hy (by omega)
      refine ⟨n + 1, z, ?_, hz⟩
      rw [Tour.stepN_succ']
      change (D.step root x).bind _ = _
      rw [hs]
      exact hn

/-- The port of a start node. -/
def port : Node → ℕ
  | .start i => i
  | _ => 0

/-- **The descent meets the facts used by the search of its predecessors**: at most five
candidates, the starts are the ports of the root row below `ports`, the end of the root row is
the sink, and the heights are below `height`. -/
theorem hyp (hv : D.Valid root Lb) (hb : D.Bounded root G T H) :
    (D.tour root).Hyp (D.Legal root Lb) Lb Node.start (.done []) port D.ports 5
      (D.height G T H) where
  sound := sound hv
  nc_le {z} _ := by
    change nc z.2 ≤ 5
    cases z.2 <;> simp [nc]
  idx_le {z} _ := by
    change idx z.2 ≤ 5
    cases z.2 <;> simp only [idx] <;> first | omega | (split_ifs <;> omega)
  base h := h.1
  start_legal hx hp := ⟨hx, hp⟩
  start_mark _ := rfl
  port_start {z} h hm := by
    obtain ⟨x, k⟩ := z
    cases k <;> first | exact ⟨rfl, h.2⟩ | cases hm
  sink_legal hx := ⟨hx, trivial, rfl⟩
  sink_step _ := rfl
  sink_final := rfl
  final_sink {y} _ h := by
    obtain ⟨x, k⟩ := y
    cases k with
    | done rs => cases rs with
      | nil => rfl
      | cons => cases h
    | _ => cases h
  port_eq _ := rfl
  below {y} hy _ := below hv hb hy
  ends hx := ends hv hb hx

/-! ### Sizes of nodes -/

/-- The binary digits of a record. -/
def Record.bits (r : Record) : ℕ := Nat.size r.code + Nat.size r.term + Nat.size r.token

/-- The binary digits of the numbers of a node outside its records. -/
def Node.own : Node → ℕ
  | .start i => Nat.size i
  | .walk _ ℓ o => Nat.size ℓ + Nat.size o
  | .chosen _ ℓ e => Nat.size ℓ + Nat.size e
  | .arrived _ r => r.bits
  | .done _ => 0
  | .pop _ ℓ n => Nat.size ℓ + Nat.size n

/-- The binary digits of a node. -/
def Node.bits (k : Node) : ℕ := (k.records.map Record.bits).sum + k.own

/-- The group code of a node, or `0` at a start or an end. -/
def Node.code : Node → ℕ
  | .walk _ ℓ _ | .chosen _ ℓ _ | .pop _ ℓ _ => ℓ
  | .arrived _ r => r.code
  | _ => 0

variable (D) in
/-- Budgets of rows that pay for the digits of a node: an entered child row has at most the
budget of its row less the slack of the group of its line, and a record, a walk number, a term
or a residual of a group of a row has at most `α` times the slack of the group in digits. -/
structure Budgeted (budget : ρ → ℕ) (slack : ρ → ℕ → ℕ) (α : ℕ) : Prop where
  child_le {c c' : ρ} {ℓ e q : ℕ} {l : DescentLine ρ σ} : D.line c ℓ e = some l →
    l.child = some (c', q) → budget c' + slack c ℓ ≤ budget c
  record_le {c : ρ} {r : Record} : D.RecordOk c r → r.bits ≤ α * slack c r.code
  walk_le {c : ρ} {ℓ o : ℕ} : ℓ < D.groups c → o < D.ordinals c ℓ →
    Nat.size ℓ + Nat.size o ≤ α * slack c ℓ
  term_le {c : ρ} {ℓ e : ℕ} : ℓ < D.groups c → e < D.terms c ℓ →
    Nat.size ℓ + Nat.size e ≤ α * slack c ℓ
  pop_le {c : ρ} {ℓ n : ℕ} : ℓ < D.groups c →
    n ≤ Nat.pair (D.terms c ℓ) D.tokens + 1 → Nat.size ℓ + Nat.size n ≤ α * slack c ℓ

variable {budget : ρ → ℕ} {slack : ρ → ℕ → ℕ} {α : ℕ}

/-- Every group of a row has a positive slack, since a pop node of the group costs digits
(`Budgeted.pop_le`). -/
theorem Budgeted.slack_pos (hB : D.Budgeted budget slack α) {c : ρ} {ℓ : ℕ}
    (h : ℓ < D.groups c) : 0 < slack c ℓ :=
  Nat.pos_of_ne_zero fun h0 => by simpa [h0] using hB.pop_le (n := 1) h (by omega)

/-- **The records cost at most the budget spent**: the digits of the records of a legal list,
plus `α` times the budget of their row, are at most `α` times the budget of the root row. -/
private theorem stack_bits_le (hB : D.Budgeted budget slack α) {rs : List Record} {c : ρ}
    (hs : D.Stack root rs) (hc : D.row root rs = some c) :
    (rs.map Record.bits).sum + α * budget c ≤ α * budget root := by
  induction rs generalizing c with
  | nil => cases hc; simp
  | cons r rs ih =>
    obtain ⟨l, hl, q, hq⟩ := row_cons_eq_some.mp hc
    obtain ⟨c', hc', hl'⟩ := lineAt_eq_some.mp hl
    have h₁ := ih hs.1 hc'
    have h₂ := hB.record_le (hs.2 c' hc')
    have h₃ := Nat.mul_le_mul_left α (hB.child_le hl' hq)
    rw [Nat.mul_add] at h₃
    simp only [List.map_cons, List.sum_cons]
    omega

/-- **The number of records is at most the budget spent**, for records with an invariant `I`
that the records below the top one inherit, when the child row of the line of the top record has
a smaller budget than the row below it. -/
theorem length_add_budget_le {I : List Record → Prop} (hI : ∀ {r rs}, I (r :: rs) → I rs)
    (hdec : ∀ {r : Record} {rs : List Record} {c c' : ρ} {q : ℕ} {l : DescentLine ρ σ},
      I (r :: rs) → D.row root rs = some c → D.line c r.code r.term = some l →
        l.child = some (c', q) → budget c' < budget c)
    {rs : List Record} {c : ρ} (hs : I rs)
    (hc : D.row root rs = some c) : rs.length + budget c ≤ budget root := by
  induction rs generalizing c with
  | nil => cases hc; simp
  | cons r rs ih =>
    obtain ⟨l, hl, q, hq⟩ := row_cons_eq_some.mp hc
    obtain ⟨c', hc', hl'⟩ := lineAt_eq_some.mp hl
    have := hdec hs hc' hl' hq
    have := ih (hI hs) hc'
    simp only [List.length_cons]
    omega

/-- **The size of a legal node**: its records cost at most `α` times the budget spent since the
root row, and its own numbers at most `α` times the slack of its group, or the digits of the
ports at a start. -/
theorem bits_le (hB : D.Budgeted budget slack α) {k : Node} (hk : D.NodeLegal root k) {c : ρ}
    (hc : D.row root k.records = some c) :
    k.bits ≤ α * (budget root - budget c) + α * slack c k.code + Nat.size D.ports := by
  have hs := stack_bits_le hB (stack_records hk) hc
  have hown : k.own ≤ α * slack c k.code + Nat.size D.ports := by
    cases k with
    | start i => exact (Nat.size_le_size (le_of_lt hk)).trans (Nat.le_add_left _ _)
    | walk rs ℓ o =>
      obtain ⟨-, c', hc', hℓ, ho⟩ := hk
      cases hc.symm.trans hc'
      exact (hB.walk_le hℓ ho).trans (Nat.le_add_right _ _)
    | chosen rs ℓ e =>
      obtain ⟨-, c', hc', hℓ, he⟩ := hk
      cases hc.symm.trans hc'
      exact (hB.term_le hℓ he).trans (Nat.le_add_right _ _)
    | arrived rs r =>
      obtain ⟨-, c', hc', hr⟩ := hk
      cases hc.symm.trans hc'
      exact (hB.record_le hr).trans (Nat.le_add_right _ _)
    | done rs => exact Nat.zero_le _
    | pop rs ℓ n =>
      obtain ⟨-, c', hc', hℓ, -, hn⟩ := hk
      cases hc.symm.trans hc'
      exact (hB.pop_le hℓ hn).trans (Nat.le_add_right _ _)
  rw [Nat.mul_sub]
  unfold Node.bits
  omega

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
