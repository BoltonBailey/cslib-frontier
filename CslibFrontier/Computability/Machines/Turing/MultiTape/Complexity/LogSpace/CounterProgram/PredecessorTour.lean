/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Tours of the predecessors of a state

A deterministic program on states `σ × κ`, a shared part and a node, of which some are *starts*.
The states from which the program reaches a state `y` form a tree, which a search traverses with
one state and one candidate index, since a state determines its successor and its index among the
predecessors of the successor. A start is identified by its position among the starts of the tree
of its last state. So a run of the program is undone without a copy of the start. Searching a tree
in this way is from [Cook and McKenzie][CookMcKenzie1987].

This file has the combinatorics of the search, without programs: the starts of a tree in search
order and the steps of the search. The search as a procedure of a counter program with calls is
not part of this file.

## Main definitions

* `Turing.CounterProgram.WithCalls.Tour`: the program and its numbered predecessors.
* `Turing.CounterProgram.WithCalls.Tour.marks`: the starts in the tree of a state, in search order.
* `Turing.CounterProgram.WithCalls.Tour.Run`: the steps of the search.

## Main results

* `Turing.CounterProgram.WithCalls.Tour.Sound.run_marks`: the search meets the starts in order.
* `Turing.CounterProgram.WithCalls.Tour.Sound.nodup_marks`: the starts in a tree are distinct.

## References

* [S. A. Cook, P. McKenzie, *Problems complete for deterministic logarithmic
  space*][CookMcKenzie1987]
-/

@[expose] public section

namespace Turing.CounterProgram.WithCalls

/-- A deterministic program on states with a shared part `σ` and a node `κ`, whose predecessors
are numbered by candidates below `nc`. -/
structure Tour (σ κ : Type*) where
  /-- The next state. -/
  step : σ × κ → Option (σ × κ)
  /-- The predecessor with a given candidate. -/
  pre : σ × κ → ℕ → Option (σ × κ)
  /-- The number of candidates at a node. -/
  nc : κ → ℕ
  /-- The candidate of a state among the predecessors of the next one. -/
  idx : κ → ℕ
  /-- The starts. -/
  mark : κ → Bool
  /-- The nodes at which a run may end. -/
  final : κ → Bool

namespace Tour

variable {σ κ : Type*} (t : Tour σ κ)

/-! ### Trees of predecessors -/

/-- The control of the search at a node: entered, a candidate asked, or left. -/
inductive Ctl
  | enter
  | ask (i : ℕ)
  | exit

/-- The first control point at a node with `n` candidates, in direction `b`. -/
def first (b : Bool) (n : ℕ) : Ctl :=
  if n = 0 then .exit else .ask (if b then 0 else n - 1)

/-- The control point after candidate `i` of `n`, in direction `b`. -/
def adv (b : Bool) (n i : ℕ) : Ctl :=
  if b then (if i + 1 < n then .ask (i + 1) else .exit) else if 0 < i then .ask (i - 1) else .exit

/-- The candidates below `n` in direction `b`. -/
def order (b : Bool) (n : ℕ) : List ℕ :=
  if b then List.range n else (List.range n).reverse

/-- The starts in the tree of a state of height below `h`, in the order of direction `b`. -/
def marks (b : Bool) : ℕ → σ × κ → List (σ × κ)
  | 0, _ => []
  | h + 1, y => if t.mark y.2 then [y] else
      (order b (t.nc y.2)).flatMap fun i => (t.pre y i).elim [] (marks b h)

/-- The tree of a state has height below `h`. -/
def Below : ℕ → σ × κ → Prop
  | 0, _ => False
  | h + 1, y => t.mark y.2 = true ∨ ∀ i < t.nc y.2, ∀ x, t.pre y i = some x → Below h x

/-- `n` steps. -/
def stepN : ℕ → σ × κ → Option (σ × κ)
  | 0, x => some x
  | n + 1, x => (stepN n x).bind t.step

/-- The program is deterministic, with the candidates as indices of the predecessors, on the
legal states `L`. Legal states need not occur in any run from a start. -/
structure Sound (L : σ × κ → Prop) : Prop where
  step_eq {y x : σ × κ} {i : ℕ} : L y → i < t.nc y.2 → t.pre y i = some x →
    t.step x = some y ∧ t.idx x.2 = i
  pre_eq {x y : σ × κ} : L x → t.step x = some y →
    t.idx x.2 < t.nc y.2 ∧ t.pre y (t.idx x.2) = some x
  pre_legal {y x : σ × κ} {i : ℕ} : L y → i < t.nc y.2 → t.pre y i = some x → L x
  step_legal {x y : σ × κ} : L x → t.step x = some y → L y
  mark_nc {k : κ} : t.mark k = true → t.nc k = 0

variable {t} {L : σ × κ → Prop}

theorem stepN_add (a b : ℕ) (x : σ × κ) : t.stepN (a + b) x = (t.stepN a x).bind (t.stepN b) := by
  induction b with
  | zero => cases t.stepN a x <;> rfl
  | succ b ih => rw [← Nat.add_assoc, stepN, ih, Option.bind_assoc]; rfl

theorem stepN_succ' (n : ℕ) (x : σ × κ) : t.stepN (n + 1) x = (t.step x).bind (t.stepN n) := by
  rw [Nat.add_comm, stepN_add]; rfl

theorem Sound.legal_stepN (hs : t.Sound L) {n : ℕ} {x y : σ × κ} (hx : L x)
    (h : t.stepN n x = some y) : L y := by
  induction n generalizing y with
  | zero => cases h; exact hx
  | succ n ih =>
    obtain ⟨z, hz, hy⟩ := Option.bind_eq_some_iff.1 h
    exact hs.step_legal (ih hz) hy

/-- A run ends in at most one state without a successor. -/
theorem stepN_end_unique {a b : ℕ} {x y y' : σ × κ} (h : t.stepN a x = some y)
    (hy : t.step y = none) (h' : t.stepN b x = some y') (hy' : t.step y' = none) : y = y' := by
  wlog hab : a ≤ b generalizing a b y y'
  · exact (this h' hy' h hy (by omega)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [stepN_add, h, Option.bind_some] at h'
  cases k with
  | zero => cases h'; rfl
  | succ k => rw [Tour.stepN_succ', hy] at h'; cases h'

private theorem Sound.lt_of_stepN (hs : t.Sound L) {n h : ℕ} {x y : σ × κ} (hx : L x)
    (hb : t.Below h y) (hn : t.stepN n x = some y) : n < h := by
  induction n generalizing y h with
  | zero => cases h <;> simp_all [Below]
  | succ n ih =>
    obtain ⟨z, hz, hzy⟩ := Option.bind_eq_some_iff.1 hn
    obtain ⟨hi, hp⟩ := hs.pre_eq (hs.legal_stepN hx hz) hzy
    cases h with
    | zero => exact hb.elim
    | succ h =>
      rcases hb with hm | hb
      · rw [hs.mark_nc hm] at hi; omega
      · have := ih (hb _ hi _ hp) hz; omega

/-- The number of steps from a legal state to a state with a tree of bounded height is unique. -/
private theorem Sound.stepN_inj (hs : t.Sound L) {a b h : ℕ} {x y : σ × κ} (hx : L x)
    (hb : t.Below h y) (ha : t.stepN a x = some y) (hb' : t.stepN b x = some y) : a = b := by
  wlog hab : a < b generalizing a b
  · rcases Nat.lt_or_ge b a with h' | h'
    · exact (this hb' ha h').symm
    · omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  rw [show a + k + 1 = a + (k + 1) by omega, stepN_add, ha, Option.bind_some] at hb'
  have hy := hs.legal_stepN hx ha
  have hcyc : ∀ c, t.stepN (c * (k + 1)) y = some y := by
    intro c
    induction c with
    | zero => rw [Nat.zero_mul]; rfl
    | succ c ih => rw [Nat.succ_mul, stepN_add, ih, Option.bind_some, hb']
  have := hs.lt_of_stepN hy hb (hcyc h)
  have : h ≤ h * (k + 1) := Nat.le_mul_of_pos_right h (by omega)
  omega

private theorem mem_order {b : Bool} {n i : ℕ} : i ∈ order b n ↔ i < n := by
  cases b <;> simp [order]

/-- The starts in the tree of a legal state are legal starts that reach it. -/
theorem Sound.mem_marks (hs : t.Sound L) {b : Bool} {h : ℕ} {x y : σ × κ} (hy : L y)
    (hm : x ∈ t.marks b h y) : t.mark x.2 = true ∧ L x ∧ ∃ n < h, t.stepN n x = some y := by
  induction h generalizing y with
  | zero => simp [marks] at hm
  | succ h ih =>
    simp only [marks] at hm
    split at hm
    · next hmy => simp only [List.mem_singleton] at hm; subst hm; exact ⟨hmy, hy, 0, by omega, rfl⟩
    · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hm
      rcases hc : t.pre y i with _ | c
      · simp [hc] at hx
      · rw [hc, Option.elim_some] at hx
        have hi := mem_order.1 hi
        obtain ⟨hmx, hlx, n, hn, hxc⟩ := ih (hs.pre_legal hy hi hc) hx
        refine ⟨hmx, hlx, n + 1, by omega, ?_⟩
        rw [stepN, hxc, Option.bind_some, (hs.step_eq hy hi hc).1]

/-- A legal start that reaches a state is among the starts of its tree. -/
theorem Sound.mem_marks_of_stepN (hs : t.Sound L) (b : Bool) {n h : ℕ} {x y : σ × κ} (hx : L x)
    (hm : t.mark x.2 = true) (hn : t.stepN n x = some y) (hb : t.Below h y) :
    x ∈ t.marks b h y := by
  induction n generalizing y h with
  | zero =>
    cases hn
    cases h with
    | zero => exact hb.elim
    | succ h => simp [marks, hm]
  | succ n ih =>
    obtain ⟨z, hz, hzy⟩ := Option.bind_eq_some_iff.1 hn
    obtain ⟨hi, hp⟩ := hs.pre_eq (hs.legal_stepN hx hz) hzy
    cases h with
    | zero => exact hb.elim
    | succ h =>
      rcases hb with hmy | hb
      · rw [hs.mark_nc hmy] at hi; omega
      · have hmy : t.mark y.2 = false := by
          by_contra hc; rw [hs.mark_nc (by simpa using hc)] at hi; omega
        simp only [marks, hmy, Bool.false_eq_true, ↓reduceIte]
        exact List.mem_flatMap.2 ⟨_, mem_order.2 hi, by rw [hp]; exact ih hz (hb _ hi _ hp)⟩

/-- The starts in the tree of a legal state are distinct. -/
theorem Sound.nodup_marks (hs : t.Sound L) (b : Bool) {h : ℕ} {y : σ × κ} (hy : L y)
    (hb : t.Below h y) : (t.marks b h y).Nodup := by
  induction h generalizing y with
  | zero => exact hb.elim
  | succ h ih =>
    simp only [marks]
    split
    · simp
    · next hmy =>
      have hb : ∀ i < t.nc y.2, ∀ x, t.pre y i = some x → t.Below h x := by
        rcases hb with hm | hb
        · exact absurd hm hmy
        · exact hb
      have hnd : (order b (t.nc y.2)).Nodup := by
        cases b <;> simp only [order] <;> simp [List.nodup_range]
      refine List.nodup_flatMap.2 ⟨fun i hi => ?_, hnd.pairwise_of_forall_ne fun i hi j hj hij =>
          ?_⟩
      · have hi := mem_order.1 hi
        rcases hc : t.pre y i with _ | c
        · simp
        · exact ih (hs.pre_legal hy hi hc) (hb i hi c hc)
      · intro x hxi hxj
        have hi := mem_order.1 hi
        have hj := mem_order.1 hj
        rcases hci : t.pre y i with _ | ci
        · simp [hci] at hxi
        rcases hcj : t.pre y j with _ | cj
        · simp [hcj] at hxj
        simp only [hci, hcj, Option.elim_some] at hxi hxj
        obtain ⟨-, hx, a, -, ha⟩ := hs.mem_marks (hs.pre_legal hy hi hci) hxi
        obtain ⟨-, -, a', -, ha'⟩ := hs.mem_marks (hs.pre_legal hy hj hcj) hxj
        obtain ⟨hsi, hii⟩ := hs.step_eq hy hi hci
        obtain ⟨hsj, hij'⟩ := hs.step_eq hy hj hcj
        have e1 : t.stepN (a + 1) x = some y := by rw [stepN, ha, Option.bind_some, hsi]
        have e2 : t.stepN (a' + 1) x = some y := by rw [stepN, ha', Option.bind_some, hsj]
        have := hs.stepN_inj (h := h + 1) hx (Or.inr hb) e1 e2
        obtain rfl : a = a' := by omega
        rw [ha] at ha'
        cases ha'
        exact hij (hii.symm.trans hij')

theorem marks_false (h : ℕ) (y : σ × κ) : t.marks false h y = (t.marks true h y).reverse := by
  induction h generalizing y with
  | zero => rfl
  | succ h ih =>
    by_cases hm : t.mark y.2
    · simp [marks, hm]
    · simp only [marks, hm, Bool.false_eq_true, ↓reduceIte, order, List.reverse_flatMap]
      congr 1
      funext i
      rcases hp : t.pre y i with _ | x <;> simp [hp, ih]

/-! ### The search -/

/-- One step of the search in direction `b`, which meets a start or nothing. -/
inductive Step (b : Bool) : (σ × κ) × Ctl → Option (σ × κ) → (σ × κ) × Ctl → Prop
  | mark {z : σ × κ} : t.mark z.2 = true → Step b (z, .enter) (some z) (z, .exit)
  | expand {z : σ × κ} : t.mark z.2 = false → Step b (z, .enter) none (z, first b (t.nc z.2))
  | down {z x : σ × κ} {i : ℕ} : t.pre z i = some x → Step b (z, .ask i) none (x, .enter)
  | skip {z : σ × κ} {i : ℕ} : t.pre z i = none →
    Step b (z, .ask i) none (z, adv b (t.nc z.2) i)
  | up {z y : σ × κ} : t.step z = some y →
    Step b (z, .exit) none (y, adv b (t.nc y.2) (t.idx z.2))

/-- Steps of the search and the starts that they meet. -/
inductive Run (b : Bool) : (σ × κ) × Ctl → List (σ × κ) → (σ × κ) × Ctl → Prop
  | refl (c : (σ × κ) × Ctl) : Run b c [] c
  | cons {c c' c'' : (σ × κ) × Ctl} {e : Option (σ × κ)} {l : List (σ × κ)} :
    t.Step b c e c' → Run b c' l c'' → Run b c (e.toList ++ l) c''

variable (t) in
/-- Legal points of the search: a legal state and a candidate below the number of candidates. -/
def LegalCtl (L : σ × κ → Prop) : (σ × κ) × Ctl → Prop
  | (z, ctl) => L z ∧ ∀ i, ctl = .ask i → i < t.nc z.2

theorem Run.trans {b : Bool} {c c' c'' : (σ × κ) × Ctl} {l l' : List (σ × κ)}
    (h : t.Run b c l c') (h' : t.Run b c' l' c'') : t.Run b c (l ++ l') c'' := by
  induction h with
  | refl => exact h'
  | cons hs _ ih => rw [List.append_assoc]; exact .cons hs (ih h')

/-- A run splits at a start that it meets. -/
theorem Run.split {b : Bool} {c c' : (σ × κ) × Ctl} {u v : List (σ × κ)} {m : σ × κ}
    (h : t.Run b c (u ++ m :: v) c') : t.Run b c u (m, .enter) ∧ t.Run b (m, .exit) v c' := by
  generalize hl : u ++ m :: v = l at h
  induction h generalizing u with
  | refl => simp at hl
  | @cons c c₁ _ e l hs hr ih =>
    rcases e with _ | z
    · obtain ⟨h₁, h₂⟩ := ih (by simpa using hl)
      exact ⟨by simpa using Run.cons hs h₁, h₂⟩
    · cases hs with
      | mark hm =>
        rcases u with _ | ⟨a, u⟩
        · simp only [List.nil_append, Option.toList_some, List.cons_append, List.cons.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          exact ⟨.refl _, hr⟩
        · simp only [List.cons_append, Option.toList_some, List.cons.injEq] at hl
          obtain ⟨rfl, hl⟩ := hl
          obtain ⟨h₁, h₂⟩ := ih hl
          exact ⟨by simpa using Run.cons (.mark hm) h₁, h₂⟩

private theorem first_lt (b : Bool) (n : ℕ) :
    ∀ i, first b n = .ask i → i < n := by
  intro i h
  unfold first at h
  split at h
  · cases h
  · cases h; cases b <;> simp <;> omega

private theorem adv_lt {b : Bool} {n i : ℕ} (hi : i < n) : ∀ j, adv b n i = .ask j → j < n := by
  intro j h
  unfold adv at h
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> split at h <;> cases h <;> omega

theorem Sound.step_legal_ctl (hs : t.Sound L) {b : Bool} {c c' : (σ × κ) × Ctl}
    {e : Option (σ × κ)} (h : t.Step b c e c') (hc : t.LegalCtl L c) : t.LegalCtl L c' := by
  cases h with
  | mark => exact ⟨hc.1, by simp⟩
  | expand => exact ⟨hc.1, first_lt _ _⟩
  | down hp => exact ⟨hs.pre_legal hc.1 (hc.2 _ rfl) hp, by simp⟩
  | skip => exact ⟨hc.1, adv_lt (hc.2 _ rfl)⟩
  | up hy => exact ⟨hs.step_legal hc.1 hy, adv_lt (hs.pre_eq hc.1 hy).1⟩

theorem Sound.run_legal (hs : t.Sound L) {b : Bool} {c c' : (σ × κ) × Ctl} {l : List (σ × κ)}
    (h : t.Run b c l c') (hc : t.LegalCtl L c) : (∀ z ∈ l, L z) ∧ t.LegalCtl L c' := by
  induction h with
  | refl => exact ⟨by simp, hc⟩
  | cons hst _ ih =>
    obtain ⟨h₁, h₂⟩ := ih (hs.step_legal_ctl hst hc)
    refine ⟨fun z hz => ?_, h₂⟩
    rcases List.mem_append.1 hz with hz | hz
    · cases hst <;> simp only [Option.toList_some, Option.toList_none, List.mem_cons,
        List.not_mem_nil, or_false] at hz; subst hz; exact hc.1
    · exact h₁ z hz

/-- The candidates from a control point on, in the order of the search. -/
private def rest (b : Bool) (n : ℕ) : Ctl → List ℕ
  | .ask i => if b then List.range' i (n - i) else (List.range (i + 1)).reverse
  | _ => []

private theorem rest_ask (b : Bool) {n i : ℕ} (hi : i < n) :
    rest b n (.ask i) = i :: rest b n (adv b n i) := by
  cases b
  · by_cases h0 : 0 < i
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp [rest, adv, List.range_succ]
    · obtain rfl : i = 0 := by omega
      simp [rest, adv]
  · by_cases h1 : i + 1 < n
    · simp [rest, adv, h1, show n - i = n - (i + 1) + 1 by omega, List.range'_succ]
    · simp [rest, adv, h1, show n - i = 1 by omega]

private theorem rest_first (b : Bool) (n : ℕ) : rest b n (first b n) = order b n := by
  unfold first
  split
  · subst n; cases b <;> simp [rest, order]
  · cases b
    · simp [rest, order, show n - 1 + 1 = n by omega]
    · simp [rest, order, List.range_eq_range']

/-- The search of the tree of a legal state meets its starts in order. -/
theorem Sound.run_marks (hs : t.Sound L) (b : Bool) {h : ℕ} {z : σ × κ} (hz : L z)
    (hb : t.Below h z) : t.Run b (z, .enter) (t.marks b h z) (z, .exit) := by
  induction h generalizing z with
  | zero => exact hb.elim
  | succ h ih =>
    by_cases hm : t.mark z.2
    · simpa [marks, hm] using Run.cons (.mark hm) (.refl _)
    · have hm : t.mark z.2 = false := by simpa using hm
      have hb : ∀ i < t.nc z.2, ∀ x, t.pre z i = some x → t.Below h x := by
        rcases hb with hb | hb
        · rw [hm] at hb; cases hb
        · exact hb
      simp only [marks, hm, Bool.false_eq_true, ↓reduceIte]
      have key : ∀ c : Ctl, (∀ i, c = .ask i → i < t.nc z.2) → c ≠ .enter →
          t.Run b (z, c) ((rest b (t.nc z.2) c).flatMap
            fun i => (t.pre z i).elim [] (marks t b h)) (z, .exit) := by
        intro c hc hce
        obtain ⟨k, hk⟩ : ∃ k, (match c with
            | .ask i => if b then t.nc z.2 - i else i + 1 | _ => 0) ≤ k := ⟨_, le_rfl⟩
        induction k generalizing c with
        | zero =>
          rcases c with _ | i | _
          · exact absurd rfl hce
          · have := hc i rfl; cases b <;> simp at hk; omega
          · exact .refl _
        | succ k ihk =>
          rcases c with _ | i | _
          · exact absurd rfl hce
          · have hi := hc i rfl
            have hadv := adv_lt (b := b) hi
            have hk' : (match adv b (t.nc z.2) i with
                | .ask i => if b then t.nc z.2 - i else i + 1 | _ => 0) ≤ k := by
              cases b
              · by_cases h0 : 0 < i
                · have := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 h0))
                  simp [adv, h0, this] at hk ⊢; omega
                · simp [adv, h0] at hk ⊢
              · by_cases h1 : i + 1 < t.nc z.2 <;> simp [adv, h1] at hk ⊢; omega
            have hrest := ihk _ hadv (by unfold adv; split <;> split <;> simp) hk'
            rw [rest_ask b hi, List.flatMap_cons]
            rcases hp : t.pre z i with _ | x
            · simpa using Run.cons (.skip hp) hrest
            · obtain ⟨hsx, hix⟩ := hs.step_eq hz hi hp
              have hup : t.Step b (x, .exit) none (z, adv b (t.nc z.2) i) := by
                rw [← hix]; exact .up hsx
              have := (Run.cons (.down hp) (ih (hs.pre_legal hz hi hp) (hb i hi x hp))).trans
                (Run.cons hup hrest)
              simpa using this
          · exact .refl _
      simpa [Run.cons (.expand hm), rest_first] using
        Run.cons (.expand hm) (key _ (first_lt b _) (by unfold first; split <;> simp))

end Tour

end Turing.CounterProgram.WithCalls
