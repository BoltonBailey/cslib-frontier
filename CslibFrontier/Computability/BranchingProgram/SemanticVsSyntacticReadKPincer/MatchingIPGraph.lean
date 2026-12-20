/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.SemanticReadK
import Mathlib.Tactic.Ring

/-!
# Perfect-Matching Inner Product (`matchingIP`) and Scan-Graph Edge Budget

Defines the triangular undirected-edge indexing `matchingEdgeIdx`, the perfect-matching inner
product predicate `matchingIP m` on `Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool`, Boolean XOR-fold
helpers, and the ranked branching-program graph `matchingGraph` together with its per-edge query
count bound `matchingGraph_edge_count`.

## Main definitions

* `Cslib.BranchingPrograms.matchingEdgeIdx`: symmetric triangular index mapping distinct vertices
  `u ≠ v` of `Fin (2 * m)` into `Fin (m * (2 * m - 1))`.
* `Cslib.BranchingPrograms.matchingIP`: Boolean function recognizing `1`-regular simple graphs
  (perfect matchings) on `Fin (2 * m)` whose matched vertex-payload inner product over `𝔽₂` is `1`.
* `Cslib.BranchingPrograms.MatchingNode`, `Cslib.BranchingPrograms.matchingGraph`: state space and
  ranked branching-program graph scanning each vertex's incident edges and reading payload bits
  only along the first matched back-edge `v < u`.

## Main results

* `Cslib.BranchingPrograms.matchingEdgeIdx_symm`,
  `Cslib.BranchingPrograms.matchingEdgeIdx_eq_iff`: symmetry and unordered-pair characterization of
  `matchingEdgeIdx`.
* `Cslib.BranchingPrograms.matchingGraph_edge_count`: every edge coordinate is queried at most once
  from each endpoint along any execution trace of a compiled `matchingGraph`.

## Implementation notes

* `matchingEdgeIdx` encodes `{u, v}` via `b * (b - 1) / 2 + a` where `a = min u v < b = max u v`,
  avoiding any quotient or `Sym2` overhead so `matchingIP` stays computable (`decide`-friendly).
* `matchingGraph` visits each ordered pair `(u, j)` in lexicographic order of `matchingStepPos u j`,
  inserting `yFirst`/`ySecond` payload checks only on the first true edge `(u, v)` with `v < u`.
  The payload query budget (`≤ 1`) and evaluation correctness are proved in `MatchingIPUpper`.
-/

public section

namespace Cslib.BranchingPrograms

open Finset

/-! ### Undirected triangular edge indexing and `matchingIP` -/

/-- Triangular index `(max u v) * (max u v - 1) / 2 + min u v` mapping distinct vertices
`u ≠ v` of `Fin (2 * m)` symmetrically into `Fin (m * (2 * m - 1))`. -/
@[expose]
def matchingEdgeIdx {m : ℕ} (u v : Fin (2 * m)) (hne : u ≠ v) : Fin (m * (2 * m - 1)) :=
  let a := min u.val v.val
  let b := max u.val v.val
  ⟨b * (b - 1) / 2 + a, by
    have hab : a < b := by
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · simp only [a, b, Nat.min_eq_left h.le, Nat.max_eq_right h.le]
        exact h
      · simp only [a, b, Nat.min_eq_right h.le, Nat.max_eq_left h.le]
        exact h
    have hb : b < 2 * m := max_lt u.isLt v.isLt
    have htri : b * (b - 1) / 2 + b ≤ (2 * m - 1) * (2 * m - 2) / 2 + (2 * m - 1) := by
      have hb1 : b ≤ 2 * m - 1 := by omega
      exact Nat.add_le_add (Nat.div_le_div_right (Nat.mul_le_mul hb1 (by omega))) hb1
    have htop : (2 * m - 1) * (2 * m - 2) / 2 + (2 * m - 1) = m * (2 * m - 1) := by
      have heven : 2 * (m - 1) = 2 * m - 2 := by omega
      rw [← heven, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
      cases m with
      | zero => omega
      | succ k => rw [Nat.add_sub_cancel, ← Nat.mul_succ, Nat.mul_comm]
    omega⟩

/-- `matchingEdgeIdx` is symmetric in its two distinct vertex arguments. -/
theorem matchingEdgeIdx_symm {m : ℕ} (u v : Fin (2 * m)) (hne : u ≠ v) :
    matchingEdgeIdx u v hne = matchingEdgeIdx v u hne.symm := by
  apply Fin.ext
  dsimp only [matchingEdgeIdx]
  rw [Nat.min_comm, Nat.max_comm]

/-- Two distinct vertex pairs map to the same `matchingEdgeIdx` iff they represent the same
unordered edge. -/
theorem matchingEdgeIdx_eq_iff {m : ℕ} {u₁ v₁ u₂ v₂ : Fin (2 * m)}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) :
    matchingEdgeIdx u₁ v₁ h₁ = matchingEdgeIdx u₂ v₂ h₂ ↔
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  refine ⟨fun heq => ?_, fun h => ?_⟩
  · have hv := congrArg Fin.val heq
    dsimp only [matchingEdgeIdx] at hv
    set a₁ := min u₁.val v₁.val
    set b₁ := max u₁.val v₁.val
    set a₂ := min u₂.val v₂.val
    set b₂ := max u₂.val v₂.val
    have hab₁ : a₁ < b₁ := by
      have := Fin.val_ne_of_ne h₁
      omega
    have hab₂ : a₂ < b₂ := by
      have := Fin.val_ne_of_ne h₂
      omega
    -- The larger endpoint determines the triangular block uniquely.
    have htri_lt : ∀ {a x y : ℕ}, a < x → x < y →
        x * (x - 1) / 2 + a < y * (y - 1) / 2 := fun {a x y} hax hxy => by
      have h1 : x * (x - 1) / 2 + a < (x + 1) * x / 2 := by
        cases x with
        | zero => omega
        | succ x' =>
          have heq : (x' + 1 + 1) * (x' + 1) = (x' + 1) * x' + (x' + 1) * 2 := by ring
          rw [Nat.add_sub_cancel, heq, Nat.add_mul_div_right _ _ Nat.two_pos]
          omega
      have h2 : (x + 1) * x / 2 ≤ y * (y - 1) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul hxy (by omega))
      omega
    have hb_eq : b₁ = b₂ := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := htri_lt hab₁ hlt
        omega
      · have := htri_lt hab₂ hgt
        omega
    have ha_eq : a₁ = a₂ := by
      rw [hb_eq] at hv
      omega
    simp only [Fin.ext_iff]
    omega
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact matchingEdgeIdx_symm u₁ v₁ h₁

/-- **Perfect-matching inner product (`matchingIP m`)** on `m * (2 * m - 1)` undirected edge bits
and `2 * m` vertex payload bits (`N = m * (2 * m + 1)` bits total): evaluates to `true` iff the
edge bits form a `1`-regular simple graph (perfect matching) on `Fin (2 * m)` and the `𝔽₂` sum
of `y u && y v` over all matched edges `{u, v}` equals `1`. -/
@[expose]
def matchingIP (m : ℕ) (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool) : Bool :=
  let oneReg := (List.finRange (2 * m)).all fun u =>
    (((List.finRange (2 * m)).filter fun v =>
      if h : u ≠ v then w (Sum.inl (matchingEdgeIdx u v h)) else false).length) == 1
  let ip := (List.finRange (2 * m)).foldl (fun acc v =>
    (List.finRange (2 * m)).foldl (fun a u =>
      if h : u < v then
        if w (Sum.inl (matchingEdgeIdx u v (Fin.ne_of_lt h))) &&
            w (Sum.inr u) && w (Sum.inr v) then !a else a
      else a) acc) false
  oneReg && ip

/-! ### Boolean XOR-fold helpers and pair counting -/

/-- Factoring the initial bit out of a toggling `List.foldl`. -/
theorem foldl_xor_bool {α : Type*} (l : List α) (f : α → Bool) (init : Bool) :
    l.foldl (fun a x => if f x then !a else a) init =
      xor init (l.foldl (fun a x => if f x then !a else a) false) := by
  induction l generalizing init with
  | nil => simp
  | cons x t ih =>
    simp only [List.foldl_cons]
    rw [ih (if f x then !init else init), ih (if f x then !false else false)]
    cases init <;> cases f x <;> simp

/-- A toggling `List.foldl` starting from `false` computes the parity of `l.countP f`. -/
theorem foldl_xor_eq_decide_countP {α : Type*} (l : List α) (f : α → Bool) :
    l.foldl (fun a q => if f q then !a else a) false = decide (l.countP f % 2 = 1) := by
  induction l with
  | nil => rfl
  | cons q rest ih =>
    rw [List.foldl_cons, foldl_xor_bool, ih, List.countP_cons]
    cases f q
    · simp
    · simp only [↓reduceIte]
      rcases Nat.mod_two_eq_zero_or_one (rest.countP f) with h | h <;> simp [Nat.add_mod, h]

/-- Number of strictly ordered pairs `(p.snd < p.fst)` in `Fin n × Fin n` is `n * (n - 1) / 2`. -/
theorem card_lt_pairs_fin (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.snd < p.fst} = n * (n - 1) / 2 := by
  let e : {p : Fin n × Fin n // p.snd < p.fst} ≃ Σ i : Fin n, Fin i.val :=
    { toFun := fun p => ⟨p.val.fst, ⟨p.val.snd.val, p.property⟩⟩
      invFun := fun s => ⟨(s.1, ⟨s.2.val, lt_trans s.2.isLt s.1.isLt⟩), s.2.isLt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun x => x) n]
  exact Finset.sum_range_id n

/-! ### Scan-graph state space, degree helpers, and edge-query bound -/

section MatchingGraphCore

/-- State space of the semantic read-`2` deterministic scan graph for `matchingIP m`. -/
inductive MatchingNode (m : ℕ) : Type
  | sink (b : Bool)
  | edgeStep (u : Fin (2 * m)) (j : Fin (2 * m - 1)) (acc seen : Bool)
  | yFirst (p : {p : Fin (2 * m) × Fin (2 * m) // p.snd < p.fst}) (acc : Bool)
  | ySecond (p : {p : Fin (2 * m) × Fin (2 * m) // p.snd < p.fst}) (acc : Bool)

/-- Explicit equivalence flattening `MatchingNode m` into finite sums and products. -/
@[expose]
def matchingNodeEquiv (m : ℕ) :
    MatchingNode m ≃
      Bool ⊕
      (Fin (2 * m) × Fin (2 * m - 1) × Bool × Bool) ⊕
      ({p : Fin (2 * m) × Fin (2 * m) // p.snd < p.fst} × Bool) ⊕
      ({p : Fin (2 * m) × Fin (2 * m) // p.snd < p.fst} × Bool) where
  toFun
    | .sink b => .inl b
    | .edgeStep u j acc seen => .inr (.inl (u, j, acc, seen))
    | .yFirst p acc => .inr (.inr (.inl (p, acc)))
    | .ySecond p acc => .inr (.inr (.inr (p, acc)))
  invFun
    | .inl b => .sink b
    | .inr (.inl (u, j, acc, seen)) => .edgeStep u j acc seen
    | .inr (.inr (.inl (p, acc))) => .yFirst p acc
    | .inr (.inr (.inr (p, acc))) => .ySecond p acc
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

variable {m : ℕ}

/-- The `j`-th vertex distinct from `u` in `Fin (2 * m)`. -/
@[expose]
def matchingOther (u : Fin (2 * m)) (j : Fin (2 * m - 1)) : Fin (2 * m) :=
  if h : j.val < u.val then ⟨j.val, by omega⟩
  else ⟨j.val + 1, by omega⟩

/-- Converts an ordered pair `p` with `p.snd < p.fst` to the neighbor scan index `p.snd` in
`Fin (2 * m - 1)`. -/
@[expose]
def matchingPairIdx (p : {p : Fin (2 * m) × Fin (2 * m) // p.snd < p.fst}) : Fin (2 * m - 1) :=
  ⟨p.val.snd.val, lt_of_lt_of_le p.property (Nat.le_sub_one_of_lt p.val.fst.isLt)⟩

theorem matchingOther_ne (u : Fin (2 * m)) (j : Fin (2 * m - 1)) :
    u ≠ matchingOther u j := fun heq => by
  have hv := congrArg Fin.val heq
  dsimp only [matchingOther] at hv
  split_ifs at hv <;> simp only at hv <;> omega

theorem matchingOther_lt_iff (u : Fin (2 * m)) (j : Fin (2 * m - 1)) :
    matchingOther u j < u ↔ j.val < u.val := by
  dsimp only [matchingOther]
  split_ifs with h
  · simp [Fin.lt_def, h]
  · simp only [Fin.lt_def, h, iff_false]
    omega

theorem matchingOther_injective (u : Fin (2 * m)) :
    Function.Injective (matchingOther u) := fun j₁ j₂ h => by
  have hv := congrArg Fin.val h
  dsimp only [matchingOther] at hv
  split_ifs at hv <;> simp only at hv <;> exact Fin.ext (by omega)

/-- Lexicographic scan index `u * (2 * m - 1) + j` of the ordered pair `(u, j)`. -/
@[expose]
def matchingStepPos (u : Fin (2 * m)) (j : Fin (2 * m - 1)) : ℕ :=
  u.val * (2 * m - 1) + j.val

private theorem matchingStepPos_lt (u : Fin (2 * m)) (j : Fin (2 * m - 1)) :
    matchingStepPos u j < 2 * m * (2 * m - 1) := by
  have h2 : (u.val + 1) * (2 * m - 1) ≤ 2 * m * (2 * m - 1) := Nat.mul_le_mul_right _ u.isLt
  rw [Nat.add_mul, one_mul] at h2
  have := j.isLt
  dsimp only [matchingStepPos]
  omega

/-- Next scan state after finishing the edge query at `(u, j)` with accumulator `acc` and
degree flag `seen'`. -/
@[expose]
def matchingAfterEdge (u : Fin (2 * m)) (j : Fin (2 * m - 1))
    (acc seen' : Bool) : MatchingNode m :=
  if hj : j.val + 1 < 2 * m - 1 then .edgeStep u ⟨j.val + 1, hj⟩ acc seen'
  else if !seen' then .sink false
  else if hu : u.val + 1 < 2 * m then
    .edgeStep ⟨u.val + 1, hu⟩ ⟨0, Nat.zero_lt_of_lt j.isLt⟩ acc false
  else .sink acc

/-- Strictly decreasing topological rank on `MatchingNode m`. -/
@[expose]
def matchingRank : MatchingNode m → ℕ
  | .sink _ => 0
  | .edgeStep u j _ _ => 3 * (2 * m * (2 * m - 1) - 1 - matchingStepPos u j) + 3
  | .yFirst p _ => 3 * (2 * m * (2 * m - 1) - 1 - matchingStepPos p.val.fst (matchingPairIdx p)) + 2
  | .ySecond p _ =>
      3 * (2 * m * (2 * m - 1) - 1 - matchingStepPos p.val.fst (matchingPairIdx p)) + 1

theorem matchingRank_afterEdge_lt (u : Fin (2 * m))
    (j : Fin (2 * m - 1)) (acc seen' : Bool) {ph : ℕ} (hph : 1 ≤ ph) :
    matchingRank (matchingAfterEdge u j acc seen') <
      3 * (2 * m * (2 * m - 1) - 1 - matchingStepPos u j) + ph := by
  have hlt := matchingStepPos_lt u j
  dsimp only [matchingAfterEdge]
  split_ifs with hj hs hu
  · have := matchingStepPos_lt u ⟨j.val + 1, hj⟩
    dsimp only [matchingRank, matchingStepPos] at *
    omega
  · dsimp only [matchingRank]
    omega
  · have : (u.val + 1) * (2 * m - 1) = u.val * (2 * m - 1) + (2 * m - 1) :=
      Nat.succ_mul u.val (2 * m - 1)
    have := matchingStepPos_lt ⟨u.val + 1, hu⟩ ⟨0, Nat.zero_lt_of_lt j.isLt⟩
    have := j.isLt
    dsimp only [matchingRank, matchingStepPos] at *
    omega
  · dsimp only [matchingRank]
    omega

/-- Branching transition function for `matchingGraph`. -/
@[expose]
def matchingStepFn :
    MatchingNode m →
      BranchingProgram.Step (Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) Bool (MatchingNode m)
  | .sink b => .sink b
  | .edgeStep u j acc seen =>
    .branch (Sum.inl (matchingEdgeIdx u (matchingOther u j) (matchingOther_ne u j))) fun b =>
      if !b then matchingAfterEdge u j acc seen
      else if seen then .sink false
      else if hlt : matchingOther u j < u then .yFirst ⟨(u, matchingOther u j), hlt⟩ acc
      else matchingAfterEdge u j acc true
  | .yFirst p acc =>
    .branch (Sum.inr p.val.fst) fun yu =>
      if yu then .ySecond p acc else matchingAfterEdge p.val.fst (matchingPairIdx p) acc true
  | .ySecond p acc =>
    .branch (Sum.inr p.val.snd) fun yv =>
      matchingAfterEdge p.val.fst (matchingPairIdx p) (if yv then !acc else acc) true

/-- Ranked branching-program graph computing `matchingIP m` for `1 ≤ m`. -/
@[expose]
def matchingGraph (hm : 1 ≤ m) :
    BranchingProgram.Graph (Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) Bool (MatchingNode m) where
  start := .edgeStep ⟨0, by omega⟩ ⟨0, by omega⟩ false false
  node := matchingStepFn
  rank := matchingRank
  rank_lt := fun v i next a hv => by
    cases v with
    | sink b => simp [matchingStepFn] at hv
    | edgeStep u j acc seen =>
      simp only [matchingStepFn, BranchingProgram.Step.branch.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      dsimp only
      split_ifs with h1 h2 hlt
      · exact matchingRank_afterEdge_lt u j acc seen (by decide)
      · dsimp only [matchingRank]
        omega
      · have hjeq : (matchingOther u j).val = j.val := by
          have hlt' := (matchingOther_lt_iff u j).mp hlt
          simp [matchingOther, hlt']
        dsimp only [matchingRank, matchingStepPos, matchingPairIdx]
        rw [hjeq]
        omega
      · exact matchingRank_afterEdge_lt u j acc true (by decide)
    | yFirst p acc =>
      simp only [matchingStepFn, BranchingProgram.Step.branch.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      dsimp only
      split_ifs
      · dsimp only [matchingRank]
        omega
      · exact matchingRank_afterEdge_lt p.val.fst (matchingPairIdx p) acc true (by decide)
    | ySecond p acc =>
      simp only [matchingStepFn, BranchingProgram.Step.branch.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      exact matchingRank_afterEdge_lt p.val.fst (matchingPairIdx p) _ true (by decide)

variable (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool)

/-- Edge-indicator bit between vertices `u` and `v` (`false` on self-loops). -/
@[expose]
def matchingHasEdge (u v : Fin (2 * m)) : Bool :=
  if h : u ≠ v then w (Sum.inl (matchingEdgeIdx u v h)) else false

theorem matchingHasEdge_symm (u v : Fin (2 * m)) :
    matchingHasEdge w u v = matchingHasEdge w v u := by
  dsimp only [matchingHasEdge]
  by_cases h : u ≠ v
  · rw [dite_eq_left h, dite_eq_left h.symm, matchingEdgeIdx_symm u v h]
  · rw [dite_eq_right h, dite_eq_right (fun h' => h h'.symm)]

/-- Number of incident edges of `u` at scan indices `≥ k`. -/
@[expose]
def matchingDegFrom (u : Fin (2 * m)) (k : ℕ) : ℕ :=
  ((List.finRange (2 * m - 1)).drop k).countP fun j => matchingHasEdge w u (matchingOther u j)

/-- Total degree of vertex `u` in the graph encoded by `w`. -/
@[expose]
def matchingDegAll (u : Fin (2 * m)) : ℕ :=
  ((List.finRange (2 * m)).filter fun v => matchingHasEdge w u v).length

theorem matchingDegAll_eq_degFrom (u : Fin (2 * m)) :
    matchingDegAll w u = matchingDegFrom w u 0 := by
  dsimp only [matchingDegAll, matchingDegFrom]
  rw [List.drop_zero, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  -- Biject scan positions `j : Fin (2 * m - 1)` onto neighbors `v ≠ u` via `matchingOther u`.
  symm
  refine Finset.card_bij (fun j _ => matchingOther u j) (fun j hj => ?_)
    (fun _ _ _ _ h => matchingOther_injective u h) (fun v hv => ?_)
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and] at hj ⊢
    exact hj
  · simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and] at hv
    have hv_ne : v ≠ u := fun heq => by
      subst heq
      simp [matchingHasEdge] at hv
    have hv_val : v.val ≠ u.val := Fin.val_ne_of_ne hv_ne
    let j : Fin (2 * m - 1) :=
      if hlt : v.val < u.val then ⟨v.val, by omega⟩ else ⟨v.val - 1, by omega⟩
    have hj_eq : matchingOther u j = v := by
      by_cases hlt : v.val < u.val
      · simp [j, hlt, matchingOther]
      · simp only [j, hlt, ↓reduceDIte, matchingOther]
        rw [dite_eq_right (by omega)]
        exact Fin.ext (Nat.sub_add_cancel (by omega))
    exact ⟨j, by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, hj_eq]
      exact hv, hj_eq⟩

private theorem matchingStepPos_afterEdge_gt {u : Fin (2 * m)}
    {j : Fin (2 * m - 1)} {acc seen' : Bool} {u' : Fin (2 * m)} {j' : Fin (2 * m - 1)}
    {acc' seen'' : Bool} (heq : matchingAfterEdge u j acc seen' = .edgeStep u' j' acc' seen'') :
    matchingStepPos u j < matchingStepPos u' j' := by
  dsimp only [matchingAfterEdge] at heq
  split_ifs at heq with hj hs hu
  · cases heq
    dsimp only [matchingStepPos]
    omega
  · cases heq
    have : (u.val + 1) * (2 * m - 1) = u.val * (2 * m - 1) + (2 * m - 1) :=
      Nat.succ_mul u.val (2 * m - 1)
    have := j.isLt
    dsimp only [matchingStepPos]
    omega

/-- Current scan position used to bound remaining edge queries from node `v`. -/
@[expose]
def matchingCurPos : MatchingNode m → ℕ
  | .sink _ => 2 * m * (2 * m - 1)
  | .edgeStep u j _ _ => matchingStepPos u j
  | .yFirst p _ => matchingStepPos p.val.fst (matchingPairIdx p) + 1
  | .ySecond p _ => matchingStepPos p.val.fst (matchingPairIdx p) + 1

/-- From any node `v` of a compiled `matchingGraph hm`, edge coordinate `Sum.inl e` is queried at
most as many times as there are remaining scan positions `(u, j)` with `matchingEdgeIdx = e`. -/
theorem matchingGraph_edge_count (hm : 1 ≤ m)
    (Q : BranchingProgram (Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) Bool)
    (idx : MatchingNode m ≃ Fin Q.size)
    (hQsink : ∀ v b, (matchingGraph hm).node v = .sink b → Q.stepOf (idx v) = .sink b)
    (hQbranch : ∀ v i next, (matchingGraph hm).node v = .branch i next →
      Q.stepOf (idx v) = .branch i fun a => idx (next a))
    (e : Fin (m * (2 * m - 1))) :
    ∀ (r : ℕ) (v : MatchingNode m), matchingRank v = r →
      (BranchingProgram.Nodes.queryTrace w Q.nodes (idx v)).count (Sum.inl e) ≤
        #{uj : Fin (2 * m) × Fin (2 * m - 1) |
          matchingEdgeIdx uj.fst (matchingOther uj.fst uj.snd)
            (matchingOther_ne uj.fst uj.snd) = e ∧
          matchingCurPos v ≤ matchingStepPos uj.fst uj.snd} := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro v hr
    have hafter_pos : ∀ (u : Fin (2 * m)) (j : Fin (2 * m - 1)) acc seen',
        matchingStepPos u j + 1 ≤ matchingCurPos (matchingAfterEdge u j acc seen') :=
      fun u j acc seen' => by
        cases h : matchingAfterEdge u j acc seen' with
        | sink _ => exact matchingStepPos_lt u j
        | edgeStep _ _ _ _ => exact matchingStepPos_afterEdge_gt h
        | yFirst _ _ =>
          dsimp only [matchingAfterEdge] at h
          split_ifs at h
        | ySecond _ _ =>
          dsimp only [matchingAfterEdge] at h
          split_ifs at h
    -- Payload-query nodes (`yFirst`/`ySecond`) do not query `Sum.inl e` or decrease position.
    have hyStep : ∀ (v' : MatchingNode m) (i : Fin (2 * m)) (nxt : Bool → MatchingNode m),
        (matchingGraph hm).node v' = .branch (Sum.inr i) nxt →
        matchingRank v' = r →
        matchingCurPos v' ≤ matchingCurPos (nxt (w (Sum.inr i))) →
        (BranchingProgram.Nodes.queryTrace w Q.nodes (idx v')).count (Sum.inl e) ≤
          #{uj : Fin (2 * m) × Fin (2 * m - 1) |
            matchingEdgeIdx uj.fst (matchingOther uj.fst uj.snd)
              (matchingOther_ne uj.fst uj.snd) = e ∧
            matchingCurPos v' ≤ matchingStepPos uj.fst uj.snd} := fun v' i nxt hnode hrv hpos => by
      rw [BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch Q.nodes w (hQbranch v' _ _ hnode),
        List.count_cons]
      have hr' : matchingRank (nxt (w (Sum.inr i))) < r :=
        hrv ▸ (matchingGraph hm).rank_lt v' _ _ (w (Sum.inr i)) hnode
      have hih := ih _ hr' _ rfl
      have hbeq : ((Sum.inr i : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) == Sum.inl e) = false := rfl
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact hih.trans (Finset.card_le_card fun uj huj => by
        simp only [mem_filter, mem_univ, true_and] at huj ⊢
        exact ⟨huj.1, hpos.trans huj.2⟩)
    cases v with
    | sink b =>
      rw [BranchingProgram.Nodes.queryTrace_eq_of_stepOf_sink Q.nodes w (hQsink (.sink b) b rfl)]
      simp
    | edgeStep u j acc seen =>
      rw [BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch Q.nodes w
        (hQbranch (.edgeStep u j acc seen) _ _ rfl), List.count_cons]
      have hr' : matchingRank _ < matchingRank (.edgeStep u j acc seen) :=
        (matchingGraph hm).rank_lt (.edgeStep u j acc seen) _ _
          (w (Sum.inl (matchingEdgeIdx u (matchingOther u j) (matchingOther_ne u j)))) rfl
      have hih := ih _ (hr ▸ hr') _ rfl
      have hnxt_pos : matchingStepPos u j + 1 ≤
          matchingCurPos (if !w (Sum.inl (matchingEdgeIdx u (matchingOther u j)
              (matchingOther_ne u j))) then matchingAfterEdge u j acc seen
            else if seen then .sink false
            else if hlt : matchingOther u j < u then .yFirst ⟨(u, matchingOther u j), hlt⟩ acc
            else matchingAfterEdge u j acc true) := by
        split_ifs with h1 h2 hlt
        · exact hafter_pos u j acc seen
        · exact matchingStepPos_lt u j
        · have hjeq : (matchingOther u j).val = j.val := by
            simp [matchingOther, (matchingOther_lt_iff u j).mp hlt]
          simp only [matchingCurPos, matchingStepPos, matchingPairIdx, hjeq, le_rfl]
        · exact hafter_pos u j acc true
      set S := univ.filter fun uj : Fin (2 * m) × Fin (2 * m - 1) =>
        matchingEdgeIdx uj.fst (matchingOther uj.fst uj.snd)
          (matchingOther_ne uj.fst uj.snd) = e ∧
        matchingStepPos u j < matchingStepPos uj.fst uj.snd
      have hih' : _ ≤ #S := hih.trans (Finset.card_le_card fun uj huj => by
        simp only [S, mem_filter, mem_univ, true_and] at huj ⊢
        exact ⟨huj.1, show matchingStepPos u j < matchingStepPos uj.1 uj.2 by omega⟩)
      -- Charge `(u, j)` itself when its edge index equals `e`.
      by_cases heq : matchingEdgeIdx u (matchingOther u j) (matchingOther_ne u j) = e
      · simp only [beq_iff_eq.mpr (congrArg Sum.inl heq), ↓reduceIte]
        refine (Nat.add_le_add_right hih' 1).trans ?_
        rw [← Finset.card_insert_of_notMem (a := (u, j)) (s := S) (by simp [S])]
        exact Finset.card_le_card fun uj huj => by
          simp only [S, Finset.mem_insert, mem_filter, mem_univ, true_and] at huj ⊢
          rcases huj with rfl | ⟨h1, h2⟩
          · exact ⟨heq, le_rfl⟩
          · exact ⟨h1, h2.le⟩
      · simp only [beq_false_of_ne fun h => heq (Sum.inl.inj h), Bool.false_eq_true, ↓reduceIte,
          add_zero]
        exact hih'.trans (Finset.card_le_card fun uj huj => by
          simp only [S, mem_filter, mem_univ, true_and] at huj ⊢
          exact ⟨huj.1, huj.2.le⟩)
    | yFirst p acc =>
      exact hyStep (.yFirst p acc) p.val.fst _ rfl hr (by
        split_ifs
        · rfl
        · exact hafter_pos p.val.fst (matchingPairIdx p) acc true)
    | ySecond p acc =>
      exact hyStep (.ySecond p acc) p.val.snd _ rfl hr (hafter_pos p.val.fst
        (matchingPairIdx p) _ true)

end MatchingGraphCore

end Cslib.BranchingPrograms
