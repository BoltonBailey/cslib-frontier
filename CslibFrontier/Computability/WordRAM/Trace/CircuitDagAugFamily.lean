/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPrevConsumer
public import CslibFrontier.Computability.WordRAM.Trace.AdjacentRowCode
import CslibFrontier.Tactic.StrideOmega

/-!
# A circuit-DAG code family for broadcast and adjacency checks

A `pi` or `balanced` node of a `Dag` names a member of a code family and reads the raw code of
each member from the family. `AugFamily` indexes three families of small formulas that the
register-trace compiler places in such nodes, with record width `k + 1 + width` for broadcasts:

* `AugFamily.broadcastSources count k width`: the members of `broadcastCircuit.sources` for a
  broadcast keyed on the first `k` header bits and tagged by bit `k`. Each member gates one value
  bit of one record by the negated tag.
* `AugFamily.broadcastLinks count k width`: the members of `adjacentEqualityCircuit` for the same
  keys. Each compares the keys of two consecutive records, and the first member is constant
  false.
* `AugFamily.adjacentRow n a w`: the row checks `Probe.rowCheck`, whose conjunction is
  `Probe.adjacentCheck`.

`AugFamily.memberCode` writes the gates of member `t` directly by index arithmetic, through
`EqualBitsCode.gates` and `Probe.AdjacentCode.row`, without building a formula. Closed forms give
the prefix sums of `DagCodeFamilySums`. `AugFamily.inputMembers` lists the members that can read
a given input wire, as `DagCodeFamilyPrev` requires: at most two, or the `width` members gated by
one tag, when the parameters fit the input block, and all members otherwise. The `member_*_eq`
theorems identify each member with the code of the formula it stands for.

## Main definitions

* `AugFamily`, `AugFamily.memberCode`: the three families and their member codes.
* `AugFamily.sizeSum`, `AugFamily.outputSum`, `AugFamily.aritySum`: closed-form prefix sums of
  gate, output and argument counts.
* `AugFamily.inputMembers`: the members that can read an input wire.

## Main results

* The instances `DagCodeFamilySums AugFamily` and `DagCodeFamilyPrev AugFamily`.
* `AugFamily.member_broadcastSources_eq`, `AugFamily.member_broadcastLinks_eq` and
  `AugFamily.member_adjacentRow_eq` identify each member code with the code of its formula.
* `AugFamily.realizes_adjacentCheck`: a `balanced` node over `AugFamily.adjacentRow n a w`
  realizes `Probe.adjacentCheck n a w`.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits Circuits.Boolean

/-- Three parametric code families for `pi` and `balanced` nodes of a circuit DAG. -/
inductive AugFamily where
  /-- The source seeds of a broadcast over `count` records keyed on `k` bits. -/
  | broadcastSources (count k width : ℕ)
  /-- The adjacent-key links of the same broadcast. -/
  | broadcastLinks (count k width : ℕ)
  /-- The row checks of `Probe.adjacentCheck n a w`. -/
  | adjacentRow (n a w : ℕ)
  deriving DecidableEq, Inhabited

namespace AugFamily

/-- Member `t` raw circuit code for `AugFamily`. -/
def memberCode : AugFamily → ℕ → List (Circuits.Boolean.Op × List ℕ) × List ℕ
  | .broadcastSources count k width, t =>
    let R := k + 1 + width
    let n := count * R
    let bit := t / count
    let r := t % count
    ([(.not, [k + R * r]), (.and, [n, k + 1 + bit + R * r])], [n + 1])
  | .broadcastLinks count k width, t =>
    let R := k + 1 + width
    let n := count * R
    if t = 0 then ([(.const false, [])], [n])
    else
      (EqualBitsCode.gates n (fun j : Fin k => j.val + R * (t - 1))
        (fun j : Fin k => j.val + R * t), [n + 6 * k])
  | .adjacentRow n a w, t =>
    let R := (a + (w + w)) + 1
    let frag := Probe.AdjacentCode.row a w t (n * R)
    (frag.gates, [frag.output])

instance : DagCodeFamily AugFamily where
  member := memberCode

/-- Closed-form prefix sum of member gate counts. -/
def sizeSum : AugFamily → ℕ → ℕ
  | .broadcastSources _ _ _, m => 2 * m
  | .broadcastLinks _ k _, m => if m = 0 then 0 else 1 + (m - 1) * (6 * k + 1)
  | .adjacentRow _ a w, m => if m = 0 then 0 else (6 * w + 2) + (m - 1) * (12 * a + 12 * w + 9)

/-- Closed-form prefix sum of member output counts (every member has 1 output). -/
def outputSum : AugFamily → ℕ → ℕ
  | _, m => m

/-- Closed-form prefix sum of member argument counts. -/
def aritySum : AugFamily → ℕ → ℕ
  | .broadcastSources _ _ _, m => 3 * m
  | .broadcastLinks _ k _, m => if m = 0 then 0 else (m - 1) * (10 * k)
  | .adjacentRow _ a w, m => if m = 0 then 0 else (10 * w + 2) + (m - 1) * (20 * a + 20 * w + 9)

/-- Candidate members `t < m` referencing input wire `w < n`. -/
def inputMembers : AugFamily → ℕ → ℕ → ℕ → List ℕ
  | .broadcastSources count k width, n, m, w =>
    let R := k + 1 + width
    if count = 0 ∨ count * R < n ∨ width * count < m then List.range m
    else
      let r := w / R
      let off := w % R
      if off = k then (List.range width).map fun bit => r + count * bit
      else if k + 1 ≤ off then [r + count * (off - (k + 1))]
      else []
  | .broadcastLinks count k width, n, m, w =>
    let R := k + 1 + width
    if count * R < n then List.range m
    else
      let r := w / R
      let off := w % R
      if off < k then [r, r + 1] else []
  | .adjacentRow n' a w, n, m, wire =>
    let R := (a + (w + w)) + 1
    if n' * R < n then List.range m
    else
      let r := wire / R
      [r, r + 1]

/-! ### Gate counts, arities, and wire ranges of `EqualBitsCode.gates` and `AdjacentCode.row` -/

private theorem dagArity_nil : dagArity [] = 0 := rfl

private theorem dagArity_cons (x : Circuits.Boolean.Op × List ℕ)
    (xs : List (Circuits.Boolean.Op × List ℕ)) :
    dagArity (x :: xs) = x.2.length + dagArity xs := by simp [dagArity]

private theorem dagArity_append (xs ys : List (Circuits.Boolean.Op × List ℕ)) :
    dagArity (xs ++ ys) = dagArity xs + dagArity ys := by simp [dagArity]

private theorem dagArity_equalBitsCode_bitTests {k : ℕ} (frontier : ℕ) (a b : Fin k → ℕ) :
    dagArity (EqualBitsCode.bitTests frontier a b) = 8 * k := by
  simp only [EqualBitsCode.bitTests, dagArity, List.map_flatten, List.sum_flatten, List.map_ofFn,
    Function.comp_def, EqualBitsCode.bitTest, List.map_cons, List.map_nil, List.length_cons,
    List.length_nil, List.sum_cons, List.sum_nil]
  simp
  omega

private theorem dagArity_equalBitsCode_joins (frontier k : ℕ) :
    dagArity (EqualBitsCode.joins frontier k) = 2 * k := by
  simp only [EqualBitsCode.joins, dagArity, List.map_ofFn, Function.comp_def, List.length_cons,
    List.length_nil]
  simp
  omega

/-- The equality code of `k`-bit keys has `10 * k` gate arguments. -/
theorem dagArity_equalBitsCode_gates {k : ℕ} (frontier : ℕ) (a b : Fin k → ℕ) :
    dagArity (EqualBitsCode.gates frontier a b) = 10 * k := by
  simp only [EqualBitsCode.gates, dagArity_append, dagArity_equalBitsCode_bitTests,
    dagArity_equalBitsCode_joins, dagArity_cons, dagArity_nil, List.length_nil]
  omega

private theorem mem_argWires_equalBitsCode_gates {k : ℕ} {frontier : ℕ} {a b : Fin k → ℕ} {x : ℕ}
    (hx : x ∈ argWires (EqualBitsCode.gates frontier a b, [])) :
    (∃ j : Fin k, x = a j ∨ x = b j) ∨ (frontier ≤ x ∧ x < frontier + 6 * k) := by
  rw [EqualBitsCode.gates, argWires, List.mem_flatMap] at hx
  obtain ⟨g, hg, hxg⟩ := hx
  simp only [List.mem_append, List.mem_singleton] at hg
  rcases hg with (hH | rfl) | hJ
  · rw [EqualBitsCode.bitTests, List.mem_flatten] at hH
    obtain ⟨l, hl, hgl⟩ := hH
    rw [List.mem_ofFn] at hl
    obtain ⟨j, rfl⟩ := hl
    simp only [EqualBitsCode.bitTest, List.mem_cons, List.not_mem_nil, or_false] at hgl
    rcases hgl with rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxg
    · exact Or.inl ⟨j, hxg⟩
    · exact Or.inl ⟨j, Or.inl hxg⟩
    · exact Or.inl ⟨j, Or.inr hxg⟩
    all_goals rcases hxg with rfl | rfl <;> exact Or.inr ⟨by omega, by have := j.isLt; omega⟩
  · simp at hxg
  · rw [EqualBitsCode.joins, List.mem_ofFn] at hJ
    obtain ⟨j, rfl⟩ := hJ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxg
    rcases hxg with rfl | rfl <;> exact Or.inr ⟨by omega, by have := j.isLt; omega⟩

/-- The row check code has `6 * w + 2` gates for the first row and `12 * a + 12 * w + 9`
after it. -/
theorem length_row_gates (a w t frontier : ℕ) :
    (Probe.AdjacentCode.row a w t frontier).gates.length =
      if t = 0 then 6 * w + 2 else 12 * a + 12 * w + 9 := by
  unfold Probe.AdjacentCode.row
  split_ifs <;> simp [Probe.AdjacentCode.join, Probe.AdjacentCode.binary, Probe.AdjacentCode.neg,
    Probe.AdjacentCode.negate, Probe.AdjacentCode.input, Probe.AdjacentCode.compare,
    EqualBitsCode.length_gates]
  omega

/-- The output of a row check code is its last gate. -/
theorem output_row (a w t frontier : ℕ) :
    (Probe.AdjacentCode.row a w t frontier).output =
      frontier + (if t = 0 then 6 * w + 1 else 12 * a + 12 * w + 8) := by
  unfold Probe.AdjacentCode.row
  split_ifs <;> simp [Probe.AdjacentCode.join, Probe.AdjacentCode.binary, Probe.AdjacentCode.neg,
    Probe.AdjacentCode.negate, Probe.AdjacentCode.input, Probe.AdjacentCode.compare,
    EqualBitsCode.length_gates]
  omega

/-- The row check code has `10 * w + 2` gate arguments for the first row and
`20 * a + 20 * w + 9` after it. -/
theorem dagArity_row_gates (a w t frontier : ℕ) :
    dagArity (Probe.AdjacentCode.row a w t frontier).gates =
      if t = 0 then 10 * w + 2 else 20 * a + 20 * w + 9 := by
  unfold Probe.AdjacentCode.row
  split_ifs <;> simp [Probe.AdjacentCode.join, Probe.AdjacentCode.binary, Probe.AdjacentCode.neg,
    Probe.AdjacentCode.negate, Probe.AdjacentCode.input, Probe.AdjacentCode.compare,
    dagArity_append, dagArity_cons, dagArity_nil, dagArity_equalBitsCode_gates]
  omega

private def PlanWiresIn (P : ℕ → Prop) (p : Probe.AdjacentCode.Plan) : Prop :=
  ∀ f, ((f ≤ (p f).output ∧ (p f).output < f + (p f).gates.length) ∨ P (p f).output) ∧
    ∀ g ∈ (p f).gates, ∀ y ∈ g.2, (f ≤ y ∧ y < f + (p f).gates.length) ∨ P y

private theorem planWiresIn_compare {P : ℕ → Prop} {k l r : ℕ}
    (hl : ∀ y, l ≤ y → y < l + k → P y) (hr : ∀ y, r ≤ y → y < r + k → P y) :
    PlanWiresIn P (Probe.AdjacentCode.compare k l r) := fun f => by
  refine ⟨Or.inl (by simp [Probe.AdjacentCode.compare, EqualBitsCode.length_gates]),
    fun g hg y hy => ?_⟩
  rcases mem_argWires_equalBitsCode_gates (List.mem_flatMap.2 ⟨g, hg, hy⟩) with ⟨j, rfl | rfl⟩ | hge
  · exact Or.inr (hl _ (by omega) (by have := j.isLt; omega))
  · exact Or.inr (hr _ (by omega) (by have := j.isLt; omega))
  · exact Or.inl (by simp [Probe.AdjacentCode.compare, EqualBitsCode.length_gates]; omega)

private theorem planWiresIn_join {P : ℕ → Prop} {op : Circuits.Boolean.Op}
    {a b : Probe.AdjacentCode.Plan} (ha : PlanWiresIn P a) (hb : PlanWiresIn P b) :
    PlanWiresIn P (Probe.AdjacentCode.join op a b) := fun f => by
  obtain ⟨hoa, hga⟩ := ha f
  obtain ⟨hob, hgb⟩ := hb (f + (a f).gates.length)
  simp only [Probe.AdjacentCode.join, Probe.AdjacentCode.binary, List.length_append,
    List.length_singleton, List.mem_append, List.mem_singleton]
  refine ⟨Or.inl (by omega), fun g hg y hy => ?_⟩
  rcases hg with (hg | hg) | rfl
  · exact (hga g hg y hy).imp_left (by omega)
  · exact (hgb g hg y hy).imp_left (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hoa.imp_left (by omega)
    · exact hob.imp_left (by omega)

private theorem planWiresIn_neg {P : ℕ → Prop} {a : Probe.AdjacentCode.Plan}
    (ha : PlanWiresIn P a) : PlanWiresIn P (Probe.AdjacentCode.neg a) := fun f => by
  obtain ⟨hoa, hga⟩ := ha f
  simp only [Probe.AdjacentCode.neg, Probe.AdjacentCode.negate, List.length_append,
    List.length_singleton, List.mem_append, List.mem_singleton]
  refine ⟨Or.inl (by omega), fun g hg y hy => ?_⟩
  rcases hg with hg | rfl
  · exact (hga g hg y hy).imp_left (by omega)
  · simp only [List.mem_singleton] at hy; subst hy; exact hoa.imp_left (by omega)

private theorem mem_argWires_row_lt (a w t frontier x : ℕ)
    (hx : x ∈ argWires ((Probe.AdjacentCode.row a w t frontier).gates, [])) :
    (frontier ≤ x ∧ x < frontier + (Probe.AdjacentCode.row a w t frontier).gates.length) ∨
      let R := (a + (w + w)) + 1
      (R * t ≤ x ∧ x < R * (t + 1)) ∨ (0 < t ∧ R * (t - 1) ≤ x ∧ x < R * t) := by
  set R := (a + (w + w)) + 1
  let P (y : ℕ) : Prop := (R * t ≤ y ∧ y < R * (t + 1)) ∨ (0 < t ∧ R * (t - 1) ≤ y ∧ y < R * t)
  have hMul : R * (t + 1) = R * t + R := by rw [Nat.mul_add, Nat.mul_one]
  have hSub (ht : t ≠ 0) : R * t = R * (t - 1) + R := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
  have hcur {l k : ℕ} (h : R * t ≤ l ∧ l + k ≤ R * (t + 1)) : ∀ y, l ≤ y → y < l + k → P y :=
    fun _ _ _ => Or.inl (by omega)
  have hprev {l k : ℕ} (ht : t ≠ 0) (h : R * (t - 1) ≤ l ∧ l + k ≤ R * t) :
      ∀ y, l ≤ y → y < l + k → P y := fun _ _ _ => Or.inr ⟨by omega, by omega⟩
  have hIn (i : ℕ) (hi : P i) : PlanWiresIn P (Probe.AdjacentCode.input i) := fun _ =>
    ⟨Or.inr hi, fun _ hg => by simp [Probe.AdjacentCode.input] at hg⟩
  have hPlan : PlanWiresIn P (Probe.AdjacentCode.row a w t) := by
    unfold Probe.AdjacentCode.row
    dsimp only
    simp only [show a + (w + w) + 1 = R from rfl]
    split_ifs with ht
    · exact planWiresIn_join (hIn _ (Or.inl (by omega)))
        (planWiresIn_compare (hcur (by omega)) (hcur (by omega)))
    · have hS := hSub ht
      have hSame : PlanWiresIn P (Probe.AdjacentCode.compare a (R * (t - 1) + 1) (R * t + 1)) :=
        planWiresIn_compare (hprev ht (by omega)) (hcur (by omega))
      exact planWiresIn_join (hIn _ (Or.inl (by omega)))
        (planWiresIn_join
          (planWiresIn_join hSame (planWiresIn_compare (hcur (by omega)) (hprev ht (by omega))))
          (planWiresIn_join (planWiresIn_neg hSame)
            (planWiresIn_compare (hcur (by omega)) (hcur (by omega)))))
  obtain ⟨g, hg, hxg⟩ := List.mem_flatMap.1 hx
  exact (hPlan frontier).2 g hg x hxg

/-! ### `DagCodeFamilySums` and `DagCodeFamilyPrev` instances -/

private theorem dagPrefix_const_tail {w : List (Circuits.Boolean.Op × List ℕ) × List ℕ → ℕ}
    {f : ℕ → List (Circuits.Boolean.Op × List ℕ) × List ℕ} {c₀ c₁ : ℕ}
    (h0 : w (f 0) = c₀) (hs : ∀ m, w (f (m + 1)) = c₁) :
    ∀ k, (if k = 0 then 0 else c₀ + (k - 1) * c₁) = dagPrefix w f k
  | 0 => rfl
  | 1 => by rw [dagPrefix_succ, dagPrefix, h0]; simp
  | m + 2 => by
    rw [dagPrefix_succ, ← dagPrefix_const_tail h0 hs (m + 1), hs]
    simp only [Nat.succ_ne_zero, ↓reduceIte, show m + 2 - 1 = m + 1 from rfl,
      show m + 1 - 1 = m from rfl]
    ring

private theorem dagPrefix_const {w : List (Circuits.Boolean.Op × List ℕ) × List ℕ → ℕ}
    {f : ℕ → List (Circuits.Boolean.Op × List ℕ) × List ℕ} {c : ℕ} (hf : ∀ m, w (f m) = c) :
    ∀ k, c * k = dagPrefix w f k
  | 0 => rfl
  | m + 1 => by rw [dagPrefix_succ, ← dagPrefix_const hf m, hf]; ring

instance : DagCodeFamilySums AugFamily where
  memberSizeSum := sizeSum
  memberSizeSum_eq fam k := by
    cases fam with
    | broadcastSources count k' width =>
      exact dagPrefix_const (fun _ => by simp [DagCodeFamily.member, memberCode]) k
    | broadcastLinks count k' width =>
      exact dagPrefix_const_tail (by simp [DagCodeFamily.member, memberCode])
        (fun _ => by simp [DagCodeFamily.member, memberCode, EqualBitsCode.length_gates]) k
    | adjacentRow n a w =>
      exact dagPrefix_const_tail (by simp [DagCodeFamily.member, memberCode, length_row_gates])
        (fun _ => by simp [DagCodeFamily.member, memberCode, length_row_gates]) k
  memberOutputSum := outputSum
  memberOutputSum_eq fam k := by
    simpa [outputSum] using dagPrefix_const (c := 1) (fun m => by
      cases fam <;> simp only [DagCodeFamily.member, memberCode]
      · rfl
      · split_ifs <;> rfl
      · rfl) k
  memberAritySum := aritySum
  memberAritySum_eq fam k := by
    cases fam with
    | broadcastSources count k' width =>
      exact dagPrefix_const
        (fun _ => by simp [DagCodeFamily.member, memberCode, dagArity]) k
    | broadcastLinks count k' width =>
      simpa [aritySum] using dagPrefix_const_tail (c₀ := 0) (c₁ := 10 * k')
        (by simp [DagCodeFamily.member, memberCode, dagArity])
        (fun _ => by simp [DagCodeFamily.member, memberCode, dagArity_equalBitsCode_gates]) k
    | adjacentRow n a w =>
      exact dagPrefix_const_tail (by simp [DagCodeFamily.member, memberCode, dagArity_row_gates])
        (fun _ => by simp [DagCodeFamily.member, memberCode, dagArity_row_gates]) k

private theorem add_mul_div_mod {a R q : ℕ} (ha : a < R) :
    (a + R * q) % R = a ∧ (a + R * q) / R = q :=
  ⟨by stride_omega, by stride_omega⟩

private theorem mem_inputMembers_broadcastSources {count k width n m wire t : ℕ} (hwn : wire < n)
    (ht : t < m) (hmem : wire ∈ (memberCode (.broadcastSources count k width) t).2 ∨
      wire ∈ argWires (memberCode (.broadcastSources count k width) t)) :
    t ∈ inputMembers (.broadcastSources count k width) n m wire := by
  simp only [memberCode, argWires, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  unfold inputMembers; dsimp only
  set R := k + 1 + width
  by_cases hbad : count = 0 ∨ count * R < n ∨ width * count < m
  · rw [ite_eq_left hbad]; exact List.mem_range.2 ht
  · rw [ite_eq_right hbad]
    have hbit : t / count < width := by stride_omega
    have hrecomp : t % count + count * (t / count) = t := by stride_omega
    rcases hmem with rfl | rfl | rfl | rfl
    · omega
    · obtain ⟨hmod, hdiv⟩ := add_mul_div_mod (a := k) (R := R) (q := t % count) (by omega)
      rw [hmod, ite_eq_left rfl, hdiv, List.mem_map]
      exact ⟨t / count, List.mem_range.2 hbit, hrecomp⟩
    · omega
    · obtain ⟨hmod, hdiv⟩ :=
        add_mul_div_mod (a := k + 1 + t / count) (R := R) (q := t % count) (by omega)
      have hne : k + 1 + t / count ≠ k :=
        Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_add_right _ _))
      rw [hmod, ite_eq_right hne, ite_eq_left (Nat.le_add_right _ _), hdiv]
      simp [hrecomp]

private theorem mem_inputMembers_broadcastLinks {count k width n m wire t : ℕ} (hwn : wire < n)
    (ht : t < m) (hmem : wire ∈ (memberCode (.broadcastLinks count k width) t).2 ∨
      wire ∈ argWires (memberCode (.broadcastLinks count k width) t)) :
    t ∈ inputMembers (.broadcastLinks count k width) n m wire := by
  simp only [memberCode] at hmem
  unfold inputMembers; dsimp only
  set R := k + 1 + width
  by_cases hbad : count * R < n
  · rw [ite_eq_left hbad]; exact List.mem_range.2 ht
  · rw [ite_eq_right hbad]
    split_ifs at hmem with ht0
    · simp only [argWires, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_singleton, List.not_mem_nil, or_false] at hmem; omega
    · rcases hmem with hout | harg
      · simp only [List.mem_singleton] at hout; omega
      · rcases mem_argWires_equalBitsCode_gates harg with ⟨j, rfl | rfl⟩ | hge
        · obtain ⟨hmod, hdiv⟩ :=
            add_mul_div_mod (a := j.val) (R := R) (q := t - 1) (by have := j.isLt; omega)
          rw [hmod, ite_eq_left j.isLt, hdiv]; simp [show t - 1 + 1 = t by omega]
        · obtain ⟨hmod, hdiv⟩ :=
            add_mul_div_mod (a := j.val) (R := R) (q := t) (by have := j.isLt; omega)
          rw [hmod, ite_eq_left j.isLt, hdiv]; simp
        · omega

private theorem mem_inputMembers_adjacentRow {n' a w n m wire t : ℕ} (hwn : wire < n)
    (ht : t < m) (hmem : wire ∈ (memberCode (.adjacentRow n' a w) t).2 ∨
      wire ∈ argWires (memberCode (.adjacentRow n' a w) t)) :
    t ∈ inputMembers (.adjacentRow n' a w) n m wire := by
  simp only [memberCode] at hmem
  unfold inputMembers; dsimp only
  set R := a + (w + w) + 1
  by_cases hbad : n' * R < n
  · rw [ite_eq_left hbad]; exact List.mem_range.2 ht
  · rw [ite_eq_right hbad]
    rcases hmem with hout | harg
    · simp only [List.mem_singleton, output_row] at hout; omega
    · rcases mem_argWires_row_lt a w t (n' * R) wire harg with hge | hcur | ⟨htPos, hprev⟩
      · omega
      · rw [show wire / R = t by stride_omega]
        simp
      · rw [show wire / R = t - 1 by stride_omega]
        simp [show t - 1 + 1 = t by omega]

instance : DagCodeFamilyPrev AugFamily where
  inputMembers := inputMembers
  mem_inputMembers fam _ _ _ _ hwn ht hmem := by
    cases fam with
    | broadcastSources => exact mem_inputMembers_broadcastSources hwn ht hmem
    | broadcastLinks => exact mem_inputMembers_broadcastLinks hwn ht hmem
    | adjacentRow => exact mem_inputMembers_adjacentRow hwn ht hmem
  outputsAllGates fam n _ :=
    match fam with
    | .broadcastSources count k width => decide (n ≤ count * (k + 1 + width) + 1)
    | .broadcastLinks count k width => decide (n ≤ count * (k + 1 + width))
    | .adjacentRow n' a w => decide (n ≤ n' * ((a + (w + w)) + 1))
  outputsAllGates_spec fam n m h t _ w hw := by
    cases fam <;> simp only [decide_eq_true_eq] at h <;>
      simp only [DagCodeFamily.member, memberCode] at hw
    · simp only [List.mem_singleton] at hw; omega
    · split_ifs at hw <;> simp only [List.mem_singleton] at hw <;> omega
    · simp only [List.mem_singleton, output_row] at hw; omega

/-! ### Realization of `broadcastCircuit.sources`, `adjacentEqualityCircuit`, `adjacentCheck` -/

/-- A source-seed member is the code of the negated tag gating one value bit. -/
theorem member_broadcastSources_eq (count k width : ℕ) (t : Fin (width * count)) :
    DagCodeFamily.member (AugFamily.broadcastSources count k width) t.val =
      ((Formula.input (finProdFinEquiv
          ((finProdFinEquiv.symm t).2, Fin.castAdd width (Fin.last k)))).not.and
        (Formula.input (finProdFinEquiv
          ((finProdFinEquiv.symm t).2,
            Fin.natAdd (k + 1) (finProdFinEquiv.symm t).1)))).toCircuit.code := by
  rw [Probe.AdjacentCode.notAndInput_code]
  simp only [DagCodeFamily.member, memberCode, finProdFinEquiv_apply_val,
    finProdFinEquiv_symm_apply, Fin.val_castAdd, Fin.val_last, Fin.val_natAdd,
    Fin.divNat, Fin.modNat]

/-- A link member is the code of the key comparison with the previous record, and the first is
constant false. -/
theorem member_broadcastLinks_eq (count k width : ℕ) (t : Fin count) :
    DagCodeFamily.member (AugFamily.broadcastLinks count k width) t.val =
      (if h : 0 < t.val then
        (Formula.equalBits
          (fun bit : Fin k => finProdFinEquiv
            ((⟨t.val - 1, by omega⟩ : Fin count), Fin.castAdd width (Fin.castSucc bit)))
          (fun bit : Fin k => finProdFinEquiv
            (t, Fin.castAdd width (Fin.castSucc bit)))).toCircuit
      else (Formula.const false).toCircuit).code := by
  simp only [DagCodeFamily.member, memberCode]
  by_cases ht : t.val = 0
  · simp [ht, Formula.const, Formula.toCircuit, Circuit.code_comp, Circuit.code_pi,
      Circuit.code_oneGate, Circuit.appendCodes, Circuit.compCode, Circuit.compCodeWire]
  · have hpos : 0 < t.val := Nat.pos_of_ne_zero ht
    simp only [ht, ↓reduceIte, hpos, ↓reduceDIte]
    rw [Formula.code_toCircuit_equalBits]
    simp only [finProdFinEquiv_apply_val, Fin.val_castAdd, Fin.val_castSucc, Nat.mul_comm]

/-- A row member is the code of the row check `Probe.rowCheck`. -/
theorem member_adjacentRow_eq (n a w : ℕ) (t : Fin n) :
    DagCodeFamily.member (AugFamily.adjacentRow n a w) t.val =
      (Probe.rowCheck a w t).toCircuit.code := by
  have h := Probe.AdjacentCode.shiftCode_eq_compile (Probe.rowCheck a w t) 0
  rw [Probe.AdjacentCode.row_exact] at h
  have hShift : Circuit.shiftCodeWire (n * ((a + (w + w)) + 1)) 0 = id := by
    funext x
    simp [Circuit.shiftCodeWire]
  simpa only [DagCodeFamily.member, memberCode, Circuit.shiftCode, hShift, List.map_id,
    Prod.mk.eta, List.map_id', Nat.add_zero] using h.symm

/-- Realization of `(Probe.adjacentCheck n a w).toCircuit` by a `DagNode.balanced` node. -/
theorem realizes_adjacentCheck {W S : Type*} [DagWireMap W] [DagSubstMap S]
    {D : Dag W S AugFamily} {i op unit n a w : ℕ}
    (h : D.nodes[i]? = some (.balanced (n * ((a + (w + w)) + 1)) op unit n (.adjacentRow n a w)))
    (hop : op < i) (hunit : unit < i)
    (Hop : D.Realizes op (Circuit.oneGate .and id))
    (Hunit : D.Realizes unit (Formula.const (n := n * ((a + (w + w)) + 1)) true).toCircuit) :
    D.Realizes i (Probe.adjacentCheck n a w).toCircuit := by
  rw [Probe.adjacentCheck_toCircuit_eq]
  exact Dag.realizes_balanced (opC := Circuit.oneGate (σ := signature) .and id) _
    h hop hunit Hop Hunit (member_adjacentRow_eq n a w)

end AugFamily

end Cslib.WordRAM.RegisterTrace.Compiler
