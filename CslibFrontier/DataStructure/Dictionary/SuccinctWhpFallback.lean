/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpProb
import CslibFrontier.Tactic.FinsetCard

/-!
# Small-Regime Array, In-Place Slot Permutation, and CSR Fallback Model

This module develops three pure building blocks for the with-high-probability fixed-capacity
succinct dynamic dictionary (`Cslib.DataStructure.Dictionary.SuccinctWhp`):

1. **Small-regime deterministic array (`SmallDictState`)**: when `n_max < whpThreshold c`, the
   dictionary stores up to `n_max` `(present, key, value)` triples scanned in
   `n_max < whpThreshold c` deterministic steps (`failureProb = 0`).
2. **In-place cycle-following slot rearrangement (`permuteByTarget`)**: rearranges `qArr` and `vArr`
   in place across `n_max` physical slots along any injective partial map `{s < n_max | active s} →
   Fin n_max`, using a single 1-bit `active` marker array and fixed `n_max`-iteration loops. Both
   `fastMode → fallbackMode` compaction and `fallbackMode → fastMode` self-healing instantiate this
   single primitive.
3. **Compressed-sparse-row (`CsrState`) fallback dictionary and overflow-free `GoodSeedOnState`
   checker**: stores arbitrary bucket loads `(X_0, …, X_{M - 1})` (`∑ X_b ≤ n_max`) in `1 · OPT +
   o(n_max)` bits via bucket prefix sums `fbStart[0 .. M]` plus Feistel quotients and values, with
   exact `Dynamic.step` refinement for **every** seed `θ` and an overflow-free decision procedure
   for `GoodSeedOnState`.

## Main definitions

* `Cslib.DataStructure.Dictionary.SuccinctWhp.SmallDictState`, `smallScan`, `smallQuery`,
  `smallInsert`, `smallDelete`, `ValidSmallState`: deterministic small-regime dictionary model.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.permuteByTarget`: in-place cycle-following slot
  rearrangement.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.CsrState`, `csrAdjustStarts`, `csrQuery`,
  `csrInsert`, `csrDelete`, `ValidCsrState`, `checkBalancedBucketNat`, `checkGoodSeedOnState`:
  CSR fallback dictionary and self-healing eligibility checker.

## Main results

* `Cslib.DataStructure.Dictionary.SuccinctWhp.smallQuery_spec`, `smallInsert_spec`,
  `smallDelete_spec`: exact `Dynamic.step` refinement in the small regime.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.permuteByTarget_spec`: exact in-place bijection
  specification of `permuteByTarget`.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.csrAdjustStarts_zero`, `csrAdjustStarts_succ`,
  `csrQuery_spec`, `csrInsert_spec`, `csrDelete_spec`, `checkGoodSeedOnState_spec`: exact
  `Function.update` recurrence for `csrAdjustStarts`, `Dynamic.step` refinement in CSR fallback
  mode, and exact equivalence with `GoodSeedOnState`.
-/

public section

namespace Cslib.DataStructure.Dictionary.SuccinctWhp

open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Finset
open scoped BigOperators

/-! ## Section 1: Small-regime deterministic dictionary (`n_max < whpThreshold c`) -/

/-- Pure state of the small-regime bit-packed array dictionary (`0 .. n_max - 1`). -/
structure SmallDictState where
  /-- Occupancy bit (`0` = empty, non-zero = active) at slot `i < n_max`. -/
  present : ℕ → ℕ
  /-- Stored key `< U` at slot `i < n_max`. -/
  keys : ℕ → ℕ
  /-- Stored value `< V` at slot `i < n_max`. -/
  vals : ℕ → ℕ

/-- Initial empty `SmallDictState`. -/
@[expose] def emptySmallState : SmallDictState where
  present := fun _ => 0
  keys := fun _ => 0
  vals := fun _ => 0

/-- Single step of the `n_max`-slot scan at index `i`, maintaining `(foundIdx1, freeIdx1)` where `0`
encodes `none` and `idx + 1` encodes `some idx`. -/
@[expose] def smallScanStep (st : SmallDictState) (u_val i : ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  if st.present i != 0 then
    if st.keys i == u_val && acc.1 == 0 then (i + 1, acc.2) else acc
  else
    if acc.2 == 0 then (acc.1, i + 1) else acc

/-- Prefix scan over `0 .. k - 1` returning `(foundIdx1, freeIdx1)`. -/
@[expose] def smallScan (st : SmallDictState) (u_val : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 => smallScanStep st u_val k (smallScan st u_val k)

/-- Small-regime lookup of `u_val`. -/
@[expose] def smallQuery (n_max : ℕ) (st : SmallDictState) (u_val : ℕ) : Option ℕ :=
  let (f1, _) := smallScan st u_val n_max
  if f1 = 0 then none else some (st.vals (f1 - 1))

/-- Small-regime insertion / overwrite of `(u_val, v_val)`. -/
@[expose] def smallInsert (n_max : ℕ) (st : SmallDictState) (u_val v_val : ℕ) : SmallDictState :=
  let (f1, free1) := smallScan st u_val n_max
  if f1 != 0 then
    { st with vals := Function.update st.vals (f1 - 1) v_val }
  else if free1 != 0 then
    let idx := free1 - 1
    { present := Function.update st.present idx 1
      keys := Function.update st.keys idx u_val
      vals := Function.update st.vals idx v_val }
  else st

/-- Small-regime deletion of `u_val`. -/
@[expose] def smallDelete (n_max : ℕ) (st : SmallDictState) (u_val : ℕ) : SmallDictState :=
  let (f1, _) := smallScan st u_val n_max
  if f1 != 0 then
    { st with present := Function.update st.present (f1 - 1) 0 }
  else st

/-- Representation invariant relating `SmallDictState` to `dict : Dictionary.State U`. -/
@[expose] def ValidSmallState (U V n_max : ℕ) (st : SmallDictState) (dict : State U) : Prop :=
  (∀ i < n_max, st.present i ≤ 1) ∧
  (∀ i < n_max, st.present i ≠ 0 → st.keys i < U ∧ st.vals i < V) ∧
  (∀ i < n_max, ∀ j < n_max, st.present i ≠ 0 → st.present j ≠ 0 →
    st.keys i = st.keys j → i = j) ∧
  ∀ u : Fin U,
    (dict u = none ↔ ∀ i < n_max, st.present i ≠ 0 → st.keys i ≠ u.val) ∧
    ∀ v, dict u = some v ↔ ∃ i < n_max, st.present i ≠ 0 ∧ st.keys i = u.val ∧ st.vals i = v

theorem validSmallState_empty (U V n_max : ℕ) :
    ValidSmallState U V n_max emptySmallState (Dictionary.empty U) :=
  ⟨fun _ _ => Nat.zero_le 1, fun _ _ h => absurd rfl h,
    fun _ _ _ _ h => absurd rfl h, fun _ =>
      ⟨by simp [Dictionary.empty, emptySmallState],
        fun _ => by simp [Dictionary.empty, emptySmallState]⟩⟩

private theorem smallScan_props (st : SmallDictState) (u_val : ℕ) (k : ℕ) :
    let (f1, free1) := smallScan st u_val k
    (f1 = 0 ↔ ∀ i < k, st.present i ≠ 0 → st.keys i ≠ u_val) ∧
    (f1 ≠ 0 → f1 - 1 < k ∧ st.present (f1 - 1) ≠ 0 ∧ st.keys (f1 - 1) = u_val) ∧
    (free1 = 0 ↔ ∀ i < k, st.present i ≠ 0) ∧
    (free1 ≠ 0 → free1 - 1 < k ∧ st.present (free1 - 1) = 0) := by
  induction k with
  | zero => simp [smallScan]
  | succ k ih =>
    simp only [smallScan, smallScanStep, Nat.forall_lt_succ_right] at ih ⊢
    split_ifs <;> grind

/-- Small-regime lookup matches `dict u`. -/
theorem smallQuery_spec {U V n_max : ℕ} {st : SmallDictState} {dict : State U}
    (hv : ValidSmallState U V n_max st dict) (u : Fin U) :
    smallQuery n_max st u.val = dict u := by
  have hsc := smallScan_props st u.val n_max
  unfold smallQuery
  dsimp only
  split_ifs with hf0
  · exact ((hv.2.2.2 u).1.mpr (hsc.1.mp hf0)).symm
  · obtain ⟨hlt, hp, hk⟩ := hsc.2.1 hf0
    exact ((hv.2.2.2 u).2 _).mpr ⟨_, hlt, hp, hk, rfl⟩ |>.symm

/-- The `none` clause of an option-valued slot map follows from its `some` clause. -/
private theorem map_of_some_iff {o : Option ℕ} {A B : ℕ → Prop} {K W : ℕ → ℕ} {q : ℕ}
    (h : ∀ v, o = some v ↔ ∃ i, A i ∧ B i ∧ K i = q ∧ W i = v) :
    (o = none ↔ ∀ i, A i → B i → K i ≠ q) ∧
      ∀ v, o = some v ↔ ∃ i, A i ∧ B i ∧ K i = q ∧ W i = v :=
  ⟨⟨fun ho i ha hb hq => by simpa [ho] using (h (W i)).mpr ⟨i, ha, hb, hq, rfl⟩, fun hall => by
    cases ho : o with
    | none => rfl
    | some v =>
      obtain ⟨i, ha, hb, hq, -⟩ := (h v).mp ho
      exact absurd hq (hall i ha hb)⟩, h⟩

/-- Small-regime deletion preserves `ValidSmallState` and refines `Function.update dict u none`. -/
theorem smallDelete_spec {U V n_max : ℕ} {st : SmallDictState} {dict : State U}
    (hv : ValidSmallState U V n_max st dict) (u : Fin U) :
    ValidSmallState U V n_max (smallDelete n_max st u.val) (Function.update dict u none) := by
  obtain ⟨hp_le, hkv, hinj, hmap⟩ := hv
  have hsc := smallScan_props st u.val n_max
  unfold smallDelete
  by_cases hf0 : (smallScan st u.val n_max).1 = 0
  · simp only [hf0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [Function.update_eq_self_iff.mpr ((hmap u).1.mpr (hsc.1.mp hf0)).symm]
    exact ⟨hp_le, hkv, hinj, hmap⟩
  · obtain ⟨hidx_lt, hp_idx, hk_idx⟩ := hsc.2.1 hf0
    simp only [bne_iff_ne, ne_eq, hf0, not_false_eq_true, ↓reduceIte]
    clear hsc
    refine ⟨by grind, by grind, by grind, fun x => map_of_some_iff fun v => ?_⟩
    simp only [Function.update_apply]; grind [Fin.ext_iff]

/-- Small-regime insertion preserves `ValidSmallState` and refines
`Function.update dict u (some v)` whenever `Dynamic.valid V n_max dict (.insert u v)`. -/
theorem smallInsert_spec {U V n_max : ℕ} {st : SmallDictState} {dict : State U}
    (hv : ValidSmallState U V n_max st dict) {u : Fin U} {v : ℕ}
    (hvalid : Dynamic.valid V n_max dict (.insert u v)) :
    ValidSmallState U V n_max (smallInsert n_max st u.val v)
      (Function.update dict u (some v)) := by
  obtain ⟨hcap, hv_lt⟩ := hvalid
  obtain ⟨hp_le, hkv, hinj, hmap⟩ := hv
  have hsc := smallScan_props st u.val n_max
  unfold smallInsert
  set p := smallScan st u.val n_max
  by_cases hf0 : p.1 = 0
  · have hnone_u : dict u = none := (hmap u).1.mpr (hsc.1.mp hf0)
    have hfr_ne : p.2 ≠ 0 := by
      intro hfr0
      have hall_act := hsc.2.2.1.mp hfr0
      let toKey : Fin n_max → Fin U := fun i =>
        ⟨st.keys i.val, (hkv i.val i.isLt (hall_act i.val i.isLt)).1⟩
      have hle : n_max ≤ #(Dictionary.dom dict) := by
        simpa using card_le_card_of_injOn (s := univ) toKey
          (fun i _ => by_contra fun hnot =>
            (hmap (toKey i)).1.mp (Dictionary.notMem_dom_iff.mp hnot)
              i.val i.isLt (hall_act i.val i.isLt) rfl)
          (fun i _ j _ heq => Fin.ext (hinj i.val i.isLt j.val j.isLt
            (hall_act i.val i.isLt) (hall_act j.val j.isLt) (congrArg Fin.val heq)))
      rcases hcap with hlt | hsome
      · omega
      · simp [hnone_u] at hsome
    obtain ⟨hidx_lt, hp0_idx⟩ := hsc.2.2.2 hfr_ne
    have hfree := hsc.1.mp hf0
    clear hsc hcap hnone_u
    simp only [hf0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq,
      hfr_ne, not_false_eq_true]
    refine ⟨by grind, by grind, by grind, fun x => map_of_some_iff fun w => ?_⟩
    simp only [Function.update_apply]; grind [Fin.ext_iff]
  · obtain ⟨hidx_lt, hp_idx, hk_idx⟩ := hsc.2.1 hf0
    simp only [bne_iff_ne, ne_eq, hf0, not_false_eq_true, ↓reduceIte]
    clear hsc hcap
    refine ⟨hp_le, by grind, hinj, fun x => map_of_some_iff fun w => ?_⟩
    simp only [Function.update_apply]; grind [Fin.ext_iff]

/-! ## Section 2: In-place cycle-following slot rearrangement (`permuteByTarget`) -/

/-- State tuple `(running, curDest, curQ, curV, act, qArr, vArr)` for `permuteInnerStep`. -/
abbrev PermChainState := Bool × ℕ × ℕ × ℕ × (ℕ → Bool) × (ℕ → ℕ) × (ℕ → ℕ)

/-- Single step of a cycle-following chain along `dest`. -/
@[expose] def permuteInnerStep (dest : ℕ → ℕ) (st : PermChainState) : PermChainState :=
  let (running, curDest, curQ, curV, act, qArr, vArr) := st
  if !running then st
  else if act curDest then
    let nxtDest := dest curDest
    let nxtQ := qArr curDest
    let nxtV := vArr curDest
    (true, nxtDest, nxtQ, nxtV,
      Function.update act curDest false,
      Function.update qArr curDest curQ,
      Function.update vArr curDest curV)
  else
    (false, curDest, curQ, curV, act,
      Function.update qArr curDest curQ,
      Function.update vArr curDest curV)

/-- Run `k` steps of `permuteInnerStep`. -/
@[expose] def permuteInnerLoop (dest : ℕ → ℕ) : ℕ → PermChainState → PermChainState
  | 0, st => st
  | k + 1, st => permuteInnerLoop dest k (permuteInnerStep dest st)

/-- Outer step at source slot `s`: if `act s` is still `true`, extracts `(qArr s, vArr s)` and runs
`n_max` inner chain steps. -/
@[expose] def permuteOuterStep (n_max : ℕ) (dest : ℕ → ℕ) (s : ℕ)
    (triple : (ℕ → Bool) × (ℕ → ℕ) × (ℕ → ℕ)) :
    (ℕ → Bool) × (ℕ → ℕ) × (ℕ → ℕ) :=
  let (act, qArr, vArr) := triple
  if act s then
    let st₀ : PermChainState :=
      (true, dest s, qArr s, vArr s, Function.update act s false, qArr, vArr)
    let (_, _, _, _, act', qArr', vArr') := permuteInnerLoop dest n_max st₀
    (act', qArr', vArr')
  else triple

/-- Run `permuteOuterStep` across `s = 0 .. k - 1`. -/
@[expose] def permuteOuterLoop (n_max : ℕ) (dest : ℕ → ℕ) :
    ℕ → (ℕ → Bool) × (ℕ → ℕ) × (ℕ → ℕ) → (ℕ → Bool) × (ℕ → ℕ) × (ℕ → ℕ)
  | 0, triple => triple
  | k + 1, triple => permuteOuterStep n_max dest k (permuteOuterLoop n_max dest k triple)

/-- Rearrange `(qArr, vArr)` in place across `0 .. n_max - 1` so every `s < n_max` with
`act₀ s = true` lands at `dest s`. -/
@[expose] def permuteByTarget (n_max : ℕ) (dest : ℕ → ℕ) (act₀ : ℕ → Bool)
    (qArr vArr : ℕ → ℕ) : (ℕ → ℕ) × (ℕ → ℕ) :=
  let actInit : ℕ → Bool := fun i => decide (i < n_max) && act₀ i
  let (_, qArr', vArr') := permuteOuterLoop n_max dest n_max (actInit, qArr, vArr)
  (qArr', vArr')

/-- Invariant of the in-place permutation arrays: elements in `placed` are at their target
destinations, elements in `A₀ \ extracted` are still active at their original positions, and all
entries satisfy `(Q_bnd, V_bnd)`. The idle (outer) invariant is `extracted = placed`; the active
chain invariant is `extracted = insert p_cur placed`. -/
private def PermArrInv (dest : ℕ → ℕ) (A₀ placed extracted : Finset ℕ)
    (q₀ v₀ : ℕ → ℕ) (Q_bnd V_bnd : ℕ)
    (act : ℕ → Bool) (qArr vArr : ℕ → ℕ) : Prop :=
  placed ⊆ A₀ ∧
  (∀ i, act i = true ↔ i ∈ A₀ \ extracted) ∧
  (∀ s ∈ A₀ \ extracted, qArr s = q₀ s ∧ vArr s = v₀ s) ∧
  (∀ p ∈ placed, qArr (dest p) = q₀ p ∧ vArr (dest p) = v₀ p) ∧
  (∀ i, qArr i < Q_bnd ∧ vArr i < V_bnd)

private theorem PermArrInv.extract {dest : ℕ → ℕ} {A₀ placed extracted : Finset ℕ}
    {q₀ v₀ : ℕ → ℕ} {Q_bnd V_bnd : ℕ} {act : ℕ → Bool} {qArr vArr : ℕ → ℕ}
    (h : PermArrInv dest A₀ placed extracted q₀ v₀ Q_bnd V_bnd act qArr vArr)
    {x : ℕ} (hx : act x = true) :
    x ∈ A₀ \ extracted ∧ qArr x = q₀ x ∧ vArr x = v₀ x ∧
    PermArrInv dest A₀ placed (insert x extracted) q₀ v₀ Q_bnd V_bnd
      (Function.update act x false) qArr vArr := by
  have hx_mem : x ∈ A₀ \ extracted := (h.2.1 x).mp hx
  refine ⟨hx_mem, (h.2.2.1 x hx_mem).1, (h.2.2.1 x hx_mem).2,
    h.1, fun i => ?_, fun s hs => h.2.2.1 s (by simp_all), h.2.2.2.1, h.2.2.2.2⟩
  by_cases hi : i = x <;> simp [hi, h.2.1 i]

private theorem PermArrInv.place {dest : ℕ → ℕ} {A₀ placed extracted : Finset ℕ}
    {q₀ v₀ : ℕ → ℕ} {Q_bnd V_bnd : ℕ} {act : ℕ → Bool} {qArr vArr : ℕ → ℕ}
    (hinj : ∀ s₁ ∈ A₀, ∀ s₂ ∈ A₀, dest s₁ = dest s₂ → s₁ = s₂)
    (hqv₀ : ∀ i, q₀ i < Q_bnd ∧ v₀ i < V_bnd)
    {p : ℕ} (hp : p ∈ A₀ \ placed)
    (h : PermArrInv dest A₀ placed extracted q₀ v₀ Q_bnd V_bnd act qArr vArr)
    (hnd : dest p ∉ A₀ \ extracted) :
    PermArrInv dest A₀ (insert p placed) extracted q₀ v₀ Q_bnd V_bnd
      act (Function.update qArr (dest p) (q₀ p)) (Function.update vArr (dest p) (v₀ p)) := by
  obtain ⟨hpA, hp_np⟩ := mem_sdiff.mp hp
  refine ⟨insert_subset_iff.mpr ⟨hpA, h.1⟩, h.2.1,
    fun s hs => by have hne : s ≠ dest p := fun heq => hnd (heq ▸ hs); simp [hne, h.2.2.1 s hs],
    fun r hr => ?_, fun i => by by_cases hi : i = dest p <;> simp [hi, hqv₀ p, h.2.2.2.2 i]⟩
  rcases mem_insert.mp hr with rfl | hr_old
  · simp
  · have hne : dest r ≠ dest p := fun hd => hp_np (hinj r (h.1 hr_old) p hpA hd ▸ hr_old)
    simp [hne, h.2.2.2.1 r hr_old]

private theorem permuteInnerLoop_spec {dest : ℕ → ℕ} {A₀ : Finset ℕ}
    (hinj : ∀ s₁ ∈ A₀, ∀ s₂ ∈ A₀, dest s₁ = dest s₂ → s₁ = s₂)
    {q₀ v₀ : ℕ → ℕ} {Q_bnd V_bnd : ℕ}
    (hqv₀ : ∀ i, q₀ i < Q_bnd ∧ v₀ i < V_bnd) :
    ∀ (k : ℕ) (pending : Option ℕ) (curDest curQ curV : ℕ)
      (act : ℕ → Bool) (qArr vArr : ℕ → ℕ) (placed : Finset ℕ),
      (match pending with
      | none => PermArrInv dest A₀ placed placed q₀ v₀ Q_bnd V_bnd act qArr vArr
      | some p =>
        p ∈ A₀ \ placed ∧
        #(A₀ \ insert p placed) + 1 ≤ k ∧
        curDest = dest p ∧ curQ = q₀ p ∧ curV = v₀ p ∧
        PermArrInv dest A₀ placed (insert p placed) q₀ v₀ Q_bnd V_bnd act qArr vArr) →
      let st' := permuteInnerLoop dest k (pending.isSome, curDest, curQ, curV, act, qArr, vArr)
      ∃ placed', placed ⊆ placed' ∧ (∀ p ∈ pending, p ∈ placed') ∧
        PermArrInv dest A₀ placed' placed' q₀ v₀ Q_bnd V_bnd
          st'.2.2.2.2.1 st'.2.2.2.2.2.1 st'.2.2.2.2.2.2 := by
  intro k
  induction k with
  | zero =>
    rintro (_ | p) curDest curQ curV act qArr vArr placed hinv
    · exact ⟨placed, Subset.rfl, (fun _ hp => nomatch hp), hinv⟩
    · omega
  | succ k ih =>
    rintro (_ | p) curDest curQ curV act qArr vArr placed hinv
    · exact ih none curDest curQ curV act qArr vArr placed hinv
    · obtain ⟨hp, hk_le, rfl, rfl, rfl, hinv⟩ := hinv
      set extSet := insert p placed
      dsimp only [permuteInnerLoop, Option.isSome_some, permuteInnerStep]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hact_d : act (dest p)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hnd : dest p ∉ A₀ \ extSet := fun hm =>
          Bool.false_ne_true (hact_d.symm.trans ((hinv.2.1 _).mpr hm))
        obtain ⟨placed', hsub', -, hout'⟩ := ih none (dest p) (q₀ p) (v₀ p) act
          (Function.update qArr (dest p) (q₀ p)) (Function.update vArr (dest p) (v₀ p))
          extSet (hinv.place hinj hqv₀ hp hnd)
        exact ⟨placed', (subset_insert _ _).trans hsub',
          fun _ hmem => hsub' (Option.mem_some_iff.mp hmem ▸ mem_insert_self p placed), hout'⟩
      · simp only [↓reduceIte]
        obtain ⟨hd_mem, hqd, hvd, hinv_ext⟩ := hinv.extract hact_d
        have hcard_lt : #(A₀ \ insert (dest p) extSet) < #(A₀ \ extSet) := by
          rw [show A₀ \ insert (dest p) extSet = (A₀ \ extSet).erase (dest p) by
            ext x; simp [mem_sdiff, mem_insert, and_left_comm]]
          exact card_erase_lt_of_mem hd_mem
        rw [hqd, hvd]
        obtain ⟨placed', hsub', -, hout'⟩ := ih (some (dest p)) (dest (dest p))
          (q₀ (dest p)) (v₀ (dest p)) (Function.update act (dest p) false)
          (Function.update qArr (dest p) (q₀ p)) (Function.update vArr (dest p) (v₀ p))
          extSet ⟨hd_mem, by omega, rfl, rfl, rfl, hinv_ext.place hinj hqv₀ hp (by simp)⟩
        exact ⟨placed', (subset_insert _ _).trans hsub',
          fun _ hmem => hsub' (Option.mem_some_iff.mp hmem ▸ mem_insert_self p placed), hout'⟩

/-- **Exact in-place permutation theorem (`permuteByTarget_spec`)**:
if `dest` is injective on `A₀ = {s < n_max | act₀ s = true}` and maps `A₀` into `< n_max`, then
`permuteByTarget` places `(q₀ s, v₀ s)` at `dest s` for every `s ∈ A₀` while preserving global
value bounds `(Q_bnd, V_bnd)`. -/
theorem permuteByTarget_spec {n_max : ℕ} {dest : ℕ → ℕ} {act₀ : ℕ → Bool}
    {q₀ v₀ : ℕ → ℕ} {Q_bnd V_bnd : ℕ}
    (hinj : ∀ s₁ < n_max, ∀ s₂ < n_max, act₀ s₁ = true → act₀ s₂ = true →
      dest s₁ = dest s₂ → s₁ = s₂)
    (hqv₀ : ∀ i, q₀ i < Q_bnd ∧ v₀ i < V_bnd) :
    let (q', v') := permuteByTarget n_max dest act₀ q₀ v₀
    (∀ s < n_max, act₀ s = true → q' (dest s) = q₀ s ∧ v' (dest s) = v₀ s) ∧
    (∀ i, q' i < Q_bnd ∧ v' i < V_bnd) := by
  let A₀ : Finset ℕ := (range n_max).filter fun s => act₀ s = true
  have hA₀_lt : ∀ s ∈ A₀, s < n_max := fun s hs => mem_range.mp (mem_filter.mp hs).1
  have hinj_A : ∀ s₁ ∈ A₀, ∀ s₂ ∈ A₀, dest s₁ = dest s₂ → s₁ = s₂ := fun s₁ h₁ s₂ h₂ hd =>
    hinj s₁ (hA₀_lt s₁ h₁) s₂ (hA₀_lt s₂ h₂) (mem_filter.mp h₁).2 (mem_filter.mp h₂).2 hd
  let actInit : ℕ → Bool := fun i => decide (i < n_max) && act₀ i
  have houter : ∀ k ≤ n_max,
      let (act_k, q_k, v_k) := permuteOuterLoop n_max dest k (actInit, q₀, v₀)
      ∃ placed, (∀ s ∈ A₀, s < k → s ∈ placed) ∧
        PermArrInv dest A₀ placed placed q₀ v₀ Q_bnd V_bnd act_k q_k v_k := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨∅, fun _ _ hs => absurd hs (Nat.not_lt_zero _), empty_subset _,
        fun i => by simp [actInit, A₀], fun _ _ => ⟨rfl, rfl⟩,
        fun _ hp => absurd hp (notMem_empty _), hqv₀⟩
    | succ k ih =>
      obtain ⟨placed, hcov, hout⟩ := ih (Nat.le_of_succ_le hk)
      dsimp only [permuteOuterLoop, permuteOuterStep]
      set tr := permuteOuterLoop n_max dest k (actInit, q₀, v₀)
      cases hact_k : tr.1 k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨placed, fun s hsA hslt => ?_, hout⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hslt with hlt | rfl
        · exact hcov s hsA hlt
        · by_contra hnp
          exact Bool.false_ne_true (hact_k.symm.trans ((hout.2.1 s).mpr (mem_sdiff.mpr ⟨hsA, hnp⟩)))
      · simp only [↓reduceIte]
        obtain ⟨hk_mem, hqk, hvk, hout_ext⟩ := hout.extract hact_k
        have hcard_le : #(A₀ \ insert k placed) + 1 ≤ n_max := by
          have hsub : A₀ \ insert k placed ⊆ (range n_max).erase k := fun x hx =>
            mem_erase.mpr ⟨fun h => (mem_sdiff.mp hx).2 (h ▸ mem_insert_self _ _),
              mem_range.mpr (hA₀_lt x (mem_sdiff.mp hx).1)⟩
          have hkm : k ∈ range n_max := mem_range.mpr (by omega)
          finset_card [card_range n_max]
        obtain ⟨placed', hpl_sub, hk_in, hout'⟩ := permuteInnerLoop_spec hinj_A hqv₀ n_max
          (some k) (dest k) (tr.2.1 k) (tr.2.2 k) (Function.update tr.1 k false) tr.2.1 tr.2.2
          placed ⟨hk_mem, hcard_le, rfl, hqk, hvk, hout_ext⟩
        refine ⟨placed', fun s hsA hslt => ?_, hout'⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hslt with hlt | rfl
        · exact hpl_sub (hcov s hsA hlt)
        · exact hk_in s rfl
  obtain ⟨placed, hcov, hout⟩ := houter n_max le_rfl
  exact ⟨fun s hs_lt hact_s => hout.2.2.2.1 s (hcov s (mem_filter.mpr ⟨mem_range.mpr hs_lt, hact_s⟩)
    hs_lt), hout.2.2.2.2⟩

/-! ## Section 3: Compressed-sparse-row (`CsrState`) fallback dictionary and `GoodSeedOnState` -/

/-- Compressed-sparse-row bucket fallback state over `M = numBucketsWhp n_max` Feistel buckets. -/
structure CsrState where
  /-- Bucket boundary prefix sums `fbStart 0 = 0 ≤ fbStart 1 ≤ … ≤ fbStart M ≤ n_max`. -/
  fbStart : ℕ → ℕ
  /-- Stored Feistel quotients `< 2 ^ quotBitsWhp U n_max`. -/
  qArr : ℕ → ℕ
  /-- Stored values `< V`. -/
  vArr : ℕ → ℕ

/-- Scan `len` slots starting at `lo` for `qArr (lo + k) == q_val`, returning `0` if absent or
`(lo + k) + 1` for the matching index. -/
@[expose] def csrScanRange (qArr : ℕ → ℕ) (lo q_val : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 =>
    let prev := csrScanRange qArr lo q_val len
    if prev != 0 then prev
    else if qArr (lo + len) == q_val then (lo + len) + 1
    else 0

/-- Shift `(qArr, vArr)` down by 1 across `i₀ .. i₀ + cnt - 1`
(`arr'[i₀ + k] = arr[i₀ + k + 1]`). -/
@[expose] def csrShiftDown (i₀ : ℕ) : ℕ → (ℕ → ℕ) × (ℕ → ℕ) → (ℕ → ℕ) × (ℕ → ℕ)
  | 0, p => p
  | cnt + 1, p =>
    let (q1, v1) := csrShiftDown i₀ cnt p
    let pos := i₀ + cnt
    (Function.update q1 pos (q1 (pos + 1)), Function.update v1 pos (v1 (pos + 1)))

/-- Shift `(qArr, vArr)` up by 1 from `N` down across `cnt` elements (`idx = N - k`). -/
@[expose] def csrShiftUp (N : ℕ) : ℕ → (ℕ → ℕ) × (ℕ → ℕ) → (ℕ → ℕ) × (ℕ → ℕ)
  | 0, p => p
  | cnt + 1, p =>
    let (q1, v1) := csrShiftUp N cnt p
    let idx := N - cnt
    (Function.update q1 idx (q1 (idx - 1)), Function.update v1 idx (v1 (idx - 1)))

/-- Adjust `fbStart (b + 1 + k)` by `-1` (if `dec = true`) or `+1` (if `dec = false`) for
`k = 0 .. cnt - 1`. Defined directly by range membership `[b + 1, b + 1 + cnt)` so each
lookup evaluates `f x` at most once (`O(1)` overhead per update rather than `Θ(2 ^ cnt)`
eta-expanded `Function.update` recursion). -/
@[expose] def csrAdjustStarts (b : ℕ) (dec : Bool) (cnt : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  if b + 1 ≤ x ∧ x < b + 1 + cnt then
    if dec then f x - 1 else f x + 1
  else
    f x

/-- CSR fallback lookup of `(b, q_val)`. -/
@[expose] def csrQuery (csr : CsrState) (b q_val : ℕ) : Option ℕ :=
  let lo := csr.fbStart b
  let len := csr.fbStart (b + 1) - lo
  let f1 := csrScanRange csr.qArr lo q_val len
  if f1 = 0 then none else some (csr.vArr (f1 - 1))

/-- CSR fallback deletion of `(b, q_val)` across `M` buckets. -/
@[expose] def csrDelete (M : ℕ) (csr : CsrState) (b q_val : ℕ) : CsrState :=
  let lo := csr.fbStart b
  let len := csr.fbStart (b + 1) - lo
  let f1 := csrScanRange csr.qArr lo q_val len
  if f1 != 0 then
    let i₀ := f1 - 1
    let N := csr.fbStart M
    let (q', v') := csrShiftDown i₀ (N - 1 - i₀) (csr.qArr, csr.vArr)
    let fb' := csrAdjustStarts b true (M - b) csr.fbStart
    ⟨fb', q', v'⟩
  else csr

/-- CSR fallback insertion / overwrite of `(b, q_val, v_val)` across `M` buckets. -/
@[expose] def csrInsert (M : ℕ) (csr : CsrState) (b q_val v_val : ℕ) : CsrState :=
  let lo := csr.fbStart b
  let hi := csr.fbStart (b + 1)
  let f1 := csrScanRange csr.qArr lo q_val (hi - lo)
  if f1 != 0 then
    { csr with vArr := Function.update csr.vArr (f1 - 1) v_val }
  else
    let N := csr.fbStart M
    let (q1, v1) := csrShiftUp N (N - hi) (csr.qArr, csr.vArr)
    let q' := Function.update q1 hi q_val
    let v' := Function.update v1 hi v_val
    let fb' := csrAdjustStarts b false (M - b) csr.fbStart
    ⟨fb', q', v'⟩

/-- Exact invariant relating `CsrState` to `dict : Dictionary.State U` under bucket hash `h1`. -/
@[expose] def ValidCsrState (U V n_max : ℕ) (h1 : ℕ → ℕ) (csr : CsrState)
    (dict : State U) : Prop :=
  let M := numBucketsWhp n_max
  csr.fbStart 0 = 0 ∧
  (∀ b < M, csr.fbStart b ≤ csr.fbStart (b + 1)) ∧
  csr.fbStart M ≤ n_max ∧
  (∀ b < M, ∀ i, csr.fbStart b ≤ i → i < csr.fbStart (b + 1) →
    let u_val := feistelReconstruct (bWhp n_max) h1 b (csr.qArr i)
    u_val < U ∧
    feistelBucket (bWhp n_max) h1 u_val = b ∧
    keyQuotient (bWhp n_max) u_val = csr.qArr i ∧
    csr.qArr i < 2 ^ quotBitsWhp U n_max ∧
    csr.vArr i < V) ∧
  (∀ b < M, ∀ i j, csr.fbStart b ≤ i → i < csr.fbStart (b + 1) →
    csr.fbStart b ≤ j → j < csr.fbStart (b + 1) → csr.qArr i = csr.qArr j → i = j) ∧
  ∀ u : Fin U,
    let b := feistelBucket (bWhp n_max) h1 u.val
    let q := keyQuotient (bWhp n_max) u.val
    (dict u = none ↔ ∀ i, csr.fbStart b ≤ i → i < csr.fbStart (b + 1) → csr.qArr i ≠ q) ∧
    ∀ v, dict u = some v ↔
      ∃ i, csr.fbStart b ≤ i ∧ i < csr.fbStart (b + 1) ∧ csr.qArr i = q ∧ csr.vArr i = v

theorem fbStart_mono_of_adj {M : ℕ} {f : ℕ → ℕ} (hadj : ∀ b < M, f b ≤ f (b + 1)) :
    ∀ a b, a ≤ b → b ≤ M → f a ≤ f b := by
  intro a b hab hbM
  induction b with
  | zero => exact (Nat.le_zero.mp hab) ▸ le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (hadj b (by omega))

private theorem csr_slot_bucket_unique {M i b₁ b₂ : ℕ} {f : ℕ → ℕ}
    (hmono : ∀ a b, a ≤ b → b ≤ M → f a ≤ f b)
    (hb₁ : b₁ < M) (hb₂ : b₂ < M)
    (hlo₁ : f b₁ ≤ i) (hhi₁ : i < f (b₁ + 1))
    (hlo₂ : f b₂ ≤ i) (hhi₂ : i < f (b₂ + 1)) : b₁ = b₂ := by
  rcases lt_trichotomy b₁ b₂ with hlt | heq | hgt
  · exact (hhi₁.not_ge ((hmono _ _ hlt hb₂.le).trans hlo₂)).elim
  · exact heq
  · exact (hhi₂.not_ge ((hmono _ _ hgt hb₁.le).trans hlo₁)).elim

private theorem csrScanRange_props (qArr : ℕ → ℕ) (lo q_val len : ℕ) :
    let f1 := csrScanRange qArr lo q_val len
    (f1 = 0 ↔ ∀ i, lo ≤ i → i < lo + len → qArr i ≠ q_val) ∧
    (f1 ≠ 0 → lo ≤ f1 - 1 ∧ f1 - 1 < lo + len ∧ qArr (f1 - 1) = q_val) := by
  induction len with
  | zero => simp only [csrScanRange]; grind
  | succ len ih =>
    simp only [csrScanRange] at ih ⊢
    split_ifs <;> grind

private theorem csr_scan_bucket {U V n_max : ℕ} {h1 : ℕ → ℕ} {csr : CsrState} {dict : State U}
    (hv : ValidCsrState U V n_max h1 csr dict) (u : Fin U) :
    let b := feistelBucket (bWhp n_max) h1 u.val
    let q := keyQuotient (bWhp n_max) u.val
    let hit := csrScanRange csr.qArr (csr.fbStart b) q (csr.fbStart (b + 1) - csr.fbStart b)
    (hit = 0 ↔ dict u = none) ∧
    (hit ≠ 0 → csr.fbStart b ≤ hit - 1 ∧ hit - 1 < csr.fbStart (b + 1) ∧
      csr.qArr (hit - 1) = q) := by
  have h := csrScanRange_props csr.qArr (csr.fbStart (feistelBucket (bWhp n_max) h1 u.val))
    (keyQuotient (bWhp n_max) u.val)
    (csr.fbStart (feistelBucket (bWhp n_max) h1 u.val + 1) -
      csr.fbStart (feistelBucket (bWhp n_max) h1 u.val))
  rw [Nat.add_sub_of_le (hv.2.1 _ (feistelBucket_lt ..))] at h
  exact ⟨h.1.trans (hv.2.2.2.2.2 u).1.symm, h.2⟩

theorem csrShiftDown_apply (i₀ cnt : ℕ) (qArr vArr : ℕ → ℕ) (x : ℕ) :
    (csrShiftDown i₀ cnt (qArr, vArr)).1 x =
      (if i₀ ≤ x ∧ x < i₀ + cnt then qArr (x + 1) else qArr x) ∧
    (csrShiftDown i₀ cnt (qArr, vArr)).2 x =
      (if i₀ ≤ x ∧ x < i₀ + cnt then vArr (x + 1) else vArr x) := by
  induction cnt generalizing x with
  | zero => simp [csrShiftDown]
  | succ cnt ih =>
    dsimp only [csrShiftDown]
    grind

theorem csrShiftUp_apply (N cnt : ℕ) (hcnt : cnt ≤ N) (qArr vArr : ℕ → ℕ) (x : ℕ) :
    (csrShiftUp N cnt (qArr, vArr)).1 x =
      (if N - cnt < x ∧ x ≤ N then qArr (x - 1) else qArr x) ∧
    (csrShiftUp N cnt (qArr, vArr)).2 x =
      (if N - cnt < x ∧ x ≤ N then vArr (x - 1) else vArr x) := by
  induction cnt generalizing x with
  | zero => simp [csrShiftUp]
  | succ cnt ih =>
    dsimp only [csrShiftUp]
    have := ih (by omega)
    grind

/-- Zero-step identity for `csrAdjustStarts`. -/
theorem csrAdjustStarts_zero (b : ℕ) (dec : Bool) (f : ℕ → ℕ) :
    csrAdjustStarts b dec 0 f = f := by
  funext x
  simp only [csrAdjustStarts]
  split_ifs <;> omega

/-- One-step `Function.update` recurrence for `csrAdjustStarts`, matching the imperative
in-place bucket-start adjustment loop. -/
theorem csrAdjustStarts_succ (b : ℕ) (dec : Bool) (cnt : ℕ) (f : ℕ → ℕ) :
    csrAdjustStarts b dec (cnt + 1) f =
      Function.update (csrAdjustStarts b dec cnt f) (b + 1 + cnt)
        (if dec then csrAdjustStarts b dec cnt f (b + 1 + cnt) - 1
         else csrAdjustStarts b dec cnt f (b + 1 + cnt) + 1) := by
  funext x
  grind [csrAdjustStarts, Function.update_apply]

private theorem csrAdjustStarts_apply {b M : ℕ} (hb : b < M) (dec : Bool)
    (f : ℕ → ℕ) (x : ℕ) :
    csrAdjustStarts b dec (M - b) f x =
      if b + 1 ≤ x ∧ x ≤ M then (if dec then f x - 1 else f x + 1) else f x := by
  simp only [csrAdjustStarts]
  split_ifs <;> omega

private theorem csrAdjustStarts_props {b M : ℕ} {f : ℕ → ℕ}
    (hadj : ∀ j < M, f j ≤ f (j + 1)) (hb : b < M) (dec : Bool)
    (hgap : dec = true → f b < f (b + 1)) :
    let f' := csrAdjustStarts b dec (M - b) f
    f' 0 = f 0 ∧ (∀ b' < M, f' b' ≤ f' (b' + 1)) ∧
      f' M = cond dec (f M - 1) (f M + 1) := by
  refine ⟨by rw [csrAdjustStarts_apply hb]; split_ifs <;> omega, fun b' hb' => ?_,
    by rw [csrAdjustStarts_apply hb]; cases dec <;>
       simp only [cond, ↓reduceIte, Bool.false_eq_true] <;> split_ifs <;> omega⟩
  rw [csrAdjustStarts_apply hb, csrAdjustStarts_apply hb]
  have := hadj b' hb'
  cases dec <;> grind

private theorem csr_slot_mem_dom {U V n_max : ℕ} {h1 : ℕ → ℕ} {csr : CsrState}
    {dict : State U} (hv : ValidCsrState U V n_max h1 csr dict)
    {b i : ℕ} (hb : b < numBucketsWhp n_max) (hlo : csr.fbStart b ≤ i)
    (hhi : i < csr.fbStart (b + 1)) :
    let u_val := feistelReconstruct (bWhp n_max) h1 b (csr.qArr i)
    ∃ hu : u_val < U,
      feistelBucket (bWhp n_max) h1 u_val = b ∧
      keyQuotient (bWhp n_max) u_val = csr.qArr i ∧
      (⟨u_val, hu⟩ : Fin U) ∈ Dictionary.dom dict := by
  obtain ⟨hU, hb_eq, hq_eq, -, -⟩ := hv.2.2.2.1 b hb i hlo hhi
  exact ⟨hU, hb_eq, hq_eq, Dictionary.mem_dom_iff.mpr ⟨csr.vArr i, ((hv.2.2.2.2.2 _).2 _).mpr
    ⟨i, by rwa [hb_eq], by rwa [hb_eq], hq_eq.symm, rfl⟩⟩⟩

private theorem csr_dom_exists_slot {U V n_max : ℕ} {h1 : ℕ → ℕ} {csr : CsrState}
    {dict : State U} (hv : ValidCsrState U V n_max h1 csr dict)
    {u : Fin U} (hu : u ∈ Dictionary.dom dict) :
    let b := feistelBucket (bWhp n_max) h1 u.val
    ∃ i, csr.fbStart b ≤ i ∧ i < csr.fbStart (b + 1) ∧
      feistelReconstruct (bWhp n_max) h1 b (csr.qArr i) = u.val := by
  obtain ⟨v, hv_u⟩ := Dictionary.mem_dom_iff.mp hu
  obtain ⟨i, hlo, hhi, hqi, -⟩ := ((hv.2.2.2.2.2 u).2 v).mp hv_u
  exact ⟨i, hlo, hhi, by rw [hqi, feistelReconstruct_feistelBucket]⟩

private theorem csr_slot_reconstruct_inj {U V n_max : ℕ} {h1 : ℕ → ℕ} {csr : CsrState}
    {dict : State U} (hv : ValidCsrState U V n_max h1 csr dict)
    {b₁ b₂ i j : ℕ} (hb₁ : b₁ < numBucketsWhp n_max) (hb₂ : b₂ < numBucketsWhp n_max)
    (hlo₁ : csr.fbStart b₁ ≤ i) (hhi₁ : i < csr.fbStart (b₁ + 1))
    (hlo₂ : csr.fbStart b₂ ≤ j) (hhi₂ : j < csr.fbStart (b₂ + 1))
    (heq : feistelReconstruct (bWhp n_max) h1 b₁ (csr.qArr i) =
      feistelReconstruct (bWhp n_max) h1 b₂ (csr.qArr j)) : i = j := by
  obtain ⟨-, hfb₁, hq₁, -, -⟩ := hv.2.2.2.1 b₁ hb₁ i hlo₁ hhi₁
  obtain ⟨-, hfb₂, hq₂, -, -⟩ := hv.2.2.2.1 b₂ hb₂ j hlo₂ hhi₂
  have hbeq : b₁ = b₂ := by rw [← hfb₁, heq, hfb₂]
  subst hbeq
  exact hv.2.2.2.2.1 b₁ hb₁ i j hlo₁ hhi₁ hlo₂ hhi₂ (by rw [← hq₁, heq, hq₂])

private theorem csr_slot_ne_of_ne_key {U n_max i i₀ : ℕ} {h1 : ℕ → ℕ} {csr : CsrState}
    (hadj : ∀ b < numBucketsWhp n_max, csr.fbStart b ≤ csr.fbStart (b + 1))
    {u x : Fin U} (hxu : x ≠ u)
    (hlo₀ : csr.fbStart (feistelBucket (bWhp n_max) h1 u.val) ≤ i₀)
    (hhi₀ : i₀ < csr.fbStart (feistelBucket (bWhp n_max) h1 u.val + 1))
    (hq₀ : csr.qArr i₀ = keyQuotient (bWhp n_max) u.val)
    (hlo : csr.fbStart (feistelBucket (bWhp n_max) h1 x.val) ≤ i)
    (hhi : i < csr.fbStart (feistelBucket (bWhp n_max) h1 x.val + 1))
    (hqi : csr.qArr i = keyQuotient (bWhp n_max) x.val) : i ≠ i₀ := by
  rintro rfl
  have hbx := csr_slot_bucket_unique (fbStart_mono_of_adj hadj)
    (feistelBucket_lt ..) (feistelBucket_lt ..) hlo hhi hlo₀ hhi₀
  exact hxu (Fin.ext (eq_of_feistelBucket_eq_of_keyQuotient_eq hbx (hqi.symm.trans hq₀)))

/-- Exact bucket-slice bijection for `ValidCsrState`: for every `b : Fin (numBucketsWhp n_max)`,
`(Dictionary.dom dict).filter (feistelBucket = b)` has cardinality
`csr.fbStart (b + 1) - csr.fbStart b`, and `#(Dictionary.dom dict) = csr.fbStart M`. -/
theorem ValidCsrState.bucket_and_dom_card {U V n_max : ℕ} {h1 : ℕ → ℕ} {csr : CsrState}
    {dict : State U} (hv : ValidCsrState U V n_max h1 csr dict) :
    (∀ b : Fin (numBucketsWhp n_max),
      #((Dictionary.dom dict).filter fun u =>
        feistelBucket (bWhp n_max) h1 u.val = b.val) =
        csr.fbStart (b.val + 1) - csr.fbStart b.val) ∧
    #(Dictionary.dom dict) = csr.fbStart (numBucketsWhp n_max) := by
  have hper_b (b : Fin (numBucketsWhp n_max)) :
      #((Dictionary.dom dict).filter fun u =>
        feistelBucket (bWhp n_max) h1 u.val = b.val) =
        csr.fbStart (b.val + 1) - csr.fbStart b.val := by
    let g : ℕ → ℕ := fun i => feistelReconstruct (bWhp n_max) h1 b.val (csr.qArr i)
    have himg : (Ico (csr.fbStart b.val) (csr.fbStart (b.val + 1))).image g =
        ((Dictionary.dom dict).filter fun u =>
          feistelBucket (bWhp n_max) h1 u.val = b.val).map Fin.valEmbedding := by
      ext x
      simp only [mem_image, mem_map, mem_filter, mem_Ico, Fin.valEmbedding_apply]
      constructor
      · rintro ⟨i, ⟨hlo, hhi⟩, rfl⟩
        obtain ⟨hU, hb, -, hmem⟩ := csr_slot_mem_dom hv b.isLt hlo hhi
        exact ⟨⟨g i, hU⟩, ⟨hmem, hb⟩, rfl⟩
      · rintro ⟨u, ⟨hmem, hb⟩, rfl⟩
        obtain ⟨i, hlo, hhi, hrec⟩ := csr_dom_exists_slot hv hmem
        rw [hb] at hlo hhi hrec
        exact ⟨i, ⟨hlo, hhi⟩, hrec⟩
    rw [← card_map, ← himg, card_image_of_injOn (fun i hi j hj heq =>
      csr_slot_reconstruct_inj hv b.isLt b.isLt (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
        (mem_Ico.mp hj).1 (mem_Ico.mp hj).2 heq), Nat.card_Ico]
  refine ⟨hper_b, ?_⟩
  have htel : ∀ k ≤ numBucketsWhp n_max,
      ∑ b ∈ range k, (csr.fbStart (b + 1) - csr.fbStart b) = csr.fbStart k := fun k hk => by
    induction k with
    | zero => simp [hv.1]
    | succ k ih => rw [sum_range_succ, ih (by omega)]; have := hv.2.1 k (by omega); omega
  rw [card_eq_sum_card_fiberwise (t := univ) (fun u _ => mem_univ
    (⟨feistelBucket (bWhp n_max) h1 u.val, feistelBucket_lt _ _ _⟩ : Fin (numBucketsWhp n_max)))]
  simp only [Fin.ext_iff, hper_b]
  rw [Fin.sum_univ_eq_sum_range (fun k => csr.fbStart (k + 1) - csr.fbStart k), htel _ le_rfl]

/-- CSR fallback lookup matches `dict u` for every seed `h1`. -/
theorem csrQuery_spec {U V n_max : ℕ} {h1 : ℕ → ℕ} {csr : CsrState} {dict : State U}
    (hv : ValidCsrState U V n_max h1 csr dict) (u : Fin U) :
    csrQuery csr (feistelBucket (bWhp n_max) h1 u.val) (keyQuotient (bWhp n_max) u.val) =
      dict u := by
  have hsc := csr_scan_bucket hv u
  dsimp only [csrQuery]
  split_ifs with hf0
  · exact (hsc.1.mp hf0).symm
  · obtain ⟨hlo, hhi, hqi⟩ := hsc.2 hf0
    exact (((hv.2.2.2.2.2 u).2 _).mpr ⟨_, hlo, hhi, hqi, rfl⟩).symm

private theorem csr_delete_slot_iff {M b b' i₀ : ℕ} {f : ℕ → ℕ}
    (hadj : ∀ j < M, f j ≤ f (j + 1)) (hb : b < M) (hb' : b' < M)
    (hlo₀ : f b ≤ i₀) (hhi₀ : i₀ < f (b + 1)) (i' : ℕ) :
    let orig := if i' < i₀ then i' else i' + 1
    let fb' := csrAdjustStarts b true (M - b) f
    (fb' b' ≤ i' ∧ i' < fb' (b' + 1)) ↔ (f b' ≤ orig ∧ orig < f (b' + 1)) := by
  dsimp only
  rw [csrAdjustStarts_apply hb, csrAdjustStarts_apply hb]
  simp only [↓reduceIte]
  have hmono := fbStart_mono_of_adj hadj
  rcases lt_trichotomy b' b with hlt | rfl | hgt
  · have := hmono (b' + 1) b (by omega) hb.le; split_ifs <;> omega
  · have := hadj b' hb'; split_ifs <;> omega
  · have := hmono (b + 1) b' hgt hb'.le; have := hadj b' hb'; split_ifs <;> omega

/-- CSR fallback deletion preserves `ValidCsrState` and refines `Function.update dict u none` for
every seed `h1`. -/
theorem csrDelete_spec {U V n_max : ℕ} {h1 : ℕ → ℕ} {csr : CsrState} {dict : State U}
    (hv : ValidCsrState U V n_max h1 csr dict) (u : Fin U) :
    ValidCsrState U V n_max h1
      (csrDelete (numBucketsWhp n_max) csr
        (feistelBucket (bWhp n_max) h1 u.val) (keyQuotient (bWhp n_max) u.val))
      (Function.update dict u none) := by
  have hsc := csr_scan_bucket hv u
  dsimp only [csrDelete]
  set b := feistelBucket (bWhp n_max) h1 u.val
  set q := keyQuotient (bWhp n_max) u.val
  set f1 := csrScanRange csr.qArr (csr.fbStart b) q (csr.fbStart (b + 1) - csr.fbStart b)
  by_cases hf0 : f1 = 0
  · simp only [hf0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rwa [Function.update_eq_self_iff.mpr (hsc.1.mp hf0).symm]
  · simp only [bne_iff_ne, ne_eq, hf0, not_false_eq_true, ↓reduceIte]
    dsimp only [ValidCsrState]
    obtain ⟨hfb0, hadj, hfbM_le, hvalid_i, hinj, hmap⟩ := hv
    set M := numBucketsWhp n_max
    have hb_lt : b < M := feistelBucket_lt (bWhp n_max) h1 u.val
    obtain ⟨hlo_0, hhi_0, hq_0⟩ := hsc.2 hf0
    have hmono := fbStart_mono_of_adj hadj
    set i₀ := f1 - 1
    set N := csr.fbStart M
    have hi₀_lt_N : i₀ < N := hhi_0.trans_le (hmono (b + 1) M hb_lt le_rfl)
    set sh := csrShiftDown i₀ (N - 1 - i₀) (csr.qArr, csr.vArr)
    set fb' := csrAdjustStarts b true (M - b) csr.fbStart
    let orig (i' : ℕ) := if i' < i₀ then i' else i' + 1
    have hslot (b' : ℕ) (hb' : b' < M) (i' : ℕ) :
        (fb' b' ≤ i' ∧ i' < fb' (b' + 1)) ↔
          csr.fbStart b' ≤ orig i' ∧ orig i' < csr.fbStart (b' + 1) :=
      csr_delete_slot_iff hadj hb_lt hb' hlo_0 hhi_0 i'
    have hsh_orig {b' i' : ℕ} (hb' : b' < M) (hhi' : orig i' < csr.fbStart (b' + 1)) :
        sh.1 i' = csr.qArr (orig i') ∧ sh.2 i' = csr.vArr (orig i') := by
      have hN : orig i' < N := hhi'.trans_le (hmono (b' + 1) M hb' le_rfl)
      obtain ⟨hqx, hvx⟩ := csrShiftDown_apply i₀ (N - 1 - i₀) csr.qArr csr.vArr i'
      dsimp only [sh, orig] at hN ⊢; rw [hqx, hvx]; split_ifs at hN ⊢ <;> omega
    obtain ⟨hfb'0, hfb'adj, hfb'M⟩ := csrAdjustStarts_props hadj hb_lt true (fun _ => by omega)
    refine ⟨hfb'0.trans hfb0, hfb'adj, by rw [show fb' M = csr.fbStart M - 1 from hfb'M]; omega,
      fun b' hb' i' hlo' hhi' => by
        obtain ⟨hlo, hhi⟩ := (hslot b' hb' i').mp ⟨hlo', hhi'⟩
        rw [(hsh_orig hb' hhi).1, (hsh_orig hb' hhi).2]
        exact hvalid_i b' hb' _ hlo hhi,
      fun b' hb' i' j' hloi hhii hloj hhij heq => by
        obtain ⟨hlo1, hhi1⟩ := (hslot b' hb' i').mp ⟨hloi, hhii⟩
        obtain ⟨hlo2, hhi2⟩ := (hslot b' hb' j').mp ⟨hloj, hhij⟩
        rw [(hsh_orig hb' hhi1).1, (hsh_orig hb' hhi2).1] at heq
        have horig := hinj b' hb' _ _ hlo1 hhi1 hlo2 hhi2 heq
        dsimp only [orig] at horig; split_ifs at horig <;> omega,
      fun x => map_of_some_iff fun v => ?_⟩
    by_cases hxu : x = u
    · subst hxu
      simp only [Function.update_self, reduceCtorEq, false_iff, not_exists, not_and]
      intro i' hlo' hhi' hq_eq _
      obtain ⟨hlo, hhi⟩ := (hslot b hb_lt i').mp ⟨hlo', hhi'⟩
      rw [(hsh_orig hb_lt hhi).1] at hq_eq
      have heq := hinj b hb_lt _ i₀ hlo hhi hlo_0 hhi_0 (hq_eq.trans hq_0.symm)
      dsimp only [orig] at heq; split_ifs at heq <;> omega
    · rw [Function.update_of_ne hxu, (hmap x).2 v]
      set bx := feistelBucket (bWhp n_max) h1 x.val
      have hbx_lt : bx < M := feistelBucket_lt (bWhp n_max) h1 x.val
      refine ⟨fun ⟨i, hlo, hhi, hqi, hvi⟩ => ?_, fun ⟨i', hlo', hhi', hq', hv'⟩ => ?_⟩
      · have hne := csr_slot_ne_of_ne_key hadj hxu hlo_0 hhi_0 hq_0 hlo hhi hqi
        let i' := if i < i₀ then i else i - 1
        have horig : orig i' = i := by grind
        obtain ⟨hlo', hhi'⟩ := (hslot bx hbx_lt i').mpr ⟨horig ▸ hlo, horig ▸ hhi⟩
        obtain ⟨hqe, hve⟩ := hsh_orig hbx_lt (horig.symm ▸ hhi)
        exact ⟨i', hlo', hhi', by rw [hqe, horig, hqi], by rw [hve, horig, hvi]⟩
      · obtain ⟨hlo, hhi⟩ := (hslot bx hbx_lt i').mp ⟨hlo', hhi'⟩
        obtain ⟨hqe, hve⟩ := hsh_orig hbx_lt hhi
        exact ⟨_, hlo, hhi, hqe.symm.trans hq', hve.symm.trans hv'⟩

theorem keyQuotient_lt_two_pow_quotBitsWhp {U n_max : ℕ} (hnU : n_max ≤ U) (u : Fin U) :
    keyQuotient (bWhp n_max) u.val < 2 ^ quotBitsWhp U n_max := by
  refine Nat.div_lt_of_lt_mul ?_
  rw [mul_comm, ← Nat.pow_add, quotBitsWhp_add_bWhp hnU]
  rcases le_or_gt U 1 with hU1 | hU1
  · have hu0 : u.val = 0 := by omega
    rw [hu0]
    exact Nat.two_pow_pos _
  · exact u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)

private theorem csr_insert_slot_iff {M b b' : ℕ} {f : ℕ → ℕ}
    (hadj : ∀ j < M, f j ≤ f (j + 1)) (hb : b < M) (hb' : b' < M) (i' : ℕ) :
    let hi := f (b + 1)
    let orig := if i' < hi then i' else i' - 1
    let fb' := csrAdjustStarts b false (M - b) f
    (fb' b' ≤ i' ∧ i' < fb' (b' + 1)) ↔
      (b' = b ∧ i' = hi) ∨ (i' ≠ hi ∧ f b' ≤ orig ∧ orig < f (b' + 1)) := by
  dsimp only
  rw [csrAdjustStarts_apply hb, csrAdjustStarts_apply hb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hmono := fbStart_mono_of_adj hadj
  rcases lt_trichotomy b' b with hlt | rfl | hgt
  · have := hmono (b' + 1) (b + 1) (by omega) hb; split_ifs <;> omega
  · have := hadj b' hb'; split_ifs <;> omega
  · have := hmono (b + 1) b' hgt hb'.le; split_ifs <;> omega

/-- CSR fallback insertion preserves `ValidCsrState` and refines
`Function.update dict u (some v)` whenever `n_max ≤ U` and
`Dynamic.valid V n_max dict (.insert u v)`. -/
theorem csrInsert_spec {U V n_max : ℕ} (hnU : n_max ≤ U) {h1 : ℕ → ℕ} {csr : CsrState}
    {dict : State U} (hv : ValidCsrState U V n_max h1 csr dict) {u : Fin U} {v : ℕ}
    (hvalid : Dynamic.valid V n_max dict (.insert u v)) :
    ValidCsrState U V n_max h1
      (csrInsert (numBucketsWhp n_max) csr
        (feistelBucket (bWhp n_max) h1 u.val) (keyQuotient (bWhp n_max) u.val) v)
      (Function.update dict u (some v)) := by
  have hdom_card := hv.bucket_and_dom_card.2
  have hsc := csr_scan_bucket hv u
  dsimp only [ValidCsrState, csrInsert]
  obtain ⟨hcap, hv_lt⟩ := hvalid
  obtain ⟨hfb0, hadj, hfbM_le, hvalid_i, hinj, hmap⟩ := hv
  set M := numBucketsWhp n_max
  set b := feistelBucket (bWhp n_max) h1 u.val
  set q := keyQuotient (bWhp n_max) u.val
  have hb_lt : b < M := feistelBucket_lt (bWhp n_max) h1 u.val
  set f1 := csrScanRange csr.qArr (csr.fbStart b) q (csr.fbStart (b + 1) - csr.fbStart b)
  by_cases hfnz : f1 != 0
  · simp only [hfnz, ↓reduceIte]
    obtain ⟨hlo_0, hhi_0, hq_0⟩ := hsc.2 (by simpa using hfnz)
    set i₀ := f1 - 1
    refine ⟨hfb0, hadj, hfbM_le, fun b' hb' i hlo hhi => ?_, hinj,
      fun x => map_of_some_iff fun w => ?_⟩
    · obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := hvalid_i b' hb' i hlo hhi
      exact ⟨hp1, hp2, hp3, hp4, by by_cases h : i = i₀ <;> simp [h, hv_lt, hp5]⟩
    · by_cases hxu : x = u
      · subst hxu
        simp only [Function.update_self, Option.some.injEq]
        refine ⟨fun h => h ▸ ⟨i₀, hlo_0, hhi_0, hq_0, by simp⟩, fun ⟨i, hlo, hhi, hqi, hwi⟩ => ?_⟩
        rwa [hinj b hb_lt i i₀ hlo hhi hlo_0 hhi_0 (hqi.trans hq_0.symm),
          Function.update_self] at hwi
      · rw [Function.update_of_ne hxu, (hmap x).2 w]
        exact exists_congr fun i => and_congr_right fun hlo => and_congr_right fun hhi =>
          and_congr_right fun hqi => by
            rw [Function.update_of_ne (csr_slot_ne_of_ne_key hadj hxu hlo_0 hhi_0 hq_0 hlo hhi hqi)]
  · simp only [hfnz, Bool.false_eq_true, ↓reduceIte]
    have hnone_u : dict u = none := hsc.1.mp (by simpa using hfnz)
    have hall := (hmap u).1.mp hnone_u
    have hmono := fbStart_mono_of_adj hadj
    set hi := csr.fbStart (b + 1)
    set N := csr.fbStart M
    have hhi_le_N : hi ≤ N := hmono (b + 1) M hb_lt le_rfl
    have hN_lt : N < n_max := hcap.elim (hdom_card ▸ ·) (by simp [hnone_u])
    set sh := csrShiftUp N (N - hi) (csr.qArr, csr.vArr)
    set q' := Function.update sh.1 hi q
    set v' := Function.update sh.2 hi v
    set fb' := csrAdjustStarts b false (M - b) csr.fbStart
    let orig (i' : ℕ) := if i' < hi then i' else i' - 1
    have hslot (b' : ℕ) (hb' : b' < M) (i' : ℕ) := csr_insert_slot_iff hadj hb_lt hb' i'
    have hqv_orig {b' i' : ℕ} (hb' : b' < M) (hhi : orig i' < csr.fbStart (b' + 1))
        (hne : i' ≠ hi) : q' i' = csr.qArr (orig i') ∧ v' i' = csr.vArr (orig i') := by
      have hN : orig i' < N := hhi.trans_le (hmono (b' + 1) M hb' le_rfl)
      obtain ⟨hqx, hvx⟩ := csrShiftUp_apply N (N - hi) (by omega) csr.qArr csr.vArr i'
      simp only [q', v', sh, orig, Function.update_of_ne hne, hqx, hvx] at hN ⊢
      split_ifs at hN ⊢ <;> first | exact ⟨rfl, rfl⟩ | omega
    have hqv_new : q' hi = q ∧ v' hi = v := ⟨Function.update_self .., Function.update_self ..⟩
    obtain ⟨hfb'0, hfb'adj, hfb'M⟩ := csrAdjustStarts_props hadj hb_lt false (by simp)
    refine ⟨hfb'0.trans hfb0, hfb'adj, hfb'M.trans_le hN_lt,
      fun b' hb' i' hlo' hhi' => ?_, fun b' hb' i' j' hloi hhii hloj hhij heq => ?_,
      fun x => map_of_some_iff fun w => ?_⟩
    · rcases (hslot b' hb' i').mp ⟨hlo', hhi'⟩ with ⟨rfl, rfl⟩ | ⟨hne, hlo, hhi⟩
      · rw [hqv_new.1, hqv_new.2, feistelReconstruct_feistelBucket]
        exact ⟨u.isLt, rfl, rfl, keyQuotient_lt_two_pow_quotBitsWhp hnU u, hv_lt⟩
      · rw [(hqv_orig hb' hhi hne).1, (hqv_orig hb' hhi hne).2]
        exact hvalid_i b' hb' _ hlo hhi
    · rcases (hslot b' hb' i').mp ⟨hloi, hhii⟩ with ⟨rfl, rfl⟩ | ⟨hni, hloi', hhii'⟩ <;>
      rcases (hslot _ hb' j').mp ⟨hloj, hhij⟩ with ⟨hb_eq, rfl⟩ | ⟨hnj, hloj', hhij'⟩
      · rfl
      · exact absurd ((hqv_new.1.symm.trans heq).trans (hqv_orig hb' hhij' hnj).1).symm
          (hall _ hloj' hhij')
      · subst hb_eq
        exact absurd ((hqv_orig hb' hhii' hni).1.symm.trans (heq.trans hqv_new.1))
          (hall _ hloi' hhii')
      · have horig := hinj b' hb' _ _ hloi' hhii' hloj' hhij'
          ((hqv_orig hb' hhii' hni).1.symm.trans (heq.trans (hqv_orig hb' hhij' hnj).1))
        split_ifs at horig <;> omega
    · by_cases hxu : x = u
      · subst hxu
        simp only [Function.update_self, Option.some.injEq]
        have hnew := (hslot b hb_lt hi).mpr (Or.inl ⟨rfl, rfl⟩)
        refine ⟨fun h => h ▸ ⟨hi, hnew.1, hnew.2, hqv_new.1, hqv_new.2⟩,
          fun ⟨i', hlo', hhi', hq', hv'⟩ => ?_⟩
        rcases (hslot b hb_lt i').mp ⟨hlo', hhi'⟩ with ⟨_, rfl⟩ | ⟨hne, hlo, hhi⟩
        · exact hqv_new.2.symm.trans hv'
        · exact absurd ((hqv_orig hb_lt hhi hne).1.symm.trans hq') (hall _ hlo hhi)
      · rw [Function.update_of_ne hxu, (hmap x).2 w]
        set bx := feistelBucket (bWhp n_max) h1 x.val
        have hbx_lt : bx < M := feistelBucket_lt (bWhp n_max) h1 x.val
        refine ⟨fun ⟨i, hlo, hhi, hqi, hwi⟩ => ?_, fun ⟨i', hlo', hhi', hqi', hwi'⟩ => ?_⟩
        · let i' := if i < hi then i else i + 1
          have hne : i' ≠ hi := by grind
          have horig : orig i' = i := by grind
          obtain ⟨hlo', hhi'⟩ := (hslot bx hbx_lt i').mpr
            (Or.inr ⟨hne, hlo.trans horig.symm.le, horig.le.trans_lt hhi⟩)
          obtain ⟨hqe, hve⟩ := hqv_orig hbx_lt (horig.le.trans_lt hhi) hne
          exact ⟨i', hlo', hhi', hqe.trans ((congrArg csr.qArr horig).trans hqi),
            hve.trans ((congrArg csr.vArr horig).trans hwi)⟩
        · rcases (hslot bx hbx_lt i').mp ⟨hlo', hhi'⟩ with ⟨hbx, rfl⟩ | ⟨hne, hlo, hhi⟩
          · exact absurd (Fin.ext (eq_of_feistelBucket_eq_of_keyQuotient_eq hbx
              (hqi'.symm.trans hqv_new.1))) hxu
          · obtain ⟨hqe, hve⟩ := hqv_orig hbx_lt hhi hne
            exact ⟨_, hlo, hhi, hqe.symm.trans hqi', hve.symm.trans hwi'⟩

-- Positive executable large-`M` scaling witness (`M = numBucketsWhp (2 ^ 128) ≥ 2 ^ 25` buckets):
-- exercises multi-bucket `csrInsert` (fresh inserts + overwrite), `csrDelete` (with `csrShiftDown`
-- across buckets), `csrQuery`, and `fbStart` reads well beyond `M = 25`.
private example :
    let M := numBucketsWhp (2 ^ 128)
    let csr₀ : CsrState := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩
    let csr₁ := csrInsert M csr₀ 0 42 100
    let csr₂ := csrInsert M csr₁ 5 77 200
    let csr₃ := csrInsert M csr₂ 0 42 300
    let csr₄ := csrDelete M csr₃ 0 42
    2 ^ 25 ≤ M ∧
    csr₃.fbStart 0 = 0 ∧ csr₃.fbStart 1 = 1 ∧ csr₃.fbStart 5 = 1 ∧
    csr₃.fbStart 6 = 2 ∧ csr₃.fbStart M = 2 ∧
    csrQuery csr₃ 0 42 = some 300 ∧ csrQuery csr₃ 5 77 = some 200 ∧
    csr₄.fbStart 0 = 0 ∧ csr₄.fbStart 1 = 0 ∧ csr₄.fbStart 5 = 0 ∧
    csr₄.fbStart 6 = 1 ∧ csr₄.fbStart M = 1 ∧
    csrQuery csr₄ 0 42 = none ∧ csrQuery csr₄ 5 77 = some 200 := by
  decide

private theorem validCsrState_empty (U V n_max : ℕ) (h1 : ℕ → ℕ) :
    ValidCsrState U V n_max h1 ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩ (Dictionary.empty U) :=
  ⟨rfl, fun _ _ => le_rfl, Nat.zero_le _, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
    fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _),
    fun _ => ⟨iff_of_true rfl fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ => iff_of_false (by simp [Dictionary.empty]) fun ⟨_, _, h, _⟩ =>
        Nat.not_lt_zero _ h⟩⟩

-- Positive `ValidCsrState` refinement witness on two distinct Feistel buckets (`0` and `5`) sharing
-- quotient `0` across `numBucketsWhp (2 ^ 128)` buckets via `csrInsert_spec`, `csrDelete_spec`,
-- and `csrQuery_spec`.
private example :
    let U := 2 ^ 128
    let h1 : ℕ → ℕ := fun _ => 0
    let M := numBucketsWhp U
    let u₀ : Fin U := ⟨0, by positivity⟩
    let u₅ : Fin U := ⟨5, by norm_num⟩
    let csr₀ : CsrState := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩
    let csr₁ :=
      csrInsert M csr₀ (feistelBucket (bWhp U) h1 u₀.val) (keyQuotient (bWhp U) u₀.val) 100
    let csr₂ :=
      csrInsert M csr₁ (feistelBucket (bWhp U) h1 u₅.val) (keyQuotient (bWhp U) u₅.val) 200
    let csr₃ :=
      csrDelete M csr₂ (feistelBucket (bWhp U) h1 u₀.val) (keyQuotient (bWhp U) u₀.val)
    let dict₃ := Function.update
      (Function.update (Function.update (Dictionary.empty U) u₀ (some 100)) u₅ (some 200)) u₀ none
    ValidCsrState U 1000 U h1 csr₃ dict₃ ∧
    csrQuery csr₃ (feistelBucket (bWhp U) h1 u₀.val) (keyQuotient (bWhp U) u₀.val) = none ∧
    csrQuery csr₃ (feistelBucket (bWhp U) h1 u₅.val) (keyQuotient (bWhp U) u₅.val) = some 200 := by
  intro U h1 M u₀ u₅ csr₀ csr₁ csr₂ csr₃ dict₃
  have hv₁ := csrInsert_spec le_rfl (validCsrState_empty U 1000 U h1) (u := u₀) (v := 100)
    ⟨Or.inl (by simp only [Dictionary.dom_empty, card_empty]; positivity), by decide⟩
  have hcard₁ : #(Dictionary.dom (Function.update (Dictionary.empty U) u₀ (some 100))) < U := by
    have hle := Dictionary.card_dom_insert_le (Dictionary.empty U) u₀ 100
    simp only [Dictionary.dom_empty, card_empty, zero_add] at hle
    exact lt_of_le_of_lt hle (by norm_num [U])
  have hv₂ := csrInsert_spec le_rfl hv₁ (u := u₅) (v := 200) ⟨Or.inl hcard₁, by decide⟩
  have hv₃ : ValidCsrState U 1000 U h1 csr₃ dict₃ := csrDelete_spec hv₂ u₀
  have hne : u₅ ≠ u₀ := by decide
  refine ⟨hv₃, (csrQuery_spec hv₃ u₀).trans (Function.update_self ..),
    (csrQuery_spec hv₃ u₅).trans ?_⟩
  simp only [dict₃, Function.update_of_ne hne, Function.update_self]

-- Boundary witness for `csrAdjustStarts` half-open interval endpoints, recurrence equations,
-- zero-decrement saturation, and absent-quotient / wrong-bucket `csrDelete` no-ops.
private example :
    let M := 2 ^ 25
    let f : ℕ → ℕ := fun x => 10 * x
    let g := csrAdjustStarts 3 false (M - 3) f
    let csr₀ : CsrState := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩
    let csr₂ := csrInsert M (csrInsert M csr₀ 0 42 100) 5 77 200
    csrAdjustStarts 3 false 0 f 4 = 40 ∧
    csrAdjustStarts 3 false 2 f 5 =
      Function.update (csrAdjustStarts 3 false 1 f) 5 (csrAdjustStarts 3 false 1 f 5 + 1) 5 ∧
    g 3 = 30 ∧ g 4 = 41 ∧ g M = 10 * M + 1 ∧ g (M + 1) = 10 * (M + 1) ∧
    csrAdjustStarts 0 true M (fun _ => 0) 1 = 0 ∧
    (csrDelete M csr₂ 0 999).fbStart M = 2 ∧
    csrQuery (csrDelete M csr₂ 5 42) 0 42 = some 100 := by
  intro M f g csr₀ csr₂
  rw [csrAdjustStarts_zero, csrAdjustStarts_succ]
  decide

-- Negative witness: when `CsrState` is at full capacity (`#(Dictionary.dom dict₁) = n_max = 1`),
-- inserting a fresh key `u₁` fails `Dynamic.valid` and falsifies `ValidCsrState` on the unguarded
-- `csrInsert` output (`fbStart M = 2 > 1 = n_max`).
private example :
    let h1 : ℕ → ℕ := fun _ => 0
    let M := numBucketsWhp 1
    let u₀ : Fin 2 := ⟨0, by decide⟩
    let u₁ : Fin 2 := ⟨1, by decide⟩
    let csr₀ : CsrState := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩
    let csr₁ :=
      csrInsert M csr₀ (feistelBucket (bWhp 1) h1 u₀.val) (keyQuotient (bWhp 1) u₀.val) 7
    let dict₁ := Function.update (Dictionary.empty 2) u₀ (some 7)
    let csrBad :=
      csrInsert M csr₁ (feistelBucket (bWhp 1) h1 u₁.val) (keyQuotient (bWhp 1) u₁.val) 5
    ValidCsrState 2 10 1 h1 csr₁ dict₁ ∧
    ¬ Dynamic.valid 10 1 dict₁ (.insert u₁ 5) ∧
    ¬ ValidCsrState 2 10 1 h1 csrBad (Function.update dict₁ u₁ (some 5)) := by
  intro h1 M u₀ u₁ csr₀ csr₁ dict₁ csrBad
  have hv₁ : ValidCsrState 2 10 1 h1 csr₁ dict₁ :=
    csrInsert_spec (by decide) (validCsrState_empty 2 10 1 h1) (u := u₀) (v := 7)
      ⟨Or.inl (by simp), by decide⟩
  have hcard₁ : #(Dictionary.dom dict₁) = 1 := by
    rw [hv₁.bucket_and_dom_card.2]
    decide
  have hnone₁ : dict₁ u₁ = none := by
    simp [dict₁, Dictionary.empty, u₀, u₁]
  have hbadM : csrBad.fbStart (numBucketsWhp 1) = 2 := by decide
  refine ⟨hv₁, fun hval => ?_, fun hvBad => by have hle := hvBad.2.2.1; omega⟩
  rcases hval.1 with hlt | hsome
  · omega
  · simp [hnone₁] at hsome

/-! ### Overflow-free `GoodSeedOnState` decision & salt-discovery procedure on `CsrState` -/

/-- Overflow-free single-bucket load-balance test (`M * X_b ≤ N + M * δ ∧ N ≤ M * X_b + M * δ`)
using only division and remainder `< max (N + 1) M`. -/
@[expose] def checkBalancedBucketNat (M δ N X_b : ℕ) : Bool :=
  let qN := N / M
  let rN := N % M
  let lb := if rN == 0 then qN - δ else (qN + 1) - δ
  decide (X_b ≤ qN + δ) && decide (lb ≤ X_b)

private theorem checkBalancedBucketNat_eq_true_iff {M δ N X_b : ℕ} (hM : 0 < M) :
    checkBalancedBucketNat M δ N X_b = true ↔
      (M * X_b ≤ N + M * δ ∧ N ≤ M * X_b + M * δ) := by
  unfold checkBalancedBucketNat
  have hdiv := Nat.div_add_mod N M
  have hmod_lt : N % M < M := Nat.mod_lt N hM
  have hsc (a b : ℕ) : a ≤ b ↔ M * a ≤ M * b := (Nat.mul_le_mul_left_iff hM).symm
  have := hsc X_b (N / M + δ)
  have := hsc (N / M + δ + 1) X_b
  have := hsc (N / M + 1) (X_b + δ)
  have := hsc (X_b + δ) (N / M)
  have := hsc (N / M) (X_b + δ)
  simp only [Nat.mul_add, Nat.mul_one, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  split_ifs <;> omega

/-- Scan `b = 0 .. k - 1` to find the bucket `b` satisfying
`fbStart b ≤ i ∧ i < fbStart (b + 1)`. -/
@[expose] def csrBucketOfIdx (fbStart : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if fbStart k ≤ i && i < fbStart (k + 1) then k
    else csrBucketOfIdx fbStart i k

theorem csrBucketOfIdx_spec {M : ℕ} {fbStart : ℕ → ℕ} (h0 : fbStart 0 = 0)
    (_hadj : ∀ b < M, fbStart b ≤ fbStart (b + 1)) :
    ∀ k ≤ M, ∀ i < fbStart k,
      let b := csrBucketOfIdx fbStart i k
      b < k ∧ fbStart b ≤ i ∧ i < fbStart (b + 1) := by
  intro k hk
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    intro i hi
    simp only [csrBucketOfIdx, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs with hcond
    · exact ⟨Nat.lt_succ_self k, hcond⟩
    · obtain ⟨h1, h2, h3⟩ := ih (by omega) i (by omega)
      exact ⟨by omega, h2, h3⟩

/-- `csrBucketOfIdx` depends only on `fbStart 0 .. fbStart k`. -/
theorem csrBucketOfIdx_congr {f₁ f₂ : ℕ → ℕ} {i k : ℕ}
    (h : ∀ b ≤ k, f₁ b = f₂ b) :
    csrBucketOfIdx f₁ i k = csrBucketOfIdx f₂ i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [csrBucketOfIdx]
    rw [h k (Nat.le_succ k), h (k + 1) le_rfl, ih (fun b hb => h b (Nat.le_succ_of_le hb))]

/-- Check all buckets `0 .. k - 1` for
`checkBalancedBucketNat M δ N (fbStart (b + 1) - fbStart b)`. -/
@[expose] def checkAllBalancedCsr (M δ N : ℕ) (fbStart : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    checkAllBalancedCsr M δ N fbStart k &&
      checkBalancedBucketNat M δ N (fbStart (k + 1) - fbStart k)

/-- Check `rKeyOf j != rKeyOf i` across `j = 0 .. k - 1`. -/
@[expose] def checkNoEqBefore (f : ℕ → ℕ) (target : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkNoEqBefore f target k && (f k != target)

/-- Check pairwise distinctness of `f` on `0 .. k - 1`. -/
@[expose] def checkPairwiseDistinctOn (f : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkPairwiseDistinctOn f k && checkNoEqBefore f (f k) k

private theorem checkNoEqBefore_iff (f : ℕ → ℕ) (target k : ℕ) :
    checkNoEqBefore f target k = true ↔ ∀ j < k, f j ≠ target := by
  induction k with
  | zero => simp [checkNoEqBefore]
  | succ k ih =>
    simp only [checkNoEqBefore, Bool.and_eq_true, ih, bne_iff_ne, Nat.forall_lt_succ_right]

private theorem checkPairwiseDistinctOn_iff (f : ℕ → ℕ) (k : ℕ) :
    checkPairwiseDistinctOn f k = true ↔ ∀ i < k, ∀ j < k, f i = f j → i = j := by
  induction k with
  | zero => simp [checkPairwiseDistinctOn]
  | succ k ih =>
    simp only [checkPairwiseDistinctOn, Bool.and_eq_true, ih, checkNoEqBefore_iff,
      Nat.forall_lt_succ_right]
    grind

/-- Search `s = 0 .. k - 1` for the first salt `s` making `fpAt s` pairwise distinct on
`lo .. lo + len - 1`, returning `0` if none exists or `s + 1` if found. -/
@[expose] def findSaltInRange (fpAt : ℕ → ℕ → ℕ) (lo len : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 =>
    let prev := findSaltInRange fpAt lo len s
    if prev != 0 then prev
    else if checkPairwiseDistinctOn (fun t => fpAt s (lo + t)) len then s + 1
    else 0

private theorem findSaltInRange_props (fpAt : ℕ → ℕ → ℕ) (lo len sMax : ℕ) :
    let res := findSaltInRange fpAt lo len sMax
    (res = 0 ↔ ∀ s < sMax, ¬(∀ i < len, ∀ j < len, fpAt s (lo + i) = fpAt s (lo + j) → i = j)) ∧
    (res ≠ 0 → res - 1 < sMax ∧
      ∀ i < len, ∀ j < len, fpAt (res - 1) (lo + i) = fpAt (res - 1) (lo + j) → i = j) := by
  induction sMax with
  | zero => simp [findSaltInRange]
  | succ s ih =>
    simp only [findSaltInRange, Nat.forall_lt_succ_right, bne_iff_ne, ne_eq,
      checkPairwiseDistinctOn_iff] at ih ⊢
    split_ifs with hp hc
    · exact ⟨iff_of_false (by simp) fun h => h.2 hc, fun _ => ⟨by omega, by simpa using hc⟩⟩
    · exact ⟨iff_of_true rfl ⟨ih.1.mp hp, hc⟩, fun h => absurd rfl h⟩
    · obtain ⟨hlt, hinj⟩ := ih.2 hp
      exact ⟨iff_of_false hp fun h => h.1 _ hlt hinj, fun _ => ⟨by omega, hinj⟩⟩

/-- Pure overflow-free `GoodSeedOnState` check and per-bucket collision-free salt finder on
`CsrState`. Returns `(ok, saltOfBucket)`. -/
@[expose] def checkGoodSeedOnState (c U n_max : ℕ) (θ : SeedWhp c U n_max) (csr : CsrState) :
    Bool × (ℕ → ℕ) :=
  let M := numBucketsWhp n_max
  let N := csr.fbStart M
  let h1 := bktHash c U n_max θ.bkt
  let keyValAt : ℕ → ℕ := fun i =>
    let b := csrBucketOfIdx csr.fbStart i M
    feistelReconstruct (bWhp n_max) h1 b (csr.qArr i)
  let rKeyAt : ℕ → ℕ := fun i =>
    if h : keyValAt i < U then fpReducedKey c U n_max θ.fp ⟨keyValAt i, h⟩ else 0
  let fpAt : ℕ → ℕ → ℕ := fun s i =>
    if hs : s < sMaxWhp c n_max then
      if hu : keyValAt i < U then fpHash c U n_max θ.fp ⟨s, hs⟩ ⟨keyValAt i, hu⟩ else 0
    else 0
  let okBal := checkAllBalancedCsr M (deltaWhp n_max) N csr.fbStart M
  let okInj := checkPairwiseDistinctOn rKeyAt N
  let salt1Of : ℕ → ℕ := fun b =>
    findSaltInRange fpAt (csr.fbStart b) (csr.fbStart (b + 1) - csr.fbStart b) (sMaxWhp c n_max)
  let allSaltsFound : ℕ → Bool := Nat.rec true fun b prev => prev && (salt1Of b != 0)
  (okBal && okInj && allSaltsFound M, fun b => salt1Of b - 1)

private theorem checkAllBalancedCsr_iff (M δ N : ℕ) (fbStart : ℕ → ℕ) (k : ℕ) :
    checkAllBalancedCsr M δ N fbStart k = true ↔
      ∀ b < k, checkBalancedBucketNat M δ N (fbStart (b + 1) - fbStart b) = true := by
  induction k with
  | zero => simp [checkAllBalancedCsr]
  | succ k ih => simp only [checkAllBalancedCsr, Bool.and_eq_true, ih, Nat.forall_lt_succ_right]

theorem csrBucketOfIdx_eq_of_in_range {M : ℕ} {fbStart : ℕ → ℕ}
    (h0 : fbStart 0 = 0) (hadj : ∀ b < M, fbStart b ≤ fbStart (b + 1))
    {b i : ℕ} (hb : b < M) (hlo : fbStart b ≤ i) (hhi : i < fbStart (b + 1)) :
    csrBucketOfIdx fbStart i M = b := by
  have hmono := fbStart_mono_of_adj hadj
  have hi_M : i < fbStart M := hhi.trans_le (hmono (b + 1) M (by omega) le_rfl)
  obtain ⟨hb'_lt, hlo', hhi'⟩ := csrBucketOfIdx_spec h0 hadj M le_rfl i hi_M
  exact csr_slot_bucket_unique hmono hb'_lt hb hlo' hhi' hlo hhi

/-- Pairwise distinctness of a guarded function along a bijection `0 .. len - 1 ≃ S` is
equivalent to `Set.InjOn` on `S`. -/
private theorem injOn_iff_pairwise_of_bij {U len : ℕ} {S : Finset (Fin U)}
    {keyAt : ℕ → ℕ} (f : Fin U → ℕ)
    (hmem : ∀ t < len, ∃ hu : keyAt t < U, (⟨keyAt t, hu⟩ : Fin U) ∈ S)
    (hinj : ∀ t₁ < len, ∀ t₂ < len, keyAt t₁ = keyAt t₂ → t₁ = t₂)
    (hsurj : ∀ u ∈ S, ∃ t < len, keyAt t = u.val) :
    (∀ t₁ < len, ∀ t₂ < len,
      (if h : keyAt t₁ < U then f ⟨keyAt t₁, h⟩ else 0) =
      (if h : keyAt t₂ < U then f ⟨keyAt t₂, h⟩ else 0) → t₁ = t₂) ↔
    Set.InjOn f (S : Set (Fin U)) := by
  constructor
  · intro hp u₁ hu₁ u₂ hu₂ hf
    obtain ⟨t₁, ht₁, hk₁⟩ := hsurj u₁ (mem_coe.mp hu₁)
    obtain ⟨t₂, ht₂, hk₂⟩ := hsurj u₂ (mem_coe.mp hu₂)
    have ht := hp t₁ ht₁ t₂ ht₂ (by simp [hk₁, hk₂, u₁.isLt, u₂.isLt, hf])
    exact Fin.ext (hk₁ ▸ ht ▸ hk₂)
  · intro hf t₁ ht₁ t₂ ht₂ hval
    obtain ⟨hu₁, hm₁⟩ := hmem t₁ ht₁
    obtain ⟨hu₂, hm₂⟩ := hmem t₂ ht₂
    simp only [hu₁, hu₂, ↓reduceDIte] at hval
    exact hinj t₁ ht₁ t₂ ht₂ (congrArg Fin.val (hf hm₁ hm₂ hval))

/-- **Exact soundness and completeness of `checkGoodSeedOnState`**:
for any `ValidCsrState`, `(checkGoodSeedOnState c U n_max θ csr).1 = true ↔
GoodSeedOnState c U n_max θ dict`, and when `true`, `(checkGoodSeedOnState ...).2 b` is a valid
collision-free salt `< sMaxWhp c n_max` for every bucket `b`. -/
theorem checkGoodSeedOnState_spec {c U V n_max : ℕ} {θ : SeedWhp c U n_max}
    {csr : CsrState} {dict : State U}
    (hv : ValidCsrState U V n_max (bktHash c U n_max θ.bkt) csr dict) :
    let (ok, salts) := checkGoodSeedOnState c U n_max θ csr
    (ok = true ↔ GoodSeedOnState c U n_max θ dict) ∧
    (ok = true → ∀ b : Fin (numBucketsWhp n_max),
      ∃ hs : salts b.val < sMaxWhp c n_max,
        Set.InjOn (fpHash c U n_max θ.fp ⟨salts b.val, hs⟩)
          ((Dictionary.dom dict).filter (fun u =>
            feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u.val = b.val) :
              Set (Fin U))) := by
  obtain ⟨hcard_b, hcard_dom⟩ := hv.bucket_and_dom_card
  have hfb0 := hv.1
  have hadj := hv.2.1
  dsimp only [checkGoodSeedOnState]
  set M := numBucketsWhp n_max
  set N := csr.fbStart M
  set h1 := bktHash c U n_max θ.bkt
  have hM_pos : 0 < M := Nat.two_pow_pos _
  have hmono := fbStart_mono_of_adj hadj
  let bktDom (b : Fin M) : Finset (Fin U) :=
    (Dictionary.dom dict).filter fun u => feistelBucket (bWhp n_max) h1 u.val = b.val
  set keyValAt : ℕ → ℕ := fun i =>
    feistelReconstruct (bWhp n_max) h1 (csrBucketOfIdx csr.fbStart i M) (csr.qArr i)
  set fpAt : ℕ → ℕ → ℕ := fun s i =>
    if hs : s < sMaxWhp c n_max then
      if hu : keyValAt i < U then fpHash c U n_max θ.fp ⟨s, hs⟩ ⟨keyValAt i, hu⟩ else 0
    else 0
  set salt1Of : ℕ → ℕ := fun b =>
    findSaltInRange fpAt (csr.fbStart b) (csr.fbStart (b + 1) - csr.fbStart b) (sMaxWhp c n_max)
  have hallSalts_iff (k : ℕ) :
      Nat.rec true (fun b prev => prev && (salt1Of b != 0)) k = true ↔ ∀ b < k, salt1Of b ≠ 0 := by
    induction k with
    | zero => simp
    | succ k ih => simp only [Bool.and_eq_true, ih, bne_iff_ne, Nat.forall_lt_succ_right]
  have hkv_mem (i : ℕ) (hi : i < N) : ∃ hu : keyValAt i < U,
      feistelBucket (bWhp n_max) h1 (keyValAt i) = csrBucketOfIdx csr.fbStart i M ∧
      (⟨keyValAt i, hu⟩ : Fin U) ∈ Dictionary.dom dict := by
    obtain ⟨hb, hlo, hhi⟩ := csrBucketOfIdx_spec hfb0 hadj M le_rfl i hi
    obtain ⟨hu, hfb, -, hmem⟩ := csr_slot_mem_dom hv hb hlo hhi
    exact ⟨hu, hfb, hmem⟩
  have hkv_inj (i₁ : ℕ) (hi₁ : i₁ < N) (i₂ : ℕ) (hi₂ : i₂ < N) (heq : keyValAt i₁ = keyValAt i₂) :
      i₁ = i₂ := by
    obtain ⟨hb₁, hlo₁, hhi₁⟩ := csrBucketOfIdx_spec hfb0 hadj M le_rfl i₁ hi₁
    obtain ⟨hb₂, hlo₂, hhi₂⟩ := csrBucketOfIdx_spec hfb0 hadj M le_rfl i₂ hi₂
    exact csr_slot_reconstruct_inj hv hb₁ hb₂ hlo₁ hhi₁ hlo₂ hhi₂ heq
  have hkv_surj (u : Fin U) (hu : u ∈ Dictionary.dom dict) :
      let b := feistelBucket (bWhp n_max) h1 u.val
      ∃ i, csr.fbStart b ≤ i ∧ i < csr.fbStart (b + 1) ∧ i < N ∧ keyValAt i = u.val := by
    obtain ⟨i, hlo, hhi, hrec⟩ := csr_dom_exists_slot hv hu
    have hb_lt : feistelBucket (bWhp n_max) h1 u.val < M := feistelBucket_lt ..
    exact ⟨i, hlo, hhi, hhi.trans_le (hmono _ M hb_lt le_rfl), by
      dsimp only [keyValAt]
      rwa [csrBucketOfIdx_eq_of_in_range hfb0 hadj hb_lt hlo hhi]⟩
  have hbal_iff : checkAllBalancedCsr M (deltaWhp n_max) N csr.fbStart M = true ↔
      BalancedBuckets U n_max h1 (Dictionary.dom dict) := by
    rw [checkAllBalancedCsr_iff, BalancedBuckets, Fin.forall_iff]
    exact forall₂_congr fun b hb => by
      rw [checkBalancedBucketNat_eq_true_iff hM_pos, BalancedBucketAt, hcard_b ⟨b, hb⟩, hcard_dom]
  have hinj_iff : checkPairwiseDistinctOn
        (fun i => if h : keyValAt i < U then fpReducedKey c U n_max θ.fp ⟨keyValAt i, h⟩ else 0) N
        = true ↔ Set.InjOn (fpReducedKey c U n_max θ.fp) (Dictionary.dom dict : Set (Fin U)) := by
    rw [checkPairwiseDistinctOn_iff]
    exact injOn_iff_pairwise_of_bij _ (fun i hi => let ⟨hu, _, hm⟩ := hkv_mem i hi; ⟨hu, hm⟩)
      hkv_inj (fun u hu => let ⟨i, _, _, hiN, hk⟩ := hkv_surj u hu; ⟨i, hiN, hk⟩)
  have hsalt_b_iff (b : Fin M) (s : Fin (sMaxWhp c n_max)) :
      (∀ t₁ < csr.fbStart (b.val + 1) - csr.fbStart b.val,
       ∀ t₂ < csr.fbStart (b.val + 1) - csr.fbStart b.val,
        fpAt s.val (csr.fbStart b.val + t₁) = fpAt s.val (csr.fbStart b.val + t₂) → t₁ = t₂) ↔
      Set.InjOn (fpHash c U n_max θ.fp s) (bktDom b : Set (Fin U)) := by
    have hle := hadj b.val b.isLt
    have hhi_N := hmono (b.val + 1) M b.isLt le_rfl
    simp only [fpAt, s.isLt, ↓reduceDIte]
    refine injOn_iff_pairwise_of_bij (keyAt := fun t => keyValAt (csr.fbStart b.val + t)) _
      (fun t ht => by
        obtain ⟨hu, hfb, hmem⟩ := hkv_mem (csr.fbStart b.val + t) (by omega)
        rw [csrBucketOfIdx_eq_of_in_range hfb0 hadj b.isLt (Nat.le_add_right ..) (by omega)] at hfb
        exact ⟨hu, mem_filter.mpr ⟨hmem, hfb⟩⟩)
      (fun t₁ ht₁ t₂ ht₂ heq => by
        have := hkv_inj _ (by omega) _ (by omega) heq
        omega)
      (fun u hu => by
        obtain ⟨hmem, hfb⟩ := mem_filter.mp hu
        obtain ⟨i, hlo, hhi, -, hk⟩ := hkv_surj u hmem
        rw [hfb] at hlo hhi
        exact ⟨i - csr.fbStart b.val, by omega, by rwa [Nat.add_sub_of_le hlo]⟩)
  have hsalt_of_nz (b : Fin M) (hnz : salt1Of b.val ≠ 0) :
      ∃ hs : salt1Of b.val - 1 < sMaxWhp c n_max,
        Set.InjOn (fpHash c U n_max θ.fp ⟨salt1Of b.val - 1, hs⟩) (bktDom b : Set (Fin U)) :=
    let ⟨hs_lt, hpair⟩ := (findSaltInRange_props fpAt (csr.fbStart b.val)
      (csr.fbStart (b.val + 1) - csr.fbStart b.val) (sMaxWhp c n_max)).2 hnz
    ⟨hs_lt, (hsalt_b_iff b ⟨salt1Of b.val - 1, hs_lt⟩).mp hpair⟩
  refine ⟨?_, fun hok b =>
    hsalt_of_nz b ((hallSalts_iff M).mp (Bool.and_eq_true _ _ |>.mp hok).2 b.val b.isLt)⟩
  simp only [Bool.and_eq_true, GoodSeedOnState]
  rw [hbal_iff, hinj_iff, hallSalts_iff]
  refine ⟨fun ⟨⟨hbal, hinj_r⟩, hsalts⟩ => ⟨hinj_r, hbal, fun b =>
      let ⟨hs, hinj_s⟩ := hsalt_of_nz b (hsalts b.val b.isLt); ⟨⟨_, hs⟩, hinj_s⟩⟩,
    fun ⟨hinj_r, hbal, hsalts⟩ => ⟨⟨hbal, hinj_r⟩, fun b hb_lt h0 =>
      let ⟨s, hinj_s⟩ := hsalts ⟨b, hb_lt⟩
      (findSaltInRange_props fpAt (csr.fbStart b) (csr.fbStart (b + 1) - csr.fbStart b)
        (sMaxWhp c n_max)).1.mp h0 s.val s.isLt ((hsalt_b_iff ⟨b, hb_lt⟩ s).mpr hinj_s)⟩⟩

end Cslib.DataStructure.Dictionary.SuccinctWhp

end
