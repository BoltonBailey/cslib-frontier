/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
public import CslibFrontier.Computability.Complexity.Reduction.TruthTableVariants
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Shared universal-simulation, pigeonhole, and tower-diagonalization helpers

Internal Layer-A infrastructure shared across the truth-table hierarchy submodules:
universal simulation bounds, polynomial-time encoding combinators, range pigeonhole avoidance,
super-exponential tower bracketing, framed slot words, simulated query batches, and the unified
tower-guarded diagonalization test.

## Main results

* `Cslib.Complexity.TruthTableHierarchy.exists_desc_of_computableInPolyTime`: universal simulation
  witness for any polynomial-time function.
* `Cslib.Complexity.TruthTableHierarchy.find?_notMem_range_spec`: pigeonhole avoidance over
  `List.range (m + 1)`.
* `Cslib.Complexity.TruthTableHierarchy.not_towerDiagLang_ttReducible`: unified diagonalization
  contradiction against polynomial-time truth-table reductions.
-/

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Cslib.BitString

public section

namespace Cslib.Complexity.TruthTableHierarchy

/-! ### Universal-simulation, encoding, and polynomial-time combinators -/

/-- Extract a machine description and a monotone polynomial time bound `c * (n + 1) ^ e` from a
`ComputableInPolyTime` proof. -/
theorem exists_desc_of_computableInPolyTime {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → β}
    (hf : ComputableInPolyTime f encA encB) :
    ∃ (d : Desc) (c e : ℕ),
      ∀ (a : α) (T : ℕ), c * ((encA a).length + 1) ^ e ≤ T →
        universal (d, (encA a).map eBit, T) = ((encB (f a)).map eBit, true) := by
  obtain ⟨t, _, ht, _, _, State, _, tm, htm⟩ := hf
  obtain ⟨c, e, hce⟩ := polynomiallyBounded_iff_le.mp ht
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  refine ⟨desc eS eBit tm, c, e, fun a T hT => ?_⟩
  have hspec := (htm a).runFrom_of_le le_rfl
  rw [universal_desc, MultiTapeTM.runFrom_eq_of_halt tm _ ((hce _).trans hT) hspec.1, hspec.2]
  simp only [Cfg.Halted] at hspec
  rw [hspec.1]
  rfl

/-- Checking `out = [eBit true]` on `[eBit b]` recovers `b`. -/
theorem decide_eBit_eq_true (b : Bool) : decide ([eBit b] = [eBit true]) = b := by
  cases b <;> decide

/-- A Boolean cannot be equivalent to its own negation. -/
theorem diag_contradiction {a b : Bool} (heq : a = !b) (hiff : a = true ↔ b = true) : False := by
  subst heq
  cases b <;> simp at hiff

/-- Universal simulation of a unary-output machine yields exact length `min out.1.length B = r`. -/
theorem min_universal_unary_length {d_r : Desc} {w : List Bool} {N r B : ℕ}
    (hsim : universal (d_r, w.map eBit, N) = ((encUnary r).map eBit, true)) (hr : r ≤ B) :
    min (universal (d_r, w.map eBit, N)).1.length B = r := by
  rw [hsim]
  simpa only [List.length_map, encUnary_apply, List.length_replicate] using min_eq_left hr

/-- Universal simulation bound for a truth-table combiner `d : List Bool × List Bool → Bool`. -/
theorem sim_tt_decider_bound {d_d : Desc} {d : List Bool × List Bool → Bool}
    {cd ed L B T : ℕ} {w ans : List Bool} (hw_len : w.length = L) (hans_len : ans.length ≤ B)
    (hrun_d : ∀ (a : List Bool × List Bool) (T' : ℕ),
      cd * ((encProd encBits encBits a).length + 1) ^ ed ≤ T' →
        universal (d_d, (encProd encBits encBits a).map eBit, T') = ([eBit (d a)], true))
    (htd : cd * (2 * L + 1 + B + 1) ^ ed ≤ T) :
    universal (d_d, (encProd encBits encBits (w, ans)).map eBit, T) = ([eBit (d (w, ans))], true) :=
  hrun_d (w, ans) T ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by have : (encProd encBits encBits (w, ans)).length ≤ 2 * L + 1 + B := by enc_len [hw_len]
        omega) _)).trans htd)

/-- Universal simulation and output-length bound for a query generator `q`. -/
theorem sim_tt_query_bound {d_q : Desc} {q : List Bool × ℕ → List Bool}
    {cq_t eq_t cql dql L B T Qmax : ℕ} {w : List Bool} (hw_len : w.length = L)
    (hrun_q : ∀ (a : List Bool × ℕ) (T' : ℕ),
      cq_t * ((encProd encBits encUnary a).length + 1) ^ eq_t ≤ T' →
        universal (d_q, (encProd encBits encUnary a).map eBit, T') = ((q a).map eBit, true))
    (hqlen : ∀ a : List Bool × ℕ,
      (q a).length ≤ cql * ((encProd encBits encUnary a).length + 1) ^ dql)
    (htq : cq_t * (2 * L + 1 + B + 1) ^ eq_t ≤ T)
    (hql : cql * (2 * L + 1 + B + 1) ^ dql ≤ Qmax) {j : ℕ} (hj : j ≤ B) :
    universal (d_q, (encProd encBits encUnary (w, j)).map eBit, T) = ((q (w, j)).map eBit, true) ∧
      (q (w, j)).length ≤ Qmax := by
  have hplen : (encProd encBits encUnary (w, j)).length ≤ 2 * L + 1 + B := by enc_len [hw_len]
  exact ⟨hrun_q (w, j) T ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans htq),
    (hqlen (w, j)).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans hql)⟩

/-- Polynomial-time certificate for `encProd encBits encBits`. -/
@[fun_prop]
theorem computableInPolyTime_encProd_bits_bits {α : Type} {encIn : α ↪ List Bool}
    {f g : α → List Bool} (hf : ComputableInPolyTime f encIn encBits)
    (hg : ComputableInPolyTime g encIn encBits) :
    ComputableInPolyTime (fun a => encProd encBits encBits (f a, g a)) encIn encBits :=
  ComputableInPolyTime.bitsAppend (ComputableInPolyTime.delimit.comp hf) hg

@[fun_prop]
private theorem computableInPolyTime_encProd_bits_unary {α : Type} {encIn : α ↪ List Bool}
    {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime f encIn encBits)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun a => encProd encBits encUnary (f a, g a)) encIn encBits :=
  ComputableInPolyTime.bitsAppend (ComputableInPolyTime.delimit.comp hf)
    ((ComputableInPolyTime.bitsReplicate true).comp hg)

/-- Pigeonhole search over `List.range (m + 1)` avoiding a list `Qs` of length `≤ m`. -/
theorem find?_notMem_range_spec {f : ℕ → List Bool} {Qs : List (List Bool)} {m : ℕ}
    (hQs : Qs.length ≤ m) (hinj : Set.InjOn f (Finset.range (m + 1) : Set ℕ)) :
    let i := ((List.range (m + 1)).find? fun i => decide (f i ∉ Qs)).getD 0
    i ≤ m ∧ f i ∉ Qs := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr (by
    by_contra hall
    push Not at hall
    have hcard : m + 1 ≤ Qs.toFinset.card := by
      rw [← Finset.card_range (m + 1), ← Finset.card_image_of_injOn hinj]
      refine Finset.card_le_card fun z hz => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      exact List.mem_toFinset.mpr (by_contra fun hnot =>
        hall i (List.mem_range.mpr (Finset.mem_range.mp hi)) (decide_eq_true hnot))
    have := List.toFinset_card_le Qs
    omega))
  have hi_lt := List.mem_range.mp (List.mem_of_find?_eq_some hi)
  have hi_not := of_decide_eq_true (List.find?_some (p := fun i => decide (f i ∉ Qs)) hi)
  simp only [hi, Option.getD_some]
  exact ⟨by omega, hi_not⟩

/-! ### Super-exponential tower and canonical diagonal words -/

/-- Super-exponential tower separating diagonal witness lengths: `tower 0 = 4`,
`tower (e + 1) = 2 ^ tower e`. -/
@[expose] def tower : ℕ → ℕ
  | 0 => 4
  | e + 1 => 2 ^ tower e

/-- Every tower level is at least `4`. -/
theorem four_le_tower (e : ℕ) : 4 ≤ tower e := by
  induction e with
  | zero => exact le_rfl
  | succ _ ih => exact (by decide : 4 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by norm_num) ih)

scoped grind_pattern four_le_tower => tower e

/-- Each tower level is strictly less than the next. -/
theorem tower_lt_succ (e : ℕ) : tower e < tower (e + 1) := Nat.lt_two_pow_self

scoped grind_pattern tower_lt_succ => tower e

/-- The index `e` is bounded above by `tower e`. -/
theorem le_tower (e : ℕ) : e ≤ tower e := by
  induction e with
  | zero => exact Nat.zero_le _
  | succ _ _ => grind

scoped grind_pattern le_tower => tower e

private def towerPredStep (n : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let nxt := Ladner.capPow 2 st.1 (n + 1)
  if nxt < n then (nxt, st.2 + 1) else st

private def towerPredState (n : ℕ) : ℕ × ℕ := (towerPredStep n)^[n] (4, 0)

/-- The largest tower index `e` with `tower e < n` (for `n > 4`). -/
def towerPred (n : ℕ) : ℕ := (towerPredState n).2

/-- The largest tower value `tower e < n` (for `n > 4`). -/
def towerVal (n : ℕ) : ℕ := (towerPredState n).1

private theorem towerPredStep_iter_bounds (n j : ℕ) :
    ((towerPredStep n)^[j] (4, 0)).1 ≤ max 4 n ∧ (4 < n → ((towerPredStep n)^[j] (4, 0)).1 < n) ∧
      ((towerPredStep n)^[j] (4, 0)).2 ≤ j := by
  induction j with
  | zero => exact ⟨le_max_left _ _, id, le_rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [towerPredStep]
    split_ifs <;> omega

private theorem computableInPolyTime_towerPredState :
    ComputableInPolyTime towerPredState encUnary (encProd encUnary encUnary) := by
  refine ComputableInPolyTime.iterateWith (par := id) (count := id) (init := fun _ => (4, 0))
    (step := towerPredStep) .id' .id' (.const (4, 0)) (by polytime [towerPredStep])
    (bound := fun n => 3 * n + 10)
    (PolyBounded.of_forall_le 10 1 fun n => by enc_len [pow_one]) fun n i hi => ?_
  have h := towerPredStep_iter_bounds n i
  enc_len [id_eq] at h hi ⊢

/-- `towerPred` is computable in polynomial time (unary). -/
@[fun_prop]
theorem computableInPolyTime_towerPred : ComputableInPolyTime towerPred encUnary encUnary :=
  computableInPolyTime_towerPredState.snd'

/-- `towerVal` is computable in polynomial time (unary). -/
@[fun_prop]
theorem computableInPolyTime_towerVal : ComputableInPolyTime towerVal encUnary encUnary :=
  computableInPolyTime_towerPredState.fst'

private theorem towerPredState_eq {e n : ℕ} (hlo : tower e < n) (hhi : n ≤ tower (e + 1)) :
    towerPredState n = (tower e, e) := by
  have hmono : StrictMono tower := strictMono_nat_of_lt_succ tower_lt_succ
  have hstep_to : ∀ j ≤ e, (towerPredStep n)^[j] (4, 0) = (tower j, j) := fun j hj => by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hlt : 2 ^ tower j < n := (hmono.monotone (by omega : j + 1 ≤ e)).trans_lt hlo
      have hcap : Ladner.capPow 2 (tower j) (n + 1) = tower (j + 1) :=
        min_eq_left (by omega : 2 ^ tower j ≤ n + 1)
      simp [towerPredStep, hcap, tower, hlt]
  have hfix : towerPredStep n (tower e, e) = (tower e, e) := by
    have hcap : ¬ Ladner.capPow 2 (tower e) (n + 1) < n := by
      change ¬ min (tower (e + 1)) (n + 1) < n
      omega
    simp [towerPredStep, hcap]
  have hadd : (towerPredStep n)^[n] (4, 0) = (towerPredStep n)^[(n - e) + e] (4, 0) := by
    congr 1
    grind
  rw [towerPredState, hadd, Function.iterate_add_apply, hstep_to e le_rfl,
    Function.iterate_fixed hfix]

/-- `towerPred n = e` whenever `tower e < n ≤ tower (e + 1)`. -/
theorem towerPred_eq {e n : ℕ} (hlo : tower e < n) (hhi : n ≤ tower (e + 1)) : towerPred n = e :=
  congrArg Prod.snd (towerPredState_eq hlo hhi)

/-- `towerVal n = tower e` whenever `tower e < n ≤ tower (e + 1)`. -/
theorem towerVal_eq {e n : ℕ} (hlo : tower e < n) (hhi : n ≤ tower (e + 1)) :
    towerVal n = tower e :=
  congrArg Prod.fst (towerPredState_eq hlo hhi)

private theorem towerPred_succ_tower (e : ℕ) : towerPred (tower e + 1) = e :=
  towerPred_eq (Nat.lt_succ_self _) (by grind)

/-- At `tower e + 1`, `towerVal` recovers `tower e`. -/
@[simp]
theorem towerVal_succ_tower (e : ℕ) : towerVal (tower e + 1) = tower e :=
  towerVal_eq (Nat.lt_succ_self _) (by grind)

/-- For `4 < n`, `towerVal n < n`. -/
theorem towerVal_lt {n : ℕ} (hn : 4 < n) : towerVal n < n :=
  (towerPredStep_iter_bounds n n).2.1 hn

/-- Capped power `capPow 2 (towerVal m) N` evaluates to `2 ^ towerVal m` once `2 ^ m ≤ N`. -/
theorem capPow_towerVal_eq_of_two_pow_le {m N : ℕ} (hm : 4 < m) (hN : 2 ^ m ≤ N) :
    Ladner.capPow 2 (towerVal m) N = 2 ^ towerVal m :=
  min_eq_left ((Nat.pow_le_pow_right (by norm_num) (towerVal_lt hm).le).trans hN)

/-- Canonical diagonal witness word at `(e, L)`: `Ladner.word e` padded with `false` to `L`. -/
def diagWord (e L : ℕ) : List Bool :=
  Ladner.word e ++ List.replicate (L - (Ladner.word e).length) false

/-- `diagWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_diagWord :
    ComputableInPolyTime (fun p : ℕ × ℕ => diagWord p.1 p.2)
      (encProd encUnary encUnary) encBits := by
  polytime [diagWord]

/-- Length of `diagWord e (tower e)` is `tower e`. -/
@[simp]
theorem length_diagWord_tower (e : ℕ) : (diagWord e (tower e)).length = tower e := by
  have h1 : (Ladner.word e).length ≤ e := Nat.lt_succ_iff.mp (Ladner.length_word_lt e)
  simp only [diagWord, List.length_append, List.length_replicate]
  grind

private theorem exists_diag_index (d_r d_q d_d : Desc) (B : ℕ) :
    ∃ e, B ≤ e ∧
      decodeDesc (undelimit (diagWord e (tower e))) = d_r ∧
      decodeDesc (undelimit (dropDelimited (diagWord e (tower e)))) = d_q ∧
      decodeDesc (undelimit (dropDelimited (dropDelimited (diagWord e (tower e))))) = d_d := by
  let u : List Bool :=
    delimit (eDesc d_r) ++ (delimit (eDesc d_q) ++ (delimit (eDesc d_d) ++ List.replicate B false))
  refine ⟨Ladner.index u, ?_, ?_, ?_, ?_⟩
  · have h1 := Ladner.two_pow_length_word_le (Ladner.index u)
    rw [Ladner.word_index] at h1
    have h2 : B < 2 ^ u.length := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by norm_num) (by
        simp only [u, List.length_append, List.length_replicate]
        omega))
    omega
  all_goals
    simp only [diagWord, Ladner.word_index, u, List.append_assoc,
      dropDelimited_delimit_append, decodeDesc_undelimit_delimit_append]

/-! ### Slot words and simulated query batches -/

/-- Unary-framed slot word `delimit (encUnary i) ++ x`. -/
def slotWord (i : ℕ) (x : List Bool) : List Bool := delimit (encUnary i) ++ x

/-- `slotWord` is injective in both arguments. -/
theorem slotWord_inj {i₁ i₂ : ℕ} {x₁ x₂ : List Bool}
    (h : slotWord i₁ x₁ = slotWord i₂ x₂) : i₁ = i₂ ∧ x₁ = x₂ := by
  obtain ⟨hf, hx⟩ := delimit_append_inj h
  exact ⟨encUnary.injective hf, hx⟩

/-- `undelimit` of `slotWord i x` recovers `encUnary i`. -/
@[simp]
theorem undelimit_slotWord (i : ℕ) (x : List Bool) : undelimit (slotWord i x) = encUnary i := by
  simp [slotWord, undelimit_delimit_append]

/-- `dropDelimited` of `slotWord i x` recovers `x`. -/
@[simp]
theorem dropDelimited_slotWord (i : ℕ) (x : List Bool) : dropDelimited (slotWord i x) = x := by
  simp [slotWord, dropDelimited_delimit_append]

/-- The payload `x` is no longer than `slotWord i x`. -/
theorem length_le_slotWord (i : ℕ) (x : List Bool) : x.length ≤ (slotWord i x).length := by
  simp [slotWord]

scoped grind_pattern length_le_slotWord => slotWord i x

/-- `slotWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_slotWord {α : Type} {encIn : α ↪ List Bool}
    {fi : α → ℕ} {fx : α → List Bool} (hi : ComputableInPolyTime fi encIn encUnary)
    (hx : ComputableInPolyTime fx encIn encBits) :
    ComputableInPolyTime (fun a => slotWord (fi a) (fx a)) encIn encBits :=
  ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.delimit.comp ((ComputableInPolyTime.bitsReplicate true).comp hi)) hx

/-- Simulate `count` queries of query-generator machine `d_q` on `w` with step/length budget `N`. -/
noncomputable def simQueries (d_q : Desc) (count : ℕ) (w : List Bool) (N : ℕ) : List (List Bool) :=
  (List.range count).map fun j =>
    ((universal (d_q, (encProd encBits encUnary (w, j)).map eBit, N)).1.map (· != 0)).take N

/-- Length of `simQueries d_q count w N` equals `count`. -/
@[simp, scoped grind =]
theorem length_simQueries (d_q : Desc) (count : ℕ) (w : List Bool) (N : ℕ) :
    (simQueries d_q count w N).length = count := by
  simp [simQueries]

/-- Every query string produced by `simQueries d_q count w N` has length at most `N`. -/
theorem length_le_of_mem_simQueries {d_q : Desc} {count : ℕ} {w : List Bool} {N : ℕ}
    {z : List Bool} (hz : z ∈ simQueries d_q count w N) : z.length ≤ N := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
  exact List.length_take_le _ _

/-- `simQueries` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_simQueries {α : Type} {encIn : α ↪ List Bool}
    {fd : α → Desc} {fc : α → ℕ} {fw : α → List Bool} {fN : α → ℕ}
    (hd : ComputableInPolyTime fd encIn eDesc) (hc : ComputableInPolyTime fc encIn encUnary)
    (hw : ComputableInPolyTime fw encIn encBits) (hN : ComputableInPolyTime fN encIn encUnary) :
    ComputableInPolyTime (fun a => simQueries (fd a) (fc a) (fw a) (fN a))
      encIn (encList encBits) := by
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hc) ?_
  have _ := hd
  have _ := hw
  have _ := hN
  polytime

/-- Exact simulation equality for `simQueries`. -/
theorem simQueries_eq_map_range {d_q : Desc} {q : List Bool × ℕ → List Bool}
    {w : List Bool} {m N : ℕ}
    (hsim : ∀ j < m,
      universal (d_q, (encProd encBits encUnary (w, j)).map eBit, N) = ((q (w, j)).map eBit, true) ∧
        (q (w, j)).length ≤ N) :
    simQueries d_q m w N = (List.range m).map fun j => q (w, j) := by
  simp only [simQueries]
  refine List.map_congr_left fun j hj => ?_
  obtain ⟨hs, hql⟩ := hsim j (List.mem_range.mp hj)
  rw [hs, map_ne_zero_map_eBit, List.take_of_length_le hql]

/-! ### Generic tower-guarded diagonalization combinator -/

private noncomputable def towerDiagTest (genAns : List Bool × ℕ → List Bool)
    (p : List Bool × ℕ) : Bool :=
  let w := p.1
  let e := towerPred (w.length + 1)
  let L := towerVal (w.length + 1)
  if decide (L = w.length) && (w == diagWord e L) then
    let d_d := decodeDesc (undelimit (dropDelimited (dropDelimited w)))
    !decide ((universal (d_d, (encProd encBits encBits (w, genAns p)).map eBit, p.2)).1 =
      [eBit true])
  else false

/-- The `E` language decided by `towerDiagTest genAns` at step budget `2 ^ |w|`. -/
noncomputable def towerDiagLang (genAns : List Bool × ℕ → List Bool) : Set (List Bool) :=
  {w | towerDiagTest genAns (w, 2 ^ w.length) = true}

/-- `towerDiagLang genAns ∈ E encBits` whenever `genAns` is polynomial-time computable. -/
theorem towerDiagLang_mem_E {genAns : List Bool × ℕ → List Bool}
    (hgen : ComputableInPolyTime genAns (encProd encBits encUnary) encBits) :
    towerDiagLang genAns ∈ E encBits :=
  setOf_mem_E_of_computableInPolyTime_pad (by polytime [towerDiagTest])

/-- Unified tower-diagonalization contradiction against polynomial-time truth-table reductions. -/
theorem not_towerDiagLang_ttReducible {genAns : List Bool × ℕ → List Bool} {A : Set (List Bool)}
    {r : List Bool → ℕ} {q : List Bool × ℕ → List Bool} {d : List Bool × List Bool → Bool}
    (hr : ComputableInPolyTime r encBits encUnary)
    (hq : ComputableInPolyTime q (encProd encBits encUnary) encBits)
    (hd : ComputableInPolyTime d (encProd encBits encBits) encBool)
    {cB dB B0 : ℕ} (hrbd : ∀ w, B0 ≤ w.length → r w ≤ cB * (w.length + 1) ^ dB)
    (hans : ∀ (e : ℕ) (d_r d_q : Desc),
      let L := tower e
      let w := diagWord e L
      B0 ≤ L →
      decodeDesc (undelimit w) = d_r →
      decodeDesc (undelimit (dropDelimited w)) = d_q →
      cB * (L + 1) ^ dB ≤ 2 ^ L →
      universal (d_r, w.map eBit, 2 ^ L) = ((encUnary (r w)).map eBit, true) →
      (∀ j ≤ cB * (L + 1) ^ dB,
        universal (d_q, (encProd encBits encUnary (w, j)).map eBit, 2 ^ L) =
          ((q (w, j)).map eBit, true) ∧ (q (w, j)).length ≤ 2 ^ L) →
      genAns (w, 2 ^ L) = truthTableAnswers (q ⁻¹' A) r w)
    (hiff : ∀ w, w ∈ towerDiagLang genAns ↔ d (w, truthTableAnswers (q ⁻¹' A) r w) = true) :
    False := by
  classical
  obtain ⟨d_r, cr, er, hrun_r⟩ := exists_desc_of_computableInPolyTime hr
  obtain ⟨d_q, cq_t, eq_t, hrun_q⟩ := exists_desc_of_computableInPolyTime hq
  obtain ⟨d_d, cd, ed, hrun_d⟩ := exists_desc_of_computableInPolyTime hd
  obtain ⟨cql, dql, hqlen⟩ := hq.polyBounded_length.exists_le
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (by fun_prop : PolynomiallyBounded fun n =>
    max (cB * (n + 1) ^ dB)
      (max (cr * (n + 1) ^ er)
        (max (cq_t * (2 * n + 1 + cB * (n + 1) ^ dB + 1) ^ eq_t)
          (max (cd * (2 * n + 1 + cB * (n + 1) ^ dB + 1) ^ ed)
            (cql * (2 * n + 1 + cB * (n + 1) ^ dB + 1) ^ dql))))).eventually_lt_two_pow
  obtain ⟨e, heB, hdec_r, hdec_q, hdec_d⟩ := exists_diag_index d_r d_q d_d (max M B0)
  set L := tower e
  set w := diagWord e L
  have hw_len : w.length = L := length_diagWord_tower e
  have hPM := (hM L (by grind)).le
  have hB0L : B0 ≤ L := by grind
  have hrw_le : r w ≤ cB * (L + 1) ^ dB := by simpa only [hw_len] using hrbd w (hw_len ▸ hB0L)
  have hsim_r := hrun_r w (2 ^ L) (by
    simp only [encBits_apply, hw_len]
    omega)
  have hsim_q (j : ℕ) (hj : j ≤ cB * (L + 1) ^ dB) :=
    sim_tt_query_bound (q := q) (T := 2 ^ L) (Qmax := 2 ^ L) hw_len hrun_q hqlen
      (by omega) (by omega) hj
  have hans_eq : genAns (w, 2 ^ L) = truthTableAnswers (q ⁻¹' A) r w :=
    hans e d_r d_q hB0L hdec_r hdec_q (show cB * (L + 1) ^ dB ≤ 2 ^ L by omega) hsim_r hsim_q
  have hsim_d := sim_tt_decider_bound (d := d) (B := cB * (L + 1) ^ dB) (T := 2 ^ L)
    (ans := truthTableAnswers (q ⁻¹' A) r w) hw_len
    (length_truthTableAnswers (q ⁻¹' A) r w ▸ hrw_le) hrun_d (by omega)
  have htp1 : towerPred (L + 1) = e := towerPred_succ_tower e
  have htp2 : towerVal (L + 1) = L := towerVal_succ_tower e
  have hdw_eq : (w == diagWord e L) = true := beq_iff_eq.mpr rfl
  refine diag_contradiction (by
    simp only [towerDiagTest, hw_len, htp1, htp2, decide_true, hdw_eq, Bool.and_self, ↓reduceIte,
      hdec_d, hans_eq, hsim_d, decide_eBit_eq_true]) (hiff w)

end Cslib.Complexity.TruthTableHierarchy
