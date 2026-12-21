/-
Copyright (c) 2026 Samuel Schlesinger, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CSP.PartitionFunction
public import CslibFrontier.Logics.Propositional.CSP.ToBoolean
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Data.List.GetD

/-!
# Binary-code expansion for weighted finite-domain CSPs

A weighted constraint satisfaction problem over the finite domain `Fin q` can be compiled into a
weighted Boolean CSP over `Bool` without adding separate domain-validity constraints: each variable
`v : ℕ` is expanded into its `b = CSP.bitWidth q` Boolean bit variables `v * b, …, v * b + b - 1`
(`CSP.expandBits`), and each constraint table assigns weight `0` to every bit pattern containing an
unused code `≥ q` (`CSP.weightBoolean`).

Because every occurring variable of `F` appears in at least one constraint of `F`, any Boolean
assignment that places an invalid `b`-bit code at an occurring variable makes that constraint's
weight zero and kills the entire product. Hence the partition function is preserved identically over
any semiring `R` (`CSP.partitionFunction_expandBits`), with no auxiliary `Option Rel` alphabet, no
declared variable bound `N`, and zero occurrence blowup: every bit variable `x` occurs exactly as
many times as its original variable `x / b` (`CSP.count_vars_expandBits`), while the number of
variables and total variable occurrences scale by exactly `b` (`CSP.numVars_expandBits`,
`CSP.length_vars_expandBits`).

## Main definitions

* `Cslib.Logic.PL.CSP.expandBits`: replace each variable in every constraint scope by its
  `CSP.bitWidth q` bit variables.
* `Cslib.Logic.PL.CSP.weightBoolean`: lift a `Fin q`-domain weighting into a Boolean weighting that
  decodes `b`-bit blocks and assigns weight `0` to invalid bit codes `≥ q`.

## Main results

* `Cslib.Logic.PL.CSP.length_vars_expandBits`, `Cslib.Logic.PL.CSP.numVars_expandBits`,
  `Cslib.Logic.PL.CSP.count_vars_expandBits`: exact variable, occurrence, and multiplicity laws
  for `expandBits`.
* `Cslib.Logic.PL.CSP.length_mem_expandBits`, `Cslib.Logic.PL.CSP.weightBoolean_le`: scope-length
  and weight-bound preservation.
* `Cslib.Logic.PL.CSP.partitionFunction_expandBits`: exact preservation of `CSP.partitionFunction`
  over any semiring `R`.
-/

public section

namespace Cslib.Logic.PL.CSP

open Cslib.BitString

variable {Rel : Type*}

/-! ### Binary-code expansion and lifted weights -/

/-- Expand each variable `v` in every constraint scope of `F` into its `CSP.bitWidth q` Boolean
bit variables `v * b, …, v * b + b - 1`. -/
@[expose] def expandBits (q : ℕ) (F : CSP Rel ℕ) : CSP Rel ℕ :=
  F.map fun c => ⟨c.rel, c.scope.flatMap (CSP.bitScope (CSP.bitWidth q))⟩

/-- Lift a `Fin q`-domain weighting `wt` to a Boolean weighting: decode chunks of width
`b = CSP.bitWidth q` and give weight `0` whenever the length is not a multiple of `b`, any decoded
chunk is `≥ q`, or `q = 0`. -/
@[expose] def weightBoolean {R : Type*} [Zero R] (q : ℕ) (wt : Rel → List (Fin q) → R)
    (r : Rel) (bs : List Bool) : R :=
  let b := CSP.bitWidth q
  if hq : 0 < q then
    let vals := CSP.decodeChunks b (bs.length / b) bs
    if (bs.length % b == 0) && vals.all (decide <| · < q) then
      wt r (vals.map (CSP.toFin q hq))
    else 0
  else 0

/-! ### Variables, occurrences, arities, and weight bounds -/

/-- The variable list of `F.expandBits q` is obtained by expanding each variable occurrence of `F`
into its bit block. -/
theorem vars_expandBits (q : ℕ) (F : CSP Rel ℕ) :
    (F.expandBits q).vars = F.vars.flatMap (CSP.bitScope (CSP.bitWidth q)) := by
  simp only [expandBits, CSP.vars, List.flatMap_map, List.flatMap_assoc]

/-- Expanding into `b`-bit blocks multiplies the total number of variable occurrences by `b`. -/
theorem length_vars_expandBits (q : ℕ) (F : CSP Rel ℕ) :
    (F.expandBits q).vars.length = F.vars.length * CSP.bitWidth q := by
  rw [vars_expandBits, List.length_flatMap_of_forall_length_eq fun _ _ => CSP.bitScope_length _ _]

/-- For positive block width `b`, `x` belongs to the bit block of `v` iff `v = x / b`. -/
private theorem mem_bitScope_iff_div {b v x : ℕ} (hb : 0 < b) :
    x ∈ CSP.bitScope b v ↔ v = x / b := by
  rw [CSP.mem_bitScope_iff]
  exact ⟨fun ⟨_, hj, h⟩ => h ▸ (Nat.mul_add_div_of_lt v hj).symm,
    fun h => ⟨x % b, Nat.mod_lt x hb, h ▸ (Nat.div_add_mod' x b).symm⟩⟩

/-- A bit variable `x` occurs in `F.expandBits q` iff its original variable `x / bitWidth q` occurs
in `F`. -/
theorem mem_vars_expandBits_iff {q : ℕ} {F : CSP Rel ℕ} {x : ℕ} :
    x ∈ (F.expandBits q).vars ↔ x / CSP.bitWidth q ∈ F.vars := by
  simp [vars_expandBits, mem_bitScope_iff_div (CSP.one_le_bitWidth q)]

/-- Every bit variable `x` occurs in `F.expandBits q` exactly as many times as `x / bitWidth q`
occurs in `F`. -/
theorem count_vars_expandBits (q : ℕ) (F : CSP Rel ℕ) (x : ℕ) :
    (F.expandBits q).vars.count x = F.vars.count (x / CSP.bitWidth q) := by
  rw [vars_expandBits, List.count_flatMap, List.count_eq_length_filter, List.length_filter_eq_sum]
  refine congrArg List.sum <| List.map_congr_left fun v _ => ?_
  have hnd : (CSP.bitScope (CSP.bitWidth q) v).Nodup := List.nodup_range.map fun _ _ _ => by omega
  simp [List.Nodup.count hnd, mem_bitScope_iff_div (CSP.one_le_bitWidth q)]

/-- Expanding into `b`-bit blocks multiplies the number of distinct occurring variables by `b`. -/
theorem numVars_expandBits (q : ℕ) (F : CSP Rel ℕ) :
    (F.expandBits q).numVars = F.numVars * CSP.bitWidth q := by
  rw [CSP.numVars, CSP.numVars, ← Finset.card_range (CSP.bitWidth q), ← Finset.card_product]
  refine Finset.card_nbij' (fun x => (x / CSP.bitWidth q, x % CSP.bitWidth q))
    (fun p => p.1 * CSP.bitWidth q + p.2)
    (fun _ hx => by simp_all [mem_vars_expandBits_iff, Nat.mod_lt _ (CSP.one_le_bitWidth q)])
    (fun _ hp => by simp_all [mem_vars_expandBits_iff, Nat.mul_add_div_of_lt])
    (fun _ _ => Nat.div_add_mod' _ _)
    (fun _ hp => by simp_all [Nat.mul_add_div_of_lt, Nat.mod_eq_of_lt])

/-- If every constraint of `F` has between `1` and `k` variables, then every constraint of
`F.expandBits q` has between `1` and `k * CSP.bitWidth q` variables. -/
theorem length_mem_expandBits {q k : ℕ} {F : CSP Rel ℕ}
    (hF : ∀ c ∈ F, 1 ≤ c.scope.length ∧ c.scope.length ≤ k) :
    ∀ c ∈ F.expandBits q, 1 ≤ c.scope.length ∧ c.scope.length ≤ k * CSP.bitWidth q := by
  rintro _ hc
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  rw [List.length_flatMap_of_forall_length_eq fun _ _ => CSP.bitScope_length _ _]
  exact ⟨Nat.mul_pos (hF c₀ hc₀).1 (CSP.one_le_bitWidth q), Nat.mul_le_mul_right _ (hF c₀ hc₀).2⟩

/-- A weight bound `W` on `Fin q`-tuples of length at most `k` transfers to `CSP.weightBoolean` on
bit words of length at most `k * CSP.bitWidth q`. -/
theorem weightBoolean_le {q k W : ℕ} {wt : Rel → List (Fin q) → ℕ}
    (hW : ∀ R w, w.length ≤ k → wt R w ≤ W) :
    ∀ R bs, bs.length ≤ k * CSP.bitWidth q → CSP.weightBoolean q wt R bs ≤ W := by
  intro R bs hbs
  unfold weightBoolean
  dsimp only
  split_ifs
  · exact hW _ _ <| by
      simpa using (Nat.div_le_div_right hbs).trans_eq (Nat.mul_div_cancel k (CSP.one_le_bitWidth q))
  all_goals exact Nat.zero_le W

/-! ### Exact partition function preservation -/

/-- Encode a `Fin q`-assignment on the occurring variables of `F` into a Boolean assignment on the
occurring bit variables of `F.expandBits q`. -/
private def encodeBits {q : ℕ} {F : CSP Rel ℕ} (σ : F.vars.toFinset → Fin q) :
    (F.expandBits q).vars.toFinset → Bool := fun x =>
  (lowBits (CSP.bitWidth q)
    (σ ⟨x.val / CSP.bitWidth q,
      List.mem_toFinset.mpr (mem_vars_expandBits_iff.mp (List.mem_toFinset.mp x.property))⟩).val
    ).getD (x.val % CSP.bitWidth q) false

/-- The natural number encoded by the `b`-bit block of variable `v` under a Boolean assignment on
the occurring bit variables of `F.expandBits q`. -/
private def blockVal {q : ℕ} {F : CSP Rel ℕ} (τ : (F.expandBits q).vars.toFinset → Bool)
    (v : ℕ) : ℕ :=
  lsbValue ((CSP.bitScope (CSP.bitWidth q) v).map fun x =>
    if h : x ∈ (F.expandBits q).vars.toFinset then τ ⟨x, h⟩ else default)

/-- Reading the bit block of an occurring variable `v` under `encodeBits σ` recovers the low-bit
representation of `σ v`. -/
private theorem map_bitScope_encodeBits {q : ℕ} {F : CSP Rel ℕ} (σ : F.vars.toFinset → Fin q)
    {v : ℕ} (hv : v ∈ F.vars.toFinset) :
    ((CSP.bitScope (CSP.bitWidth q) v).map fun x =>
      if h : x ∈ (F.expandBits q).vars.toFinset then encodeBits σ ⟨x, h⟩ else default) =
      lowBits (CSP.bitWidth q) (σ ⟨v, hv⟩).val := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  simp only [List.length_map, CSP.bitScope_length] at hj
  have hmem : v * CSP.bitWidth q + j ∈ (F.expandBits q).vars.toFinset := by
    simpa [mem_vars_expandBits_iff, Nat.mul_add_div_of_lt v hj] using hv
  have hsub : (⟨(v * CSP.bitWidth q + j) / CSP.bitWidth q,
      List.mem_toFinset.mpr (mem_vars_expandBits_iff.mp (List.mem_toFinset.mp hmem))⟩ :
      F.vars.toFinset) = ⟨v, hv⟩ := Subtype.ext (Nat.mul_add_div_of_lt v hj)
  simp only [CSP.bitScope, List.getElem_map, List.getElem_range, hmem, dite_true, encodeBits, hsub,
    Nat.mul_add_mod_of_lt hj]
  exact List.getD_eq_getElem _ false (length_lowBits _ _ ▸ hj)

/-- Evaluating `weightBoolean` on an expanded constraint under `τ` decodes each scope variable via
`blockVal τ`, returning `0` whenever any scope variable has an invalid code `≥ q`. -/
private theorem weightBoolean_eval_blockVal {R : Type*} [Zero R] {q : ℕ} (hq : 0 < q)
    (wt : Rel → List (Fin q) → R) {F : CSP Rel ℕ}
    (τ : (F.expandBits q).vars.toFinset → Bool) (c : Constraint Rel ℕ) :
    CSP.weightBoolean q wt c.rel
      ((c.scope.flatMap (CSP.bitScope (CSP.bitWidth q))).map fun x =>
        if h : x ∈ (F.expandBits q).vars.toFinset then τ ⟨x, h⟩ else default) =
      if (c.scope.map (blockVal τ)).all (decide <| · < q) then
        wt c.rel ((c.scope.map (blockVal τ)).map (CSP.toFin q hq))
      else 0 := by
  have hg : ∀ v ∈ c.scope, ((CSP.bitScope (CSP.bitWidth q) v).map fun x =>
      if h : x ∈ (F.expandBits q).vars.toFinset then τ ⟨x, h⟩ else default).length =
      CSP.bitWidth q := fun _ _ => by simp
  have hlen := List.length_flatMap_of_forall_length_eq hg
  rw [List.map_flatMap, weightBoolean]
  simp only [hq, ↓reduceDIte, hlen, Nat.mul_div_cancel _ (CSP.one_le_bitWidth q),
    Nat.mul_mod_left, beq_self_eq_true, Bool.true_and,
    CSP.decodeChunks_flatMap (CSP.bitWidth q) c.scope _ hg]
  rfl

/-- The binary-code expansion preserves the weighted partition function identically over any
semiring `R`, with invalid `b`-bit codes weighted `0` inside each constraint table. -/
theorem partitionFunction_expandBits {R : Type*} [Semiring R] {q : ℕ} [Inhabited (Fin q)]
    (wt : Rel → List (Fin q) → R) (F : CSP Rel ℕ) :
    (F.expandBits q).partitionFunction (CSP.weightBoolean q wt) = F.partitionFunction wt := by
  have hq : 0 < q := Fin.pos default
  have hblock (σ : F.vars.toFinset → Fin q) (v : F.vars.toFinset) :
      blockVal (encodeBits σ) v.val = (σ v).val := by
    rw [blockVal, map_bitScope_encodeBits σ v.property]
    exact lsbValue_lowBits ((σ v).is_lt.trans_le (CSP.le_two_pow_bitWidth q))
  rw [partitionFunction, partitionFunction, ← Finset.sum_subset (Finset.filter_subset
      (fun τ : (F.expandBits q).vars.toFinset → Bool => ∀ v : F.vars.toFinset, blockVal τ v.val < q)
      Finset.univ) fun τ _ hτ => ?_]
  · symm
    refine Finset.sum_nbij' (encodeBits (q := q) (F := F))
      (fun τ v => CSP.toFin q hq (blockVal τ v.val))
      (fun σ _ => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun v => (hblock σ v).symm ▸ (σ v).isLt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun σ _ => funext fun v => by simp [hblock])
      (fun τ hτ => funext fun x => ?_) (fun σ _ => ?_)
    · let chunk := (CSP.bitScope (CSP.bitWidth q) (x.val / CSP.bitWidth q)).map fun y =>
        if h : y ∈ (F.expandBits q).vars.toFinset then τ ⟨y, h⟩ else default
      have hclen : chunk.length = CSP.bitWidth q := by simp [chunk]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      dsimp only [encodeBits]
      rw [CSP.toFin_val_of_lt hq
        (hτ ⟨_, List.mem_toFinset.mpr
          (mem_vars_expandBits_iff.mp (List.mem_toFinset.mp x.property))⟩)]
      change (lowBits (CSP.bitWidth q) (lsbValue chunk)).getD (x.val % CSP.bitWidth q) false = τ x
      rw [show lowBits (CSP.bitWidth q) (lsbValue chunk) = chunk from
          hclen ▸ lowBits_lsbValue chunk,
        chunk.getD_eq_getElem false (hclen.symm ▸ Nat.mod_lt x.val (CSP.one_le_bitWidth q))]
      simp [chunk, CSP.bitScope, Nat.div_add_mod', List.mem_toFinset.mp x.property]
    · rw [weight, weight, show (F.expandBits q).map _ = F.map _ from List.map_map]
      refine congrArg List.prod <| List.map_congr_left fun c hc => ?_
      have hscope {v : ℕ} (hv : v ∈ c.scope) : v ∈ F.vars.toFinset :=
        List.mem_toFinset.mpr <| List.mem_flatMap.mpr ⟨c, hc, hv⟩
      dsimp only [Function.comp_def]
      rw [weightBoolean_eval_blockVal hq wt (encodeBits σ) c,
        ite_eq_left (List.all_map.trans <| List.all_eq_true.mpr fun v hv => by
          simp [hblock σ ⟨v, hscope hv⟩]),
        List.map_map]
      exact congrArg (wt c.rel) <| List.map_congr_left fun v hv => by
        simp [hscope hv, hblock σ ⟨v, hscope hv⟩]
  · obtain ⟨v, hv, hvlt⟩ : ∃ x ∈ F.vars, q ≤ blockVal τ x := by simpa using hτ
    obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hv
    refine List.prod_eq_zero <| List.mem_map.mpr ⟨⟨c.rel, _⟩, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
    rw [weightBoolean_eval_blockVal hq wt τ c]
    exact ite_eq_right fun hall =>
      Nat.not_lt_of_ge hvlt <| by
        simpa using List.all_eq_true.mp hall _ (List.mem_map.mpr ⟨v, hvc, rfl⟩)

end Cslib.Logic.PL.CSP
