/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka.Defs
import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka.Algebra
import CslibFrontier.Foundations.Data.Fin.Prefix
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Foundations.Data.List.SumIndicator
import Mathlib.FieldTheory.Finite.Basic

/-!
# Internal online-echelon functional model and ghost-basis invariants

Internal online row-echelon functional model (`EchelonState`, `reduceRowNat`, `insertRowNat`,
`accumGroupNat`, `processGroupNat`, `processLayerNat`), binary modular exponentiation
(`modPowAux`), canonical echelon invariant (`EchelonShape`), pivot-count monotonicity
(`pivotCount`), and ghost-basis invariant (`GhostBasisInv`) for
`Cslib.Algorithms.WordRAM.ROABP`.

Publicly imported by internal sibling submodules (`Compression`, `Subroutines`, `Execution`,
`PolyTime`) and kept out of `CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka`'s public
API via private imports in `SparseRazShpilka`.

## Implementation notes

* `EchelonState w` bundles the active-pivot indicator `has : Fin w → ℕ` and basis matrix
  `mat : Matrix (Fin w) (Fin w) ℕ`, replacing anonymous pairs `(has, U)`.
* `GroupedCellTerm.InBounds`, `GroupedCellTerm.Valid`, `EchelonShape`, `ReduceRowSpec`,
  `GhostBasis`, and `GhostBasisInv` are documented `Prop`-valued `structure`s so proofs access
  invariants by field name rather than positional conjunction projections.
-/

public section

namespace Cslib.Algorithms.WordRAM.ROABP.Internal

open Cslib.Algorithms.WordRAM.ROABP MvPolynomial

/-! ## Grouped cell terms and echelon state -/

/-- A state-compressed, residue-reduced sparse term within a single active-exponent group. -/
structure GroupedCellTerm where
  /-- Compressed source state index `< effWidth`. -/
  row : ℕ
  /-- Compressed target state index `< effWidth`. -/
  col : ℕ
  /-- Reduced residue coefficient `< modulus`. -/
  coeff : ℕ
  deriving DecidableEq, Repr

/-- Index bounds for a grouped cell term against effective width `w`. -/
structure GroupedCellTerm.InBounds (w : ℕ) (t : GroupedCellTerm) : Prop where
  /-- Compressed source state index lies below `w`. -/
  row_lt : t.row < w
  /-- Compressed target state index lies below `w`. -/
  col_lt : t.col < w

/-- Full validity of a grouped cell term against effective width `w` and modulus `p`. -/
structure GroupedCellTerm.Valid (w p : ℕ) (t : GroupedCellTerm) : Prop extends t.InBounds w where
  /-- Reduced residue coefficient lies below `p`. -/
  coeff_lt : t.coeff < p

/-- Compressed layer list of grouped terms by distinct active exponent. -/
@[expose] def groupedLayerTerms (p : ℕ) (states : List ℕ) (terms : List SparseNatCellTerm) :
    List (List GroupedCellTerm) :=
  (layerActiveExps terms).map fun e =>
    (terms.filter fun t => decide (t.exp = e)).map fun t =>
      { row := states.idxOf t.row, col := states.idxOf t.col, coeff := t.coeff % p }

/-- The number of exponent groups in `groupedLayerTerms` equals the number of active exponents. -/
@[simp]
theorem groupedLayerTerms_length (p : ℕ) (states : List ℕ) (terms : List SparseNatCellTerm) :
    (groupedLayerTerms p states terms).length = (layerActiveExps terms).length := by
  simp [groupedLayerTerms]

/-- Online row-echelon basis state `(has, mat)` of width `w` over `ℕ` (residues modulo `p`). -/
structure EchelonState (w : ℕ) where
  /-- Pivot presence indicator (`1` if column `c` has a pivot row, `0` otherwise). -/
  has : Fin w → ℕ
  /-- Row-echelon matrix whose active row `c` has leading `1` in column `c`. -/
  mat : Matrix (Fin w) (Fin w) ℕ

/-- Empty echelon basis with no active pivots. -/
@[expose] def EchelonState.zero (w : ℕ) : EchelonState w where
  has _ := 0
  mat := 0

@[local grind =]
private theorem echelonState_zero_has (w : ℕ) (c : Fin w) : (EchelonState.zero w).has c = 0 := rfl

/-- Initial echelon basis for `e_src`: pivot at `src` with row `e_src`. -/
@[expose] def EchelonState.init (w src : ℕ) : EchelonState w where
  has c := if c.val = src then 1 else 0
  mat := Matrix.of fun i j => if i.val = src ∧ j.val = src then 1 else 0

/-- Pivot indicator entry of `EchelonState.init`. -/
@[simp, scoped grind =]
theorem echelonState_init_has (w src : ℕ) (c : Fin w) :
    (EchelonState.init w src).has c = if c.val = src then 1 else 0 := rfl

/-- Matrix entry of `EchelonState.init`. -/
@[simp, scoped grind =]
theorem echelonState_init_mat (w src : ℕ) (i j : Fin w) :
    (EchelonState.init w src).mat i j = if i.val = src ∧ j.val = src then 1 else 0 := rfl

/-! ## Binary modular exponentiation -/

/-- Binary modular exponentiation `res * base ^ exp % p` matching the WordRAM loop. -/
@[expose] def modPowAux (p : ℕ) (base exp res : ℕ) : ℕ :=
  if exp = 0 then res
  else
    let res' := if exp &&& 1 = 1 then (res * base) % p else res
    modPowAux p ((base * base) % p) (exp >>> 1) res'
termination_by exp
decreasing_by
  simp only [Nat.shiftRight_eq_div_pow, pow_one]
  omega

private theorem modPowAux_eq {p : ℕ} (hp : 1 < p) :
    ∀ (exp base res : ℕ), res < p →
      modPowAux p base exp res = (res * base ^ exp) % p := by
  intro exp
  induction exp using Nat.strong_induction_on with
  | _ exp ih =>
    intro base res hres
    rw [modPowAux]
    by_cases h0 : exp = 0
    · subst h0
      simpa using (Nat.mod_eq_of_lt hres).symm
    · simp only [h0, ↓reduceIte]
      have hbit : exp &&& 1 = exp % 2 := Nat.and_one_is_mod exp
      have hdiv : exp >>> 1 = exp / 2 := by simp [Nat.shiftRight_eq_div_pow]
      have hres' : (if exp &&& 1 = 1 then res * base % p else res) < p := by
        split_ifs
        exacts [Nat.mod_lt _ (by omega), hres]
      change modPowAux p (base * base % p) (exp >>> 1) _ = _
      rw [ih (exp >>> 1) (by omega) _ _ hres', ← ZMod.natCast_eq_natCast_iff', hbit, hdiv]
      rcases Nat.mod_two_eq_zero_or_one exp with h | h <;>
        simp only [h, Nat.zero_ne_one, ↓reduceIte, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_pow] <;>
        · conv_rhs => rw [← Nat.div_add_mod exp 2, h, pow_add, mul_comm 2, pow_mul, sq]
          ring

theorem modPowAux_lt {p : ℕ} (hp : 1 < p) (base exp res : ℕ) (hres : res < p) :
    modPowAux p base exp res < p := by
  rw [modPowAux_eq hp exp base res hres]
  exact Nat.mod_lt _ (by omega)

private theorem zmod_mul_modPowAux_eq_one {p a : ℕ} (hprime : p.Prime)
    (ha0 : 0 < a) (hap : a < p) :
    (a : ZMod p) * ((modPowAux p a (p - 2) 1 : ℕ) : ZMod p) = 1 := by
  have : Fact p.Prime := ⟨hprime⟩
  have ha_ne : (a : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt ha0 hap
  rw [modPowAux_eq hprime.one_lt _ a 1 hprime.one_lt, one_mul, ZMod.natCast_mod, Nat.cast_pow,
    ← pow_succ', show p - 2 + 1 = p - 1 by have := hprime.two_le; omega]
  simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one (a : ZMod p) ha_ne

/-! ## Pure functional model of online-echelon sparse Raz–Shpilka -/

/-- One pivot-elimination step reducing `row` by pivot row `c` of `st`. -/
@[expose] def reduceRowStep (p : ℕ) {w : ℕ} (st : EchelonState w)
    (row : Fin w → ℕ) (c : Fin w) : Fin w → ℕ :=
  if st.has c = 1 then
    let factor := row c
    let negF := (p - factor) % p
    fun j => (row j + negF * st.mat c j) % p
  else row

/-- An inactive pivot column leaves `row` unchanged under `reduceRowStep`. -/
@[simp]
theorem reduceRowStep_of_has_ne_one {p w : ℕ} {st : EchelonState w}
    {row : Fin w → ℕ} {c : Fin w} (hc : st.has c ≠ 1) :
    reduceRowStep p st row c = row := by
  simp [reduceRowStep, hc]

/-- An active pivot column eliminates column `c` under `reduceRowStep`. -/
theorem reduceRowStep_of_has_eq_one {p w : ℕ} {st : EchelonState w}
    {row : Fin w → ℕ} {c : Fin w} (hc : st.has c = 1) (j : Fin w) :
    reduceRowStep p st row c j = (row j + (p - row c) % p * st.mat c j) % p := by
  simp [reduceRowStep, hc]

/-- Reduce a row vector against all existing pivot rows in `st` in column order. -/
@[expose] def reduceRowNat (p : ℕ) {w : ℕ} (st : EchelonState w)
    (row : Fin w → ℕ) : Fin w → ℕ :=
  (List.finRange w).foldl (reduceRowStep p st) row

/-- First nonzero coordinate of `row`, if any. -/
@[expose] def firstNonzero? (w : ℕ) (row : Fin w → ℕ) : Option (Fin w) :=
  (List.finRange w).find? fun c => decide (row c ≠ 0)

/-- Insert one row into the online row-echelon basis `st` modulo `p`. -/
@[expose] def insertRowNat (p : ℕ) {w : ℕ} (st : EchelonState w)
    (row : Fin w → ℕ) : EchelonState w :=
  let r := reduceRowNat p st row
  match firstNonzero? w r with
  | none => st
  | some piv =>
    let inv := modPowAux p (r piv) (p - 2) 1
    { has := Function.update st.has piv 1
      mat := Matrix.of fun i j => if i = piv then (r j * inv) % p else st.mat i j }

/-- When the reduced row has no nonzero entry, `insertRowNat` leaves `st` unchanged. -/
theorem insertRowNat_of_firstNonzero?_none {p w : ℕ} {st : EchelonState w} {row : Fin w → ℕ}
    (hfn : firstNonzero? w (reduceRowNat p st row) = none) :
    insertRowNat p st row = st := by
  simp [insertRowNat, hfn]

/-- Pivot indicators after `insertRowNat` inserts a new pivot at `piv`. -/
theorem insertRowNat_has_of_firstNonzero?_some {p w : ℕ} {st : EchelonState w}
    {row : Fin w → ℕ} {piv : Fin w}
    (hfn : firstNonzero? w (reduceRowNat p st row) = some piv) :
    (insertRowNat p st row).has = Function.update st.has piv 1 := by
  simp [insertRowNat, hfn]

/-- Basis matrix after `insertRowNat` inserts a new pivot at `piv`. -/
theorem insertRowNat_mat_of_firstNonzero?_some {p w : ℕ} {st : EchelonState w}
    {row : Fin w → ℕ} {piv : Fin w}
    (hfn : firstNonzero? w (reduceRowNat p st row) = some piv) :
    (insertRowNat p st row).mat = Matrix.of fun i j =>
      if i = piv then
        (reduceRowNat p st row j * modPowAux p (reduceRowNat p st row piv) (p - 2) 1) % p
      else st.mat i j := by
  simp [insertRowNat, hfn]

/-- Accumulate `W = currU * C_{r, g} (mod p)` from the grouped sparse terms of one
exponent group. -/
@[expose] def accumGroupNat (p : ℕ) {w : ℕ} (currU : Matrix (Fin w) (Fin w) ℕ)
    (terms : List GroupedCellTerm) : Matrix (Fin w) (Fin w) ℕ :=
  terms.foldl (fun W t =>
    Matrix.of fun u j =>
      if t.col = j.val then
        if hrow : t.row < w then
          (W u j + (currU u ⟨t.row, hrow⟩ * t.coeff) % p) % p
        else W u j
      else W u j) 0

/-- Insert all `w` rows of `W` into `st` in index order. -/
@[expose] def insertAllRowsNat (p : ℕ) {w : ℕ} (W : Matrix (Fin w) (Fin w) ℕ)
    (st : EchelonState w) : EchelonState w :=
  (List.finRange w).foldl (fun s u => insertRowNat p s (fun j => W u j)) st

/-- Process one exponent group of a layer: form `W` and insert all `w` rows into `nextState`. -/
@[expose] def processGroupNat (p : ℕ) {w : ℕ} (currU : Matrix (Fin w) (Fin w) ℕ)
    (nextState : EchelonState w) (terms : List GroupedCellTerm) : EchelonState w :=
  insertAllRowsNat p (accumGroupNat p currU terms) nextState

/-- Process one complete layer by folding `processGroupNat` over its exponent groups. -/
@[expose] def processLayerNat (p : ℕ) {w : ℕ} (currState : EchelonState w)
    (groups : List (List GroupedCellTerm)) : EchelonState w :=
  groups.foldl (processGroupNat p currState.mat) (EchelonState.zero w)

/-- Final online-echelon state after processing all active-state-compressed, exponent-grouped
layers of `inst`. -/
@[expose] def echelonFinalState (inst : ModSparseROABP) :
    EchelonState inst.activeStates.length :=
  let states := inst.activeStates
  (inst.layers.map (groupedLayerTerms inst.modulus states)).foldl
    (processLayerNat inst.modulus) (EchelonState.init states.length (states.idxOf inst.src))

/-! ## Echelon shape, pivot counts, and row-reduction correctness -/

section EchelonInvariants

variable {p w : ℕ}

/-- Structural echelon-basis invariant over `ZMod p` for `st : EchelonState w`. -/
structure EchelonShape (p : ℕ) {w : ℕ} (st : EchelonState w) : Prop where
  /-- Each indicator entry is `0` or `1`. -/
  has_le : ∀ c, st.has c ≤ 1
  /-- Every matrix entry is a canonical residue `< p`. -/
  mat_lt : ∀ i j, st.mat i j < p
  /-- Every active pivot row has `1` on the diagonal. -/
  diag_one : ∀ c, st.has c = 1 → st.mat c c = 1
  /-- Every active pivot row vanishes strictly left of its pivot column. -/
  lower_zero : ∀ c, st.has c = 1 → ∀ j : Fin w, j.val < c.val → st.mat c j = 0
  /-- Every inactive row is identically zero. -/
  inactive_zero : ∀ c, st.has c = 0 → ∀ j : Fin w, st.mat c j = 0

scoped grind_pattern EchelonShape.has_le => EchelonShape p st, st.has c
scoped grind_pattern EchelonShape.inactive_zero => EchelonShape p st, st.mat c j

/-- Number of active pivot rows in `has`. -/
@[expose] def pivotCount {w : ℕ} (has : Fin w → ℕ) : ℕ :=
  (Finset.univ.filter fun c : Fin w => has c = 1).card

theorem pivotCount_le (has : Fin w → ℕ) : pivotCount has ≤ w := by
  simpa only [pivotCount, Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Fin w)) (fun c => has c = 1)

scoped grind_pattern pivotCount_le => pivotCount has

theorem echelonShape_zero (hp : 0 < p) : EchelonShape p (EchelonState.zero w) where
  has_le _ := Nat.zero_le 1
  mat_lt _ _ := hp
  diag_one _ h := by grind
  lower_zero _ h := by grind
  inactive_zero _ _ _ := rfl

theorem echelonShape_init (hp1 : 1 < p) (src : ℕ) :
    EchelonShape p (EchelonState.init w src) where
  has_le _ := by grind
  mat_lt _ _ := by grind
  diag_one _ _ := by grind
  lower_zero _ _ _ _ := by grind
  inactive_zero _ _ _ := by grind

theorem reduceRowStep_lt {st : EchelonState w}
    {row : Fin w → ℕ} (hrow : ∀ j, row j < p) (c : Fin w) :
    ∀ j, reduceRowStep p st row c j < p := by
  intro j
  by_cases hc : st.has c = 1
  · rw [reduceRowStep_of_has_eq_one hc]
    exact Nat.mod_lt _ (Nat.zero_lt_of_lt (hrow c))
  · rw [reduceRowStep_of_has_ne_one hc]
    exact hrow j

/-- Postcondition for reducing `row` against the first `k` pivot columns of `st`. -/
structure ReduceRowSpec (p : ℕ) {w : ℕ} (st : EchelonState w)
    (row r : Fin w → ℕ) (k : ℕ) : Prop where
  /-- Every entry of the reduced row lies below `p`. -/
  lt : ∀ j, r j < p
  /-- Active pivot columns below `k` have been eliminated. -/
  zero_active : ∀ c : Fin w, c.val < k → st.has c = 1 → r c = 0
  /-- `row` equals `r` plus a linear combination of active pivot rows below `k`. -/
  exists_comb : ∃ lam : Fin w → ZMod p,
    (∀ c, (c.val ≥ k ∨ st.has c = 0) → lam c = 0) ∧
    ∀ j : Fin w, (row j : ZMod p) =
      (r j : ZMod p) + ∑ c : Fin w, lam c * (st.mat c j : ZMod p)

theorem reduceRowNat_spec {st : EchelonState w}
    (hsh : EchelonShape p st) {row : Fin w → ℕ} (hrow : ∀ j, row j < p) :
    ReduceRowSpec p st row (reduceRowNat p st row) w := by
  suffices h : ∀ k ≤ w,
      ReduceRowSpec p st row (((List.finRange w).take k).foldl (reduceRowStep p st) row) k by
    simpa only [reduceRowNat, List.take_of_length_le (show (List.finRange w).length ≤ w by simp)]
      using h w le_rfl
  intro k
  induction k with
  | zero =>
    exact fun _ => ⟨hrow, fun _ hc => absurd hc (Nat.not_lt_zero _), 0, fun _ _ => rfl,
      fun _ => by simp⟩
  | succ k ih =>
    intro hk
    have hklt : k < w := by omega
    obtain ⟨hr_lt, hr_zero, lam, hlam_supp, hlam_eq⟩ := ih (Nat.le_of_succ_le hk)
    let c₀ : Fin w := ⟨k, hklt⟩
    set r₀ := ((List.finRange w).take k).foldl (reduceRowStep p st) row
    rw [List.take_succ_eq_append_getElem (by simp [hklt]), List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    simp only [List.getElem_finRange, Fin.cast_mk]
    change ReduceRowSpec p st row (reduceRowStep p st r₀ c₀) (k + 1)
    by_cases hc0 : st.has c₀ = 1
    · refine ⟨reduceRowStep_lt hr_lt c₀, fun c hc hhas => ?_,
        Function.update lam c₀ (r₀ c₀ : ZMod p), fun c hc => ?_, fun j => ?_⟩
      · by_cases hcc : c = c₀
        · subst hcc
          simp only [reduceRowStep, hc0, ↓reduceIte, hsh.diag_one c₀ hc0, mul_one,
            Nat.add_mod_mod, Nat.add_sub_of_le (hr_lt c₀).le, Nat.mod_self]
        · simp [reduceRowStep, hc0, hr_zero c (by grind) hhas, hsh.lower_zero c₀ hc0 c (by grind)]
      · simp only [Function.update_apply]
        split_ifs <;> [grind; exact hlam_supp c (by grind)]
      · rw [hlam_eq j]
        conv_rhs =>
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀), Function.update_self,
            Finset.sum_congr rfl fun c hc => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]]
        conv_lhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
          hlam_supp c₀ (Or.inl le_rfl), zero_mul, zero_add]
        simp only [reduceRowStep, hc0, ↓reduceIte, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
          Nat.cast_sub (hr_lt c₀).le, ZMod.natCast_self, zero_sub]
        ring
    · simp only [reduceRowStep, hc0, ↓reduceIte]
      exact ⟨hr_lt, fun c hc hhas => hr_zero c (by grind) hhas,
        lam, fun c hc => hlam_supp c (by grind), hlam_eq⟩

private theorem firstNonzero?_eq_none_iff (r : Fin w → ℕ) :
    firstNonzero? w r = none ↔ ∀ j : Fin w, r j = 0 := by
  simp only [firstNonzero?, List.find?_eq_none, List.mem_finRange, true_implies,
    decide_eq_true_eq, not_not]

private theorem firstNonzero?_eq_some_spec {r : Fin w → ℕ} {piv : Fin w}
    (h : firstNonzero? w r = some piv) :
    r piv ≠ 0 ∧ ∀ j : Fin w, j.val < piv.val → r j = 0 := by
  obtain ⟨h1, idx, hidx, heq, hbefore⟩ := List.find?_eq_some_iff_getElem.mp h
  simp only [List.length_finRange, List.getElem_finRange, decide_eq_true_eq] at h1 hidx heq hbefore
  refine ⟨h1, fun j hj => ?_⟩
  have hval : idx = piv.val := congrArg Fin.val heq
  simpa using hbefore j.val (by omega)

private theorem echelonShape_insertPivot (hprime : p.Prime) {st : EchelonState w}
    (hsh : EchelonShape p st) {r : Fin w → ℕ} {piv : Fin w} (hr_lt : ∀ j, r j < p)
    (hrpiv_ne : r piv ≠ 0) (hr_before : ∀ j < piv, r j = 0) :
    EchelonShape p
      { has := Function.update st.has piv 1
        mat := Matrix.of fun i j =>
          if i = piv then (r j * modPowAux p (r piv) (p - 2) 1) % p else st.mat i j } := by
  have hinv_mul := zmod_mul_modPowAux_eq_one hprime (Nat.pos_of_ne_zero hrpiv_ne) (hr_lt piv)
  refine ⟨fun c => ?_, fun i j => ?_, fun c hc => ?_, fun c hc j hj => ?_, fun c hc j => ?_⟩
  · by_cases hc : c = piv <;> simp [hc, hsh.has_le c]
  · simp only [Matrix.of_apply]
    split_ifs
    exacts [Nat.mod_lt _ hprime.pos, hsh.mat_lt i j]
  · by_cases hcp : c = piv
    · subst hcp
      simp only [Matrix.of_apply, ↓reduceIte]
      simpa only [Nat.mod_mod, Nat.mod_eq_of_lt hprime.one_lt] using
        (ZMod.natCast_eq_natCast_iff' ((r c * modPowAux p (r c) (p - 2) 1) % p) 1 p).mp
          (by simpa only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one] using hinv_mul)
    · simp only [Function.update_of_ne hcp, Matrix.of_apply, hcp, ↓reduceIte] at hc ⊢
      exact hsh.diag_one c hc
  · by_cases hcp : c = piv
    · subst hcp
      simp only [Matrix.of_apply, ↓reduceIte, hr_before j hj, zero_mul, Nat.zero_mod]
    · simp only [Function.update_of_ne hcp, Matrix.of_apply, hcp, ↓reduceIte] at hc ⊢
      exact hsh.lower_zero c hc j hj
  · have hcp : c ≠ piv := by rintro rfl; simp at hc
    simp only [Function.update_of_ne hcp, Matrix.of_apply, hcp, ↓reduceIte] at hc ⊢
    exact hsh.inactive_zero c hc j

theorem echelonShape_insertRowNat (hprime : p.Prime) {st : EchelonState w}
    (hsh : EchelonShape p st) {row : Fin w → ℕ} (hrow : ∀ j, row j < p) :
    EchelonShape p (insertRowNat p st row) ∧
    pivotCount st.has ≤ pivotCount (insertRowNat p st row).has ∧
    (match firstNonzero? w (reduceRowNat p st row) with
      | none => pivotCount (insertRowNat p st row).has = pivotCount st.has
      | some _ => pivotCount (insertRowNat p st row).has = pivotCount st.has + 1) := by
  obtain ⟨hr_lt, hr_zero, _⟩ := reduceRowNat_spec hsh hrow
  set r := reduceRowNat p st row
  cases hfn : firstNonzero? w r with
  | none =>
    dsimp only [insertRowNat]
    rw [hfn]
    exact ⟨hsh, le_rfl, rfl⟩
  | some piv =>
    obtain ⟨hrpiv_ne, hr_before⟩ := firstNonzero?_eq_some_spec hfn
    have hpiv0 : st.has piv = 0 := by
      have := hsh.has_le piv
      by_contra hne
      exact hrpiv_ne (hr_zero piv piv.isLt (by omega))
    have hcnt : pivotCount (Function.update st.has piv 1) = pivotCount st.has + 1 := by
      have hmem : piv ∉ Finset.univ.filter fun c : Fin w => st.has c = 1 := by simp [hpiv0]
      rw [pivotCount,
        show (Finset.univ.filter fun c : Fin w => Function.update st.has piv 1 c = 1) =
          insert piv (Finset.univ.filter fun c : Fin w => st.has c = 1) by
        ext c
        by_cases h : c = piv <;> simp [h], Finset.card_insert_of_notMem hmem, pivotCount]
    dsimp only [insertRowNat]
    rw [hfn]
    dsimp only
    exact ⟨echelonShape_insertPivot hprime hsh hr_lt hrpiv_ne hr_before, by omega, hcnt⟩

theorem echelonShape_foldl_insertRowNat (hprime : p.Prime)
    {W : Matrix (Fin w) (Fin w) ℕ} (hW_lt : ∀ u j, W u j < p)
    (us : List (Fin w)) {st : EchelonState w} (hsh : EchelonShape p st) :
    EchelonShape p (us.foldl (fun s u => insertRowNat p s (fun j => W u j)) st) ∧
      pivotCount st.has ≤
        pivotCount (us.foldl (fun s u => insertRowNat p s (fun j => W u j)) st).has := by
  induction us generalizing st with
  | nil => exact ⟨hsh, le_rfl⟩
  | cons u us ih =>
    obtain ⟨hsh', hle', _⟩ := echelonShape_insertRowNat hprime hsh (hW_lt u)
    obtain ⟨hsh'', hle''⟩ := ih hsh'
    exact ⟨hsh'', hle'.trans hle''⟩

theorem accumGroupNat_spec (hp : 0 < p) (currU : Matrix (Fin w) (Fin w) ℕ)
    (terms : List GroupedCellTerm) (ht : ∀ t ∈ terms, t.InBounds w) :
    (∀ u j, accumGroupNat p currU terms u j < p) ∧
    ∀ u j : Fin w,
      (accumGroupNat p currU terms u j : ZMod p) =
        ∑ q : Fin w, (currU u q : ZMod p) *
          ((terms.map fun t =>
            if t.row = q.val ∧ t.col = j.val then (t.coeff : ZMod p) else 0).sum) := by
  induction terms using List.reverseRecOn with
  | nil =>
    exact ⟨fun _ _ => hp, fun _ _ => by simp [accumGroupNat]⟩
  | append_singleton terms t ih =>
    have ht_cur : t.InBounds w := ht t (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨hprev_lt, hprev_eq⟩ := ih fun x hx => ht x (List.mem_append_left _ hx)
    simp only [accumGroupNat, List.foldl_append, List.foldl_cons, List.foldl_nil, Matrix.of_apply]
    refine ⟨fun u j => ?_, fun u j => ?_⟩
    · split_ifs
      exacts [Nat.mod_lt _ hp, hprev_lt u j, hprev_lt u j]
    · simp only [ht_cur.row_lt, ↓reduceDIte]
      simp_rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, mul_add]
      rw [Finset.sum_add_distrib, ← hprev_eq u j]
      by_cases hj : t.col = j.val
      · simp only [hj, and_true, ↓reduceIte, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
        congr 1
        rw [Finset.sum_eq_single ⟨t.row, ht_cur.row_lt⟩
          (fun q _ hq => by simp [show t.row ≠ q.val from fun h => hq (Fin.ext h.symm)])
          (by simp)]
        simp
      · simp only [hj, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero]
        rfl

theorem echelonShape_processGroupNat (hprime : p.Prime)
    {currU : Matrix (Fin w) (Fin w) ℕ} {g : List GroupedCellTerm}
    (hg : ∀ t ∈ g, t.InBounds w) {st : EchelonState w} (hsh : EchelonShape p st) :
    EchelonShape p (processGroupNat p currU st g) ∧
      pivotCount st.has ≤ pivotCount (processGroupNat p currU st g).has :=
  echelonShape_foldl_insertRowNat hprime (accumGroupNat_spec hprime.pos currU g hg).1
    (List.finRange w) hsh

theorem echelonShape_foldl_processGroupNat (hprime : p.Prime)
    {currU : Matrix (Fin w) (Fin w) ℕ} {gs : List (List GroupedCellTerm)}
    (hgs : ∀ g ∈ gs, ∀ t ∈ g, t.InBounds w) {st : EchelonState w} (hsh : EchelonShape p st) :
    EchelonShape p (gs.foldl (processGroupNat p currU) st) ∧
      pivotCount st.has ≤ pivotCount (gs.foldl (processGroupNat p currU) st).has := by
  induction gs generalizing st with
  | nil => exact ⟨hsh, le_rfl⟩
  | cons g gs ih =>
    obtain ⟨hsh', hle'⟩ := echelonShape_processGroupNat hprime (hgs g List.mem_cons_self) hsh
    obtain ⟨hsh'', hle''⟩ := ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) hsh'
    exact ⟨hsh'', hle'.trans hle''⟩

end EchelonInvariants

/-! ## Ghost-basis invariant across rows, groups, and layers -/

section GhostBasisSection

variable {p n w : ℕ}

/-- Witness predicate stating that `b` is a linearly independent ghost basis supported on `S`,
contained in the span of `spanSet`, and representing `target` via the active rows of `st`. -/
structure GhostBasis {p n w : ℕ} (S : Set (Fin n)) (st : EchelonState w)
    (target : Fin w → MvPolynomial (Fin n) (ZMod p))
    (spanSet : Set (MvPolynomial (Fin n) (ZMod p)))
    (b : Fin w → MvPolynomial (Fin n) (ZMod p)) : Prop where
  /-- Every active basis element is supported on `S`. -/
  supported : ∀ c, st.has c = 1 → b c ∈ supported (ZMod p) S
  /-- Every active basis element lies in the span of `spanSet`. -/
  mem_span : ∀ c, st.has c = 1 → b c ∈ Submodule.span (ZMod p) spanSet
  /-- Active basis elements are linearly independent over `ZMod p`. -/
  linearIndependent : LinearIndependent (ZMod p) (fun c : {c : Fin w // st.has c = 1} => b c.val)
  /-- Each coordinate `target q` is reconstructed from `st.mat` and `b`. -/
  target_eq : ∀ q : Fin w,
    target q = ∑ c : Fin w, if st.has c = 1 then (st.mat c q : ZMod p) • b c else 0

/-- Combined echelon + ghost-basis invariant for a running vector `target`. -/
structure GhostBasisInv {p n w : ℕ} (S : Set (Fin n)) (st : EchelonState w)
    (target : Fin w → MvPolynomial (Fin n) (ZMod p))
    (spanSet : Set (MvPolynomial (Fin n) (ZMod p))) : Prop where
  /-- The echelon matrix `st` is in reduced pivot form. -/
  shape : EchelonShape p st
  /-- There exists a ghost basis representing `target`. -/
  exists_basis : ∃ b : Fin w → MvPolynomial (Fin n) (ZMod p), GhostBasis S st target spanSet b

private theorem insertRowNat_zero_row {st : EchelonState w} :
    insertRowNat p st (fun _ => 0) = st := by
  have hred (xs : List (Fin w)) : xs.foldl (reduceRowStep p st) (fun _ => 0) = fun _ => 0 := by
    induction xs with
    | nil => rfl
    | cons c cs ih =>
      have h0 : reduceRowStep p st (fun _ => 0) c = fun _ => 0 :=
        funext fun j => by by_cases hc : st.has c = 1 <;> simp [hc, reduceRowStep_of_has_eq_one]
      rw [List.foldl_cons, h0, ih]
  exact insertRowNat_of_firstNonzero?_none (by
    rw [reduceRowNat, hred]
    exact (firstNonzero?_eq_none_iff _).mpr fun _ => rfl)

private theorem coeff_eq_zero_of_add_smul_eq_zero [Fact p.Prime]
    {S : Set (MvPolynomial (Fin n) (ZMod p))}
    {v q : MvPolynomial (Fin n) (ZMod p)} {c : ZMod p}
    (hv : v ∈ Submodule.span (ZMod p) S) (hq : q ∉ Submodule.span (ZMod p) S)
    (h : v + c • q = 0) : c = 0 := by
  by_contra hne
  have hq_eq : q = (-c⁻¹) • v := by
    calc q = c⁻¹ • (c • q) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = (-c⁻¹) • v := by rw [eq_neg_of_add_eq_zero_right h, smul_neg, neg_smul]
  exact hq (hq_eq ▸ Submodule.smul_mem _ _ hv)

private theorem linearIndependent_insertPivot [Fact p.Prime]
    {has : Fin w → ℕ} {piv : Fin w} (hpiv0 : has piv = 0)
    {b : Fin w → MvPolynomial (Fin n) (ZMod p)}
    {spanSet : Set (MvPolynomial (Fin n) (ZMod p))}
    {qpoly : MvPolynomial (Fin n) (ZMod p)} {lam : Fin w → ZMod p} {rpiv : ZMod p}
    (hrpiv_ne : rpiv ≠ 0)
    (hb_span : ∀ c, has c = 1 → b c ∈ Submodule.span (ZMod p) spanSet)
    (hb_ind : LinearIndependent (ZMod p) (fun c : {c : Fin w // has c = 1} => b c.val))
    (hq_ind : qpoly ∉ Submodule.span (ZMod p) spanSet) :
    LinearIndependent (ZMod p)
      (fun c : {c : Fin w // Function.update has piv 1 c = 1} =>
        if c.val = piv then rpiv • qpoly else b c.val + lam c.val • qpoly) := by
  let has' := Function.update has piv 1
  rw [Fintype.linearIndependent_iff]
  intro α hα
  let pivSub : {c : Fin w // has' c = 1} := ⟨piv, by simp [has']⟩
  have hne_piv : ∀ c : {c : Fin w // has c = 1}, c.val ≠ piv :=
    fun c h => absurd (h ▸ c.property) (by omega)
  let oldToNew : {c : Fin w // has c = 1} → {c : Fin w // has' c = 1} :=
    fun c => ⟨c.val, by simp [has', hne_piv c, c.property]⟩
  have hbij : (∑ c ∈ Finset.univ.erase pivSub,
        α c • (if c.val = piv then rpiv • qpoly else b c.val + lam c.val • qpoly)) =
      ∑ c : {c : Fin w // has c = 1},
        (α (oldToNew c) • b c.val + (α (oldToNew c) * lam c.val) • qpoly) :=
    (Finset.sum_bij (fun c _ => oldToNew c)
      (fun c _ => Finset.mem_erase.mpr
        ⟨fun h => hne_piv c (congrArg Subtype.val h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Subtype.ext (congrArg (fun x : {c : Fin w // has' c = 1} => x.val) h))
      (fun c hc => ⟨⟨c.val, by
        simpa [has', show c.val ≠ piv from fun h => (Finset.mem_erase.mp hc).1 (Subtype.ext h)]
          using c.property⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      (fun c _ => by simp [oldToNew, hne_piv c, smul_add, smul_smul])).symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pivSub), hbij, Finset.sum_add_distrib,
    ← Finset.sum_smul] at hα
  have hα' : (∑ c : {c : Fin w // has c = 1}, α (oldToNew c) • b c.val) +
      (α pivSub * rpiv +
        ∑ c : {c : Fin w // has c = 1}, α (oldToNew c) * lam c.val) • qpoly = 0 := by
    simp only [pivSub, ↓reduceIte, smul_smul] at hα
    rw [add_smul, ← hα]
    abel
  have hqcoeff0 := coeff_eq_zero_of_add_smul_eq_zero
    (Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hb_span c.val c.property)) hq_ind hα'
  rw [hqcoeff0, zero_smul, add_zero] at hα'
  have hold0 : ∀ c : {c : Fin w // has c = 1}, α (oldToNew c) = 0 :=
    Fintype.linearIndependent_iff.mp hb_ind _ hα'
  have hpiv0_α : α pivSub = 0 :=
    (mul_eq_zero.mp (by simpa [hold0] using hqcoeff0)).resolve_right hrpiv_ne
  intro c
  by_cases hcp : c.val = piv
  · exact (Subtype.ext hcp : c = pivSub) ▸ hpiv0_α
  · exact (Subtype.ext rfl : c = oldToNew ⟨c.val, by simpa [has', hcp] using c.property⟩) ▸ hold0 _

private theorem sum_insertPivot_eq [Fact p.Prime]
    {st : EchelonState w} (hhas_le : ∀ c, st.has c ≤ 1)
    {piv : Fin w} (hpiv0 : st.has piv = 0)
    {b : Fin w → MvPolynomial (Fin n) (ZMod p)} {qpoly : MvPolynomial (Fin n) (ZMod p)}
    {r : Fin w → ℕ} {inv : ℕ} (hinv_mul : (r piv : ZMod p) * (inv : ZMod p) = 1)
    {lam : Fin w → ZMod p} (hlam_zero : ∀ c, st.has c = 0 → lam c = 0)
    {j : Fin w} {rowj : ZMod p}
    (hlam_eq : rowj = (r j : ZMod p) + ∑ c : Fin w, lam c * (st.mat c j : ZMod p)) :
    (∑ c : Fin w, if st.has c = 1 then (st.mat c j : ZMod p) • b c else 0) + rowj • qpoly =
      ∑ c : Fin w,
        if Function.update st.has piv 1 c = 1 then
          ((if c = piv then (r j * inv) % p else st.mat c j : ℕ) : ZMod p) •
            (if c = piv then (r piv : ZMod p) • qpoly else b c + lam c • qpoly)
        else 0 := by
  rw [hlam_eq, add_smul, Finset.sum_smul, add_left_comm, ← Finset.sum_add_distrib]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ piv), hpiv0]
  simp only [Nat.zero_ne_one, ↓reduceIte, hlam_zero piv hpiv0, zero_mul, zero_smul, add_zero,
    zero_add]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ piv)]
  congr 1
  · simp only [Function.update_self, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, smul_smul]
    congr 1
    linear_combination -(r j : ZMod p) * hinv_mul
  · refine Finset.sum_congr rfl fun c hc => ?_
    have hne : c ≠ piv := Finset.ne_of_mem_erase hc
    simp only [Function.update_of_ne hne, hne, ↓reduceIte]
    by_cases h1 : st.has c = 1
    · simp only [h1, ↓reduceIte, smul_add, smul_smul, mul_comm]
    · have := hhas_le c
      simp [h1, hlam_zero c (by omega)]

private theorem ghostBasisInv_insertRow (hprime : p.Prime) {S : Set (Fin n)}
    {st : EchelonState w}
    {target : Fin w → MvPolynomial (Fin n) (ZMod p)}
    {spanSet : Set (MvPolynomial (Fin n) (ZMod p))}
    {row : Fin w → ℕ} (hrow : ∀ j, row j < p)
    {qpoly : MvPolynomial (Fin n) (ZMod p)} (hq_supp : qpoly ∈ supported (ZMod p) S)
    (hq_ind : qpoly ∉ Submodule.span (ZMod p) spanSet)
    (hinv : GhostBasisInv S st target spanSet) :
    GhostBasisInv S (insertRowNat p st row)
      (fun j => target j + (row j : ZMod p) • qpoly)
      (insert qpoly spanSet) := by
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨hsh, b, hb⟩ := hinv
  obtain ⟨hr_lt, hr_zero, lam, hlam_supp, hlam_eq⟩ := reduceRowNat_spec hsh hrow
  have hlam_zero : ∀ c, st.has c = 0 → lam c = 0 := fun c hc => hlam_supp c (Or.inr hc)
  set r := reduceRowNat p st row
  have hsub := Submodule.span_mono (R := ZMod p) (Set.subset_insert qpoly spanSet)
  have hq_mem : qpoly ∈ Submodule.span (ZMod p) (insert qpoly spanSet) :=
    Submodule.subset_span (Set.mem_insert _ _)
  cases hfn : firstNonzero? w r with
  | none =>
    have hr0 : ∀ j, r j = 0 := (firstNonzero?_eq_none_iff r).mp hfn
    dsimp only [insertRowNat]
    rw [hfn]
    refine ⟨hsh, fun c => b c + lam c • qpoly,
      fun c hc => Subalgebra.add_mem _ (hb.supported c hc) (Subalgebra.smul_mem _ hq_supp _),
      fun c hc => Submodule.add_mem _ (hsub (hb.mem_span c hc)) (Submodule.smul_mem _ _ hq_mem),
      Fintype.linearIndependent_iff.mpr fun α hα => ?_, fun j => ?_⟩
    · have hsplit : (∑ c : {c : Fin w // st.has c = 1}, α c • b c.val) +
          (∑ c : {c : Fin w // st.has c = 1}, α c * lam c.val) • qpoly = 0 := by
        simpa only [smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul] using hα
      rw [coeff_eq_zero_of_add_smul_eq_zero (Submodule.sum_mem _ fun c _ =>
        Submodule.smul_mem _ _ (hb.mem_span c.val c.property)) hq_ind hsplit,
        zero_smul, add_zero] at hsplit
      exact Fintype.linearIndependent_iff.mp hb.linearIndependent α hsplit
    · rw [hb.target_eq j, hlam_eq j, hr0 j, Nat.cast_zero, zero_add, Finset.sum_smul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : st.has c = 1
      · simp only [hc, ↓reduceIte, smul_add, smul_smul, mul_comm]
      · simp [hc, hlam_zero c (by have := hsh.has_le c; omega)]
  | some piv =>
    obtain ⟨hrpiv_ne, hr_before⟩ := firstNonzero?_eq_some_spec hfn
    have hpiv0 : st.has piv = 0 := by_contra fun hne =>
      hrpiv_ne (hr_zero piv piv.isLt (by have := hsh.has_le piv; omega))
    have hinv_mul := zmod_mul_modPowAux_eq_one hprime (Nat.pos_of_ne_zero hrpiv_ne) (hr_lt piv)
    dsimp only [insertRowNat]
    rw [hfn]
    refine ⟨echelonShape_insertPivot hprime hsh hr_lt hrpiv_ne hr_before,
      fun c => if c = piv then (r piv : ZMod p) • qpoly else b c + lam c • qpoly,
      fun c hc => ?_, fun c hc => ?_,
      linearIndependent_insertPivot hpiv0 (left_ne_zero_of_mul_eq_one hinv_mul) hb.mem_span
        hb.linearIndependent hq_ind,
      fun j => by
        dsimp only [Matrix.of_apply]
        rw [hb.target_eq j]
        exact sum_insertPivot_eq hsh.has_le hpiv0 hinv_mul hlam_zero (hlam_eq j)⟩
    · split_ifs with hcp
      exacts [Subalgebra.smul_mem _ hq_supp _,
        Subalgebra.add_mem _ (hb.supported c (by simpa [hcp] using hc))
          (Subalgebra.smul_mem _ hq_supp _)]
    · split_ifs with hcp
      exacts [Submodule.smul_mem _ _ hq_mem,
        Submodule.add_mem _ (hsub (hb.mem_span c (by simpa [hcp] using hc)))
          (Submodule.smul_mem _ _ hq_mem)]

private theorem sum_fin_lt_succ {M : Type*} [AddCommMonoid M] {m k : ℕ} (hk : k < m)
    (f : Fin m → M) :
    (∑ i : Fin m, if i.val < k + 1 then f i else 0) =
      (∑ i : Fin m, if i.val < k then f i else 0) + f ⟨k, hk⟩ := by
  simpa only [Finset.sum_filter, and_true, ↓reduceIte] using
    Fin.sum_filter_val_lt_succ hk (fun _ => True) f

private theorem processGroupNat_spec {l : ℕ} (hprime : p.Prime)
    {S : Set (Fin n)} {v : Fin n} {curr : EchelonState w} (hsh : EchelonShape p curr)
    {qBasis : {u : Fin w // curr.has u = 1} × Fin l → MvPolynomial (Fin n) (ZMod p)}
    {qFull : Fin l → Fin w → MvPolynomial (Fin n) (ZMod p)}
    (hq_eq : ∀ (u : {u : Fin w // curr.has u = 1}) (g : Fin l), qBasis (u, g) = qFull g u.val)
    (hq_supp : ∀ g u, curr.has u = 1 → qFull g u ∈ supported (ZMod p) (insert v S))
    (hq_ind : LinearIndependent (ZMod p) qBasis)
    {g₀ : Fin l} {terms : List GroupedCellTerm} (hterms : ∀ t ∈ terms, t.InBounds w)
    {st₀ : EchelonState w}
    {baseTarget : Fin w → MvPolynomial (Fin n) (ZMod p)}
    {baseSet : Set ({u : Fin w // curr.has u = 1} × Fin l)}
    (hdisj : ∀ u : {u : Fin w // curr.has u = 1}, (u, g₀) ∉ baseSet)
    (hprev : GhostBasisInv (insert v S) st₀ baseTarget (qBasis '' baseSet)) :
    GhostBasisInv (insert v S) (processGroupNat p curr.mat st₀ terms)
      (fun j => baseTarget j +
        ∑ u : Fin w, if curr.has u = 1 then
          (accumGroupNat p curr.mat terms u j : ZMod p) • qFull g₀ u else 0)
      (qBasis '' (baseSet ∪ {pair | pair.snd = g₀})) := by
  have : Fact p.Prime := ⟨hprime⟩
  set W := accumGroupNat p curr.mat terms
  obtain ⟨hW_lt, hW_eq⟩ := accumGroupNat_spec hprime.pos curr.mat terms hterms
  let rowSet (m : ℕ) : Set ({u : Fin w // curr.has u = 1} × Fin l) :=
    baseSet ∪ {pair | pair.snd = g₀ ∧ pair.fst.val.val < m}
  let rowTarget (m : ℕ) (j : Fin w) : MvPolynomial (Fin n) (ZMod p) :=
    baseTarget j +
      ∑ u : Fin w, if u.val < m then
        (if curr.has u = 1 then (W u j : ZMod p) • qFull g₀ u else 0) else 0
  suffices hrowLoop : ∀ m ≤ w,
      GhostBasisInv (insert v S)
        (((List.finRange w).take m).foldl (fun st u => insertRowNat p st (fun j => W u j)) st₀)
        (rowTarget m) (qBasis '' rowSet m) by
    simpa only [processGroupNat, insertAllRowsNat, rowSet, rowTarget, Fin.is_lt, and_true,
      ↓reduceIte, List.take_of_length_le (show (List.finRange w).length ≤ w by simp)]
      using hrowLoop w le_rfl
  intro m
  induction m with
  | zero =>
    exact fun _ => by
      simpa only [List.take_zero, List.foldl_nil, rowSet, rowTarget, Nat.not_lt_zero, and_false,
        ↓reduceIte, Finset.sum_const_zero, add_zero, Set.ofPred_false, Set.union_empty] using hprev
  | succ m ihm =>
    intro hm
    have hmlt : m < w := by omega
    let u₀ : Fin w := ⟨m, hmlt⟩
    rw [List.take_succ_eq_append_getElem (by simp [hmlt]), List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    simp only [List.getElem_finRange, Fin.cast_mk]
    by_cases hu1 : curr.has u₀ = 1
    · let x₀ : {u : Fin w // curr.has u = 1} × Fin l := (⟨u₀, hu1⟩, g₀)
      have hx_notMem : x₀ ∉ rowSet m := fun h => h.elim (hdisj _) fun ⟨_, h2⟩ => Nat.lt_irrefl m h2
      have hset_eq : insert (qBasis x₀) (qBasis '' rowSet m) = qBasis '' rowSet (m + 1) :=
        (Set.image_insert_eq ..).symm.trans <| congrArg _ <| Set.ext fun ⟨⟨u, hu⟩, g⟩ => by
          simp only [rowSet, x₀, u₀, Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq,
            Prod.mk.injEq, Subtype.mk.injEq, Fin.ext_iff]
          grind
      have hstep := ghostBasisInv_insertRow hprime (hW_lt u₀)
        (hq_eq _ g₀ ▸ hq_supp g₀ u₀ hu1) (hq_ind.notMem_span_image hx_notMem) (ihm (by omega))
      rwa [hset_eq, show (fun j => rowTarget m j + (W u₀ j : ZMod p) • qBasis x₀) =
          rowTarget (m + 1) from funext fun j => by
          simp only [rowTarget, hq_eq, x₀, sum_fin_lt_succ hmlt, u₀, hu1, ↓reduceIte, add_assoc]]
        at hstep
    · have hu0 : curr.has u₀ = 0 := by have := hsh.has_le u₀; omega
      have hW0 : (fun j => W u₀ j) = fun _ => 0 := funext fun j =>
        Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp <| by
          rw [hW_eq u₀ j]
          exact Finset.sum_eq_zero fun q _ => by
            rw [hsh.inactive_zero u₀ hu0 q, Nat.cast_zero, zero_mul]) (hW_lt u₀ j)
      have hset_eq : rowSet (m + 1) = rowSet m := Set.ext fun ⟨⟨u, hu⟩, g⟩ => by
        have : u.val ≠ m := fun h => absurd ((Fin.ext h : u = u₀) ▸ hu) (by omega)
        simp only [rowSet, Set.mem_union, Set.mem_ofPred_eq]
        grind
      rw [hW0, insertRowNat_zero_row]
      simpa only [hset_eq, show rowTarget (m + 1) = rowTarget m from funext fun j => by
        simp only [rowTarget, sum_fin_lt_succ hmlt, u₀, hu0, zero_ne_one, ↓reduceIte, add_zero]]
        using ihm (by omega)

/-- Multivariate layer matrix reconstructed from grouped compressed terms and distinct exponents
over any commutative semiring `R`. -/
@[expose] noncomputable def groupedLayerMvMatrix (R : Type*) [CommSemiring R] (n w : ℕ) (v : Fin n)
    (exps : List ℕ) (groups : Fin exps.length → List GroupedCellTerm) :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) R) :=
  Matrix.of fun r c =>
    ∑ g : Fin exps.length,
      (((groups g).map fun t =>
        if t.row = r.val ∧ t.col = c.val then (t.coeff : R) else 0).sum •
        (X v : MvPolynomial (Fin n) R) ^ exps[g.val])

theorem processLayerNat_spec (hprime : p.Prime)
    {S : Set (Fin n)} {v : Fin n} (hv : v ∉ S)
    {curr : EchelonState w} {vec : Fin w → MvPolynomial (Fin n) (ZMod p)}
    (hinv : GhostBasisInv S curr vec Set.univ)
    (exps : List ℕ) (hexps : exps.Nodup)
    (groups : Fin exps.length → List GroupedCellTerm)
    (hgroups : ∀ g, ∀ t ∈ groups g, t.InBounds w) :
    GhostBasisInv (insert v S) (processLayerNat p curr (List.ofFn groups))
      (fun j => ∑ q : Fin w,
        vec q * groupedLayerMvMatrix (ZMod p) n w v exps groups q j) Set.univ := by
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨hsh, b, hb⟩ := hinv
  let active := {u : Fin w // curr.has u = 1}
  let qFull (g : Fin exps.length) u := b u * (X v : MvPolynomial (Fin n) (ZMod p)) ^ exps[g.val]
  let qBasis (pair : active × Fin exps.length) := qFull pair.snd pair.fst.val
  have hq_ind : LinearIndependent (ZMod p) qBasis := by
    let eAct := Fintype.equivFin active
    simpa [qBasis, qFull, Function.comp_def] using
      (linearIndependent_mul_X_pow_of_notMem hv
        (fun i => hb.supported (eAct.symm i).val (eAct.symm i).property)
        (hb.linearIndependent.comp eAct.symm eAct.symm.injective) hexps).comp
        (Equiv.prodCongr eAct (Equiv.refl _)) (Equiv.prodCongr eAct (Equiv.refl _)).injective
  have hq_supp : ∀ g u, curr.has u = 1 → qFull g u ∈ supported (ZMod p) (insert v S) :=
    fun _ u hu => Subalgebra.mul_mem _
      (MvPolynomial.supported_mono (Set.subset_insert v S) (hb.supported u hu))
      (Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.mpr (Set.mem_insert v S)) _)
  let groupSet (k : ℕ) : Set (active × Fin exps.length) := {pair | pair.snd.val < k}
  let groupTarget (k : ℕ) (j : Fin w) : MvPolynomial (Fin n) (ZMod p) :=
    ∑ g : Fin exps.length, if g.val < k then
      ∑ u : Fin w, if curr.has u = 1 then
        (accumGroupNat p curr.mat (groups g) u j : ZMod p) • qFull g u else 0 else 0
  have hgroupLoop : ∀ k ≤ exps.length,
      GhostBasisInv (insert v S)
        (((List.ofFn groups).take k).foldl (processGroupNat p curr.mat) (EchelonState.zero w))
        (groupTarget k) (qBasis '' groupSet k) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨echelonShape_zero hprime.pos, 0,
      fun _ h => by simp [EchelonState.zero] at h, fun _ h => by simp [EchelonState.zero] at h,
      Fintype.linearIndependent_iff.mpr fun _ _ c => by simpa [EchelonState.zero] using c.property,
      fun _ => by simp [groupTarget, EchelonState.zero]⟩
    | succ k ih =>
      intro hk
      have hklt : k < exps.length := by omega
      rw [List.take_succ_eq_append_getElem (by simp [hklt]), List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      simpa only [List.getElem_ofFn, active, groupTarget, sum_fin_lt_succ hklt,
          show groupSet k ∪ {p | p.snd = ⟨k, hklt⟩} = groupSet (k + 1) from Set.ext fun ⟨_, g⟩ => by
            simp only [groupSet, Set.mem_union, Set.mem_ofPred_eq, Fin.ext_iff]; omega] using
        processGroupNat_spec hprime hsh (g₀ := ⟨k, hklt⟩) (fun _ _ => rfl) hq_supp hq_ind
          (hgroups ⟨k, hklt⟩) (fun _ h => Nat.lt_irrefl k h) (ih (by omega))
  obtain ⟨hsh', b', hb'⟩ : GhostBasisInv (insert v S) (processLayerNat p curr (List.ofFn groups))
      (groupTarget exps.length) (qBasis '' groupSet exps.length) := by
    simpa only [processLayerNat, List.take_of_length_le (Nat.le_of_eq (List.length_ofFn ..))]
      using hgroupLoop exps.length le_rfl
  refine ⟨hsh', b', hb'.supported, fun _ _ => Submodule.subset_span (Set.mem_univ _),
    hb'.linearIndependent, fun j => ?_⟩
  rw [← hb'.target_eq j]
  simp only [groupTarget, Fin.is_lt, ↓reduceIte, groupedLayerMvMatrix, Matrix.of_apply, qFull]
  simp_rw [hb.target_eq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_comm.trans <| Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : curr.has u = 1
  · simp only [hu, ↓reduceIte, (accumGroupNat_spec hprime.pos _ _ (hgroups g)).2 u j,
      Finset.sum_smul, smul_eq_C_mul, map_mul]
    exact Finset.sum_congr rfl fun q _ => by ring
  · simp [hu]

theorem ghostBasisInv_init {src : ℕ} (hprime : p.Prime)
    (hsrc_lt : src < w) {S : Set (Fin n)} :
    GhostBasisInv (p := p) S (EchelonState.init w src)
      (fun j => if (⟨src, hsrc_lt⟩ : Fin w) = j then 1 else 0) Set.univ := by
  refine ⟨echelonShape_init hprime.one_lt src, fun _ => 1,
    fun _ _ => one_mem _, fun _ _ => Submodule.subset_span (Set.mem_univ _), ?_, fun j => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro α hα c
    have huniq : ∀ x : {c : Fin w // (EchelonState.init w src).has c = 1}, x = c := fun x =>
      Subtype.ext (Fin.ext (by
        have hx := x.property
        have hc := c.property
        simp only [EchelonState.init] at hx hc
        grind))
    rw [Finset.sum_eq_single c (fun x _ h => (h (huniq x)).elim)
      (fun h => (h (Finset.mem_univ c)).elim)] at hα
    simpa [smul_eq_C_mul] using hα
  · rw [Finset.sum_eq_single ⟨src, hsrc_lt⟩
      (fun c _ hc => by simp [EchelonState.init, show c.val ≠ src from fun h => hc (Fin.ext h)])
      (fun h => (h (Finset.mem_univ _)).elim)]
    by_cases hj : (⟨src, hsrc_lt⟩ : Fin w) = j <;>
      simp_all [EchelonState.init, Fin.ext_iff, eq_comm]

end GhostBasisSection

/-! ## Active-state and partition helpers -/

theorem activeStates_nodup (inst : ModSparseROABP) : inst.activeStates.Nodup :=
  List.nodup_eraseDupsBy_eq _

theorem mem_activeStates_iff (inst : ModSparseROABP) (x : ℕ) :
    x ∈ inst.activeStates ↔
      x = inst.src ∨ x = inst.snk ∨ ∃ L ∈ inst.layers, ∃ t ∈ L, x = t.row ∨ x = t.col := by
  simp only [ModSparseROABP.activeStates, List.mem_eraseDupsBy_eq, List.mem_cons,
    List.mem_flatMap, List.mem_flatten, List.not_mem_nil, or_false]
  grind

/-- Both endpoints of every sparse term in a layer belong to `inst.activeStates`. -/
theorem mem_activeStates_of_term {inst : ModSparseROABP} {L : List SparseNatCellTerm}
    (hL : L ∈ inst.layers) {t : SparseNatCellTerm} (ht : t ∈ L) :
    t.row ∈ inst.activeStates ∧ t.col ∈ inst.activeStates :=
  ⟨(mem_activeStates_iff inst t.row).mpr (Or.inr (Or.inr ⟨L, hL, t, ht, Or.inl rfl⟩)),
   (mem_activeStates_iff inst t.col).mpr (Or.inr (Or.inr ⟨L, hL, t, ht, Or.inr rfl⟩))⟩

theorem activeStates_src_lt (inst : ModSparseROABP) :
    inst.activeStates.idxOf inst.src < inst.activeStates.length :=
  List.idxOf_lt_length_of_mem ((mem_activeStates_iff inst inst.src).mpr (Or.inl rfl))

theorem activeStates_snk_lt (inst : ModSparseROABP) :
    inst.activeStates.idxOf inst.snk < inst.activeStates.length :=
  List.idxOf_lt_length_of_mem ((mem_activeStates_iff inst inst.snk).mpr (Or.inr (Or.inl rfl)))

theorem activeStates_lt_width {inst : ModSparseROABP} (hwf : inst.WellFormed) :
    ∀ x ∈ inst.activeStates, x < inst.width := by
  intro x hx
  rcases (mem_activeStates_iff inst x).mp hx with rfl | rfl | ⟨L, hL, t, ht, rfl | rfl⟩
  · exact hwf.src_lt
  · exact hwf.snk_lt
  · exact (hwf.terms_lt L hL t ht).1
  · exact (hwf.terms_lt L hL t ht).2

theorem list_sum_partition_by_key {α β M : Type*} [DecidableEq β] [AddCommMonoid M]
    (key : α → β) (f : α → M) (keys : List β) (hkeys : keys.Nodup) :
    ∀ (L : List α), (∀ a ∈ L, key a ∈ keys) →
      (L.map f).sum =
        (keys.map fun k => ((L.filter fun a => decide (key a = k)).map f).sum).sum := by
  intro L
  induction L with
  | nil => exact fun _ => by simp [List.sum_eq_zero]
  | cons a as ih =>
    intro hmem
    simp only [List.map_cons, List.sum_cons, ih fun x hx => hmem x (List.mem_cons_of_mem a hx)]
    conv_rhs =>
      rw [List.map_congr_left (g := fun k => (if k = key a then f a else 0) +
          ((as.filter fun x => decide (key x = k)).map f).sum) fun k _ => by
        by_cases hka : k = key a
        · subst hka
          simp
        · simp [hka, Ne.symm hka]]
    rw [List.sum_map_add, List.sum_map_ite_eq_of_nodup hkeys (key a) (fun _ => f a),
      ite_eq_left (hmem a List.mem_cons_self)]

theorem sum_group_lengths_eq (p : ℕ) (states : List ℕ) (L : List SparseNatCellTerm) :
    ((groupedLayerTerms p states L).map List.length).sum = L.length := by
  have hpart := list_sum_partition_by_key (fun t : SparseNatCellTerm => t.exp) (fun _ => (1 : ℕ))
    (layerActiveExps L) (List.nodup_eraseDupsBy_eq _) L
    (fun t ht => (List.mem_eraseDupsBy_eq).mpr (List.mem_map_of_mem ht))
  simpa [groupedLayerTerms, List.map_const', List.sum_replicate, Function.comp_def] using hpart.symm

end Cslib.Algorithms.WordRAM.ROABP.Internal
