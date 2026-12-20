/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Copositive
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MotzkinStraus
public import CslibFrontier.Foundations.Data.Rat.Basic
public import Mathlib.Tactic.Matrix.ListMatrix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CoNP-Completeness of Matrix Copositivity

Testing whether an encoded symmetric rational matrix `M` is *copositive*—meaning `x ⬝ᵥ M *ᵥ x ≥ 0`
for all entrywise nonnegative vectors `x`—is `coNP`-complete, and testing non-copositivity is
`NP`-complete. The completeness statements are credited to [MurtyKabadi1987] (secondary search
summaries indicate that [MurtyKabadi1987] proves hardness by reducing from subset sum rather than
`Clique`; the published text was not inspected). This library's `Clique`/Motzkin–Straus
reduction (`polyTimeReducible_Clique_NonCopositive`), the row-list representation `SymRatMatrix`,
binary encoding `encSymRatMatrix`, denominator-cleared verifier `NonCopositive.check`, and the
KKT/Cramer bounded integer witness derivation are original to this formalization.

By `Matrix.exists_nat_dotProduct_lt_zero_of_rat`, a symmetric rational matrix fails to be
copositive if and only if it admits a polynomially bit-bounded nonnegative integer vector `p` with
`p ⬝ᵥ M *ᵥ p < 0`. A polynomial-time verifier clears denominators by multiplying by the product
`D` of entry denominators and evaluates `p ⬝ᵥ M_int *ᵥ p < 0`, placing `NonCopositive` in `NP`
and `Copositive` in `coNP`. In the reverse direction, the Motzkin–Straus copositivity
characterization (`SimpleGraph.exists_nonneg_dotProduct_copositiveCliqueMatrix_lt_zero_iff`) gives
a polynomial-time many-one reduction from `Clique` to `NonCopositive`.

## Main definitions

- `Cslib.Complexity.SymRatMatrix`, `Cslib.Complexity.encSymRatMatrix`: symmetric rational square
  matrices represented by row lists and their binary encoding via `Turing.MultiTapeTM.encRat`.
- `Cslib.Complexity.Copositive`, `Cslib.Complexity.NonCopositive`: the copositivity and
  non-copositivity decision problems.
- `Cslib.Complexity.NonCopositive.check`: polynomial-time verifier relation for `NonCopositive`.
- `Cslib.Complexity.cliqueToSymRatMatrix`: polynomial-time reduction from `Clique` to
  `NonCopositive`.

## Main results

- `Cslib.Complexity.NonCopositive.mem_NP`, `Cslib.Complexity.Copositive.mem_coNP`: `NP` / `coNP`
  membership using the bounded nonnegative integer witness theorem.
- `Cslib.Complexity.polyTimeReducible_Clique_NonCopositive`: polynomial-time many-one reduction
  `Clique ≤ₚ NonCopositive`.
- `Cslib.Complexity.NonCopositive_npHard`, `Cslib.Complexity.NonCopositive_npComplete`:
  `NP`-completeness of `NonCopositive`.
- `Cslib.Complexity.Copositive_coNPHard`, `Cslib.Complexity.Copositive_coNPComplete`:
  `coNP`-completeness of `Copositive`.

## References

- [MotzkinStraus1965] T. S. Motzkin and E. G. Straus, *Maxima for graphs and a new proof of a
  theorem of Turán*, Canadian Journal of Mathematics 17, 1965, 533–540 (bibliographic metadata
  only; the published text is uninspected, and no internal theorem numbers are claimed).
- [MurtyKabadi1987] K. G. Murty and S. N. Kabadi, *Some NP-complete problems in quadratic and
  nonlinear programming*, Mathematical Programming 39(2), 1987, 117–129 (bibliographic metadata
  only; the published text is uninspected, and no internal theorem numbers are claimed).
-/

public section

namespace Cslib.Complexity

open Matrix Turing.MultiTapeTM

/-! ### Symmetric rational matrix encoding -/

/-- Binary encoding of a rational matrix row list. -/
abbrev encRatMatrixRows : List (List ℚ) ↪ List Bool :=
  encList (encList encRat)

/-- A square symmetric rational matrix represented by its list of rows. -/
structure SymRatMatrix where
  /-- The rows of the matrix. -/
  rows : List (List ℚ)
  /-- Every row has length equal to the number of rows. -/
  square : ∀ r ∈ rows, r.length = rows.length
  /-- Symmetry of entries under index transposition. -/
  symm : ∀ i j, (rows.getD i []).getD j 0 = (rows.getD j []).getD i 0

@[ext]
theorem SymRatMatrix.ext {M₁ M₂ : SymRatMatrix} (h : M₁.rows = M₂.rows) : M₁ = M₂ := by
  rcases M₁, M₂ with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
  simpa using h

/-- Binary encoding of symmetric rational matrices via their row lists. -/
@[expose] def encSymRatMatrix : SymRatMatrix ↪ List Bool where
  toFun M := encRatMatrixRows M.rows
  inj' _ _ h := SymRatMatrix.ext (encRatMatrixRows.injective h)

/-- Binary encoding of `(M, p)` pairs for `NonCopositive` verification. -/
abbrev encSymRatMatrixWitness : SymRatMatrix × List ℕ ↪ List Bool :=
  encProd encSymRatMatrix (encList encNat)

/-- Interpret a `SymRatMatrix` as an `n × n` `Matrix` over `ℚ`, where `n = M.rows.length`. -/
@[expose] def SymRatMatrix.toMatrix (M : SymRatMatrix) :
    Matrix (Fin M.rows.length) (Fin M.rows.length) ℚ :=
  Matrix.of fun i j => (M.rows.getD i []).getD j 0

theorem SymRatMatrix.isSymm_toMatrix (M : SymRatMatrix) : M.toMatrix.IsSymm := by
  ext i j
  exact M.symm j i

/-- The language of symmetric rational matrices that are copositive. -/
@[expose] def Copositive : Set SymRatMatrix :=
  {M | M.toMatrix.IsCopositive}

/-- The language of symmetric rational matrices that are not copositive. -/
@[expose] def NonCopositive : Set SymRatMatrix :=
  {M | ¬ M.toMatrix.IsCopositive}

theorem mem_Copositive_iff {M : SymRatMatrix} : M ∈ Copositive ↔ M.toMatrix.IsCopositive :=
  Iff.rfl

theorem mem_NonCopositive_iff {M : SymRatMatrix} : M ∈ NonCopositive ↔ ¬ M.toMatrix.IsCopositive :=
  Iff.rfl

theorem NonCopositive_eq_compl : NonCopositive = Copositiveᶜ := rfl

theorem Copositive_eq_compl : Copositive = NonCopositiveᶜ :=
  Set.ext fun _ => not_not.symm

/-- Copositivity of a `SymRatMatrix` over `ℚ` coincides with copositivity over `ℝ`. -/
theorem mem_Copositive_iff_real {M : SymRatMatrix} :
    M ∈ Copositive ↔ (M.toMatrix.map (Rat.cast : ℚ → ℝ)).IsCopositive :=
  Matrix.isCopositive_rat_iff_map_real M.isSymm_toMatrix

/-! ### NP verifier for non-copositivity -/

/-- Common denominator for all entries of a rational matrix `M`: the product of its denominators. -/
@[expose] def SymRatMatrix.commonDenom (M : SymRatMatrix) : ℤ :=
  (M.rows.flatten.map fun q : ℚ => (q.den : ℤ)).prod

/-- Integerized matrix obtained by multiplying each entry of `M` by `M.commonDenom`. -/
@[expose] def SymRatMatrix.intRows (M : SymRatMatrix) : List (List ℤ) :=
  let D := M.commonDenom
  M.rows.map fun r => r.map fun q => q.num * (D / (q.den : ℤ))

/-- Polynomial-time verifier relation for `NonCopositive`: `p` has length `M.rows.length` and
`p ⬝ᵥ M.intRows *ᵥ p < 0`. -/
@[expose] def NonCopositive.check (M : SymRatMatrix) (p : List ℕ) : Bool :=
  let M_int := M.intRows
  let p_int : List ℤ := p.map Nat.cast
  let quad : ℤ :=
    Mathlib.Tactic.Matrix.ListMatrix.dotProduct M.rows.length p_int
      (M_int.map fun row =>
        Mathlib.Tactic.Matrix.ListMatrix.dotProduct M.rows.length row p_int)
  decide (p.length = M.rows.length) && decide (quad < 0)

private def SymRatMatrix.commonDenomNat (M : SymRatMatrix) : ℕ :=
  (M.rows.flatten.map fun q : ℚ => q.den).prod

private theorem SymRatMatrix.commonDenomNat_pos (M : SymRatMatrix) : 0 < M.commonDenomNat :=
  List.prod_pos fun _ h => (List.mem_map.1 h).elim fun q hq => hq.2 ▸ q.pos

private theorem SymRatMatrix.commonDenom_eq_nat (M : SymRatMatrix) :
    M.commonDenom = (M.commonDenomNat : ℤ) := by
  simpa only [SymRatMatrix.commonDenom, SymRatMatrix.commonDenomNat, List.map_map,
    Function.comp_def] using (Nat.cast_list_prod (R := ℤ) (M.rows.flatten.map Rat.den)).symm

private theorem SymRatMatrix.toMatrix_eq_getElem (M : SymRatMatrix) (i j : Fin M.rows.length) :
    M.toMatrix i j =
      M.rows[i.val][j.val]'(by rw [M.square _ (List.getElem_mem i.isLt)]; exact j.isLt) := by
  simp [SymRatMatrix.toMatrix, M.square _ (List.getElem_mem i.isLt)]

private theorem SymRatMatrix.den_dvd_commonDenomNat (M : SymRatMatrix)
    {i j : Fin M.rows.length} :
    (M.toMatrix i j).den ∣ M.commonDenomNat := by
  rw [M.toMatrix_eq_getElem i j]
  exact List.dvd_prod (List.mem_map.2 ⟨_, List.mem_flatten.2
    ⟨_, List.getElem_mem i.isLt, List.getElem_mem _⟩, rfl⟩)

private noncomputable def SymRatMatrix.intMatrix (M : SymRatMatrix) :
    Matrix (Fin M.rows.length) (Fin M.rows.length) ℤ :=
  Matrix.of fun i j => (M.intRows.getD i []).getD j 0

private theorem SymRatMatrix.intMatrix_eq (M : SymRatMatrix) (i j : Fin M.rows.length) :
    M.intMatrix i j =
      (M.toMatrix i j).num * ((M.commonDenomNat / (M.toMatrix i j).den : ℕ) : ℤ) := by
  have hj := M.square _ (List.getElem_mem i.isLt)
  simp [SymRatMatrix.intMatrix, SymRatMatrix.intRows, hj, ← M.toMatrix_eq_getElem i j,
    M.commonDenom_eq_nat, Int.natCast_ediv]

private theorem SymRatMatrix.intMatrix_mul_eq (M : SymRatMatrix)
    (i j : Fin M.rows.length) :
    (M.commonDenomNat : ℚ) * M.toMatrix i j = (M.intMatrix i j : ℚ) :=
  M.intMatrix_eq i j ▸ Rat.clearDenom_entry M.den_dvd_commonDenomNat

private theorem SymRatMatrix.dotProduct_check_eq (M : SymRatMatrix) {p : List ℕ}
    (hlen : p.length = M.rows.length) :
    let pFin : Fin M.rows.length → ℕ := fun i => p.getD i.val 0
    Mathlib.Tactic.Matrix.ListMatrix.dotProduct M.rows.length (p.map Nat.cast)
        (M.intRows.map fun row =>
          Mathlib.Tactic.Matrix.ListMatrix.dotProduct M.rows.length row (p.map Nat.cast)) =
      (fun i => (pFin i : ℤ)) ⬝ᵥ (M.intMatrix *ᵥ fun i => (pFin i : ℤ)) := by
  simp only [Mathlib.Tactic.Matrix.ListMatrix.dotProduct_eq,
    Mathlib.Tactic.Matrix.ofList_apply, dotProduct, Matrix.mulVec,
    SymRatMatrix.intMatrix, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·)
    (by simp [List.getD_eq_getElem?_getD, hlen]) ?_
  rw [List.getD_eq_getElem _ _ (by simp [SymRatMatrix.intRows]), List.getElem_map]
  refine Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·)
    (by simp [SymRatMatrix.intRows])
    (by simp [List.getD_eq_getElem?_getD, hlen])

private theorem SymRatMatrix.dotProduct_scale (M : SymRatMatrix) (pFin : Fin M.rows.length → ℕ) :
    (M.commonDenomNat : ℚ) *
        ((fun i => (pFin i : ℚ)) ⬝ᵥ (M.toMatrix *ᵥ fun i => (pFin i : ℚ))) =
      (((fun i => (pFin i : ℤ)) ⬝ᵥ (M.intMatrix *ᵥ fun i => (pFin i : ℤ)) : ℤ) : ℚ) := by
  rw [Matrix.dotProduct_scale_of_eq (M₂ := M.intMatrix.map (Int.cast : ℤ → ℚ))
    (fun i j => by simpa only [Matrix.map_apply] using M.intMatrix_mul_eq i j),
    Matrix.intCast_dotProduct_mulVec_nat]

private theorem NonCopositive.sound_of_check {M : SymRatMatrix} {p : List ℕ}
    (hc : NonCopositive.check M p = true) : M ∈ NonCopositive := by
  simp only [NonCopositive.check, Bool.and_eq_true, decide_eq_true_eq] at hc
  rw [SymRatMatrix.dotProduct_check_eq M hc.1] at hc
  intro hcop
  have hnonneg := mul_nonneg (Nat.cast_nonneg M.commonDenomNat)
    (hcop (fun i => (p.getD i.val 0 : ℚ)) fun _ => Nat.cast_nonneg _)
  rw [M.dotProduct_scale] at hnonneg
  exact not_lt_of_ge hnonneg (Int.cast_lt_zero.2 hc.2)

private theorem list_prod_le_two_pow_sum {α : Type*} (l : List α) (f w : α → ℕ)
    (hf : ∀ a ∈ l, f a ≤ 2 ^ w a) : (l.map f).prod ≤ 2 ^ (l.map w).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (hf a List.mem_cons_self) (ih fun x hx => hf x (List.mem_cons_of_mem a hx))

private theorem sum_encRat_flatten_le_rows (rows : List (List ℚ)) :
    (rows.flatten.map fun q => (encRat q).length).sum ≤ (encList (encList encRat) rows).length := by
  refine le_trans ?_ (sum_length_le_length_encList (encList encRat) rows)
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (sum_length_le_length_encList encRat r) ih

private theorem NonCopositive.complete_of_mem {M : SymRatMatrix} (hM : M ∈ NonCopositive) :
    ∃ p : List ℕ,
      NonCopositive.check M p = true ∧
        (encList encNat p).length ≤
          ((Polynomial.X * (16 * (Polynomial.X + 1) ^ 2 + 3)).eval (encSymRatMatrix M).length) := by
  set L := (encSymRatMatrix M).length
  set n := M.rows.length
  have hn_le_L : n ≤ L :=
    SizedListEncoding.length_le (encA := encList encRat) (encL := encList (encList encRat)) M.rows
  have hden_le : M.commonDenomNat ≤ 2 ^ L :=
    (list_prod_le_two_pow_sum M.rows.flatten Rat.den (fun q => (encRat q).length) fun q _ =>
      ((Nat.lt_size_self q.den).le.trans_eq (by simp [encNat_apply, Nat.size_eq_bits_len])).trans
        (Nat.pow_le_pow_right (by omega) (length_encRat_den_le q))).trans
      (Nat.pow_le_pow_right (by omega) (sum_encRat_flatten_le_rows M.rows))
  have hB : ∀ i j : Fin n, |M.intMatrix i j| ≤ ((2 ^ (2 * L) : ℕ) : ℤ) := fun i j => by
    have hq_enc : (encRat (M.toMatrix i j)).length ≤ L := M.toMatrix_eq_getElem i j ▸
      (SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat) _ _
        (List.getElem_mem _)).trans
        (SizedListEncoding.length_elem_le (encA := encList encRat)
          (encL := encList (encList encRat)) M.rows _ (List.getElem_mem i.isLt))
    have hnum_le : (M.toMatrix i j).num.natAbs ≤ 2 ^ L := (Nat.lt_size_self _).le.trans
      (Nat.pow_le_pow_right (by omega) <| by
        linarith [length_encRat_num_le (M.toMatrix i j), length_encIntBin (M.toMatrix i j).num])
    rw [M.intMatrix_eq i j, abs_mul, abs_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_natAbs,
      ← Int.natCast_mul]
    exact Int.ofNat_le.2 ((Nat.mul_le_mul hnum_le ((Nat.div_le_self _ _).trans hden_le)).trans_eq
      (by rw [← pow_add, two_mul]))
  obtain ⟨pFin, hpFin_le, hpFin_neg⟩ :=
    Matrix.exists_nat_dotProduct_lt_zero_of_rat M.commonDenomNat_pos M.isSymm_toMatrix
      M.intMatrix_mul_eq hB hM
  refine ⟨List.ofFn pFin, ?_, ?_⟩
  · simp only [NonCopositive.check, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn,
      SymRatMatrix.dotProduct_check_eq M List.length_ofFn, true_and]
    rw [show (fun i : Fin M.rows.length => ((List.ofFn pFin).getD i.val 0 : ℤ)) =
          fun i => (pFin i : ℤ) from funext fun i => by simp,
      ← Int.cast_lt (R := ℚ), Int.cast_zero, ← M.dotProduct_scale pFin]
    exact mul_neg_of_pos_of_neg (Nat.cast_pos.2 M.commonDenomNat_pos) hpFin_neg
  · have hn2 : n ≤ 2 ^ L := hn_le_L.trans Nat.lt_two_pow_self.le
    have hle1 : n.factorial ≤ 2 ^ (L ^ 2) := (Nat.factorial_le_pow n).trans <|
      (Nat.pow_le_pow_left hn2 n).trans <| (pow_mul 2 L n).symm.trans_le <|
        Nat.pow_le_pow_right (by omega) (by nlinarith)
    have hbase : n * (2 ^ (2 * L)) ^ 2 + 1 ≤ 2 ^ (5 * L + 1) := by
      have : n * (2 ^ (2 * L)) ^ 2 ≤ 2 ^ (5 * L) := (Nat.mul_le_mul_right _ hn2).trans_eq
        (by rw [← pow_mul, ← pow_add, show L + 2 * L * 2 = 5 * L by ring])
      linarith [Nat.one_le_two_pow (n := 5 * L), pow_succ 2 (5 * L)]
    have hle2 : (n * (max (2 ^ (2 * L)) 1) ^ 2 + 1) ^ n ≤ 2 ^ (6 * L ^ 2 + L) := by
      rw [max_eq_left Nat.one_le_two_pow]
      exact (Nat.pow_le_pow_left hbase n).trans <| (pow_mul 2 _ n).symm.trans_le <|
        Nat.pow_le_pow_right (by omega) (by nlinarith)
    have hpow_elem : ∀ a ∈ List.ofFn pFin, (encNat a).length ≤ 8 * (L + 1) ^ 2 + 1 := fun _ ha => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
      simp only [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
      exact ((Fintype.card_fin _ ▸ hpFin_le i).trans (Nat.mul_le_mul hle1 hle2)).trans_lt <|
        (pow_add 2 _ _).symm.trans_lt (Nat.pow_lt_pow_right (by omega) (by nlinarith))
    refine (length_encList_le encNat (List.ofFn pFin) hpow_elem).trans ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_one, List.length_ofFn]
    exact (Nat.mul_le_mul_right _ hn_le_L).trans_eq' (by ring)

theorem NonCopositive.exists_check_eq_true_iff (M : SymRatMatrix) :
    (∃ p : List ℕ, NonCopositive.check M p = true) ↔ M ∈ NonCopositive :=
  ⟨fun ⟨_, hp⟩ => NonCopositive.sound_of_check hp, fun hM =>
    let ⟨p, hp, _⟩ := NonCopositive.complete_of_mem hM; ⟨p, hp⟩⟩

@[local fun_prop]
private theorem computableInPolyTime_rows :
    ComputableInPolyTime SymRatMatrix.rows encSymRatMatrix encRatMatrixRows :=
  ComputableInPolyTime.of_eq (f := SymRatMatrix.rows)
    (encIn := encSymRatMatrix) (encOut := encRatMatrixRows) fun _ => rfl

@[local fun_prop]
private theorem computableInPolyTime_commonDenom :
    ComputableInPolyTime SymRatMatrix.commonDenom encSymRatMatrix encIntBin := by
  unfold SymRatMatrix.commonDenom
  simp only [List.flatten_eq_flatMap]
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_intRows :
    ComputableInPolyTime SymRatMatrix.intRows encSymRatMatrix (encList (encList encIntBin)) := by
  fun_prop [SymRatMatrix.intRows]

theorem NonCopositive.computableInPolyTime_check :
    ComputableInPolyTime (fun x : SymRatMatrix × List ℕ => NonCopositive.check x.1 x.2)
      encSymRatMatrixWitness encBool := by
  fun_prop [NonCopositive.check]

theorem NonCopositive.mem_NP : NonCopositive ∈ NP encSymRatMatrix :=
  Set.ext (a := {M | ∃ p, NonCopositive.check M p = true}) NonCopositive.exists_check_eq_true_iff ▸
    mem_NP_of_witness (Decoder.list Decoder.nat) NonCopositive.computableInPolyTime_check
      (fun _ _ => Iff.rfl)
      (fun _ _ h => NonCopositive.complete_of_mem (NonCopositive.sound_of_check h))

theorem Copositive.mem_coNP : Copositive ∈ coNP encSymRatMatrix :=
  NonCopositive.mem_NP

/-! ### Reduction from `Clique` to `NonCopositive` -/

/-- Entry `(u, v)` of the reduction matrix for `(G, k)`. -/
@[expose] def cliqueEntry (G : Graph) (k u v : ℕ) : ℚ :=
  if u = v then (((k : ℤ) - 2 : ℤ) : ℚ)
  else if G.adjBool u v then (-1 : ℚ)
  else (((k : ℤ) - 2 : ℤ) : ℚ)

/-- Row list produced by the reduction from a `Clique` instance `(G, k)` to a symmetric rational
matrix. For `k ≥ 2` on a graph with nonempty vertex list, this is the Motzkin–Straus matrix
`(k - 2) J - (k - 1) A_G`. -/
@[expose] def cliqueToRows (gk : CliqueInstance) : List (List ℚ) :=
  let ⟨G, k⟩ := gk
  if k = 0 then [[(-1 : ℚ)]]
  else if G.distinctVertices.isEmpty then [[(1 : ℚ)]]
  else if k = 1 then [[(-1 : ℚ)]]
  else
    G.distinctVertices.map fun u =>
      G.distinctVertices.map fun v => cliqueEntry G k u v

private theorem graph_adjBool_comm (G : Graph) (u v : ℕ) :
    G.adjBool u v = G.adjBool v u := by
  rw [Bool.eq_iff_iff, G.adjBool_eq_true_iff, G.adjBool_eq_true_iff, G.toSimpleGraph.adj_comm]

private theorem cliqueToRows_square (gk : CliqueInstance) :
    ∀ r ∈ cliqueToRows gk, r.length = (cliqueToRows gk).length := by
  rcases gk with ⟨G, k⟩
  dsimp only [cliqueToRows]
  split_ifs <;> simp

private theorem cliqueToRows_symm (gk : CliqueInstance) :
    ∀ i j, ((cliqueToRows gk).getD i []).getD j 0 =
      ((cliqueToRows gk).getD j []).getD i 0 := fun i j => by
  rcases gk with ⟨G, k⟩
  dsimp only [cliqueToRows]
  split_ifs
  any_goals solve | (rcases i with _ | i <;> rcases j with _ | j <;> simp)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases hi : G.distinctVertices[i]? with _ | u <;>
    rcases hj : G.distinctVertices[j]? with _ | v <;>
    simp only [hi, hj, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
      List.getElem?_nil, List.getElem?_map, cliqueEntry]
  split_ifs <;> grind [graph_adjBool_comm]

/-- Polynomial-time many-one reduction mapping a `Clique` instance `(G, k)` to a symmetric
rational matrix `M` such that `(G, k) ∈ Clique ↔ M ∈ NonCopositive`. -/
def cliqueToSymRatMatrix (gk : CliqueInstance) : SymRatMatrix where
  rows := cliqueToRows gk
  square := cliqueToRows_square gk
  symm := cliqueToRows_symm gk

@[simp]
theorem cliqueToSymRatMatrix_rows (gk : CliqueInstance) :
    (cliqueToSymRatMatrix gk).rows = cliqueToRows gk := by
  dsimp only [cliqueToSymRatMatrix]

private theorem mem_nonCopositive_of_rows_neg_one {M : SymRatMatrix} (hM : M.rows = [[-1]]) :
    M ∈ NonCopositive := by
  rcases M with ⟨rows, _, _⟩
  subst hM
  intro hcop
  have h := hcop (fun _ => 1) fun _ => zero_le_one
  norm_num [SymRatMatrix.toMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_one] at h

private theorem mem_copositive_of_rows_one {M : SymRatMatrix} (hM : M.rows = [[1]]) :
    M ∈ Copositive := by
  rcases M with ⟨rows, _, _⟩
  subst hM
  intro x hx
  simpa [SymRatMatrix.toMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_one] using
    mul_nonneg (hx ⟨0, Nat.zero_lt_one⟩) (hx ⟨0, Nat.zero_lt_one⟩)

private theorem cliqueToSymRatMatrix_mem_iff_two_le {G : Graph} {k : ℕ}
    (hk2 : 2 ≤ k) (hemp : G.distinctVertices.isEmpty = false) :
    (⟨G, k⟩ : CliqueInstance) ∈ Clique ↔ cliqueToSymRatMatrix ⟨G, k⟩ ∈ NonCopositive := by
  have _ : Nonempty {v // v ∈ G.vertices} :=
    ⟨G.vertexEquiv ⟨0, List.length_pos_of_ne_nil (by simp_all)⟩⟩
  have hrows_eq : (cliqueToSymRatMatrix ⟨G, k⟩).rows =
      G.distinctVertices.map fun u => G.distinctVertices.map fun v => cliqueEntry G k u v := by
    simp [cliqueToRows, show k ≠ 0 by omega, hemp, show k ≠ 1 by omega]
  have hlen : (cliqueToSymRatMatrix ⟨G, k⟩).rows.length = G.distinctVertices.length := by
    rw [hrows_eq, List.length_map]
  let e := (finCongr hlen).trans G.vertexEquiv
  have hsub : (cliqueToSymRatMatrix ⟨G, k⟩).toMatrix =
      ((G.induced.copositiveCliqueMatrix k).map (Int.cast : ℤ → ℚ)).submatrix e e := by
    ext i j
    have hlt (idx : Fin (cliqueToSymRatMatrix ⟨G, k⟩).rows.length) :
        idx.val < G.distinctVertices.length := hlen ▸ idx.isLt
    have hve (idx : Fin _) : (e idx : ℕ) = G.distinctVertices[idx.val]'(hlt idx) := by
      simp [e, Graph.vertexEquiv_apply, List.getElem?_eq_getElem (hlt idx)]
    simp only [SymRatMatrix.toMatrix, Matrix.of_apply, Matrix.submatrix_apply, Matrix.map_apply,
      SimpleGraph.copositiveCliqueMatrix_apply, hrows_eq, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem (hlt i), List.getElem?_eq_getElem (hlt j),
      Option.map_some, Option.getD_some, Graph.induced_adj, cliqueEntry, ← hve,
      Graph.adjBool_eq_true_iff]
    split_ifs <;> simp_all
  rw [← Graph.le_cliqueNum_iff, Graph.cliqueNum,
    ← SimpleGraph.exists_nonneg_dotProduct_copositiveCliqueMatrix_lt_zero_iff (K := ℚ)
      G.induced hk2,
    mem_NonCopositive_iff, hsub, Matrix.IsCopositive.submatrix_equiv_iff, Matrix.IsCopositive]
  push Not
  rfl

theorem cliqueToSymRatMatrix_mem_iff (gk : CliqueInstance) :
    gk ∈ Clique ↔ cliqueToSymRatMatrix gk ∈ NonCopositive := by
  rcases gk with ⟨G, k⟩
  by_cases hk0 : k = 0
  · subst hk0
    exact iff_of_true (Graph.le_cliqueNum_iff.1 (Nat.zero_le _))
      (mem_nonCopositive_of_rows_neg_one (by simp [cliqueToRows]))
  · cases hemp : G.distinctVertices.isEmpty
    · by_cases hk1 : k = 1
      · subst hk1
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil G.distinctVertices (by simp_all)
        exact iff_of_true ⟨{⟨v, Graph.mem_distinctVertices.1 hv⟩}, by simp⟩
          (mem_nonCopositive_of_rows_neg_one (by simp [cliqueToRows, hk0, hemp]))
      · exact cliqueToSymRatMatrix_mem_iff_two_le (by omega) hemp
    · exact iff_of_false (fun h => by
          have := G.length_distinctVertices.symm ▸ Graph.le_card_of_mem_Clique h
          simp [List.isEmpty_iff.1 hemp, hk0] at this)
        (fun h => h (mem_copositive_of_rows_one (by simp [cliqueToRows, hk0, hemp])))

private theorem computableInPolyTime_toRows :
    ComputableInPolyTime cliqueToRows encCliqueInstance encRatMatrixRows := by
  fun_prop [cliqueEntry, cliqueToRows]

theorem computableInPolyTime_cliqueToSymRatMatrix :
    ComputableInPolyTime cliqueToSymRatMatrix encCliqueInstance encSymRatMatrix :=
  computableInPolyTime_toRows.of_enc_eq fun _ => rfl

/-- Polynomial-time many-one reduction from `Clique` to `NonCopositive`. -/
theorem polyTimeReducible_Clique_NonCopositive :
    PolyTimeReducible encCliqueInstance encSymRatMatrix Clique NonCopositive :=
  ⟨cliqueToSymRatMatrix, computableInPolyTime_cliqueToSymRatMatrix, cliqueToSymRatMatrix_mem_iff⟩

/-- `NonCopositive` is `NP`-hard (proved here via `Clique` and Motzkin–Straus; [MurtyKabadi1987]
establishes completeness in the literature, reported via subset sum). -/
theorem NonCopositive_npHard : NPHard encSymRatMatrix NonCopositive :=
  HardUnder.trans (fun _ _ h₁ h₂ => h₁.trans h₂) Clique_npHard
    polyTimeReducible_Clique_NonCopositive

/-- `NonCopositive` is `NP`-complete (completeness statement credited to [MurtyKabadi1987];
library proof combines bounded integer witness verification with `Clique`/Motzkin–Straus). -/
theorem NonCopositive_npComplete : NPComplete encSymRatMatrix NonCopositive :=
  ⟨NonCopositive.mem_NP, NonCopositive_npHard⟩

/-- `Copositive` is `coNP`-hard (proved here via `Clique` and Motzkin–Straus). -/
theorem Copositive_coNPHard : coNPHard encSymRatMatrix Copositive := by
  rw [coNPHard, Copositive_eq_compl]
  exact HardUnder.compl (fun _ _ h => h.compl) (fun _ _ h => h) NonCopositive_npHard

/-- `Copositive` is `coNP`-complete (completeness statement credited to [MurtyKabadi1987];
library proof uses `NonCopositive` membership and the `Clique`/Motzkin–Straus reduction). -/
theorem Copositive_coNPComplete : coNPComplete encSymRatMatrix Copositive :=
  ⟨Copositive.mem_coNP, Copositive_coNPHard⟩

end Cslib.Complexity
