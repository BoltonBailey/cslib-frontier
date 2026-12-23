/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RawEntry
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryWords
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.GraphJacobian
public import CslibFrontier.Computability.Circuit.Arithmetic.Power
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryCircuit
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Raw torus words for the geometric entry circuit

The canonical input builder stores each torus point followed by that axis's
powering digits, with the source basis value at the end. The raw check makes
this layout agree with the field circuit and rejects entries outside the box.

## Main results

* `rawTorusEntryOfIndices_box` characterizes the support test for the canonical query.
* `exists_raw_graph_torus_entry_code` gives bounded code shared by all the graph queries.
* `rawTorusEntryChoicesEquiv` identifies accepting bit strings with binary entry choices.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Cslib.ForMathlib.FiniteField.Laurent

open CartierRow Cslib.BitString

variable {p b : ℕ}

/-- The `ZMod.val` values of the coordinates in the given basis, in basis order. -/
@[expose] noncomputable def torusCoordinates {E : Type*} [AddCommMonoid E]
    [Module (ZMod p) E]
    (V : Module.Basis (Fin b) (ZMod p) E) (z : E) : List ℕ :=
  List.ofFn fun i => (V.equivFun z i).val

variable [Fact p.Prime]

private theorem rawTorusAxisInputs_canonical {E : Type*} [Field E] [Algebra (ZMod p) E]
    (V : Module.Basis (Fin b) (ZMod p) E) {w : ℕ} (row : EntryCoordinateQuery) (z : E)
    (bits : BitString w) (h : row.checkedPower = some (equivFin _ bits).val) :
    rawTorusAxisInputs w (torusCoordinates V 1) ⟨row, torusCoordinates V z⟩ =
      (List.ofFn fun i : Fin (w + 1) => torusCoordinates V
        (Fin.cases z (fun a => bitVal E (bits a)) i)).flatten := by
  have hz : List.replicate (torusCoordinates V 1).length 0 = torusCoordinates V (0 : E) := by
    simp [torusCoordinates, List.ofFn_const]
  have hd : ((List.range w).map fun j =>
      if (equivFin _ bits).val.testBit j then torusCoordinates V 1
        else torusCoordinates V 0) =
      List.ofFn (fun j : Fin w => torusCoordinates V (bitVal E (bits j))) := by
    apply List.ext_getElem (by simp)
    intro j hj hj'
    have hjw : j < w := by simpa using hj'
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [testBit_equivFin bits ⟨j, hjw⟩]
    cases bits ⟨j, hjw⟩ <;> rfl
  simp only [rawTorusAxisInputs, h, Option.getD_some, hz, hd,
    List.ofFn_succ, Fin.cases_zero, Fin.cases_succ, List.flatten_cons]

private theorem rawTorusAxisValid_canonical {E : Type*} [Field E] [Algebra (ZMod p) E]
    (V : Module.Basis (Fin b) (ZMod p) E) {w : ℕ} (row : EntryCoordinateQuery) (z : Eˣ) :
    rawTorusAxisValid p b w ⟨row, torusCoordinates V z⟩ = true ↔
      ∃ e, row.checkedPower = some e ∧ e < 2 ^ w := by
  rw [rawTorusAxisValid_iff]
  have hlength : (torusCoordinates V (z : E)).length = b := List.length_ofFn
  have hres : ∀ x ∈ torusCoordinates V (z : E), x < p := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact ZMod.val_lt _
  have hnonzero : ∃ x ∈ torusCoordinates V (z : E), 0 < x := by
    by_contra! h
    apply z.ne_zero
    apply V.equivFun.injective
    rw [map_zero]
    funext i
    have hval := h (V.equivFun (z : E) i).val (List.mem_ofFn.mpr ⟨i, rfl⟩)
    apply ZMod.val_injective p
    simpa using hval
  exact ⟨fun h => h.2.2.2, fun h => ⟨hlength, hres, hnonzero, h⟩⟩

private theorem ofFn_coordinates {E : Type*} [Field E] [Algebra (ZMod p) E]
    (V : Module.Basis (Fin b) (ZMod p) E) {N : ℕ} (x : Fin N → E) :
    (List.ofFn (torusCoordinates V ∘ x)).flatten =
      List.ofFn (fun j : Fin (N * b) =>
        (V.equivFun (x (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2).val) := by
  rw [List.ofFn_eq_map, ← List.flatMap_def]
  exact List.flatMap_ofFn_prod (fun i j => (V.equivFun (x i) j).val)

variable {k : Type*} [Field k] [Finite k] [CharP k p] [Algebra (ZMod p) k]
  {a : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The encoded box coordinates and the common tables for one actual entry query. -/
@[expose] noncomputable def rawTorusEntryOfIndices {c : ℕ} (e : Option ι ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S H W : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (i j : Index ι (Fin a) H) (μ : Option ι → ℕ)
    (z : Option ι → (EvaluationField k p ((p ^ u - 1) * S))ˣ)
    (code : List (ArithOp ℕ × List ℕ) × List ℕ) (guess : ℕ) : RawTorusEntry :=
  let E := EvaluationField k p ((p ^ u - 1) * S)
  { modulus := p
    digits := W
    axes := List.ofFn fun l =>
      ⟨entryCoordinateOfIndices (p ^ u) S (Nat.card Eˣ) H i j μ (e.symm l),
        torusCoordinates V (z (e.symm l))⟩
    one := torusCoordinates V (1 : E)
    sourceRows := List.ofFn fun j : Fin a => torusCoordinates V (algebraMap k E (B j))
    targetRows := List.ofFn fun j : Fin a =>
      List.ofFn fun l => (extendCoordinate ((p ^ u - 1) * S) (B.coord j) (V l)).val
    source := i.2.val
    target := j.2.val
    code := code
    guess := guess }

/-- Raw box validity is exactly the Fourier support test, once the allotted power digit
width holds the order of the auxiliary multiplicative group. -/
theorem rawTorusEntryOfIndices_box {c : ℕ} (e : Option ι ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S H W : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (i j : Index ι (Fin a) H) (μ : Option ι → ℕ)
    (z : Option ι → (EvaluationField k p ((p ^ u - 1) * S))ˣ)
    (code : List (ArithOp ℕ × List ℕ) × List ℕ) (guess : ℕ)
    (hW : Nat.card (EvaluationField k p ((p ^ u - 1) * S))ˣ < 2 ^ W) :
    let entry := rawTorusEntryOfIndices e B u S H W V i j μ z code guess
    entry.axes.all (rawTorusAxisValid p b W) = true ↔
      EntryInBox (p ^ u) S i.1.val (fun l => (μ l : ℤ)) j.1.val := by
  intro entry
  simp only [entry, rawTorusEntryOfIndices, List.all_eq_true, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, rawTorusAxisValid_canonical]
  rw [entryInBox_iff]
  apply e.symm.forall_congr
  intro l
  rw [checkedPower_ofIndices]
  split
  · rename_i hl
    simp only [Option.some.injEq, exists_eq_left']
    exact ⟨fun _ => hl, fun _ => (Nat.sub_le _ _).trans_lt hW⟩
  · rename_i hl
    constructor
    · rintro ⟨_, he, _⟩
      cases he
    · exact fun he => (hl he).elim

private def axisWires {E : Type*} [Field E] {c W : ℕ}
    (z : Fin c → E) (bits : Fin c → BitString W) : Fin (c * (W + 1)) → E :=
  fun i =>
    let (l, j) := finProdFinEquiv.symm i
    Fin.cases (z l) (fun j => bitVal E (bits l j)) j

private def entryWires {E : Type*} [Field E] {c W : ℕ}
    (z : Fin c → E) (bits : Fin c → BitString W) (source : E) :
    Fin (c * (W + 1) + 1) → E :=
  Fin.append (axisWires z bits) (fun _ : Fin 1 => source)

private theorem rawGraphEntry_inputs {c : ℕ} (e : Option ι ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S H W : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (i j : Index ι (Fin a) H) (μ : Option ι → ℕ)
    (z : Option ι → (EvaluationField k p ((p ^ u - 1) * S))ˣ)
    (bits : Option ι → BitString W)
    (code : List (ArithOp ℕ × List ℕ) × List ℕ) (guess : ℕ)
    (hpow : ∀ l, (entryCoordinateOfIndices (p ^ u) S
      (Nat.card (EvaluationField k p ((p ^ u - 1) * S))ˣ) H i j μ l).checkedPower =
        some (equivFin _ (bits l)).val) :
    let x := entryWires (fun l => ((z (e.symm l)) : EvaluationField k p ((p ^ u - 1) * S)))
      (bits ∘ e.symm) (algebraMap k _ (B i.2))
    (rawTorusEntryOfIndices e B u S H W V i j μ z code guess).inputs =
      List.ofFn (fun l : Fin ((c * (W + 1) + 1) * b) =>
        (V.equivFun (x (finProdFinEquiv.symm l).1) (finProdFinEquiv.symm l).2).val) := by
  intro x
  rw [← ofFn_coordinates]
  unfold x entryWires RawTorusEntry.inputs
  have hrows : (List.ofFn (fun l : Fin a =>
      torusCoordinates V (algebraMap k _ (B l)))).getD i.2.val [] =
        torusCoordinates V (algebraMap k _ (B i.2)) := by
    simp only [List.getD, List.getElem?_ofFn, dite_eq_left i.2.isLt, Option.getD_some]
  simp only [rawTorusEntryOfIndices, List.map_ofFn, hrows, Fin.comp_append,
    List.ofFn_fin_append, List.flatten_append]
  have hlast : (List.ofFn fun _ : Fin 1 =>
      torusCoordinates V (algebraMap k _ (B i.2))).flatten =
        torusCoordinates V (algebraMap k _ (B i.2)) := by
    simp
  rw [show torusCoordinates V ∘ (fun _ : Fin 1 => algebraMap k _ (B i.2)) =
    (fun _ => torusCoordinates V (algebraMap k _ (B i.2))) by rfl, hlast]
  congr 1
  have hcanonical (l : Fin c) := rawTorusAxisInputs_canonical V _
    (z (e.symm l) : EvaluationField k p ((p ^ u - 1) * S)) (bits (e.symm l)) (hpow (e.symm l))
  simp only [Function.comp_def, hcanonical]
  let rows (l : Fin c) := List.ofFn (fun d : Fin (W + 1) =>
    torusCoordinates V (Fin.cases (↑(z (e.symm l))) (fun a => bitVal _ (bits (e.symm l) a)) d))
  change (List.ofFn (List.flatten ∘ rows)).flatten = _
  rw [← List.map_ofFn, ← List.flatten_flatten]
  congr 1
  rw [List.ofFn_eq_map, ← List.flatMap_def]
  exact List.flatMap_ofFn_prod (fun (l : Fin c) (d : Fin (W + 1)) =>
    torusCoordinates V (Fin.cases (↑(z (e.symm l))) (fun a => bitVal _ (bits (e.symm l) a)) d))

/-- Read the actual fixed-width torus and comparison guesses as binary naturals.
Validity is checked by the same raw program after this decoding. -/
@[expose] noncomputable def rawTorusEntryOfGuesses {c : ℕ} (e : Option ι ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S H W : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (i j : Index ι (Fin a) H) (μ : Option ι → ℕ)
    (words : Option ι → Fin b → BitString (Nat.clog 2 p))
    (code : List (ArithOp ℕ × List ℕ) × List ℕ) (guess : BitString (Nat.clog 2 p)) :
    RawTorusEntry :=
  let E := EvaluationField k p ((p ^ u - 1) * S)
  let entry := rawTorusEntryOfIndices e B u S H W V i j μ (fun _ => 1) code (equivFin _ guess).val
  { entry with axes := List.ofFn fun l =>
      ⟨entryCoordinateOfIndices (p ^ u) S (Nat.card Eˣ) H i j μ (e.symm l),
        List.ofFn fun v : Fin b => (equivFin _ (words (e.symm l) v)).val⟩ }

/-- The exact native checker cannot accept a guess with an out-of-field coordinate or a
zero torus point. The proof extracts the canonical unit words from the successful path. -/
theorem rawTorusEntryOfGuesses_units_of_accepts {c : ℕ} (e : Option ι ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S H W : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (i j : Index ι (Fin a) H) (μ : Option ι → ℕ)
    (words : Option ι → Fin b → BitString (Nat.clog 2 p))
    (code : List (ArithOp ℕ × List ℕ) × List ℕ) (guess : BitString (Nat.clog 2 p))
    (ha : (rawTorusEntryOfGuesses e B u S H W V i j μ words code guess).accepts = true) :
    ∀ l, (∀ i, (equivFin _ (words l i)).val < p) ∧
      ∃ i, (equivFin _ (words l i)).val ≠ 0 := by
  let E := EvaluationField k p ((p ^ u - 1) * S)
  intro l
  simp only [RawTorusEntry.accepts, Bool.and_eq_true] at ha
  have hx := List.all_eq_true.mp ha.2.1
    ⟨entryCoordinateOfIndices (p ^ u) S (Nat.card Eˣ) H i j μ l,
      List.ofFn fun v : Fin b => (equivFin _ (words l v)).val⟩
    (List.mem_ofFn.mpr ⟨e l, by simp [E]⟩)
  have hy := (rawTorusAxisValid_iff _ _ _ _ _).1 hx
  refine ⟨fun i => hy.2.1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩), ?_⟩
  obtain ⟨_, hy, hpos⟩ := hy.2.2.1
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  exact ⟨i, Nat.ne_of_gt hpos⟩

/-- For canonical guesses the runtime words equal the query for the decoded field units. -/
theorem rawTorusEntryOfGuesses_canonical {c : ℕ} (e : Option ι ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S H W : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (i j : Index ι (Fin a) H) (μ : Option ι → ℕ) (words : Option ι → UnitCoordinateWords p b)
    (code : List (ArithOp ℕ × List ℕ) × List ℕ) (guess : BitString (Nat.clog 2 p)) :
    rawTorusEntryOfGuesses e B u S H W V i j μ (fun l => (words l).val) code guess =
      rawTorusEntryOfIndices e B u S H W V i j μ
        (fun l => (unitCoordinateWordsEquiv V).symm (words l)) code (equivFin _ guess).val := by
  dsimp only [rawTorusEntryOfGuesses, rawTorusEntryOfIndices]
  congr 1
  apply congrArg List.ofFn
  funext l
  congr 1
  unfold torusCoordinates
  exact congrArg List.ofFn (funext fun i => (unitCoordinateWordsEquiv_symm_coordinate V _ i).symm)

open Turing.MultiTapeTM Cslib.Encoding

/-- Both basis tables use one framed prime residue per coordinate of a row. -/
theorem length_torusRow_le {p : ℕ} [NeZero p] (row : Fin b → ZMod p) :
    (encList encNat (List.ofFn fun i => (row i).val)).length ≤ b * (2 * Nat.clog 2 p + 1) :=
  length_encFinFn_le b encNat (fun i => (row i).val) fun i => length_encNat_le_of_lt_two_pow
    ((ZMod.val_lt (row i)).trans_le (Nat.le_pow_clog Nat.one_lt_two p))

/-- The signed-box shift moves either endpoint into the same interval of natural numbers. -/
theorem storedCoordinate_le {β : Type*} {H : ℕ} (I : Index ι β H) (l : Option ι) :
    (I.1.val l + (l.elim H fun _ => 0 : ℕ)).toNat ≤ 2 * H := by
  have h := (mem_testBox.mp I.1.property).2.2 l
  cases l <;> simp only [Option.elim_none, Option.elim_some, Int.natCast_zero] <;> omega

/-- The exponent at the queried axis is charged only through its binary length.
The source and target words use the fixed shift of the signed box. -/
theorem length_entryCoordinateOfIndices_le {β : Type*} (q S N H M : ℕ)
    (i j : Index ι β H) (μ : Option ι → ℕ) (l : Option ι) (hμ : μ l ≤ M) :
    let K := Nat.clog 2 (q + (q - 1) * S + N + 2 * H + M) + 1
    (encEntryCoordinateQuery (entryCoordinateOfIndices q S N H i j μ l)).length ≤ 13 * K + 6 := by
  intro K
  let D := q + (q - 1) * S + N + 2 * H + M
  have hword {v : ℕ} (hv : v ≤ D) : (encNat v).length ≤ K :=
    length_encNat_le_of_le_two_pow (hv.trans (Nat.le_pow_clog Nat.one_lt_two D))
  have ho : l.elim H (fun _ => 0) ≤ H := by cases l <;> simp
  have hq := hword (v := q) (by dsimp [D]; omega)
  have hb := hword (v := (q - 1) * S) (by dsimp [D]; omega)
  have hn := hword (v := N) (by dsimp [D]; omega)
  have hbox : 2 * H ≤ D := (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have hi := hword ((storedCoordinate_le i l).trans hbox)
  have hj := hword ((storedCoordinate_le j l).trans hbox)
  have hoff := hword (ho.trans (by omega))
  have hm := hword (hμ.trans (Nat.le_add_left ..))
  simp only [encEntryCoordinateQuery_apply, encEntryCoordinateQueryFields,
    length_encProd, entryCoordinateOfIndices]
  omega

variable {m n s : ℕ} [Fintype (DegreeIndex m n)]

/-- Compile one circuit code used by all canonical raw graph queries. On any query, including
one outside the support box, the raw native checker has the exact comparison threshold. -/
theorem exists_raw_graph_torus_entry_code {c : ℕ} (e : Option (Param m s n) ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S H W : ℕ)
    (r : Param m s n → GraphCutAdvice (Param m s n) k)
    (chart : Option (Param m s n)) (v : Param m s n → k)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (hW : Nat.card (EvaluationField k p ((p ^ u - 1) * S))ˣ < 2 ^ W) :
    let g (l : Param m s n) := (r l).equation chart l (v l)
    let E := EvaluationField k p ((p ^ u - 1) * S)
    let N := c * (W + 1) + 1
    let h := Fintype.card (Param m s n)
    let A := 2 + m + n * ((s + 1) * (2 * m + 3 * n * (s + 1) ^ 2)) + (3 * h + 12)
    let T := 6 + h * (A + 1) + (binaryPowerCircuit (1 : E) (p ^ u - 1)).size + (h + 1) * (4 * W + 4)
    ∃ M ≤ T, ∃ code : List (ArithOp ℕ × List ℕ) × List ℕ,
      let G := M * (b * (1 + 4 * b ^ 2))
      let X := Nat.clog 2 (N * b + G + 1)
      let P := Nat.clog 2 p + 2
      (Circuit.encCode (ArithOp.encoding Turing.MultiTapeTM.encNat) code).length ≤
        2 * (G * (2 * (2 * P + 1 + 2 * (2 * X + 1)) + 1)) + 1 + b * (2 * X + 1) ∧
      ∀ (i j : Index (Param m s n) (Fin a) H) (μ : Option (Param m s n) → ℕ)
        (z : Option (Param m s n) → Eˣ) (guess : ℕ),
        (rawTorusEntryOfIndices e B u S H W V i j μ z code guess).accepts =
          decide (guess < polynomialEntryThreshold B u S H g (fun l => (μ l : ℤ)) i j z) := by
  intro g E N h A T
  let wire (l : Option (Param m s n)) (j : Fin (W + 1)) : Fin N :=
    Fin.castAdd 1 (finProdFinEquiv (e l, j))
  let source : Fin N := Fin.natAdd (c * (W + 1)) (0 : Fin 1)
  obtain ⟨M, hM, code, hcode, he⟩ := exists_graph_torus_entry_code B u S H r chart v V
    (fun l => wire l 0) (fun l j => wire l j.succ) source
  refine ⟨M, hM, code, hcode, ?_⟩
  intro i j μ z guess
  let raw := rawTorusEntryOfIndices e B u S H W V i j μ z code guess
  let o := Nat.card Eˣ
  let μZ (l : Option (Param m s n)) : ℤ := μ l
  let θ := polynomialEntryThreshold B u S H g μZ i j z
  have hbox := rawTorusEntryOfIndices_box e B u S H W V i j μ z code guess hW
  change raw.accepts = decide (guess < θ)
  unfold RawTorusEntry.accepts
  simp only [raw, rawTorusEntryOfIndices, torusCoordinates, List.length_ofFn, i.2.isLt,
    j.2.isLt, decide_true, Bool.and_true]
  change (decide (guess < p) && (raw.axes.all (rawTorusAxisValid p b W) &&
    decide (guess < projectedModularEval ((p, raw.inputs, code), raw.weights)))) = _
  by_cases hb : EntryInBox (p ^ u) S i.1.val μZ j.1.val
  · have hvalid : raw.axes.all (rawTorusAxisValid p b W) = true := hbox.2 hb
    rw [hvalid, Bool.true_and]
    let exponent (l : Option (Param m s n)) :=
      o - (readExponent (p ^ u) (j.1.val - μZ) l - i.1.val l).toNat
    let bits (l : Option (Param m s n)) : BitString W :=
      (equivFin W).symm ⟨exponent l, (Nat.sub_le _ _).trans_lt hW⟩
    have hbits (l : Option (Param m s n)) : (equivFin W (bits l)).val = exponent l := by
      simp [bits]
    have hpow (l : Option (Param m s n)) : (entryCoordinateOfIndices (p ^ u) S o H i j μ
        l).checkedPower = some (equivFin _ (bits l)).val := by
      rw [hbits, checkedPower_ofIndices, ite_eq_left ((entryInBox_iff _ _ _ _ _).mp hb l)]
    let x := entryWires (fun l => ((z (e.symm l)) : E)) (bits ∘ e.symm) (algebraMap k E (B i.2))
    have hrow : raw.weights = List.ofFn (fun l =>
        (extendCoordinate ((p ^ u - 1) * S) (B.coord j.2) (V l)).val) := by
      simp only [raw, RawTorusEntry.weights, rawTorusEntryOfIndices, List.getD,
        List.getElem?_ofFn, dite_eq_left j.2.isLt, Option.getD_some]
    have hval : projectedModularEval ((p, raw.inputs, code), raw.weights) = θ := by
      rw [hrow, rawGraphEntry_inputs e B u S H W V i j μ z bits code guess hpow]
      exact he i j μZ z bits x hb hbits (by simp [x, wire, entryWires, axisWires])
        (by simp [E, x, wire, entryWires, axisWires]) (by simp [E, x, source, entryWires])
    rw [hval]
    have hθ : θ < p := by
      simp only [θ, polynomialEntryThreshold, hb, ↓reduceIte]
      exact ZMod.val_lt _
    by_cases hguess : guess < θ
    · simp [hguess, hguess.trans hθ]
    · simp [hguess]
  · have hfalse : raw.axes.all (rawTorusAxisValid p b W) = false :=
      Bool.eq_false_iff.mpr (mt hbox.1 hb)
    rw [hfalse, Bool.false_and, Bool.and_false]
    simp [θ, polynomialEntryThreshold, hb]

/-- Every accepted fixed-width raw path corresponds to a binary Cartier entry choice,
and every binary entry choice gives one accepting raw path. -/
noncomputable def rawTorusEntryChoicesEquiv {c : ℕ} (e : Option ι ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S H W : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (g : ι → MvPolynomial (Option ι) k) (i j : Index ι (Fin a) H) (μ : Option ι → ℕ)
    (code : List (ArithOp ℕ × List ℕ) × List ℕ)
    (hcode : ∀ z guess,
      (rawTorusEntryOfIndices e B u S H W V i j μ z code guess).accepts =
        decide (guess < polynomialEntryThreshold B u S H g (fun l => (μ l : ℤ)) i j z)) :
    {x : (Option ι → Fin b → BitString (Nat.clog 2 p)) × BitString (Nat.clog 2 p) //
      (rawTorusEntryOfGuesses e B u S H W V i j μ x.1 code x.2).accepts = true} ≃
      BinaryPolynomialEntryChoices B u S H V g (fun l => (μ l : ℤ)) i j where
  toFun x :=
    let words (l : Option ι) : UnitCoordinateWords p b :=
      ⟨x.val.1 l, rawTorusEntryOfGuesses_units_of_accepts e B u S H W V i j μ
        x.val.1 code x.val.2 x.property l⟩
    ⟨words, x.val.2, by
      have hx := x.property
      rw [show x.val.1 = fun l => (words l).val from rfl,
        rawTorusEntryOfGuesses_canonical, hcode, decide_eq_true_eq] at hx
      exact hx⟩
  invFun x :=
    ⟨(fun l => (x.1 l).val, x.2.val), by
      rw [rawTorusEntryOfGuesses_canonical, hcode, decide_eq_true_eq]
      exact x.2.property⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv x := by
    cases x
    rfl

end Cslib.Circuits.Arithmetic.ParseTable

end
