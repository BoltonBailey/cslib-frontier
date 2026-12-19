/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceEntry
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.BitString.Combination
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# The polynomial-time steps of the entries of the incidence network

The entry procedure of the incidence network of Lemma D.2 of [OpenAI2026ETH] (p. 56,
`Cslib.Circuits.Frontier.IncidenceNetwork.incEntry`) is polynomial-time apart from the sum of a
row over the `2 ^ |sel|` words on its selected incidences. This file proves the polynomial-time
steps, with precisions, truncation orders and selected numbers in unary: reading the indices
(`blockIndices_polyTime`), unranking and selecting (`selected_polyTime`), the validity test
(`validIndices_polyTime`), the context of a row (`rowContext_polyTime`), one term of the sum of a
row (`rowBody_polyTime`), and the entries of columns (`colEntry_polyTime`). The source states these
costs: "Each term costs polynomially many bit operations" and "The variable-side entries and checks
for invalid wire indices take polynomial time" (p. 56).

## Main results

* `Cslib.Circuits.Frontier.IncidenceNetwork.blockIndices_polyTime`,
  `Cslib.Circuits.Frontier.IncidenceNetwork.selected_polyTime`,
  `Cslib.Circuits.Frontier.IncidenceNetwork.validIndices_polyTime`: decoding.
* `Cslib.Circuits.Frontier.IncidenceNetwork.rowContext_polyTime`,
  `Cslib.Circuits.Frontier.IncidenceNetwork.rowValid_polyTime`: the context and validity of a row.
* `Cslib.Circuits.Frontier.IncidenceNetwork.factorCoeffs_polyTime`,
  `Cslib.Circuits.Frontier.IncidenceNetwork.rowTerm_polyTime`,
  `Cslib.Circuits.Frontier.IncidenceNetwork.rowBody_polyTime`: one term of a row.
* `Cslib.Circuits.Frontier.IncidenceNetwork.colEntry_polyTime`: the entries of columns.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Lemma D.2 (pp. 55–56).
-/

public section

namespace Cslib.Circuits.Frontier.IncidenceNetwork

open Turing.MultiTapeTM Cslib.GenericRAM GaloisRingArith Cslib.BitString

section PolyTime

open ComputableInPolyTime

/-! ### Decoding -/

/-- A block has at most as many index wires as incidences: `C(N, d) ≤ 2 ^ N`. -/
theorem blockWires_le (b : Block) : blockWires b ≤ b.incidences.length :=
  Nat.clog_le_of_le_pow (Nat.choose_le_two_pow _ _)

/-- The number of index wires of a block is polynomial-time, in unary. -/
theorem blockWires_polyTime : ComputableInPolyTime blockWires encBlock encUnary := by
  polytime [blockWires]

/-- One step of reading the indices is polynomial-time. -/
theorem indexStep_polyTime :
    ComputableInPolyTime (fun p : (List Bool × List ℕ) × Block => indexStep p.1 p.2)
      (encProd (encProd encBits (encList encNat)) encBlock) (encProd encBits (encList encNat)) := by
  have _ := blockWires_polyTime
  simp only [indexStep, lsbValue_eq_binaryValue_reverse]
  polytime

/-- A step of reading the indices adds at most `2 N + 1` bits for a block of `N` incidences. -/
theorem length_indexStep_le (st : List Bool × List ℕ) (b : Block) :
    (encProd encBits (encList encNat) (indexStep st b)).length ≤
      (encProd encBits (encList encNat) st).length + 2 * b.incidences.length + 1 := by
  have hval : (encNat (lsbValue (st.1.take (blockWires b)))).length ≤ b.incidences.length := by
    change (lsbValue _).bits.length ≤ _
    rw [Nat.size_eq_bits_len]
    refine (Nat.size_le.mpr ((lsbValue_lt _).trans_le
      (Nat.pow_le_pow_right (by norm_num) ?_))).trans le_rfl
    exact (List.length_take_le _ _).trans (blockWires_le b)
  enc_len [indexStep, length_encList, List.map_append, List.sum_append, List.length_drop,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

/-- **Reading the indices of the blocks is polynomial-time.** -/
theorem blockIndices_polyTime :
    ComputableInPolyTime (fun q : List Block × List Bool => blockIndices q.1 q.2)
      (encProd (encList encBlock) encBits) (encList encNat) := by
  let encQ := encProd (encList encBlock) encBits
  let encS := encProd encBits (encList encNat)
  have hstep := indexStep_polyTime.comp
    (g := fun p : ((List Block × List Bool) × (List Bool × List ℕ)) × Block => (p.1.2, p.2))
    (by polytime)
  have hgrowth (q : List Block × List Bool) (st : List Bool × List ℕ) (b : Block)
      (hb : b ∈ q.1) :
      (encS (indexStep st b)).length ≤ (encS st).length + (2 * (encQ q).length + 1) := by
    have h1 : (encS (indexStep st b)).length ≤ (encS st).length + 2 * b.incidences.length + 1 :=
      length_indexStep_le st b
    have h2 : b.incidences.length ≤ (encQ q).length := by
      have h4 := length_le_encList_of_mem encBlock hb
      have h5 := sum_length_le_length_encList (encProd encNat encNat) b.incidences
      have h6 : b.incidences.length ≤
          (b.incidences.map fun a => (encProd encNat encNat a).length).sum := by
        refine (List.length_map (f := fun a => (encProd encNat encNat a).length)
          (as := b.incidences)).symm.le.trans (List.length_le_sum_of_one_le _ fun x hx => ?_)
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
        enc_len
      have _ := (h6.trans h5).trans (encBlock_incidences_length_le b)
      enc_len [encQ]
    omega
  have hfold := foldlWithInput_of_bounded_growth (encA := encBlock) (encL := encList encBlock)
    (encB := encS) (step := fun _ st b => indexStep st b)
    (init := fun q : List Block × List Bool => (q.2, ([] : List ℕ))) (by polytime)
    ⟨fst (encList encBlock) encBits, hstep, inferInstance, inferInstance⟩
    (growth := fun q => 2 * (encQ q).length + 1) ⟨by growth_poly, hgrowth⟩
  exact ((snd encBits (encList encNat)).comp hfold).of_enc_eq fun q =>
    congrArg (encList encNat) (show blockIndices q.1 q.2 = _ from rfl)

/-- **Selecting the incidences of a block at an index is polynomial-time.** -/
theorem selectBlock_polyTime :
    ComputableInPolyTime (fun q : Block × ℕ => selectBlock q.1 q.2)
      (encProd encBlock encNat) encIncidences := by
  have _ := bitsToList.comp (computableInPolyTime_unrankCombination.comp
    (g := fun q : Block × ℕ => ((q.1.incidences.length, q.1.selected), q.2))
    (by polytime : ComputableInPolyTime _ (encProd encBlock encNat) _))
  polytime [selectBlock, encIncidences]

/-- **The selected incidences are polynomial-time**, from the blocks and the indices. -/
theorem selected_polyTime :
    ComputableInPolyTime (fun q : List Block × List ℕ => selected q.1 q.2)
      (encProd (encList encBlock) (encList encNat)) encIncidences := by
  have _ := selectBlock_polyTime
  polytime [selected]

/-- **The validity test is polynomial-time.** -/
theorem validIndices_polyTime :
    ComputableInPolyTime (fun q : List Block × List ℕ => validIndices q.1 q.2)
      (encProd (encList encBlock) (encList encNat)) encBool := by
  polytime [validIndices]

/-- Unary precision `P`, unary truncation order `ℓ`, sparse tests and selected incidences, in that
order; the first three fields are framed. -/
enc_structure encRowCtx : RowCtx where
  P : encUnary, ℓ : encUnary,
  tests : (encList (encList (encList encNat))),
  sel : encIncidences

/-- **The context of a row is polynomial-time.** -/
theorem rowContext_polyTime :
    ComputableInPolyTime (fun q : RowDesc × List Bool => rowContext q.1 q.2)
      (encProd encRowDesc encBits) encRowCtx := by
  have := selected_polyTime
  have := blockIndices_polyTime
  have h : ComputableInPolyTime (fun q : RowDesc × List Bool =>
      RowCtx.mk q.1.P q.1.ℓ q.1.tests (selected q.1.blocks (blockIndices q.1.blocks q.2)))
      (encProd encRowDesc encBits) encRowCtx := by polytime
  exact h.of_enc_eq fun ⟨⟨_, _, _, _⟩, _⟩ => rfl

/-- **The validity test of a row is polynomial-time.** -/
theorem rowValid_polyTime :
    ComputableInPolyTime
      (fun (⟨⟨_, _, _, blocks⟩, bs⟩ : RowDesc × List Bool) =>
        validIndices blocks (blockIndices blocks bs))
      (encProd encRowDesc encBits) encBool := by
  have := validIndices_polyTime
  have := blockIndices_polyTime
  have h : ComputableInPolyTime (fun q : RowDesc × List Bool =>
      validIndices q.1.blocks (blockIndices q.1.blocks q.2))
      (encProd encRowDesc encBits) encBool := by polytime
  exact h.of_enc_eq fun ⟨⟨_, _, _, _⟩, _⟩ => rfl

/-! ### One term of a row -/

/-- **The parity factor in `B_{P,ℓ}` is polynomial-time**, with `P` and `ℓ` in unary and the
count in binary. -/
theorem factorCoeffs_polyTime :
    ComputableInPolyTime (fun (((P, ℓ), x) : (ℕ × ℕ) × ℕ) => factorCoeffs P ℓ x)
      (encProd (encProd encUnary encUnary) encNat) (encList encNat) := by
  have _ := parityLinearCoeffs_polytime
  have h : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => factorCoeffs q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encNat) (encList encNat) := by
    polytime [factorCoeffs]
  exact h.of_enc_eq fun ((_, _), _) => rfl

/-- The input of `monomialsIn`: the test, its position and the chosen incidences. -/
abbrev encMonomialsIn : (List (List ℕ) × ℕ) × List (ℕ × ℕ) ↪ List Bool :=
  encProd (encProd (encList (encList encNat)) encUnary) encIncidences

/-- **Counting the monomials inside the chosen variables is polynomial-time**, in unary. -/
theorem monomialsIn_polyTime :
    ComputableInPolyTime (fun (((test, t), chosen) : (List (List ℕ) × ℕ) × List (ℕ × ℕ)) =>
        monomialsIn test t chosen) encMonomialsIn encUnary :=
  (show ComputableInPolyTime (fun q : (List (List ℕ) × ℕ) × List (ℕ × ℕ) =>
      monomialsIn q.1.1 q.1.2 q.2) encMonomialsIn encUnary by
    polytime [monomialsIn]).of_enc_eq fun ((_, _), _) => rfl

/-- The input of `rowTerm`: `P`, `ℓ` and the tests, then the chosen incidences. -/
abbrev encRowTerm : (ℕ × ℕ × List (List (List ℕ))) × List (ℕ × ℕ) ↪ List Bool :=
  encProd (encProd encUnary (encProd encUnary (encList (encList (encList encNat))))) encIncidences

/-- `truncFl ℓ` is polynomial-time from `ℓ` in unary. -/
theorem truncFl_polyTime : ComputableInPolyTime truncFl encUnary (encList encNat) :=
  (replicate (hcount := id') (hvalue := const 0)).of_enc_eq fun _ => rfl

/-- **The product of the parity factors of the tests is polynomial-time.** -/
theorem rowTerm_polyTime :
    ComputableInPolyTime
      (fun (((P, ℓ, tests), chosen) : (ℕ × ℕ × List (List (List ℕ))) × List (ℕ × ℕ)) =>
        rowTerm P ℓ tests chosen) encRowTerm (encList encNat) := by
  have _ := truncFl_polyTime
  have _ : ComputableInPolyTime
      (fun q : (((ℕ × ℕ × List (List (List ℕ))) × List (ℕ × ℕ)) × List ℕ) × ℕ =>
        monomialsIn (q.1.1.1.2.2.getD q.2 []) q.2 q.1.1.2)
      (encProd (encProd encRowTerm (encList encNat)) encUnary) encUnary :=
    monomialsIn_polyTime.comp (encIn := encProd (encProd encRowTerm (encList encNat)) encUnary)
      (g := fun q => ((q.1.1.1.2.2.getD q.2 [], q.2), q.1.1.2)) (by polytime)
  have _ : ComputableInPolyTime
      (fun q : (((ℕ × ℕ × List (List (List ℕ))) × List (ℕ × ℕ)) × List ℕ) × ℕ =>
        factorCoeffs q.1.1.1.1 q.1.1.1.2.1 (monomialsIn (q.1.1.1.2.2.getD q.2 []) q.2 q.1.1.2))
      (encProd (encProd encRowTerm (encList encNat)) encUnary) (encList encNat) :=
    factorCoeffs_polyTime.comp (encIn := encProd (encProd encRowTerm (encList encNat)) encUnary)
      (g := fun q => ((q.1.1.1.1, q.1.1.1.2.1),
        monomialsIn (q.1.1.1.2.2.getD q.2 []) q.2 q.1.1.2)) (by polytime)
  have hfold := foldlWithInput_of_bounded_growth (encIn := encRowTerm) (encA := encUnary)
    (encL := encList encUnary) (encB := encList encNat)
    (list := fun x : (ℕ × ℕ × List (List (List ℕ))) × List (ℕ × ℕ) => List.range x.1.2.2.length)
    (step := fun (x : (ℕ × ℕ × List (List (List ℕ))) × List (ℕ × ℕ)) acc t =>
      mul x.1.1 (truncFl x.1.2.1) acc
        (factorCoeffs x.1.1 x.1.2.1 (monomialsIn (x.1.2.2.getD t []) t x.2)))
    (init := fun x : (ℕ × ℕ × List (List (List ℕ))) × List (ℕ × ℕ) => one (truncFl x.1.2.1))
    (by polytime)
    ⟨by polytime, by polytime, inferInstance, inferInstance⟩
    (growth := fun x => (encUnary x.1.2.1).length * (2 * (encUnary x.1.1).length + 1))
    ⟨by growth_poly, fun x acc t _ => by
      have h := length_encList_le (length_mul x.1.1 (truncFl x.1.2.1) acc
        (factorCoeffs x.1.1 x.1.2.1 (monomialsIn (x.1.2.2.getD t []) t x.2)))
        fun _ h => lt_of_mem_mul h
      simp only [length_truncFl, encUnary_apply, List.length_replicate] at h ⊢
      nlinarith⟩
  exact hfold.of_enc_eq fun ((_, _, _), _) => rfl

/-- **The incidences chosen by a word are polynomial-time.** -/
theorem chosenBy_polyTime :
    ComputableInPolyTime (fun q : List (ℕ × ℕ) × List Bool => chosenBy q.1 q.2)
      (encProd encIncidences encBits) encIncidences := by
  have hzip := (zip (encProd encNat encNat) encBool).comp
    ((fst encIncidences encBits).prod (bitsToList.comp (snd encIncidences encBits)))
  exact ((map (fst (encProd encNat encNat) encBool)).comp
    (filterWithInput (test := fun _ p => p.2) hzip (by polytime))).of_enc_eq fun _ => rfl

/-- The encoding of the state of the sum of a row: the context and the accumulator. -/
abbrev encRowState : RowCtx × List ℕ ↪ List Bool := encProd encRowCtx (encList encNat)

/-- **One term of the sum of a row is polynomial-time.** -/
theorem rowBody_polyTime :
    ComputableInPolyTime rowBody (BooleanFold.encCallbackInput encRowState) encRowState := by
  open scoped BooleanFold in
  have _ := chosenBy_polyTime
  have _ := truncFl_polyTime
  have _ : ComputableInPolyTime
      (fun q : BooleanFold.CallbackInput (RowCtx × List ℕ) =>
        rowTerm q.acc.1.P q.acc.1.ℓ q.acc.1.tests (chosenBy q.acc.1.sel q.word))
      (BooleanFold.encCallbackInput encRowState) (encList encNat) :=
    rowTerm_polyTime.comp (encIn := BooleanFold.encCallbackInput encRowState)
      (g := fun q => ((q.acc.1.P, q.acc.1.ℓ, q.acc.1.tests), chosenBy q.acc.1.sel q.word))
      (by polytime)
  exact (by polytime : ComputableInPolyTime
    (fun q : BooleanFold.CallbackInput (RowCtx × List ℕ) =>
      (q.acc.1, if (q.acc.1.sel.length - q.word.count true) % 2 = 0 then
        add q.acc.1.P (truncFl q.acc.1.ℓ) q.acc.2
          (rowTerm q.acc.1.P q.acc.1.ℓ q.acc.1.tests (chosenBy q.acc.1.sel q.word))
      else sub q.acc.1.P (truncFl q.acc.1.ℓ) q.acc.2
        (rowTerm q.acc.1.P q.acc.1.ℓ q.acc.1.tests (chosenBy q.acc.1.sel q.word))))
    (BooleanFold.encCallbackInput encRowState) encRowState).of_enc_eq
    fun ⟨⟨_, _⟩, ⟨_, _, _, _⟩, _⟩ => by simp only [rowBody]

/-- **The entries of columns are polynomial-time.** -/
theorem colEntry_polyTime :
    ComputableInPolyTime (fun q : ColDesc × List Bool => colEntry q.1 q.2)
      (encProd encColDesc encBits) (encList encNat) := by
  have _ := blockIndices_polyTime
  have _ := selected_polyTime
  have hu : ComputableInPolyTime (fun q : ColDesc × List Bool =>
      q.1.vars.countP fun v =>
        decide (v ∉ (selected q.1.blocks (blockIndices q.1.blocks q.2)).map Prod.snd))
      (encProd encColDesc encBits) encUnary := by polytime
  exact (cons' (binary_mod_two_pow (binary_two_pow.comp hu)
    (encColDesc_P_polyTime (fst _ _))) (const [])).of_enc_eq fun ⟨⟨_, _, _⟩, _⟩ => rfl

end PolyTime

end Cslib.Circuits.Frontier.IncidenceNetwork
