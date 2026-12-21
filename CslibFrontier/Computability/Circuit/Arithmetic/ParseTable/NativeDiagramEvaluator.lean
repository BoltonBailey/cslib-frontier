/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLinkedRecordPath
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLinkedClock
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BorderClock

/-!
# Native coefficient extraction from a diagram

The initial memory contains the endpoint tape, literals and dense monomial query. The
program consumes the endpoint tape before reusing its storage for the random records.
At the larger border clock the number of accepting executions is exactly the coefficient.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 16 and 19][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler LinkerWords NativeVerifier

section Image

variable {p n links s : ℕ} (w k : ℕ) (endpoint : Fin links × Fin 2 → Slot p n)
  (literal : Slot p n → Bool) (ν : Param (n * 2) s n →₀ ℕ)

/-- Place two endpoint pairs per link over the blank record fields. Allowing repeated endpoints
also covers the self-links used for free exterior sites. -/
@[expose] def diagramImage (a : ℕ) : ℕ :=
  if h : a / 4 < links then
    let u : Fin links × Fin 2 := (⟨a / 4, h⟩, ⟨(a / 2) % 2, Nat.mod_lt _ (by decide)⟩)
    if a % 2 = 0 then (endpoint u).1.val else (endpoint u).2.val
  else
    inputMemory k (fun i j => literal (i, j)) ν a

/-- The low bit of an address selects the processor or the offset of the endpoint. -/
theorem diagramImage.coordinate (u : Fin links × Fin 2) (i : Fin 2) :
    diagramImage k endpoint literal ν (0 + 4 * u.1.val + 2 * u.2.val + i.val) =
      if i.val = 0 then (endpoint u).1.val else (endpoint u).2.val := by
  let a := 0 + 4 * u.1.val + 2 * u.2.val + i.val
  have h₁ : a / 4 = u.1.val := by dsimp only [a]; omega
  have h₂ : (a / 2) % 2 = u.2.val := by dsimp only [a]; omega
  have hi : a % 2 = i.val := by dsimp only [a]; omega
  change diagramImage k endpoint literal ν a = _
  simp [diagramImage, h₁, h₂, hi, u.1.isLt]

/-- Beyond the endpoint records the original verifier image is unchanged. -/
theorem diagramImage.rest (a : ℕ) (ha : 4 * links ≤ a) :
    diagramImage k endpoint literal ν a =
      inputMemory k
        (fun i j => literal (i, j)) ν a := by
  rw [diagramImage, dite_eq_right (show ¬ a / 4 < links by omega)]

/-- The endpoint coordinates fit in the same word width as the rest of the image. -/
theorem diagramImage.fits (hp : Fits w (p - 1)) (hn : Fits w (n - 1))
    (one : Fits w 1)
    (hq : ∀ a, Fits w (ν a)) (a : ℕ) : Fits w (diagramImage k endpoint literal ν a) := by
  unfold diagramImage
  split
  · split
    · exact hp.of_le (Nat.le_sub_one_of_lt (endpoint _).1.isLt)
    · exact hn.of_le (Nat.le_sub_one_of_lt (endpoint _).2.isLt)
  · exact inputMemory_fits k _ _ one hq a

/-- Once the record area covers the endpoint tape, wires read the original template. -/
theorem diagramImage.wire (hk : 4 * links ≤ p * k * 6) (i : Fin p) (j : Fin n) :
    diagramImage k endpoint literal ν (p * k * 6 + i.val * n + j.val) =
      (literal (i, j)).toNat := by
  rw [diagramImage.rest k endpoint literal ν _ (by omega)]
  exact inputMemory_wire k (fun i j => literal (i, j)) ν i j

/-- The packed query follows the unaltered template. -/
theorem diagramImage.query (hk : 4 * links ≤ p * k * 6) (x : Param (n * 2) s n) :
    diagramImage k endpoint literal ν
      (p * k * 6 + p * n + (counterIndex (n * 2) s n x).val) = ν x := by
  rw [diagramImage.rest k endpoint literal ν _ (by omega)]
  exact inputMemory_query k (fun i j => literal (i, j)) ν x

/-- The diagram leaves all addresses above the query untouched. -/
theorem diagramImage.zero (hk : 4 * links ≤ p * k * 6) (a : ℕ)
    (ha : p * k * 6 + (p * n + counterSpan (n * 2) s n) ≤ a) :
    diagramImage k endpoint literal ν a = 0 := by
  rw [diagramImage.rest k endpoint literal ν _ (by omega)]
  exact inputMemory_of_cells_le _ _ _ _ ha

/-- The workspace already bounds the offset coordinates and the Boolean literals. -/
private theorem diagramImage.fits_of_space (hp : Fits w p) (hc : Fits w (space s n k p))
    (hq : ∀ a, Fits w (ν a)) : ∀ a, Fits w (diagramImage k endpoint literal ν a) :=
  diagramImage.fits w k endpoint literal ν (hp.of_le (Nat.sub_le ..))
    (hc.of_le (by rw [space_eq]; omega)) (hc.of_le (by rw [space_eq]; omega)) hq

/-- If the endpoint tape ends before the wires, the same workspace and stride bounds
as for the linker suffice to start it on the diagram. -/
theorem diagramImage.start_bounded {w k : ℕ}
    (hsep : 4 * links ≤ p * k * 6) (hp : Fits w p)
    (hc : Fits w (space s n k p)) (hstride : Fits w (6 * k)) (hq : ∀ a, Fits w (ν a)) :
    (start w s n k p links 0 (diagramImage k endpoint literal ν)).Bounded w := by
  exact NativeLinked.start_bounded _ 0 links hp hc hstride
    (diagramImage.fits_of_space w k endpoint literal ν hp hc hq) ((Nat.zero_add _).le.trans hsep)

end Image

/-- The physical initial image for a diagram. The first four words of each pair in the
certificate workspace carry its two endpoint coordinates until the random records overwrite
them. The input, query and remaining scratch use the contiguous verifier layout. -/
@[expose] def diagramInput {p n links s : ℕ} (k : ℕ) (D : Diagram p n links)
    (ν : Param (n * 2) s n →₀ ℕ) (a : ℕ) : ℕ :=
  diagramImage k D.endpoint D.literal ν a

private theorem diagramInput_tape {p n links s : ℕ} (k : ℕ) (D : Diagram p n links)
    (ν : Param (n * 2) s n →₀ ℕ) : EndpointTape D 0 (diagramInput k D ν) :=
  ⟨fun u => diagramImage.coordinate k D.endpoint D.literal ν u 0,
    fun u => diagramImage.coordinate k D.endpoint D.literal ν u 1⟩

/-- The actual packed program counts the coefficient from a completely specified diagram
image, under numerical width and clock bounds and a word-sized query. -/
theorem coeff_eq_diagram_count {w s n p links : ℕ} (D : Diagram p n links)
    (ν : Param (n * 2) s n →₀ ℕ)
    (hp : Fits w p) (hc : Fits w (space s n (2 * n - 1) p))
    (hq : ∀ a, Fits w (ν a)) (clock : ℕ)
    (ht : pathTicks w s n (2 * n - 1) p links ≤ clock) :
    (wiringPolynomial s (word D)).coeff ν = (traceCount w s n (2 * n - 1) p links 0 clock
      (diagramInput (2 * n - 1) D ν) true : ℤ) := by
  let k := 2 * n - 1
  let mem := diagramInput k D ν
  have hsplt := endpoint_tape_le D
  have hx := diagramImage.fits_of_space w k D.endpoint D.literal ν hp hc hq
  apply coeff_eq_completed D ν mem 0 clock hp hc hx
    (diagramInput_tape _ _ _) ((Nat.zero_add _).le.trans hsplt) ?_ ?_ ht
  · exact fun a _ => diagramImage.wire k D.endpoint D.literal ν hsplt a.1 a.2
  · exact diagramImage.query k D.endpoint D.literal ν hsplt

open Filter Real

/-- The processor reservation and native coefficient identity for every diagram charged
to the live rows of the shorter computation. -/
abbrev ShortVolumeEvaluator (b ρ : ℝ) (cost : ℕ → ℕ) (extra : ℕ) : Prop :=
  ∀ σ : ℝ, 0 < σ → σ < ρ → ∀ aux : ℕ → ℕ, PolynomiallyBounded aux →
        ∀ᶠ n : ℕ in atTop,
          let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
          let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
          let s := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
          let k := 2 * n - 1
          let small := ⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊
          let large := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
          ∀ rows ≤ 2 * small, ∀ {p : ℕ}, p * n ≤ rows * cost w + extra * n →
            p ≤ R ∧ ∀ {links : ℕ} (D : Diagram p n links),
              ∀ ν : Param (n * 2) s n →₀ ℕ, (∀ a, ν a ≤ p * k) →
                (wiringPolynomial s (word D)).coeff ν =
                  (traceCount w s n k p links 0 (large - aux (s + n + w))
                    (diagramInput k D ν) true : ℤ)

/-- One reservation exponent works on both sides of the construction. A diagram whose
processor volume is bounded by the short computation's live rows fits the reservation,
and its actual coefficient executes at the larger clock with the same word width. -/
theorem exists_short_volume_evaluator_below {b limit : ℝ} (hb : 0 < b) (hlimit : 0 < limit)
    (cost : ℕ → ℕ) (hcost : PolynomiallyBounded cost) (extra : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < min b limit ∧ ShortVolumeEvaluator b ρ cost extra := by
  obtain ⟨η, hη, width⟩ := exists_word_cost_threshold hb
    (show PolynomiallyBounded (fun x => 4 * cost x) by fun_prop)
  let b' := min (min b limit) η
  obtain ⟨ρ, hρ, hρb, run⟩ := exists_large_clock_of_links_le
    (show 0 < b' from lt_min (lt_min hb hlimit) hη) (fun _ => 1) (by fun_prop)
  refine ⟨ρ, hρ, hρb.trans_le (min_le_left ..), fun σ hs hσ aux ha => ?_⟩
  have hres := eventually_border_resource_le hs hσ
    (w := fun _ => 0) (p := fun _ => extra) (by fun_prop) (by fun_prop) 2
  filter_upwards [run σ hs hσ aux ha, width ρ hρ (hρb.trans_le (min_le_right ..)),
    hres, eventually_ge_atTop 1] with n hrun hwidth he hn
  intro R w s k small large rows hrows p hvol
  change ((4 * cost w : ℕ) : ℝ) ≤ (n : ℝ) ^ b at hwidth
  have hp : p ≤ R := processors_le_of_short_volume hn hrows (by simpa using hwidth) he hvol
  refine ⟨hp, ?_⟩
  intro links D ν hq
  obtain ⟨ht, hf⟩ := hrun p (by simpa using hp) links
    ((Nat.le_mul_of_pos_right _ (by decide : 0 < 2)).trans (links_le D))
  change pathTicks w s n k p links + aux (s + n + w) ≤ ⌈(R : ℝ) * (n : ℝ) ^ (1 + b')⌉₊ at ht
  change Fits w (space s n k p + p * k + p + 6 * (k + 1) + s + 2 * n + 2) at hf
  have hc : Fits w (space s n k p) := hf.of_le (by omega)
  apply coeff_eq_diagram_count D ν (hf.of_le (by omega)) hc
    (fun a => hf.of_le ((hq a).trans (by omega)))
  apply le_trans (Nat.le_sub_of_add_le ht)
  apply Nat.sub_le_sub_right
  apply Nat.ceil_mono
  gcongr
  · exact_mod_cast hn
  · exact le_trans (min_le_left ..) (min_le_left ..)

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
