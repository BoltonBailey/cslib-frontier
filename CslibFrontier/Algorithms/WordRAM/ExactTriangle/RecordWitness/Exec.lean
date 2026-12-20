/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.Exec
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.NumericBounds
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordWitness.Program
import CslibFrontier.Algorithms.ExactTriangle.PieceBounds
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.PreparationSpec
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.RecordProduct.Producer
import CslibFrontier.Computability.WordRAM.Admission
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.Nat.ClogPow
import CslibFrontier.Tactic.StrideOmega

/-!
# Per-record witness execution, composition and admission bounds

Composes the read-only candidate consumer (`exec_consume`), protected producer readback
(`record_view`), original signed-array recovery (`original_matrices`, `original_magnitudes`),
generic product-and-verifier composition (`exec_after_record_product`, `exec_after_product`,
`RecordBackend.exec_witness_of_output`, `exec_of_output`), and original-input width and word
envelopes (`admissionWidth`, `physical_fits`, `signed_fits`, `admissionWidth_le_log`,
`wordBound`, `wordBound_le_pow`).

## Main definitions

* `RecordWitness.witnessWindow`: physical address envelope for product-and-verifier composition.
* `RecordWitness.WitnessPost`: shared postcondition for 400-register product-and-verifier programs.
* `RecordWitness.RecordBackend.witnessProgram`: product-and-verifier code for any `RecordBackend`.
* `RecordWitness.envelope`: numerical word/address envelope in original dimensions and magnitude.
* `RecordWitness.admissionWidth`: original-input physical word-width admission threshold.
* `RecordWitness.wordBound`: original-input prefix word/address envelope.

## Main results

* `RecordWitness.exec_consume`: complete per-record descriptor decoding and query loop execution.
* `RecordWitness.record_view`: protected prefix bounds for a prepared record under
  `Instances.Output`.
* `RecordWitness.original_matrices`: signed row-major arrays recovered from a preserved prefix.
* `RecordWitness.exec_after_record_product`: compose a proved product with `consume` at any
  ordinal.
* `RecordWitness.exec_after_product`: compose a proved product with `consume` on `Instances.Output`.
* `RecordWitness.exec_of_output`: concrete product-and-verifier execution from a producer output.
* `RecordWitness.physical_fits_of_lt_window`: physical fit from producer word bound and output
  slice.
* `RecordWitness.signed_fits`: signed arithmetic fit for original-weight verification.
* `RecordWitness.admissionWidth_le_log`: logarithmic width bound in original input parameters.
* `RecordWitness.wordBound_le_pow`: polynomial word envelope for bounded original magnitudes.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.RecordWitness

open Cslib.WordRAM Cslib.Matrix Cslib.Algorithms.ExactTriangle
open Cslib.Algorithms.MatrixMultiplication.Schonhage
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage
open Cslib.ForMathlib.Nat (two_pow_mul_clog_le_pow)

private theorem consume_preserves (j : Fin 400) (hj : j.val < 320) : consume.Preserves j := by
  have hne {k : Fin 400} (hk : 320 ≤ k.val) : Option.some k ≠ Option.some j :=
    fun h => absurd (Option.some.inj h ▸ hk) (Nat.not_le.mpr hj)
  have hsub := fun {r} (c : Code .standard r) (f : Fin r → Fin 400)
      (hf : ∀ i, (f i).val = 336 + i.val) =>
    Code.preserves_rename_of_offset c f hf j (.inl (by omega))
  refine ⟨⟨?_, hsub _ _ fun _ => rfl, ?_⟩,
    ⟨⟨?_, ?_, ?_, hsub _ _ fun _ => rfl, ?_⟩, ?_⟩, ?_⟩
  repeat any_goals refine ⟨?_, ?_⟩
  all_goals refine hne ?_
  all_goals decide

/-- Execute the actual descriptor decoder and short-circuit verifier loop. The additional
scan term uses the native counter, bounded by failed accepted pairs plus one success. -/
theorem exec_consume {w U n D g i records heap out : ℕ}
    (AB BC AC : ℕ → ℕ → ℤ) (a b : ℕ → ℕ) (x : Data 400) (v : Fin 6 → ℕ)
    (hD : x.mem 1 = D) (hg : x.mem 2 = g) (hn : x.mem 3 = n)
    (hi : x.regs (productBank RecordProduct.Reg.ordinal) = i)
    (hrecords : x.regs (productBank (RecordProduct.producerBank Instances.output)) = records)
    (hout : x.regs (productBank RecordProduct.Reg.result) = out)
    (hrec : records + i * (6 + 2 * (n * D)) + 6 ≤ heap)
    (hv : ∀ j : Fin 6, x.mem (records + i * (6 + 2 * (n * D)) + j.val) = v j)
    (hfirst : v 1 * pieceSize D g ≤ n)
    (hquery : ∀ j < v 3, x.mem (v 2 + 2 * j) = a j ∧
      x.mem (v 2 + 2 * j + 1) = b j ∧ a j < n ∧ b j < n)
    (hmem : ∀ u < n, ∀ z < n,
      x.mem (5 + (u * n + z)) = Signed.encode (AB u z) ∧
      x.mem (5 + n * n + (u * n + z)) = Signed.encode (BC u z) ∧
      x.mem (5 + n * n + n * n + (u * n + z)) = Signed.encode (AC u z))
    (hmag : ∀ u < n, ∀ z < n,
      (AB u z).natAbs ≤ U ∧ (BC u z).natAbs ≤ U ∧ (AC u z).natAbs ≤ U)
    (hU : GenericRAM.Signed.Fits w (2 * U : ℕ))
    (hfit : Fits (w + 2) (heap + out + v 2 + 4 * v 3 + 4 * D +
      2 * (n * D) + 9 * (n * n) + 4 * n + g + 2048)) :
    let first := v 1 * pieceSize D g
    let length := min (pieceSize D g) (n - first)
    ∃ y S, ExecWithin (w + 2) consume x y
        (5 * Nat.sqrt D + 8 * v 3 + (42 * length + 28) * S + 52) ∧
      y.mem = x.mem ∧ y.regs Reg.scans = S ∧
      S ≤ Nat.count (fun j => x.mem (out + j) ≠ 0 ∧
        ∀ c : Fin length, AB (a j) (b j) + BC (b j) (first + c.val) +
          AC (a j) (first + c.val) ≠ 0) (v 3) + y.regs Reg.found ∧
      (y.regs Reg.found = 0 ∨ y.regs Reg.found = 1) ∧
      (y.regs Reg.found = 1 ↔ ∃ j < v 3, x.mem (out + j) ≠ 0 ∧
        ∃ c, first ≤ c ∧ c < first + length ∧ AB (a j) (b j) + BC (b j) c + AC (a j) c = 0) ∧
      (y.regs Reg.found = 1 → ∃ j < v 3,
        x.mem (out + j) ≠ 0 ∧ y.regs Reg.witnessA = a j ∧ y.regs Reg.witnessB = b j ∧
        first ≤ y.regs Reg.witnessC ∧ y.regs Reg.witnessC < first + length ∧
        AB (a j) (b j) + BC (b j) (y.regs Reg.witnessC) +
          AC (a j) (y.regs Reg.witnessC) = 0) ∧
      ∀ j : Fin 400, j.val < 320 → y.regs j = x.regs j := by
  let first := v 1 * pieceSize D g
  let length := min (pieceSize D g) (n - first)
  have hlength : first + length ≤ n :=
    (Nat.add_le_add_left (min_le_right _ _) first).trans (Nat.add_sub_of_le hfirst).le
  obtain ⟨s, hs, sFixed, sm, sf, -, -, -, ss, si, -⟩ := exec_header (W := w + 2) x v hD hg hn hi
    hrecords hout hrec hv hfirst (by fits)
  obtain ⟨y, S, he, -, ym, -, ys, hS, yf, iffFound, yw⟩ := exec_queries
    AB BC AC a b s sFixed si ss sf (by simpa only [sm] using hquery)
    hlength (by simpa only [sm] using hmem) hmag hU (by fits)
  change ExecWithin (w + 2) (.loop (.lt Reg.index Reg.count) step) s y
    (8 * v 3 + (42 * length + 28) * S + 2) at he
  have hexe : ExecWithin (w + 2) consume x y
      (5 * Nat.sqrt D + 8 * v 3 + (42 * length + 28) * S + 52) := (hs.seq he).mono (by omega)
  exact ⟨y, S, hexe, ym.trans sm, ys, by simpa only [sm] using hS, yf,
    by simpa only [sm] using iffFound, by simpa only [sm] using yw,
    fun j hj => hexe.regs_eq (consume_preserves j hj)⟩

/-- Read the real selected record and prove every subsequent read is in the protected prefix.
The native program obtains these fields by loads; this theorem only derives their meaning. -/
theorem record_view {n D g p : ℕ} (values : ℕ → ℤ) (initial y : Data 64)
    (h : Instances.Output n D g p values initial y)
    (hD : 16 ≤ D) (hDn : D ≤ n) (hg : 1 ≤ g) (hp : p ≠ 0)
    (idx : InstanceIndex p)
    (hidx : idx ∈ instanceIndices (fun a b : Fin n => values (pairIndex (a, b))) D g p) :
    let ord := RecordProduct.recordOrdinal n D g p values idx
    let base := y.regs Instances.output + ord * (6 + 2 * (n * D))
    let q := RecordProduct.recordQueries n D p idx
    let Q := RecordProduct.recordQueryCount n D p values idx
    5 + 3 * (n * n) ≤ y.regs Instances.heap ∧
      base + 6 ≤ y.regs Instances.heap ∧ q + 2 * Q ≤ y.regs Instances.heap ∧
      idx.piece * pieceSize D g ≤ n ∧
      (∀ j : Fin 6, y.mem (base + j.val) =
        ![idx.residue.val, idx.piece, q, Q, base + 6, base + 6 + n * D] j) ∧
      (∀ j < Q, y.mem (q + 2 * j) < n ∧ y.mem (q + 2 * j + 1) < n) ∧
      (∀ j < 5 + 3 * (n * n), y.mem j = initial.mem j) := by
  have record := RecordProduct.prepared_record values h hD hDn hg hp idx hidx
  have hpiece := ((mem_instanceIndices _ idx).mp hidx).2
  exact ⟨h.inputEnd_le_heap,
    le_trans (Nat.le_add_right _ _) record.recordEnd,
    record.queryEnd.trans h.output_le_heap, (piece_start_lt hD hg hpiece).le,
    record.descriptor, record.queryCoordinates,
    fun j hj => h.2.2.2.2.2.2.2.2.2.2.2 j (Or.inl hj)⟩

/-- A preserved original payload supplies the three signed row-major weight arrays. -/
theorem original_matrices {n D g p : ℕ} (values : List ℤ) {mem : ℕ → ℕ}
    (hprefix : ∀ j < 5 + 3 * (n * n), mem j =
      (Data.init (PreparationInput.input n D g p values) : Data 64).mem j) :
    ∀ a < n, ∀ b < n,
      mem (5 + (a * n + b)) = Signed.encode (values.getD (a * n + b) 0) ∧
      mem (5 + n * n + (a * n + b)) = Signed.encode (values.getD (n * n + (a * n + b)) 0) ∧
      mem (5 + n * n + n * n + (a * n + b)) =
        Signed.encode (values.getD (2 * (n * n) + (a * n + b)) 0) := by
  intro a ha b hb
  have hcell : a * n + b < n * n := by
    simpa only [Nat.mul_comm] using Nat.mul_add_lt_mul_of_lt_of_lt ha hb
  have word (j : ℕ) (hj : j < 3 * (n * n)) :
      mem (5 + j) = Signed.encode (values.getD j 0) :=
    (hprefix _ (Nat.add_lt_add_left hj _)).trans (PreparationInput.input_word n D g p values j)
  exact ⟨word _ (by lia),
    by simpa only [Nat.add_assoc] using word (n * n + (a * n + b)) (by lia),
    by simpa only [Nat.add_assoc, two_mul] using word (2 * (n * n) + (a * n + b)) (by lia)⟩

/-- Original magnitude bounds supply every original array entry, not merely a fitting
intermediate machine state. The implicit index equation is the producer's existing layout. -/
theorem original_magnitude {n A q : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hv : ∀ z ∈ values, z.natAbs ≤ A)
    (hq : q < 3 * (n * n)) : (values.getD q 0).natAbs ≤ A :=
  hv (values.getD q 0) (List.getD_mem 0 (by omega))

/-- One input magnitude bound applies to the entries of all three weight arrays. -/
theorem original_magnitudes {n A : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hv : ∀ z ∈ values, z.natAbs ≤ A) :
    ∀ a < n, ∀ b < n,
      (values.getD (a * n + b) 0).natAbs ≤ A ∧
      (values.getD (n * n + (a * n + b)) 0).natAbs ≤ A ∧
      (values.getD (2 * (n * n) + (a * n + b)) 0).natAbs ≤ A := by
  intro a ha b hb
  have hcell : a * n + b < n * n := by
    simpa only [Nat.mul_comm] using Nat.mul_add_lt_mul_of_lt_of_lt ha hb
  exact ⟨original_magnitude values hlen hv (by lia), original_magnitude values hlen hv (by lia),
    original_magnitude values hlen hv (by lia)⟩

private theorem productBank_injective : Function.Injective productBank :=
  fun _ _ h => Fin.ext (congrArg (fun k : Fin 400 => k.val) h)

/-- Combined physical word/address envelope required by the product-and-verifier composition
at heap base `heap`, query count `Q` and product-answer offset `offset`. -/
abbrev witnessWindow (n d g heap Q offset : ℕ) : ℕ :=
  4 * heap + 4 * CallableProduct.windowSize n Q + offset + 4 * Q + 4 * d +
    2 * (n * d) + 9 * (n * n) + 4 * n + g + 4096

/-- Shared postcondition of executing 400-register product-and-verifier program `prog` with
product instruction budget `productTime qs`: exact scan/verdict accounting, signed product answers,
original-coordinate witness soundness and caller memory/register frames. -/
abbrev WitnessPost (prog : Code .standard 400) {w m n g p : ℕ} (hD : 16 ≤ D m) (hN : D m ^ 18 ≤ n)
    (values : ℕ → ℤ) (AB BC AC : ℕ → ℕ → ℤ) (x : Data 400) (idx : InstanceIndex p)
    (productTime : List (Fin n × Fin n) → ℕ) : Prop :=
  let hn : 0 < n := lt_of_lt_of_le (by omega : 0 < D m)
    ((Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN)
  let q := RecordProduct.recordQueries n (D m) p idx
  let Q := RecordProduct.recordQueryCount n (D m) p values idx
  let qs := RecordProduct.decodedQueries hn x.mem q Q
  let first := idx.piece * pieceSize (D m) g
  let length := min (pieceSize (D m) g) (n - first)
  ∃ y S, ExecWithin (w + 2) prog x y
      (productTime qs + 5 * Nat.sqrt (D m) + 8 * Q +
        (42 * length + 28) * S + 52) ∧
    y.regs Reg.scans = S ∧ (y.regs Reg.found = 0 ∨ y.regs Reg.found = 1) ∧
    S ≤ Nat.count (fun j => y.mem (y.regs (productBank RecordProduct.Reg.result) + j) ≠ 0 ∧
      ∀ c : Fin length,
        AB (x.mem (q + 2 * j)) (x.mem (q + 2 * j + 1)) +
          BC (x.mem (q + 2 * j + 1)) (first + c.val) +
          AC (x.mem (q + 2 * j)) (first + c.val) ≠ 0) Q + y.regs Reg.found ∧
    (y.regs Reg.found = 1 ↔ ∃ j < Q,
      y.mem (y.regs (productBank RecordProduct.Reg.result) + j) ≠ 0 ∧
      ∃ c, first ≤ c ∧ c < first + length ∧
        AB (x.mem (q + 2 * j)) (x.mem (q + 2 * j + 1)) +
          BC (x.mem (q + 2 * j + 1)) c + AC (x.mem (q + 2 * j)) c = 0) ∧
    (∀ j : Fin qs.length,
      y.mem (y.regs (productBank RecordProduct.Reg.result) + j.val) = Signed.encode
        ((RecordProduct.leftMatrix m n g p values idx *
          RecordProduct.rightMatrix m n g p values idx) (qs.get j).1 (qs.get j).2)) ∧
    (y.regs Reg.found = 1 →
      y.regs Reg.witnessA < n ∧ y.regs Reg.witnessB < n ∧
      first ≤ y.regs Reg.witnessC ∧ y.regs Reg.witnessC < first + length ∧
      AB (y.regs Reg.witnessA) (y.regs Reg.witnessB) +
        BC (y.regs Reg.witnessB) (y.regs Reg.witnessC) +
        AC (y.regs Reg.witnessA) (y.regs Reg.witnessC) = 0 ∧
      ∃ j < Q, y.regs Reg.witnessA = x.mem (q + 2 * j) ∧
        y.regs Reg.witnessB = x.mem (q + 2 * j + 1)) ∧
    (∀ u, u < x.regs (productBank 42) ∨
      x.regs (productBank 42) + CallableProduct.windowSize n Q ≤ u → y.mem u = x.mem u) ∧
    (∀ j : Fin 320, j.val < 65 → y.regs (productBank j) = x.regs (productBank j))

/-- Compose a proved product execution with the real consumer. The actual result offset,
exact signed answers, outside-window frame and producer registers are the only product
postconditions used. The selected physical descriptor need not retain any other record.
Concrete callers discharge the product premise with their actual programs. -/
theorem exec_after_record_product {w U m n g p i : ℕ} (values : ℕ → ℤ)
    (AB BC AC : ℕ → ℕ → ℤ) (x : Data 400)
    (hD : 16 ≤ D m) (hN : D m ^ 18 ≤ n)
    (hheaderD : x.mem 1 = D m) (hheaderG : x.mem 2 = g)
    (hheaderN : x.mem 3 = n)
    (idx : InstanceIndex p)
    (hi : x.regs (productBank RecordProduct.Reg.ordinal) = i)
    (hview :
      let heap := x.regs (productBank 42)
      let base := x.regs (productBank (RecordProduct.producerBank Instances.output)) +
        i * (6 + 2 * (n * D m))
      let q := RecordProduct.recordQueries n (D m) p idx
      let Q := RecordProduct.recordQueryCount n (D m) p values idx
      5 + 3 * (n * n) ≤ heap ∧ base + 6 ≤ heap ∧ q + 2 * Q ≤ heap ∧
        idx.piece * pieceSize (D m) g ≤ n ∧
        (∀ j : Fin 6, x.mem (base + j.val) =
          ![idx.residue.val, idx.piece, q, Q, base + 6, base + 6 + n * D m] j) ∧
        (∀ j < Q, x.mem (q + 2 * j) < n ∧ x.mem (q + 2 * j + 1) < n))
    (hmem : ∀ a < n, ∀ b < n,
      x.mem (5 + (a * n + b)) = Signed.encode (AB a b) ∧
      x.mem (5 + n * n + (a * n + b)) = Signed.encode (BC a b) ∧
      x.mem (5 + n * n + n * n + (a * n + b)) = Signed.encode (AC a b))
    (hmag : ∀ a < n, ∀ b < n,
      (AB a b).natAbs ≤ U ∧ (BC a b).natAbs ≤ U ∧ (AC a b).natAbs ≤ U)
    (hU : GenericRAM.Signed.Fits w (2 * U : ℕ))
    (product : Code .standard 320) (T offset : ℕ)
    (hproduct :
      let hn : 0 < n := lt_of_lt_of_le (by omega : 0 < D m)
        ((Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN)
      let q := RecordProduct.recordQueries n (D m) p idx
      let Q := RecordProduct.recordQueryCount n (D m) p values idx
      let qs := RecordProduct.decodedQueries hn x.mem q Q
      ∃ r : Data 320,
        ExecWithin (w + 2) product (x.comap productBank) r T ∧
        r.regs RecordProduct.Reg.result = x.regs (productBank 42) + offset ∧
        (∀ j : Fin qs.length,
          r.mem (x.regs (productBank 42) + offset + j.val) = Signed.encode
            ((RecordProduct.leftMatrix m n g p values idx *
              RecordProduct.rightMatrix m n g p values idx) (qs.get j).1 (qs.get j).2)) ∧
        (∀ u, u < x.regs (productBank 42) ∨
          x.regs (productBank 42) + CallableProduct.windowSize n Q ≤ u →
          r.mem u = x.mem u) ∧
        (∀ j : Fin 320, j.val < 65 → r.regs j = x.regs (productBank j)))
    (hfit : Fits (w + 2) (witnessWindow n (D m) g (x.regs (productBank 42))
      (RecordProduct.recordQueryCount n (D m) p values idx) offset)) :
    WitnessPost (.seq (product.rename productBank) consume) (w := w) (g := g) hD hN values
      AB BC AC x idx (fun _ => T) := by
  let heap := x.regs (productBank 42)
  let q := RecordProduct.recordQueries n (D m) p idx
  let Q := RecordProduct.recordQueryCount n (D m) p values idx
  let base := x.regs (productBank (RecordProduct.producerBank Instances.output)) +
    i * (6 + 2 * (n * D m))
  let out := heap + offset
  change Fits (w + 2) (4 * heap + 4 * CallableProduct.windowSize n Q +
    offset + 4 * Q + 4 * D m +
    2 * (n * D m) + 9 * (n * n) + 4 * n + g + 4096) at hfit
  have hDn : D m ≤ n := (Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN
  have hn : 0 < n := lt_of_lt_of_le (by omega) hDn
  let qs := RecordProduct.decodedQueries hn x.mem q Q
  obtain ⟨hinputEnd, hrec, hq, hfirst, hv, hcoords⟩ := hview
  obtain ⟨r, hr, rr, rvalues, rmem, rregs⟩ := hproduct
  let s := r.extend productBank x
  have hs : ExecWithin (w + 2) (product.rename productBank) x s
      T := hr.rename productBank_injective
  have sr (j : Fin 320) : s.regs (productBank j) = r.regs j :=
    productBank_injective.extend_apply _ _ j
  have sm (u : ℕ) (hu : u < heap) : s.mem u = x.mem u := rmem u (Or.inl hu)
  have snative (j : Fin 320) (hj : j.val < 65) :
      s.regs (productBank j) = x.regs (productBank j) := (sr j).trans (rregs j hj)
  have sout : s.regs (productBank RecordProduct.Reg.result) = out :=
    (sr RecordProduct.Reg.result).trans rr
  let v : Fin 6 → ℕ := ![idx.residue.val, idx.piece, q, Q, base + 6, base + 6 + n * D m]
  have hread (j : Fin 6) : s.mem (base + j.val) = v j :=
    (sm _ (by have := j.isLt; omega)).trans (hv j)
  have hquery : ∀ j < Q, s.mem (q + 2 * j) = x.mem (q + 2 * j) ∧
      s.mem (q + 2 * j + 1) = x.mem (q + 2 * j + 1) ∧
      x.mem (q + 2 * j) < n ∧ x.mem (q + 2 * j + 1) < n := fun j hj =>
    ⟨sm _ (by omega), sm _ (by omega), hcoords j hj⟩
  have smem : ∀ a < n, ∀ b < n,
      s.mem (5 + (a * n + b)) = Signed.encode (AB a b) ∧
      s.mem (5 + n * n + (a * n + b)) = Signed.encode (BC a b) ∧
      s.mem (5 + n * n + n * n + (a * n + b)) = Signed.encode (AC a b) := by
    intro a ha b hb
    simpa only [sm _ (by stride_omega : 5 + (a * n + b) < heap),
      sm _ (by stride_omega : 5 + n * n + (a * n + b) < heap),
      sm _ (by stride_omega : 5 + n * n + n * n + (a * n + b) < heap)] using hmem a ha b hb
  obtain ⟨y, S, he, ym, ys, hS, yf, yiff, yw, frame⟩ := exec_consume AB BC AC
    (fun j => x.mem (q + 2 * j)) (fun j => x.mem (q + 2 * j + 1)) s v
    ((sm 1 (by omega)).trans hheaderD)
    ((sm 2 (by omega)).trans hheaderG)
    ((sm 3 (by omega)).trans hheaderN)
    ((snative _ (by decide)).trans hi) (snative _ (by decide)) sout hrec hread hfirst
    hquery smem hmag hU (hfit.of_le (by
      change heap + out + q + 4 * Q + 4 * D m + 2 * (n * D m) +
        9 * (n * n) + 4 * n + g + 2048 ≤ _
      dsimp only [out]
      omega))
  change ExecWithin (w + 2) consume s y
    (5 * Nat.sqrt (D m) + 8 * Q +
      (42 * min (pieceSize (D m) g) (n - idx.piece * pieceSize (D m) g) + 28) * S + 52) at he
  change S ≤ Nat.count (fun j => s.mem (out + j) ≠ 0 ∧
    ∀ c : Fin (min (pieceSize (D m) g) (n - idx.piece * pieceSize (D m) g)),
      AB (x.mem (q + 2 * j)) (x.mem (q + 2 * j + 1)) +
        BC (x.mem (q + 2 * j + 1)) (idx.piece * pieceSize (D m) g + c.val) +
        AC (x.mem (q + 2 * j)) (idx.piece * pieceSize (D m) g + c.val) ≠ 0) Q + y.regs Reg.found
      at hS
  simp_rw [show v 1 = idx.piece from rfl, show v 3 = Q from rfl] at yiff
  have hexe : ExecWithin (w + 2) (.seq (product.rename productBank) consume) x y
      (T + 5 * Nat.sqrt (D m) + 8 * Q +
        (42 * min (pieceSize (D m) g) (n - idx.piece * pieceSize (D m) g) + 28) * S + 52) :=
    (hs.seq he).mono (by omega)
  refine ⟨y, S, hexe, ys, yf, ?_, ?_,
    fun j => by rw [frame _ (by decide), sout, ym]; exact rvalues j, ?_,
    fun u hu => by rw [ym]; exact rmem u hu,
    fun j hj => (frame _ (by change j.val < 320; omega)).trans (snative j hj)⟩
  · simpa only [ym, frame (productBank RecordProduct.Reg.result) (by decide), sout] using hS
  · simpa only [ym, frame (productBank RecordProduct.Reg.result) (by decide), sout] using yiff
  · intro hy
    obtain ⟨j, hj, -, hwa, hwb, hlo, hhi, hz⟩ := yw hy
    obtain ⟨ha, hb⟩ := hcoords j hj
    exact ⟨by simpa only [hwa] using ha, by simpa only [hwb] using hb,
      hlo, hhi, by simpa only [hwa, hwb] using hz, j, hj, hwa, hwb⟩

/-- Compose a proved product execution with the real consumer. The actual result offset,
exact signed answers, outside-window frame and producer registers are the only product
postconditions used. Concrete callers discharge this premise with their actual programs. -/
theorem exec_after_product {w U m n g p : ℕ} (values : ℕ → ℤ)
    (AB BC AC : ℕ → ℕ → ℤ) (initial : Data 64) (x : Data 400)
    (h : Instances.Output n (D m) g p values initial
      ((x.comap productBank).comap RecordProduct.producerBank))
    (hD : 16 ≤ D m) (hg : 1 ≤ g) (hp : p ≠ 0) (hN : D m ^ 18 ≤ n)
    (hheaderD : initial.mem 1 = D m) (hheaderG : initial.mem 2 = g)
    (hheaderN : initial.mem 3 = n)
    (idx : InstanceIndex p)
    (hidx : idx ∈ instanceIndices (fun a b : Fin n => values (pairIndex (a, b))) (D m) g p)
    (hi : x.regs (productBank RecordProduct.Reg.ordinal) =
      RecordProduct.recordOrdinal n (D m) g p values idx)
    (hmem : ∀ a < n, ∀ b < n,
      x.mem (5 + (a * n + b)) = Signed.encode (AB a b) ∧
      x.mem (5 + n * n + (a * n + b)) = Signed.encode (BC a b) ∧
      x.mem (5 + n * n + n * n + (a * n + b)) = Signed.encode (AC a b))
    (hmag : ∀ a < n, ∀ b < n,
      (AB a b).natAbs ≤ U ∧ (BC a b).natAbs ≤ U ∧ (AC a b).natAbs ≤ U)
    (hU : GenericRAM.Signed.Fits w (2 * U : ℕ))
    (product : Code .standard 320) (T offset : ℕ)
    (hproduct :
      let hn : 0 < n := lt_of_lt_of_le (by omega : 0 < D m)
        ((Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN)
      let q := RecordProduct.recordQueries n (D m) p idx
      let Q := RecordProduct.recordQueryCount n (D m) p values idx
      let qs := RecordProduct.decodedQueries hn x.mem q Q
      ∃ r : Data 320,
        ExecWithin (w + 2) product (x.comap productBank) r T ∧
        r.regs RecordProduct.Reg.result = x.regs (productBank 42) + offset ∧
        (∀ j : Fin qs.length,
          r.mem (x.regs (productBank 42) + offset + j.val) = Signed.encode
            ((RecordProduct.leftMatrix m n g p values idx *
              RecordProduct.rightMatrix m n g p values idx) (qs.get j).1 (qs.get j).2)) ∧
        (∀ u, u < x.regs (productBank 42) ∨
          x.regs (productBank 42) + CallableProduct.windowSize n Q ≤ u →
          r.mem u = x.mem u) ∧
        (∀ j : Fin 320, j.val < 65 → r.regs j = x.regs (productBank j)))
    (hfit : Fits (w + 2) (witnessWindow n (D m) g (x.regs (productBank 42))
      (RecordProduct.recordQueryCount n (D m) p values idx) offset)) :
    WitnessPost (.seq (product.rename productBank) consume) (w := w) (g := g) hD hN values
      AB BC AC x idx (fun _ => T) := by
  obtain ⟨hinputEnd, hrec, hq, hfirst, hv, hcoords, hprefix⟩ :=
    record_view values initial _ h hD
      ((Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN) hg hp idx hidx
  exact exec_after_record_product values AB BC AC x hD hN
    ((hprefix 1 (by omega)).trans hheaderD)
    ((hprefix 2 (by omega)).trans hheaderG)
    ((hprefix 3 (by omega)).trans hheaderN) idx hi
    ⟨hinputEnd, hrec, hq, hfirst, hv, hcoords⟩ hmem hmag hU product T offset hproduct hfit

/-- Product-and-verifier program for an arbitrary `RecordBackend`. -/
abbrev RecordBackend.witnessProgram (B : RecordProduct.RecordBackend) : Code .standard 400 :=
  .seq (B.program.rename productBank) consume

/-- Generic product-and-verifier execution from one producer output for any `RecordBackend`. -/
theorem RecordBackend.exec_witness_of_output (B : RecordProduct.RecordBackend) {w U m n g p : ℕ}
    (values : ℕ → ℤ) (AB BC AC : ℕ → ℕ → ℤ) (initial : Data 64) (x : Data 400)
    (h : Instances.Output n (D m) g p values initial
      ((x.comap productBank).comap RecordProduct.producerBank))
    (hD : 16 ≤ D m) (hg : 1 ≤ g) (hp : p ≠ 0) (hN : D m ^ 18 ≤ n)
    (hheaderD : initial.mem 1 = D m) (hheaderG : initial.mem 2 = g)
    (hheaderN : initial.mem 3 = n)
    (idx : InstanceIndex p)
    (hidx : idx ∈ instanceIndices (fun a b : Fin n => values (pairIndex (a, b))) (D m) g p)
    (hi : x.regs (productBank RecordProduct.Reg.ordinal) =
      RecordProduct.recordOrdinal n (D m) g p values idx)
    (hmem : ∀ a < n, ∀ b < n,
      x.mem (5 + (a * n + b)) = Signed.encode (AB a b) ∧
      x.mem (5 + n * n + (a * n + b)) = Signed.encode (BC a b) ∧
      x.mem (5 + n * n + n * n + (a * n + b)) = Signed.encode (AC a b))
    (hmag : ∀ a < n, ∀ b < n,
      (AB a b).natAbs ≤ U ∧ (BC a b).natAbs ≤ U ∧ (AC a b).natAbs ≤ U)
    (hU : GenericRAM.Signed.Fits w (2 * U : ℕ))
    (hfit : Fits (w + 2) (witnessWindow n (D m) g (x.regs (productBank 42))
      (RecordProduct.recordQueryCount n (D m) p values idx)
      (QueriedProduct.outputBase (B.level m) m n
        (RecordProduct.recordQueryCount n (D m) p values idx)))) :
    WitnessPost (RecordBackend.witnessProgram B) (w := w) (g := g) hD hN values AB BC AC x idx
      (B.timeBound m) := by
  apply RecordWitness.exec_after_product values AB BC AC initial x h hD hg hp hN
    hheaderD hheaderG hheaderN idx hidx hi hmem hmag hU
    B.program _ (QueriedProduct.outputBase (B.level m) m n
      (RecordProduct.recordQueryCount n (D m) p values idx)) ?_ hfit
  obtain ⟨r, hr, rr, rv, rm, rg, -⟩ := B.exec_of_output values initial
    (x.comap productBank) h hD hg hp hN hheaderD hheaderN idx hidx hi
    (hfit.of_le (by
      change 2 * x.regs (productBank 42) +
        4 * CallableProduct.windowSize n
          (RecordProduct.recordQueryCount n (D m) p values idx) + 1024 ≤ witnessWindow _ _ _ _ _ _
      unfold witnessWindow
      omega))
  refine ⟨r, hr, ?_, ?_, ?_, rg⟩
  · simpa only [RecordProduct.decodedQueries_length, Data.comap_regs] using rr
  · simpa only [RecordProduct.decodedQueries_length, Data.comap_regs, Data.comap_mem,
      Nat.add_assoc] using rv
  · simpa only [RecordProduct.decodedQueries_length, Data.comap_regs, Data.comap_mem] using rm

/-- Execute the actual product and verifier from one genuine producer output. No product
execution, accepted-pair list, witness or time certificate is a hypothesis. -/
theorem exec_of_output {w U m n g p : ℕ} (values : ℕ → ℤ)
    (AB BC AC : ℕ → ℕ → ℤ) (initial : Data 64) (x : Data 400)
    (h : Instances.Output n (D m) g p values initial
      ((x.comap productBank).comap RecordProduct.producerBank))
    (hD : 16 ≤ D m) (hg : 1 ≤ g) (hp : p ≠ 0) (hN : D m ^ 18 ≤ n)
    (hheaderD : initial.mem 1 = D m) (hheaderG : initial.mem 2 = g)
    (hheaderN : initial.mem 3 = n)
    (idx : InstanceIndex p)
    (hidx : idx ∈ instanceIndices (fun a b : Fin n => values (pairIndex (a, b))) (D m) g p)
    (hi : x.regs (productBank RecordProduct.Reg.ordinal) =
      RecordProduct.recordOrdinal n (D m) g p values idx)
    (hmem : ∀ a < n, ∀ b < n,
      x.mem (5 + (a * n + b)) = Signed.encode (AB a b) ∧
      x.mem (5 + n * n + (a * n + b)) = Signed.encode (BC a b) ∧
      x.mem (5 + n * n + n * n + (a * n + b)) = Signed.encode (AC a b))
    (hmag : ∀ a < n, ∀ b < n,
      (AB a b).natAbs ≤ U ∧ (BC a b).natAbs ≤ U ∧ (AC a b).natAbs ≤ U)
    (hU : GenericRAM.Signed.Fits w (2 * U : ℕ))
    (hfit : Fits (w + 2) (witnessWindow n (D m) g (x.regs (productBank 42))
      (RecordProduct.recordQueryCount n (D m) p values idx)
      (QueriedProduct.outputBase (19 * m) m n
        (RecordProduct.recordQueryCount n (D m) p values idx)))) :
    WitnessPost program (w := w) (g := g) hD hN values AB BC AC x idx
      (RecordProduct.timeBound (m := m)) :=
  RecordBackend.exec_witness_of_output RecordProduct.backend values AB BC AC initial x h hD hg hp
    hN hheaderD hheaderG hheaderN idx hidx hi hmem hmag hU hfit

/-- Numerical envelope in original dimensions and weight magnitude; it covers all recovery
setup and calls after the genuine producer has established its own word/address bound. -/
@[expose] def envelope (n D g p A : ℕ) : ℕ :=
  64 * (PreparationInput.wordBound n D g p A + CallableProduct.windowSize n (n ^ 2) +
    n * D + n ^ 2 + n + g + D + A + 4096)

/-- Physical width for the same fixed native program at every larger admitted word size. -/
@[expose] def admissionWidth (n D g p A : ℕ) : ℕ :=
  max (RecordProduct.admissionWidth n D g p A) (Nat.clog 2 (envelope n D g p A)) + 3

/-- The initialized native threshold is positive for every original scalar tuple. -/
theorem admissionWidth_pos (n D g p A : ℕ) : 0 < admissionWidth n D g p A := by
  unfold admissionWidth
  omega

/-- The existing product's output slice precedes its admitted virtual-window boundary. -/
theorem outputBase_lt_window {m n Q : ℕ} (hN : D m ^ 18 ≤ n) :
    QueriedProduct.outputBase (19 * m) m n Q < CallableProduct.windowSize n Q :=
  (QueriedProduct.outputBase_le_wordBudget (19 * m) m n Q).trans_lt
    (CallableProduct.source_admission hN).2.2

/-- Every pointer and temporary of a per-record caller fits from the original producer word
bound and the actual chunk count, once the caller's output slice `out` precedes the product
window. Shared by the plain and box witness callers, which differ only in that slice. -/
theorem physical_fits_of_lt_window {w n d g p A heap Q out : ℕ}
    (hheap : heap ≤ PreparationInput.wordBound n d g p A) (hQ : Q ≤ n ^ 2)
    (hout : out < CallableProduct.windowSize n Q) (hW : admissionWidth n d g p A ≤ w + 2) :
    Fits (w + 2) (witnessWindow n d g heap Q out) := by
  have hwindow : CallableProduct.windowSize n Q ≤ CallableProduct.windowSize n (n ^ 2) :=
    CallableProduct.windowSize_mono_right n hQ
  have hout := hout.le.trans hwindow
  have he : Fits (w + 2) (envelope n d g p A) := by
    exact fits_of_clog_lt (by unfold admissionWidth at hW; omega)
  apply he.of_le
  unfold witnessWindow envelope
  rw [pow_two] at hQ hwindow hout ⊢
  omega

/-- Every pointer and temporary of the actual per-record caller fits from the original
producer word bound and the actual chunk count. No intermediate fit certificate is supplied. -/
theorem physical_fits {w m n g p A heap Q : ℕ}
    (hheap : heap ≤ PreparationInput.wordBound n (D m) g p A)
    (hQ : Q ≤ n ^ 2) (hN : D m ^ 18 ≤ n)
    (hW : admissionWidth n (D m) g p A ≤ w + 2) :
    Fits (w + 2) (witnessWindow n (D m) g heap Q
      (QueriedProduct.outputBase (19 * m) m n Q)) :=
  physical_fits_of_lt_window hheap hQ (outputBase_lt_window hN) hW

/-- Two signed additions use the original envelope `2A`; the physical compiler extension
is included in the same original-input threshold. -/
theorem signed_fits {w n D g p A : ℕ} (hW : admissionWidth n D g p A ≤ w + 2) :
    GenericRAM.Signed.Fits w (2 * A : ℕ) := by
  have hw : Nat.clog 2 (envelope n D g p A) + 1 ≤ w := by
    unfold admissionWidth at hW
    omega
  have he : 2 * A < envelope n D g p A := by unfold envelope; omega
  have ht : 2 * A < 2 ^ (w - 1) := fits_of_lt_clog_le he (by omega)
  refine ⟨by omega, ?_, by exact_mod_cast ht⟩
  have hz : (0 : ℤ) ≤ (2 * A : ℕ) := by exact_mod_cast Nat.zero_le (2 * A)
  have hp : (0 : ℤ) ≤ 2 ^ (w - 1) := by positivity
  omega

/-- Every admitted physical width can be chosen logarithmic in original size. The positive
constant is explicit for each original magnitude exponent; geometry is not weakened. -/
theorem admissionWidth_le_log {n D g p A κ : ℕ} (hn : 1 ≤ n)
    (hD : D ≤ n) (hg : g ≤ n) (hp : p ≤ n) (hA : A ≤ (n + 2) ^ κ) :
    admissionWidth n D g p A ≤ (257 * κ + 5909) * Nat.clog 2 (n + 2) := by
  let b := n + 2
  let E := 2 * κ + 512
  have hb : 2 ≤ b := by dsimp only [b]; omega
  have hb1 : 1 ≤ b := by omega
  have hP : PreparationInput.wordBound n D g p A ≤ b ^ E :=
    (PreparationInput.wordBound_le_pow hn hD hg hp hA).trans
      (Nat.pow_le_pow_right hb1 (by dsimp only [E]; omega))
  have hfour : 2 * (n + n ^ 2 + 3) ≤ b ^ 4 := by
    dsimp only [b]
    nlinarith only [Nat.zero_le (n ^ 4), Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2)]
  have hM : CallableProduct.windowSize n (n ^ 2) ≤ b ^ E := by
    calc
      _ ≤ (2 * (n + n ^ 2 + 3)) ^ 128 := CallableProduct.windowSize_le n (n ^ 2)
      _ ≤ ((b ^ 2) ^ 2) ^ 128 := Nat.pow_le_pow_left (hfour.trans_eq (Nat.pow_mul b 2 2)) 128
      _ = (b ^ 2) ^ 256 := (Nat.pow_mul (b ^ 2) 2 128).symm
      _ ≤ (b ^ 2) ^ (κ + 256) := Nat.pow_le_pow_right (Nat.pow_pos hb1)
        (Nat.le_add_left 256 κ)
      _ = b ^ E := by rw [← Nat.pow_mul, (by dsimp only [E]; omega : 2 * (κ + 256) = E)]
  have hn2 : n ^ 2 ≤ b ^ E :=
    (Nat.pow_le_pow_left (by dsimp only [b]; omega) 2).trans
      (Nat.pow_le_pow_right hb1 (by dsimp only [E]; omega))
  have hAE : A ≤ b ^ E := hA.trans
    (Nat.pow_le_pow_right hb1 (by dsimp only [E]; omega))
  have hconst : 4096 ≤ b ^ E := (show 4096 ≤ (2 : ℕ) ^ 12 by decide).trans
    ((Nat.pow_le_pow_left hb 12).trans
      (Nat.pow_le_pow_right hb1 (by dsimp only [E]; omega)))
  have hsum : envelope n D g p A ≤ 576 * b ^ E := by
    have hnE : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
    have hprod : n * D ≤ n ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_left n hD
    unfold envelope
    omega
  have henvelope : envelope n D g p A ≤ b ^ (2 * κ + 522) := by
    calc
      _ ≤ 576 * b ^ E := hsum
      _ ≤ b ^ 10 * b ^ E := Nat.mul_le_mul_right _
        ((show 576 ≤ (2 : ℕ) ^ 10 by decide).trans (Nat.pow_le_pow_left hb 10))
      _ = b ^ (2 * κ + 522) := by
        rw [← Nat.pow_add, (by dsimp only [E]; omega : 10 + E = 2 * κ + 522)]
  have hlog' : Nat.clog 2 (envelope n D g p A) ≤ (257 * κ + 5906) * Nat.clog 2 b := by
    rw [Nat.clog_le_iff_le_pow (by decide), mul_comm, Nat.pow_mul]
    exact henvelope.trans ((Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) b) _).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)))
  have hmax := max_le (RecordProduct.admissionWidth_le_log hn hD hg hp hA) hlog'
  have hpositive : 1 ≤ Nat.clog 2 b := Nat.clog_pos (by decide) (by omega : 1 < b)
  unfold admissionWidth
  dsimp only [b] at hmax hpositive
  nlinarith only [hmax, hpositive]

/-- Original-input prefix word/address envelope, independent of the caller's larger width. -/
@[expose] def wordBound (n D g p A : ℕ) : ℕ := 2 ^ admissionWidth n D g p A

/-- All prefix words and memory support have a fixed polynomial envelope for each κ. -/
theorem wordBound_le_pow {n D g p A κ : ℕ} (hn : 1 ≤ n)
    (hD : D ≤ n) (hg : g ≤ n) (hp : p ≤ n) (hA : A ≤ (n + 2) ^ κ) :
    wordBound n D g p A ≤ (n + 2) ^ (514 * κ + 11818) :=
  (Nat.pow_le_pow_right (by decide) (admissionWidth_le_log hn hD hg hp hA)).trans
    (two_pow_mul_clog_le_pow (by omega) (by omega))

end Cslib.Algorithms.WordRAM.ExactTriangle.RecordWitness
