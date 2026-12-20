/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.QuerySpec
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.Residues
public import CslibFrontier.Computability.WordRAM.NatSqrt
public import Mathlib.Data.List.GetD
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Computing an ExactTriangle instance catalogue

This module builds the complete native preparation prefix from signed weights to the concatenated
query-chunk catalogue:

* `Parameters.program` computes the integer splitting parameters `sOf`, `queryCap`, `pieceSize`
  and `numPieces` via charged native square roots and integer arithmetic.
* `ResidueClasses.program` / `ResidueClasses.programAt` reads an unsigned `(n,p)` header followed
  by the three signed `n×n` weight matrices, runs the signed residue kernel on every weight, and
  enumerates the A–B residue classes into count and coordinate arrays.
* `Catalogue.program` takes the fixed `(D,g,n,p)` header followed by the three signed weight
  matrices, computes residues and query classes, computes the splitting parameters from `D,g,n`,
  and concatenates the actual query-chunk descriptors. The caller supplies neither the parameters
  nor a class, prefix or descriptor table. Subsequent matrix preparation consumes this catalogue.

The modulus remains a supplied positive argument; prime selection belongs to the outer
ExactTriangle host.

## Main definitions

* `Parameters.program`: fixed fifteen-register parameter computation.
* `ResidueClasses.input`: the mixed unsigned-header/signed-weight encoding.
* `ResidueClasses.programAt`: residue/class preparation at a fixed caller header offset.
* `ResidueClasses.program`: fixed thirty-two-register native residue/class preparation.
* `ResidueClasses.addressBound`: explicit arithmetic and allocation bound.
* `Catalogue.program`: fixed thirty-two-register native catalogue computation.
* `Catalogue.budget`: input-derived numeric bound for arithmetic and allocated addresses.
* `Catalogue.cost`: charged cost before the final halt.
* `Catalogue.Output`: computed parameters, residues, queries, descriptors and memory frame.

## Main results

* `Parameters.exec`: exact splitting parameters, word fits, cost and unchanged-memory frame.
* `ResidueClasses.exec_at`: callable execution from a fixed caller header.
* `ResidueClasses.exec_input`: initialized execution, residues, class counts, queries and frame.
* `Catalogue.exec_at`: actual execution from the fixed input header, exact parameters, residue
  and query readback, concatenated descriptors and a combined memory frame.

## References

The class/query layout follows the pinned
[Theorem 17 construction](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Programs/Sec3/Theorem17/Instances/Classes.lean).
The native composition and instruction bounds are original.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.Parameters

open Cslib.WordRAM Cslib.Algorithms.ExactTriangle

/-- Square-root input and arithmetic scratch. -/
abbrev arg : Fin 15 := 0
/-- Square-root result. -/
abbrev root : Fin 15 := 1
/-- Input matrix side. -/
abbrev size : Fin 15 := 6
/-- Target middle dimension. -/
abbrev dimension : Fin 15 := 7
/-- Piece-size divisor. -/
abbrev divisor : Fin 15 := 8
/-- Output floor square root of the middle dimension. -/
abbrev middleRoot : Fin 15 := 9
/-- Output query chunk capacity. -/
abbrev capacity : Fin 15 := 10
/-- Output maximum piece length. -/
abbrev pieceLength : Fin 15 := 11
/-- Output number of pieces. -/
abbrev pieces : Fin 15 := 12
/-- Square of the outer dimension. -/
abbrev area : Fin 15 := 13
/-- Constant one, outside the square-root register bank. -/
abbrev one : Fin 15 := 14

private abbrev sqrtReg : Fin 6 → Fin 15 := Fin.castLE (by decide)

private theorem sqrtReg_injective : Function.Injective sqrtReg := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin 15 => k.val) h)

/-- Reused charged integer square root. -/
def squareRoot : Code .standard 15 := NatSqrt.program.rename (Fin.castLE (by decide))

/-- Runtime arithmetic between the square roots. -/
def between : Code .standard 15 := ram[
  middleRoot ← root; area ← size * size; arg ← area * area; arg ← arg / dimension ]

/-- Both natural ceilings use the existing `(a+b-1)/b` convention, including zero divisors. -/
def finish : Code .standard 15 := ram[
  capacity ← root; pieceLength ← middleRoot + divisor; pieceLength ← pieceLength - one;
  pieceLength ← pieceLength / divisor; pieces ← size + pieceLength;
  pieces ← pieces - one; pieces ← pieces / pieceLength ]

/-- Fixed code; only the square-root loops depend on the runtime inputs. -/
def program : Code .standard 15 :=
  .seq (ram[ one ← #1; arg ← dimension ])
    (.seq squareRoot (.seq between (.seq squareRoot finish)))

/-- Fixed native code and no physical-width reads. -/
theorem program_fixed : program.size ≤ 64 ∧ ¬program.ReadsWidth := by decide

/-- Compute the finite splitting parameters from actual runtime dimensions. The two explicit
ceiling-addition fits cover their temporary sums, and the fourth-power bound covers the square
formed before dividing by `D`. The final halt is excluded. -/
theorem exec {w : ℕ} (x : Data 15)
    (hD : Fits w (4 * x.regs dimension + 4))
    (hN : Fits w (4 * ((x.regs size * x.regs size) * (x.regs size * x.regs size)) + 4))
    (hB : Fits w (sOf (x.regs dimension) + x.regs divisor))
    (hH : Fits w (x.regs size + pieceSize (x.regs dimension) (x.regs divisor))) :
    ∃ y, ExecWithin w program x y
        (5 * sOf (x.regs dimension) + 5 * queryCap (x.regs size) (x.regs dimension) + 27) ∧
      y.regs middleRoot = sOf (x.regs dimension) ∧
      y.regs capacity = queryCap (x.regs size) (x.regs dimension) ∧
      y.regs pieceLength = pieceSize (x.regs dimension) (x.regs divisor) ∧
      y.regs pieces = numPieces (x.regs size) (x.regs dimension) (x.regs divisor) ∧
      y.regs size = x.regs size ∧ y.regs dimension = x.regs dimension ∧
      y.regs divisor = x.regs divisor ∧ y.mem = x.mem := by
  let n := x.regs size
  let D := x.regs dimension
  let g := x.regs divisor
  have hnarea : n * n ≤ (n * n) * (n * n) := Nat.le_mul_self (n * n)
  have hquot : (n * n) * (n * n) / D ≤ (n * n) * (n * n) := Nat.div_le_self ..
  have hdivB : (sOf D + g - 1) / g ≤ sOf D + g := (Nat.div_le_self ..).trans (Nat.sub_le ..)
  unfold program squareRoot between finish
  wram_exec
  wram_call (NatSqrt.exec _ (by wram_simp; exact hD))
    canonical sqrtReg_injective with b ⟨hbroot, -, hbm, -⟩
  wram_simp at hbroot hbm
  have hbroot' : b.regs 1 = sOf D := hbroot
  wram_exec [hbroot']
  wram_call (NatSqrt.exec _ (by wram_simp; exact hN.of_le (by dsimp [n, D] at hquot ⊢; omega)))
    canonical sqrtReg_injective with d ⟨hdroot, -, hdm, -⟩
  wram_simp at hdroot hdm
  have hdroot' : d.regs 1 = queryCap n D := by
    simpa only [queryCap, pow_two] using hdroot
  have hH' : Fits w (n + (sOf D + g - 1) / g) := by
    simpa only [pieceSize, Nat.ceilDiv_eq_add_pred_div] using hH
  have hdivH' : (n + (sOf D + g - 1) / g - 1) / ((sOf D + g - 1) / g) ≤
      n + (sOf D + g - 1) / g := (Nat.div_le_self ..).trans (Nat.sub_le ..)
  wram_exec [hdroot', hbroot']
  refine ⟨?_, by wram_simp [hbroot']; rfl, by wram_simp [hdroot']; rfl,
    by wram_simp [pieceSize, Nat.ceilDiv_eq_add_pred_div]; rfl,
    by wram_simp [numPieces, pieceSize, Nat.ceilDiv_eq_add_pred_div]; rfl,
    by wram_simp, by wram_simp, by wram_simp, hdm.trans hbm⟩
  wram_simp [hbroot']
  simp only [sOf, queryCap, pow_two]
  omega

end Cslib.Algorithms.WordRAM.ExactTriangle.Parameters

namespace Cslib.Algorithms.WordRAM.ExactTriangle.ResidueClasses

open Cslib.WordRAM

open Cslib.Algorithms.WordRAM.ThreeSum.ChanHe

/-- Header cursor and class-scanner source register. -/
abbrev temp : Fin 32 := 0
/-- Class-scanner side register. -/
abbrev scanSize : Fin 32 := 2
/-- Signed-residue source register. -/
abbrev weightSrc : Fin 32 := 9
/-- Signed-residue destination register. -/
abbrev weightDst : Fin 32 := 10
/-- Signed-residue length register. -/
abbrev weightLen : Fin 32 := 11
/-- Signed modulus and subsequent class-count pointer register. -/
abbrev encodedMod : Fin 32 := 12
/-- Class-scanner query pointer register. -/
abbrev scanQueries : Fin 32 := 13
/-- Class-scanner modulus register. -/
abbrev scanModulus : Fin 32 := 14

/-- Unsigned side length. -/
abbrev size : Fin 32 := 24
/-- Unsigned positive modulus. -/
abbrev modulus : Fin 32 := 25
/-- Start of the signed weights. -/
abbrev weights : Fin 32 := 26
/-- Start of all three unsigned residue matrices. -/
abbrev residues : Fin 32 := 27
/-- Start of the computed class-count array. -/
abbrev counts : Fin 32 := 28
/-- Start of the class query blocks. -/
abbrev queries : Fin 32 := 29
/-- Area of one weight matrix. -/
abbrev area : Fin 32 := 30
/-- Constant one, preserved by both callees. -/
abbrev one : Fin 32 := 31

/-- Header followed by the three signed weight matrices in A–B, B–C, A–C order. -/
def input (n p : ℕ) (values : List ℤ) : List ℕ := [n, p] ++ values.map Signed.encode

/-- A fitting value covering every allocation endpoint and temporary for a caller header.
The adjacent header cells contain `n,p`, followed by the three signed matrices. -/
def addressBoundAt (header n p : ℕ) : ℕ :=
  header + 2 + 6 * (n * n) + p + 2 * (n * n) * p + 4

/-- The standard input places its `n,p` header immediately after the machine's length cell. -/
def addressBound (n p : ℕ) : ℕ := addressBoundAt 1 n p

private abbrev subBank (r : ℕ) (hr : r ≤ 24) : Fin r → Fin 32 := Fin.castLE (by omega)

private theorem subBank_injective (r : ℕ) (hr : r ≤ 24) : (subBank r hr).Injective :=
  fun _ _ h => Fin.ext (congrArg (fun k : Fin 32 => k.val) h)

/-- The existing signed residue conversion, including unsigned decoding of each remainder. -/
def reduce : Code .standard 32 := Residues.program.rename (Fin.castLE (by decide))

/-- Reuse the complete native class scanner. -/
def classify : Code .standard 32 := Classes.program.rename (Fin.castLE (by decide))

/-- Read a fixed caller header and compute all array bases, lengths and the encoded modulus.
The offset is a code parameter; the complete ET caller uses one fixed input format. -/
def setupAt (header : ℕ) : Code .standard 32 := ram[
  one ← #1; temp ← #header; size ← *temp; temp ← temp + one; modulus ← *temp;
  weights ← #(header + 2); area ← size * size; weightLen ← area + area;
  weightLen ← weightLen + area;
  weightSrc ← weights; weightDst ← weights + weightLen; residues ← weightDst;
  counts ← residues + weightLen; queries ← counts + modulus; encodedMod ← modulus + modulus ]

/-- Read the standard initialized input header. -/
def setup : Code .standard 32 := setupAt 1

/-- Deliver the five actual scanner arguments after residue conversion. -/
def deliver : Code .standard 32 := ram[
  temp ← residues; scanSize ← size; encodedMod ← counts;
  scanQueries ← queries; scanModulus ← modulus ]

/-- Native setup, reduction and enumeration for a fixed caller header. -/
def programAt (header : ℕ) : Code .standard 32 :=
  .seq (setupAt header) (.seq reduce (.seq deliver classify))

/-- All setup, reduction and enumeration is native code. -/
def program : Code .standard 32 := programAt 1

/-- Changing the fixed header offset changes constants but not the instruction graph. -/
theorem programAt_fixed (header : ℕ) :
    (programAt header).size ≤ 160 ∧ ¬(programAt header).ReadsWidth := by
  change (programAt 0).size ≤ 160 ∧ ¬(programAt 0).ReadsWidth
  decide

/-- Fixed instruction graph, independent of dimensions and physical width. -/
theorem program_fixed : program.size ≤ 160 ∧ ¬program.ReadsWidth := by decide

private theorem input_weight (n p : ℕ) (values : List ℤ) (q : ℕ) :
    (Data.init (input n p values) : Data 32).mem (3 + q) = Signed.encode (values.getD q 0) := by
  rw [show 3 + q = (q + 2) + 1 by omega, Data.init_mem_succ]
  simp only [input, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.cons_append, List.nil_append, List.getElem?_map]
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_map,
    Signed.encode, Int.natAbs_zero, lt_self_iff_false,
    ↓reduceIte, Nat.mul_zero, Nat.add_zero] using (List.getD_map values (n := q) Signed.encode
      (d := (0 : ℤ)))

/-- Callable residue/class preparation from a concrete caller header and signed matrix words.
The fixed offset selects the adjacent `n,p` cells; no initialized-memory shape is assumed outside
that payload. The cost and output frame include every setup, signed reduction and class scan. -/
theorem exec_at {w : ℕ} (header n p : ℕ) (values : ℕ → ℤ) (initial : Data 32)
    (hnHeader : initial.mem header = n) (hpHeader : initial.mem (header + 1) = p)
    (hinput : ∀ q < 3 * (n * n),
      initial.mem (header + 2 + q) = Signed.encode (values q))
    (hp : 0 < p) (hmod : GenericRAM.Signed.Fits w (p : ℤ))
    (hvalues : ∀ q < 3 * (n * n), GenericRAM.Signed.Fits w (values q))
    (haddress : Fits (w + 2) (addressBoundAt header n p)) :
    let base := header + 2
    ∃ y, ExecWithin (w + 2) (programAt header) initial y
        (69 * (n * n) + p * (14 * (n * n) + 14) + 30) ∧
      y.regs residues = base + 3 * (n * n) ∧ y.regs counts = base + 6 * (n * n) ∧
      y.regs queries = base + 6 * (n * n) + p ∧
      (∀ q < 3 * (n * n), y.mem (base + 3 * (n * n) + q) =
        (values q % (p : ℤ)).toNat) ∧
      (∀ j < p, y.mem (base + 6 * (n * n) + j) =
        Nat.count (fun q => (values q % (p : ℤ)).toNat = j) (n * n)) ∧
      (∀ j < p, ∀ q < n * n, (values q % (p : ℤ)).toNat = j →
        y.mem (base + 6 * (n * n) + p + 2 * (n * n) * j +
          2 * Nat.count (fun k => (values k % (p : ℤ)).toNat = j) q) = q / n ∧
        y.mem (base + 6 * (n * n) + p + 2 * (n * n) * j +
          2 * Nat.count (fun k => (values k % (p : ℤ)).toNat = j) q + 1) = q % n) ∧
      (∀ a, a < base + 3 * (n * n) ∨
        base + 6 * (n * n) + p + 2 * (n * n) * p ≤ a →
          y.mem a = initial.mem a) := by
  let N := n * n
  let base := header + 2
  let R (q : ℕ) := (values q % (p : ℤ)).toNat
  change Fits (w + 2) (base + 6 * N + p + 2 * N * p + 4) at haddress
  have h1 : Fits (w + 2) 1 := haddress.of_le (by omega)
  have hmodfit : Fits (w + 2) (p + p) := by
    have h := (Signed.encode_fits hmod).mono (show w + 1 ≤ w + 2 by omega)
    simpa [Signed.encode, two_mul, show ¬(p : ℤ) < 0 by omega] using h
  have hsizeFit : Fits (w + 2) n := haddress.of_le (by have : n ≤ N := Nat.le_mul_self n; omega)
  unfold programAt setupAt reduce deliver classify
  wram_exec [hnHeader, hpHeader]
  wram_call (Residues.exec _ (fun q => values q) hp hmod
    (by wram_simp [Signed.encode, two_mul, show ¬(p : ℤ) < 0 by omega]; omega)
    (fun q hq => hvalues q (by wram_simp at hq; omega))
    (by wram_simp; exact haddress.of_le (by omega))
    (by wram_simp; exact haddress.of_le (by omega))
    (by wram_simp; omega)
    (fun q hq => by wram_simp at hq ⊢; exact hinput q (by omega)))
    canonical (subBank_injective 16 (by decide)) with v ⟨hvm, -⟩
  wram_simp at hvm
  have hresmem (q : ℕ) (hq : q < 3 * N) : v.mem (base + 3 * N + q) = R q := by
    rw [hvm, Residues.memory, ite_eq_left (by omega),
      show base + 3 * N + q - (base + (N + N + N)) = q by omega]
  wram_exec
  wram_call (Classes.exec _ R h1
    (fun q hq => by
      wram_simp at hq ⊢
      rw [show base + (N + N + N) + q = base + 3 * N + q by omega]
      exact hresmem q (by omega))
    (by wram_simp; omega)
    (by wram_simp; omega)
    (by wram_simp; exact haddress.of_le (by dsimp [N] at *; omega))
    (by wram_simp; exact haddress.of_le (by dsimp [N] at *; omega))
    (by wram_simp; exact haddress.of_le (by dsimp [N] at *; omega)))
    canonical (subBank_injective 20 (by decide)) with z ⟨-, hzcounts, hzpairs, hzframe⟩
  wram_simp at hzcounts hzpairs hzframe
  have hbase6 : base + (N + N + N) + (N + N + N) = base + 6 * N := by omega
  rw [hbase6] at hzcounts hzpairs hzframe
  refine ⟨by wram_simp; omega, by wram_simp; omega, by wram_simp; omega, by wram_simp; omega,
    fun q hq => ?_, hzcounts, hzpairs, fun a ha => ?_⟩
  · wram_simp; rw [hzframe _ (by omega) (by omega)]; exact hresmem q hq
  · wram_simp
    rw [hzframe a (by omega) (by omega), hvm, Residues.memory]
    exact ite_eq_right (by omega)

/-- Read the input header, compute all three residue matrices and enumerate the A–B queries.
The signed width is `w`, and execution uses the existing signed compiler's `w+2` unsigned width.
The cost includes every header, reduction, argument-delivery and class-scan instruction; the
final halt is excluded. This subroutine does not choose a prime or solve an instance. -/
theorem exec_input {w : ℕ} (n p : ℕ) (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hp : 0 < p)
    (hmod : GenericRAM.Signed.Fits w (p : ℤ))
    (hvalues : ∀ q < values.length, GenericRAM.Signed.Fits w (values.getD q 0))
    (haddress : Fits (w + 2) (addressBound n p)) :
    ∃ y, ExecWithin (w + 2) program (.init (input n p values)) y
        (69 * (n * n) + p * (14 * (n * n) + 14) + 30) ∧
      y.regs residues = 3 + 3 * (n * n) ∧ y.regs counts = 3 + 6 * (n * n) ∧
      y.regs queries = 3 + 6 * (n * n) + p ∧
      (∀ q < 3 * (n * n), y.mem (3 + 3 * (n * n) + q) =
        (values.getD q 0 % (p : ℤ)).toNat) ∧
      (∀ j < p, y.mem (3 + 6 * (n * n) + j) =
        Nat.count (fun q => (values.getD q 0 % (p : ℤ)).toNat = j) (n * n)) ∧
      (∀ j < p, ∀ q < n * n, (values.getD q 0 % (p : ℤ)).toNat = j →
        y.mem (3 + 6 * (n * n) + p + 2 * (n * n) * j +
          2 * Nat.count (fun k => (values.getD k 0 % (p : ℤ)).toNat = j) q) = q / n ∧
        y.mem (3 + 6 * (n * n) + p + 2 * (n * n) * j +
          2 * Nat.count (fun k => (values.getD k 0 % (p : ℤ)).toNat = j) q + 1) = q % n) ∧
      (∀ a, a < 3 + 3 * (n * n) ∨
        3 + 6 * (n * n) + p + 2 * (n * n) * p ≤ a →
          y.mem a = (Data.init (input n p values) : Data 32).mem a) := by
  have h := exec_at (w := w) 1 n p (fun q => values.getD q 0) (.init (input n p values))
    (by simp [input, Data.init]) (by simp [input, Data.init])
    (fun q _ => input_weight n p values q) hp hmod
    (fun q hq => hvalues q (by simpa only [hlen] using hq)) haddress
  simpa only [program, Nat.reduceAdd] using h

end Cslib.Algorithms.WordRAM.ExactTriangle.ResidueClasses

end

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.Catalogue

open Cslib.WordRAM Cslib.Algorithms.ExactTriangle

/-- Computed maximum vertices per piece, preserved by descriptor enumeration. -/
abbrev pieceLength : Fin 32 := 28
/-- Computed number of pieces, preserved by descriptor enumeration. -/
abbrev pieces : Fin 32 := 29

/-- Existing parameter computation in the lower register bank. -/
@[expose]
def parameters : Code .standard 32 := Parameters.program.rename (Fin.castLE (by decide))

/-- Internal argument delivery from the fixed `D,g,n,p` header. -/
@[expose]
def deliverParameters : Code .standard 32 :=
  let header : Fin 32 := 0
  let one : Fin 32 := 31
  let n : Fin 32 := 6
  let D : Fin 32 := 7
  let g : Fin 32 := 8
  ram[ one ← #1; header ← #1; D ← *header; header ← header + one;
    g ← *header; header ← header + one; n ← *header ]

/-- Internal argument delivery and allocation after the computed query blocks. Copying the
count/query pointers precedes overwriting their old registers with the computed piece data. -/
@[expose]
def deliverChunks : Code .standard 32 :=
  let n : Fin 32 := 6
  let cap : Fin 32 := 10
  let len : Fin 32 := 11
  let num : Fin 32 := 12
  let oldCounts : Fin 32 := 28
  let oldQueries : Fin 32 := 29
  let counts := ChunkCatalogue.counts
  let queries := ChunkCatalogue.queries
  let size := ChunkCatalogue.size
  let capacity := ChunkCatalogue.capacity
  let modulus := ChunkCatalogue.modulus
  let dst := ChunkCatalogue.dst
  let header := ChunkCatalogue.addr
  ram[ counts ← oldCounts; queries ← oldQueries; size ← n; capacity ← cap;
    pieceLength ← len; pieces ← num; header ← #4; modulus ← *header;
    dst ← size * size; dst ← dst + dst; dst ← dst * modulus; dst ← dst + queries ]

/-- All class, parameter and chunk work is performed by actual native instructions. -/
@[expose]
def program : Code .standard 32 :=
  .seq (ResidueClasses.programAt 3) (.seq deliverParameters
    (.seq parameters (.seq deliverChunks ChunkCatalogue.program)))

/-- One finite instruction graph, independent of runtime sizes and physical width. -/
theorem program_fixed : program.size ≤ 320 ∧ ¬program.ReadsWidth := by decide

/-- A single explicit bound covering the fourth-power square-root input, all ceiling
temporaries and the worst-case descriptor reservation. Signed payloads have a separate bound. -/
@[expose]
def budget (n D g p : ℕ) : ℕ :=
  4 * ((n * n) * (n * n)) + 20 * p * (n * n) + 30 * (n * n) +
    8 * D + 8 * g + 8 * n + 8 * p + 64

/-- Every setup, parameter, signed residue, class scan and descriptor instruction is charged;
the final halt is added by the flat caller. -/
@[expose]
def cost (n D p : ℕ) : ℕ :=
  69 * (n * n) + p * (31 * (n * n) + 34) +
    5 * sOf D + 5 * queryCap n D + 85

private abbrev paramBank : Fin 15 → Fin 32 := Fin.castLE (by decide)

private theorem paramBank_injective : Function.Injective paramBank := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin 32 => k.val) h)

/-- Exact computed parameters, residue/query arrays, concatenated descriptors and memory
frame. This is the readback established by the actual native catalogue execution. -/
@[expose]
def Output (n D g p : ℕ) (values : ℕ → ℤ) (initial y : Data 32) : Prop :=
    let N := n * n
    let R := fun q => (values q % (p : ℤ)).toNat
    let C := fun rho => Nat.count (fun q => R q = rho) N
    let out := 5 + 6 * N + p + 2 * N * p
    y.regs ChunkCatalogue.size = n ∧ y.regs ChunkCatalogue.modulus = p ∧
    y.regs ChunkCatalogue.counts = 5 + 6 * N ∧
    y.regs ChunkCatalogue.queries = 5 + 6 * N + p ∧
    y.regs ChunkCatalogue.dst = out ∧
    y.regs ChunkCatalogue.capacity = queryCap n D ∧
    y.regs pieceLength = pieceSize D g ∧ y.regs pieces = numPieces n D g ∧
    y.regs ChunkCatalogue.written = ChunkCatalogue.before C (queryCap n D) p ∧
    y.regs ChunkCatalogue.heap = out + 3 * y.regs ChunkCatalogue.written ∧
    (∀ q < 3 * N, y.mem (5 + 3 * N + q) = R q) ∧
    (∀ rho < p, y.mem (5 + 6 * N + rho) = C rho) ∧
    (∀ rho < p, ∀ q < N, R q = rho →
      y.mem (5 + 6 * N + p + 2 * N * rho +
        2 * Nat.count (fun k => R k = rho) q) = q / n ∧
      y.mem (5 + 6 * N + p + 2 * N * rho +
        2 * Nat.count (fun k => R k = rho) q + 1) = q % n) ∧
    (∀ rho < p, ∀ k < C rho ⌈/⌉ queryCap n D,
      y.mem (out + 3 * (ChunkCatalogue.before C (queryCap n D) rho + k)) = rho ∧
      y.mem (out + 3 * (ChunkCatalogue.before C (queryCap n D) rho + k) + 1) =
        5 + 6 * N + p + 2 * rho * N + 2 * (k * queryCap n D) ∧
      y.mem (out + 3 * (ChunkCatalogue.before C (queryCap n D) rho + k) + 2) =
        min (queryCap n D) (C rho - k * queryCap n D)) ∧
    (∀ a, a < 5 + 3 * N ∨ out + 3 * y.regs ChunkCatalogue.written ≤ a →
      y.mem a = initial.mem a)

/-- Prepare the actual catalogue at the fixed header, computing both splitting parameters and
every class/chunk. The result contains no supplied layout or execution certificates. The two
input-dependent fit premises cover ordinary signed values and the explicit numeric budget. -/
theorem exec_at {w : ℕ} (n D g p : ℕ) (values : ℕ → ℤ) (initial : Data 32)
    (hDHeader : initial.mem 1 = D) (hgHeader : initial.mem 2 = g)
    (hnHeader : initial.mem 3 = n) (hpHeader : initial.mem 4 = p)
    (hinput : ∀ q < 3 * (n * n), initial.mem (5 + q) = Signed.encode (values q))
    (hD : 1 ≤ D) (hDn : D ≤ n) (hg : 1 ≤ g) (hp : 0 < p)
    (hmod : GenericRAM.Signed.Fits w (p : ℤ))
    (hvalues : ∀ q < 3 * (n * n), GenericRAM.Signed.Fits w (values q))
    (hbudget : Fits (w + 2) (budget n D g p)) :
    ∃ y, ExecWithin (w + 2) program initial y (cost n D p) ∧
      Output n D g p values initial y := by
  let N := n * n
  let R (q : ℕ) := (values q % (p : ℤ)).toNat
  let C (rho : ℕ) := Nat.count (fun q => R q = rho) N
  let countBase := 5 + 6 * N
  let queryBase := countBase + p
  let out := queryBase + 2 * N * p
  change Fits (w + 2)
    (4 * (N * N) + 20 * p * N + 30 * N + 8 * D + 8 * g + 8 * n + 8 * p + 64) at hbudget
  have hs : sOf D ≤ D := Nat.sqrt_le_self D
  have hpiece : pieceSize D g ≤ D := (pieceSize_le_sOf hg).trans hs
  have hC : ∀ rho < p, C rho ≤ N := fun _ _ => Nat.count_le _
  refine WP.exists_execWithin ?_
  unfold program deliverParameters parameters deliverChunks
  wram_call (ResidueClasses.exec_at (w := w) 3 n p values initial hnHeader hpHeader hinput hp hmod
    hvalues (by unfold ResidueClasses.addressBoundAt; fits))
    with a ⟨har, hac, haq, hares, hacounts, hapairs, haframe⟩
  change a.regs ResidueClasses.counts = countBase at hac
  change a.regs ResidueClasses.queries = queryBase at haq
  have ha1 : a.mem 1 = D := (haframe 1 (Or.inl (by omega))).trans hDHeader
  have ha2 : a.mem 2 = g := (haframe 2 (Or.inl (by omega))).trans hgHeader
  have ha3 : a.mem 3 = n := (haframe 3 (Or.inl (by omega))).trans hnHeader
  have ha4 : a.mem 4 = p := (haframe 4 (Or.inl (by omega))).trans hpHeader
  wram_exec [ha1, ha2, ha3]
  wram_call (Parameters.exec ..) canonical paramBank_injective [hbudget.of_le, N]
    with c ⟨hvs, hvq, hvB, hvH, hvn, _, _, hvm⟩
  wram_simp at hvq hvB hvH hvn hvm
  have hc4 : c.mem 4 = p := (congrFun hvm 4).trans ha4
  wram_exec [hac, haq, hvn, hvq, hvB, hvH, hc4]
  have hout_eq : (n * n + n * n) * p + queryBase = out := by dsimp [out, N]; nlinarith only []
  have hq := one_le_queryCap hD hDn
  wram_call (ChunkCatalogue.exec _ C _ _ _ (by wram_simp; dsimp [queryBase]; omega)
    (by wram_simp; nlinarith only []) (by wram_simp; fits))
    framed [hvm] with vy my ⟨hycount, hyheap, -, hycells, hyframe⟩
  rw [hout_eq] at hyheap hycells hyframe
  have hyold (a' : ℕ) (ha' : a' < out) : my a' = a.mem a' := hyframe a' (by omega)
  refine ⟨by wram_simp [cost, N]; ring_nf; omega,
    by wram_simp, by wram_simp, by wram_simp; rfl, by wram_simp; rfl,
    by wram_simp [hout_eq]; rfl, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp [hycount]; rfl,
    by wram_simp [hyheap, hycount]; rfl,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    wram_simp
    exact (hyold _ (by dsimp [out, queryBase, countBase, N] at *; omega)).trans (hares q hq)
  · intro rho hrho
    wram_simp
    exact (hyold _ (by dsimp [out, queryBase, countBase, N] at *; omega)).trans (hacounts rho hrho)
  · intro rho hrho q hq hRq
    wram_simp
    have hcount : Nat.count (fun k => R k = rho) q ≤ q := Nat.count_le _
    have hbound := Nat.mul_le_mul_left (2 * N) (Nat.succ_le_of_lt hrho)
    rw [Nat.mul_succ] at hbound
    rw [hyold _ (by dsimp [out, queryBase, countBase, N, R] at *; omega),
        hyold _ (by dsimp [out, queryBase, countBase, N, R] at *; omega)]
    exact hapairs rho hrho q hq hRq
  · wram_simp; exact hycells
  · intro a' ha'
    wram_simp at ha' ⊢
    change a' < 5 + 3 * N ∨ out + 3 * vy ChunkCatalogue.written ≤ a' at ha'
    have hlt : 5 + 3 * N ≤ out := by dsimp only [out, queryBase, countBase]; omega
    rw [hyframe a' (by omega)]
    exact haframe a' (ha'.imp_right fun _ => by change out ≤ a'; omega)

end Cslib.Algorithms.WordRAM.ExactTriangle.Catalogue

end
