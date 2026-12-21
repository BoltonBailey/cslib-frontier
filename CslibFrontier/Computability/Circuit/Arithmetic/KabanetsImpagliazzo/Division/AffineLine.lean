/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.IntPIT
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Circuit.Arithmetic.PIT.CoRP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Polynomial.Modular
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Matrix.Permanent
import CslibFrontier.Foundations.Data.Matrix.Permanent.Line
import CslibFrontier.Foundations.Data.MvPolynomial.AffineLine
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Foundations.Data.Nat.Totient
import CslibFrontier.Foundations.NumberTheory.PrimeDensity
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.List.GetD

/-!
# Internal affine-line recovery certificates for rational permanent verification

Private Layer-A scaffolding for `KabanetsImpagliazzo.Division.Verification` (never re-exported
publicly by `KabanetsImpagliazzo.Division`): proves small-prime nonvanishing of nonzero integer
circuits (`exists_point_and_prime_eval_ne_zero`), defines `LineCert` with `encLineCert` and
`decoderLineCert`, and proves polynomial-time computability (`cpt_lineCheck`), soundness
(`lineCheck_sound`), and polynomial-bit-length completeness (`exists_lineCert`) of `lineCheck`.
-/

public section

namespace Cslib.Circuits.Arithmetic.DivisionInternal

open Cslib.Complexity MvPolynomial _root_.Turing.MultiTapeTM ComputableInPolyTime
open Cslib.ForMathlib.Matrix (permanentLinePoly eval_permanentLinePoly eval_zero_permanentLinePoly
  natDegree_permanentLinePoly_le)
open Cslib.ForMathlib.MvPolynomial (restrictAffineLine eval_restrictAffineLine
  natDegree_restrictAffineLine_le)

/-! ### Integer evaluation bound and good-prime existence -/

private theorem size_le_length_encIntArithCode {n : ℕ} (c : Circuit (arithSignature ℤ) n 1) :
    c.size ≤ (encIntArithCode c.code).length := by
  rw [← Circuit.length_code_fst c]
  exact (length_le_length_encList (Circuit.encGate (ArithOp.encoding encIntBin)) c.code.1).trans
    (length_le_encProd_left _ _ c.code)

private theorem natAbs_const_le_two_pow_encCode {n : ℕ} (c : Circuit (arithSignature ℤ) n 1)
    (k : Fin c.size) {z : ℤ} (hz : (c.program.lines k).op = .const z) :
    z.natAbs ≤ 2 ^ (encIntArithCode c.code).length := by
  have hmem : (c.program.lines k).code ∈ c.code.1 := by
    change _ ∈ c.program.code; rw [Program.code_eq_ofFn_lines]; exact List.mem_ofFn.mpr ⟨k, rfl⟩
  have h1 : (encIntBin z).length ≤
      (ArithOp.encoding encIntBin (c.program.lines k).code.1).length := by
    rw [show (c.program.lines k).code.1 = .const z from hz]
    simp [ArithOp.encoding, ArithOp.equivSum, encSum]
  have hlen : (encIntBin z).length ≤ (encIntArithCode c.code).length :=
    h1.trans ((length_le_encProd_left _ _ _).trans
      ((SizedListEncoding.length_elem_le (encA := Circuit.encGate (ArithOp.encoding encIntBin))
        (encL := encList _) c.code.1 _ hmem).trans (length_le_encProd_left _ _ _)))
  rw [length_encIntBin] at hlen
  exact (Nat.lt_size_self z.natAbs).le.trans (Nat.pow_le_pow_right two_pos (by omega))

private theorem natAbs_intOp_le {B : ℕ} (hB : 2 ≤ B) (op : ArithOp ℤ)
    (args : Fin ((arithSignature ℤ).Arity op) → ℤ)
    (hc : ∀ z, op = .const z → z.natAbs ≤ B) (ha : ∀ s, (args s).natAbs ≤ B) :
    (arithInterpretation ℤ op args).natAbs ≤ B * B := by
  cases op with
  | add =>
    exact (Int.natAbs_add_le (args 0) (args 1)).trans (by have := ha 0; have := ha 1; nlinarith)
  | mul =>
    change (args 0 * args 1).natAbs ≤ B * B
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (ha 0) (ha 1)
  | const z => exact (hc z rfl).trans (by nlinarith)

private theorem natAbs_eval_intCircuit_le {n B : ℕ} (hB : 1 ≤ B)
    (c : Circuit (arithSignature ℤ) n 1)
    (hc : ∀ (k : Fin c.size) (z : ℤ), (c.program.lines k).op = .const z → z.natAbs ≤ 2 ^ B)
    (x : Fin n → ℤ) (hx : ∀ i, (x i).natAbs ≤ 2 ^ B) :
    (c.eval (arithInterpretation ℤ) x 0).natAbs ≤ 2 ^ (B * 2 ^ c.size) := by
  let lvl : Wire n c.size → ℕ
    | .input _ => 0
    | .gate k => k.val + 1
  have hmono {a b : ℕ} (h : a ≤ b) : 2 ^ (B * 2 ^ a) ≤ 2 ^ (B * 2 ^ b) :=
    Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left B (Nat.pow_le_pow_right two_pos h))
  have htr : ∀ w, (c.program.trace (arithInterpretation ℤ) x w).natAbs ≤ 2 ^ (B * 2 ^ lvl w) := by
    refine c.program.wire_induction (fun i => by simpa [lvl] using hx i) fun k ih => ?_
    rw [c.program.trace_gate]
    have hM2 : 2 ≤ 2 ^ (B * 2 ^ k.val) := by
      simpa only [pow_one] using Nat.pow_le_pow_right two_pos (Nat.mul_pos hB (Nat.two_pow_pos _))
    refine (natAbs_intOp_le hM2 (c.program.lines k).op _
      (fun z hz => (hc k z hz).trans (Nat.pow_le_pow_right two_pos
        (Nat.le_mul_of_pos_right B (Nat.two_pow_pos _))))
      (fun s => (ih s).trans (hmono (by
        cases hw : (c.program.lines k).wires s with
        | input _ => simp [lvl]
        | gate j => exact c.program.lt_of_lines_wires_eq_gate k s j hw)))).trans_eq ?_
    dsimp only [lvl]; rw [← pow_add, pow_succ, mul_two, Nat.mul_add]
  exact (htr (c.outputs 0)).trans (hmono (by
    cases c.outputs 0 with | input _ => simp [lvl] | gate k => exact k.isLt))

/-- For any nonzero integer circuit `D` of raw encoded length `L` and any `M : ℕ`, there exist a
small point `a : Fin n → ℕ` and a prime `p ∈ [2 ^ M, 2 ^ (2 * M + 4 * L + 12))` such that
`D(a) ≢ 0 (mod p)`. -/
private theorem exists_point_and_prime_eval_ne_zero {n : ℕ}
    (D : Circuit (arithSignature ℤ) n 1) (hD : D.polynomial 0 ≠ 0) (M : ℕ) :
    let L := (encIntArithCode D.code).length
    ∃ (a : Fin n → ℕ) (p : ℕ),
      p.Prime ∧ 2 ^ M ≤ p ∧ p < 2 ^ (2 * M + 4 * L + 12) ∧
      ((D.eval (arithInterpretation ℤ) (fun i => (a i : ℤ)) 0 : ℤ) : ZMod p) ≠ 0 := by
  intro L
  have hsL : D.size ≤ L := size_le_length_encIntArithCode D
  have hpos : 0 < (Finset.univ.filter fun v : Fin n → Fin (2 ^ (D.size + 1)) =>
      MvPolynomial.eval (fun i => (Nat.cast ∘ Fin.val) (v i)) (D.polynomial 0) ≠ 0).card := by
    have hdeg : 2 * (D.polynomial 0).totalDegree ≤ Fintype.card (Fin (2 ^ (D.size + 1))) := by
      rw [Fintype.card_fin, pow_succ']
      exact Nat.mul_le_mul_left 2 (D.totalDegree_polynomial_le_two_pow 0)
    have hsz := MvPolynomial.card_le_two_mul_card_filter_eval_ne_zero hD
      (Nat.cast_injective.comp (Fin.val_injective (n := 2 ^ (D.size + 1)))) hdeg
    rw [Fintype.card_fin] at hsz
    have : 0 < (2 ^ (D.size + 1)) ^ n := by positivity
    omega
  obtain ⟨af, haf⟩ := Finset.card_pos.mp hpos
  let a : Fin n → ℕ := fun i => (af i).val
  set val : ℤ := D.eval (arithInterpretation ℤ) (fun i => (a i : ℤ)) 0
  have hval_ne : val ≠ 0 := by
    simpa only [val, a, Function.comp_apply, Circuit.eval_polynomial, Finset.mem_filter,
      Finset.mem_univ, true_and] using haf
  have hNle : val.natAbs ≤ 2 ^ ((L + 1) * 2 ^ L) :=
    (natAbs_eval_intCircuit_le (B := L + 1) (by omega) D
      (fun k z hz => (natAbs_const_le_two_pow_encCode D k hz).trans
        (Nat.pow_le_pow_right two_pos (by omega)))
      (fun i => (a i : ℤ))
      (fun i => (Int.natAbs_natCast _).symm ▸ (af i).isLt.le.trans
        (Nat.pow_le_pow_right two_pos (by omega)))).trans
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hsL)))
  set K := 2 * M + 4 * L + 12
  let P := (Finset.Ico (2 ^ (K - 1)) (2 ^ K)).filter Nat.Prime
  have hpd : 2 ^ (K - 1) ≤ 3 * K * P.card := Nat.two_pow_sub_one_le_three_mul_card_primes (by omega)
  have hbad : val.natAbs.primeFactors.card ≤ (L + 1) * 2 ^ L :=
    (Nat.card_primeFactors_le_log val.natAbs).trans
      ((Nat.log_mono_right hNle).trans_eq (Nat.log_pow Nat.one_lt_two _))
  have hlt : 3 * K * ((L + 1) * 2 ^ L) < 2 ^ (K - 1) := by
    have hK : K ≤ 12 * 2 ^ (M + L) := by
      have := @Nat.lt_two_pow_self (M + L); dsimp only [K]; omega
    calc 3 * K * ((L + 1) * 2 ^ L)
        ≤ 3 * (12 * 2 ^ (M + L)) * (2 ^ L * 2 ^ L) := by gcongr; exact Nat.lt_two_pow_self
      _ = 36 * 2 ^ (M + 3 * L) := by
          rw [show M + 3 * L = (M + L) + L + L by omega, pow_add, pow_add]; ring
      _ < 2 ^ 11 * 2 ^ (M + 3 * L) := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ ≤ 2 ^ (K - 1) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by dsimp only [K]; omega)
  obtain ⟨p, hpP, hpN⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show val.natAbs.primeFactors.card < P.card by nlinarith)
  obtain ⟨hpIco, hp⟩ := Finset.mem_filter.mp hpP
  obtain ⟨hp_lo, hp_hi⟩ := Finset.mem_Ico.mp hpIco
  exact ⟨a, p, hp, (Nat.pow_le_pow_right two_pos (by dsimp only [K]; omega)).trans hp_lo,
    hp_hi, fun h0 => hpN (Nat.mem_primeFactors.mpr
      ⟨hp, Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd val p).mp h0),
        (Int.natAbs_pos.mpr hval_ne).ne'⟩)⟩

/-! ### Line certificate encoding, verifier, and polynomial-time certificate -/

/-- Certificate for polynomial interpolation along a line through the input matrix. -/
structure LineCert where
  /-- Candidate prime `p` for evaluating the numerator and denominator modulo `p`. -/
  modulus : ℕ
  /-- Row-major entries of the direction matrix `R` in the line `A + tR`. -/
  direction : List ℕ
  /-- Proposed strictly increasing values of `t` below `p` where the denominator is nonzero. -/
  nodes : List ℕ
  /-- Claimed coefficients of `perm (A + tR)` modulo `p`, constant term first. -/
  coeffs : List ℕ

/-- Binary encoding of `LineCert`. -/
enc_structure encLineCert : LineCert where
  modulus : encNat,
  direction : (encList encNat),
  nodes : (encList encNat),
  coeffs : (encList encNat)

/-- Polynomial-time total decoder for `encLineCert`. -/
def decoderLineCert : Decoder encLineCert :=
  Decoder.map
    (Decoder.pair Decoder.nat
      (Decoder.pair (Decoder.list Decoder.nat)
        (Decoder.pair (Decoder.list Decoder.nat) (Decoder.list Decoder.nat))))
    (fun (modulus, direction, nodes, coeffs) => { modulus, direction, nodes, coeffs })
    (fun c => (c.modulus, c.direction, c.nodes, c.coeffs))
    (fun _ => rfl) (fun (_, _, _, _) => rfl)

private def lineInputs (A : List (List Bool)) (p t : ℕ) (dir : List ℕ) : List ℕ :=
  (List.range (A.length * A.length)).map fun idx =>
    (((A.getD (idx / A.length) []).getD (idx % A.length) false).toNat + t * dir.getD idx 0) % p

/-- Check the affine-line interpolation certificate `c` for bit `i` of `perm A` against the top
candidate pair `(nc, dc)`. -/
def lineCheck (isPrime : ℕ → Bool) (b : Bool) (A : List (List Bool)) (i : ℕ)
    (nc dc : IntArithCode) (c : LineCert) : Bool :=
  let m := A.length
  isPrime c.modulus &&
  decide (2 ^ (m * m + 1) ≤ c.modulus) &&
  decide (c.coeffs.length = m + 1) &&
  decide (c.coeffs.headD 0 < c.modulus) &&
  decide (c.nodes.length = m + 1) &&
  (List.range (m + 1)).all (fun r => decide (c.nodes.getD r 0 < c.modulus)) &&
  (List.range m).all (fun r => decide (c.nodes.getD r 0 < c.nodes.getD (r + 1) 0)) &&
  (List.range (m + 1)).all (fun r =>
    let t := c.nodes.getD r 0
    let xs := lineInputs A c.modulus t c.direction
    let nr := (intModularOutputs c.modulus xs nc).headD 0
    let dr := (intModularOutputs c.modulus xs dc).headD 0
    let yr := Polynomial.evalCoeffListMod c.modulus t c.coeffs
    decide (1 ≤ dr) && decide ((dr * yr) % c.modulus = nr)) &&
  ((c.coeffs.headD 0).testBit i == b)

attribute [local fun_prop] binary_mod' binary_pow' binary_testBit_binary
  binary_lt' binary_le' listHeadDWithInput

@[local fun_prop]
private theorem cpt_all_range {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {p : γ → ℕ → Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hp : ComputableInPolyTime (fun q : γ × ℕ => p q.1 q.2) (encProd encIn encUnary) encBool) :
    ComputableInPolyTime (fun x => (List.range (n x)).all (p x)) encIn encBool :=
  allWithInput (by polytime) hp

@[local fun_prop]
private theorem cpt_intModularOutputs {γ : Type} {encIn : γ ↪ List Bool}
    {p : γ → ℕ} {xs : γ → List ℕ} {code : γ → IntArithCode}
    (hp : ComputableInPolyTime p encIn encNat)
    (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hcode : ComputableInPolyTime code encIn encIntArithCode) :
    ComputableInPolyTime (fun x => intModularOutputs (p x) (xs x) (code x))
      encIn (encList encNat) :=
  computableInPolyTime_intModularOutputs.comp
    (by polytime : ComputableInPolyTime (fun x => (p x, xs x, code x)) encIn _)

@[local fun_prop]
private theorem cpt_lineInputs {γ : Type} {encIn : γ ↪ List Bool}
    {A : γ → List (List Bool)} {p t : γ → ℕ} {dir : γ → List ℕ}
    (hA : ComputableInPolyTime A encIn encBoolTable)
    (hp : ComputableInPolyTime p encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hdir : ComputableInPolyTime dir encIn (encList encNat)) :
    ComputableInPolyTime (fun x => lineInputs (A x) (p x) (t x) (dir x)) encIn
      (encList encNat) := by
  let encQ := encProd encIn encUnary
  have hm : ComputableInPolyTime (fun q : γ × ℕ => (A q.1).length) encQ encUnary := by polytime
  have _ : ComputableInPolyTime (fun q : γ × ℕ => q.2 / (A q.1).length) encQ encUnary :=
    unary_div.comp (pair (snd _ _) hm)
  have _ : ComputableInPolyTime (fun q : γ × ℕ => q.2 % (A q.1).length) encQ encUnary :=
    unary_mod.comp (pair (snd _ _) hm)
  polytime [lineInputs]

/-- `lineCheck` is computable in polynomial time whenever `isPrime` is. -/
theorem cpt_lineCheck {γ : Type} {encIn : γ ↪ List Bool}
    {isPrime : ℕ → Bool} (hPrime : ComputableInPolyTime isPrime encNat encBool) (b : Bool)
    {A : γ → List (List Bool)} {i : γ → ℕ} {nc dc : γ → IntArithCode} {c : γ → LineCert}
    (hA : ComputableInPolyTime A encIn encBoolTable)
    (hi : ComputableInPolyTime i encIn encNat)
    (hnc : ComputableInPolyTime nc encIn encIntArithCode)
    (hdc : ComputableInPolyTime dc encIn encIntArithCode)
    (hc : ComputableInPolyTime c encIn encLineCert) :
    ComputableInPolyTime (fun x => lineCheck isPrime b (A x) (i x) (nc x) (dc x) (c x))
      encIn encBool := by
  have hp := encLineCert_modulus_polyTime hc
  have _ := encLineCert_direction_polyTime hc
  have _ := encLineCert_nodes_polyTime hc
  have _ := encLineCert_coeffs_polyTime hc
  have _ := hPrime.comp hp
  polytime [lineCheck]

/-! ### Soundness and completeness of `lineCheck` -/

private def tableMatMod (A : List (List Bool)) (p : ℕ) :
    Matrix (Fin A.length) (Fin A.length) (ZMod p) :=
  fun r c => (boolTableMatrix A r c : ZMod p)

private def dirMatMod (m p : ℕ) (dir : List ℕ) : Matrix (Fin m) (Fin m) (ZMod p) :=
  fun r c => (dir.getD (finProdFinEquiv (r, c)).val 0 : ZMod p)

private noncomputable def linePolyMod (A : List (List Bool)) (p : ℕ) (dir : List ℕ) :
    Polynomial (ZMod p) :=
  permanentLinePoly (tableMatMod A p) (dirMatMod A.length p dir)

private theorem eval_zero_linePolyMod (A : List (List Bool)) (p : ℕ) (dir : List ℕ) :
    (linePolyMod A p dir).eval 0 = (ZeroOnePermanent A : ZMod p) := by
  rw [linePolyMod, eval_zero_permanentLinePoly, ZeroOnePermanent, ← Nat.coe_castRingHom,
    (Nat.castRingHom (ZMod p)).map_permanent]
  rfl

private theorem natDegree_linePolyMod_le (A : List (List Bool)) (p : ℕ) (dir : List ℕ) :
    (linePolyMod A p dir).natDegree ≤ A.length := by
  simpa only [linePolyMod, Fintype.card_fin] using
    natDegree_permanentLinePoly_le (tableMatMod A p) (dirMatMod A.length p dir)

private def linePtInt (A : List (List Bool)) (t : ℕ) (dir : List ℕ)
    (q : Fin (A.length * A.length)) : ℤ :=
  let ij := finProdFinEquiv.symm q
  ((boolTableMatrix A ij.1 ij.2 + t * dir.getD q.val 0 : ℕ) : ℤ)

private theorem lineInputs_eq_ofFn (A : List (List Bool)) {p : ℕ} (t : ℕ) (dir : List ℕ) :
    lineInputs A p t dir =
      List.ofFn fun q : Fin (A.length * A.length) => (linePtInt A t dir q : ZMod p).val := by
  refine List.ext_getElem (by simp [lineInputs]) fun idx h₁ _ => ?_
  have hdiv : idx / A.length < A.length := Nat.div_lt_of_lt_mul (by simpa [lineInputs] using h₁)
  simp only [lineInputs, linePtInt, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    boolTableMatrix_apply, finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat,
    Fin.getElem_fin, Int.cast_natCast, ZMod.val_natCast, List.getD_eq_getElem _ _ hdiv]

private theorem headD_intModularOutputs_lineInputs (A : List (List Bool)) {p : ℕ} [NeZero p]
    (t : ℕ) (dir : List ℕ) (C : Circuit (arithSignature ℤ) (A.length * A.length) 1) :
    (intModularOutputs p (lineInputs A p t dir) C.code).headD 0 =
      ((MvPolynomial.eval (linePtInt A t dir) (C.polynomial 0) : ℤ) : ZMod p).val := by
  rw [lineInputs_eq_ofFn A t dir, intModularOutputs_code, List.ofFn_succ, List.ofFn_zero,
    List.headD_cons, ← Circuit.eval_polynomial]

private theorem eval_genericPermanent_line (A : List (List Bool)) (p t : ℕ) (dir : List ℕ) :
    ((MvPolynomial.eval (linePtInt A t dir) (genericMatrix ℤ A.length).permanent : ℤ) : ZMod p) =
      (linePolyMod A p dir).eval (t : ZMod p) := by
  rw [linePolyMod, eval_permanentLinePoly, RingHom.map_permanent]
  change Int.castRingHom (ZMod p) _ = _
  rw [(Int.castRingHom (ZMod p)).map_permanent]
  congr 1; ext r c
  simp [genericMatrix, linePtInt, tableMatMod, dirMatMod]

private theorem poly_eq_of_eq_on_inc_nodes {p m : ℕ} [Fact p.Prime] {ts : List ℕ}
    (hlt : ∀ r < m + 1, ts.getD r 0 < p) (hinc : ∀ r < m, ts.getD r 0 < ts.getD (r + 1) 0)
    {g f : Polynomial (ZMod p)} (hg : g.natDegree ≤ m) (hf : f.natDegree ≤ m)
    (hagree : ∀ r : Fin (m + 1), g.eval (ts.getD r.val 0 : ZMod p) =
      f.eval (ts.getD r.val 0 : ZMod p)) : g = f := by
  let nodes : Finset (ZMod p) :=
    Finset.univ.image fun r : Fin (m + 1) => (ts.getD r.val 0 : ZMod p)
  have hinj : Function.Injective fun r : Fin (m + 1) => (ts.getD r.val 0 : ZMod p) := by
    intro r₁ r₂ h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (hlt r₁.val r₁.isLt),
      ZMod.val_natCast_of_lt (hlt r₂.val r₂.isLt)] at hv
    exact (show StrictMono fun r : Fin (m + 1) => ts.getD r.val 0 from
      Fin.strictMono_iff_lt_succ.2 fun r => hinc r.val r.isLt).injective hv
  refine sub_eq_zero.mp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
    (g - f) nodes (fun z hz => by
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hz
      rw [Polynomial.eval_sub, hagree r, sub_self]) ?_)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have := (Polynomial.natDegree_sub_le g f).trans (max_le hg hf)
  omega

/-- Soundness of `lineCheck`: if `N = D * perm_m` and `lineCheck` accepts `c`, then bit `i` of
`ZeroOnePermanent A` equals `b`. -/
theorem lineCheck_sound {isPrime : ℕ → Bool}
    (hPrime : ∀ q, q.Prime ↔ isPrime q = true) {b : Bool} {A : List (List Bool)} {i : ℕ}
    {N D : Circuit (arithSignature ℤ) (A.length * A.length) 1}
    (hND : N.polynomial 0 = D.polynomial 0 * (genericMatrix ℤ A.length).permanent)
    {c : LineCert} (hlc : lineCheck isPrime b A i N.code D.code c = true) :
    (ZeroOnePermanent A).testBit i = b := by
  rcases c with ⟨p, dir, ts, coeffs⟩
  simp only [lineCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hlc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpt, hp_ge⟩, hclen⟩, hc0_lt⟩, -⟩, hts_lt⟩, hts_inc⟩, heval⟩, hbit⟩ := hlc
  have hfact : Fact p.Prime := ⟨(hPrime p).mpr hpt⟩
  let f := linePolyMod A p dir
  let g := Polynomial.ofNatCoeffList p coeffs
  have hagree (r : Fin (A.length + 1)) :
      g.eval (ts.getD r.val 0 : ZMod p) = f.eval (ts.getD r.val 0 : ZMod p) := by
    obtain ⟨hdr_pos, hmul⟩ := heval r.val r.isLt
    set t := ts.getD r.val 0
    rw [headD_intModularOutputs_lineInputs A t dir D] at hdr_pos hmul
    rw [headD_intModularOutputs_lineInputs A t dir N] at hmul
    set dv : ZMod p := ((MvPolynomial.eval (linePtInt A t dir) (D.polynomial 0) : ℤ) : ZMod p)
    have hdv_ne : dv ≠ 0 := fun h0 => by rw [h0, ZMod.val_zero] at hdr_pos; omega
    have hcast := congrArg (Nat.cast : ℕ → ZMod p) hmul
    rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      Polynomial.natCast_evalCoeffListMod] at hcast
    exact mul_left_cancel₀ hdv_ne (hcast.trans (by
      rw [hND, map_mul, Int.cast_mul, eval_genericPermanent_line A p t dir]))
  have hfg : g = f := poly_eq_of_eq_on_inc_nodes hts_lt hts_inc
    (by simpa [g, Polynomial.ofNatCoeffList, hclen] using
      Polynomial.natDegree_ofCoeffList_le (coeffs.map (Nat.cast : ℕ → ZMod p)))
    (natDegree_linePolyMod_le A p dir) hagree
  have hg0 : g.eval 0 = (coeffs.headD 0 : ZMod p) := by
    rw [show g = Polynomial.ofCoeffList (coeffs.map Nat.cast) from rfl,
      Polynomial.eval_ofCoeffList, Polynomial.evalCoeffList_headD_add_tail, zero_mul, add_zero]
    cases coeffs <;> simp
  have hv := congrArg ZMod.val
    (show (coeffs.headD 0 : ZMod p) = (ZeroOnePermanent A : ZMod p) by
      rw [← hg0, hfg, eval_zero_linePolyMod])
  rw [ZMod.val_natCast_of_lt hc0_lt,
    ZMod.val_natCast_of_lt ((zeroOnePermanent_lt_two_pow A).trans_le hp_ge)] at hv
  rwa [← hv]

private theorem exists_nonroot_nodes {p deg m : ℕ} [Fact p.Prime] {qPoly : Polynomial (ZMod p)}
    (hq_ne : qPoly ≠ 0) (hq_deg : qPoly.natDegree ≤ deg) (hgrid : deg + m + 1 ≤ p) :
    ∃ ts : List ℕ, ts.length = m + 1 ∧ (∀ v ∈ ts, v < p) ∧
      (∀ r < m, ts.getD r 0 < ts.getD (r + 1) 0) ∧
      ∀ r < m + 1, qPoly.eval (ts.getD r 0 : ZMod p) ≠ 0 := by
  let G := (Finset.range (deg + m + 1)).filter fun t : ℕ => qPoly.eval (t : ZMod p) ≠ 0
  have hG_card : m + 1 ≤ G.card := by
    have hroots : ((Finset.range (deg + m + 1)).filter
        fun t : ℕ => qPoly.eval (t : ZMod p) = 0).card ≤ deg :=
      (Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hq_ne
        (fun t₁ h₁ t₂ h₂ heq => by
          have h1 := (Finset.mem_range.mp (Finset.mem_filter.mp h₁).1).trans_le hgrid
          have h2 := (Finset.mem_range.mp (Finset.mem_filter.mp h₂).1).trans_le hgrid
          simpa only [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] using
            congrArg ZMod.val heq)
        fun _ ht => (Finset.mem_filter.mp ht).2).trans hq_deg
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.range (deg + m + 1)) (p := fun t => qPoly.eval (t : ZMod p) = 0)
    rw [Finset.card_range] at hsplit; change _ + G.card = _ at hsplit; omega
  let ts : List ℕ := (G.sort (· ≤ ·)).take (m + 1)
  have hlen : ts.length = m + 1 := by simp [ts, Finset.length_sort, hG_card]
  have hmemG : ∀ v ∈ ts, v ∈ G := fun _ hv => (Finset.mem_sort _).mp (List.mem_of_mem_take hv)
  refine ⟨ts, hlen, fun _ hv => (Finset.mem_range.mp (Finset.mem_filter.mp (hmemG _ hv)).1).trans_le
      hgrid, fun r hr => ?_, fun r hr => ?_⟩
  · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp (show ts.Pairwise (· ≤ ·) from (G.pairwise_sort _).take)
        r (r + 1) (by omega) (by omega) (Nat.lt_succ_self r))
      (List.pairwise_iff_getElem.mp (show ts.Pairwise (· ≠ ·) from (G.sort_nodup _).take)
        r (r + 1) (by omega) (by omega) (Nat.lt_succ_self r))
  · rw [List.getD_eq_getElem _ _ (by omega)]
    exact (Finset.mem_filter.mp (hmemG _ (List.getElem_mem _))).2

private theorem length_encLineCert_le {p K m : ℕ} {dir ts coeffs : List ℕ}
    (hp : p < 2 ^ K) (hd_len : dir.length ≤ m * m) (hd : ∀ v ∈ dir, v < p)
    (ht_len : ts.length ≤ m + 1) (ht : ∀ v ∈ ts, v < p)
    (hc_len : coeffs.length ≤ m + 1) (hc : ∀ v ∈ coeffs, v < p) :
    (encLineCert ⟨p, dir, ts, coeffs⟩).length ≤ 6 * (m + 1) ^ 2 * (2 * K + 1) := by
  have hltK : ∀ v < p, (encNat v).length ≤ K := fun _ hv =>
    length_encNat_le_of_lt_two_pow (hv.trans hp)
  have h0 := length_encNat_le_of_lt_two_pow hp
  have h1 := length_encList_le_mul encNat hd_len fun v hv => hltK v (hd v hv)
  have h2 := length_encList_le_mul encNat ht_len fun v hv => hltK v (ht v hv)
  have h3 := length_encList_le_mul encNat hc_len fun v hv => hltK v (hc v hv)
  have heq : (encLineCert ⟨p, dir, ts, coeffs⟩).length =
      2 * (encNat p).length + 1 + (2 * (encList encNat dir).length + 1 +
        (2 * (encList encNat ts).length + 1 + (encList encNat coeffs).length)) := by
    rw [encLineCert_apply, encLineCertFields]; enc_len
  nlinarith

/-- Completeness of `lineCheck`: given `D ≠ 0` and `N = D * perm_m`, there exists an accepted
`LineCert` of encoded length at most `6 * (m + 1) ^ 2 * (2 * K + 1)` with
`K = 2 * (m * m + LD + 2) + 4 * LD + 12`. -/
theorem exists_lineCert {isPrime : ℕ → Bool}
    (hPrime : ∀ q, q.Prime ↔ isPrime q = true) {b : Bool} (A : List (List Bool)) (i : ℕ)
    (hx : (ZeroOnePermanent A).testBit i = b)
    {N D : Circuit (arithSignature ℤ) (A.length * A.length) 1}
    (hDne : D.polynomial 0 ≠ 0)
    (hND : N.polynomial 0 = D.polynomial 0 * (genericMatrix ℤ A.length).permanent) :
    let m := A.length
    let LD := (encIntArithCode D.code).length
    let K := 2 * (m * m + LD + 2) + 4 * LD + 12
    ∃ c : LineCert,
      lineCheck isPrime b A i N.code D.code c = true ∧
      (encLineCert c).length ≤ 6 * (m + 1) ^ 2 * (2 * K + 1) := by
  intro m LD K
  obtain ⟨a, p, hp, hp_lo, hp_hi, hDa⟩ :=
    exists_point_and_prime_eval_ne_zero D hDne (m * m + LD + 2)
  have hfact : Fact p.Prime := ⟨hp⟩
  have hp_ge : 2 ^ (m * m + 1) ≤ p := (Nat.pow_le_pow_right two_pos (by omega)).trans hp_lo
  have hperm_lt : ZeroOnePermanent A < p := (zeroOnePermanent_lt_two_pow A).trans_le hp_ge
  let u : Fin (m * m) → ZMod p := fun q =>
    tableMatMod A p (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
  let dir : List ℕ := List.ofFn fun q : Fin (m * m) => ((a q : ZMod p) - u q).val
  let v : Fin (m * m) → ZMod p := fun q => (dir.getD q.val 0 : ZMod p)
  let Dp := MvPolynomial.map (Int.castRingHom (ZMod p)) (D.polynomial 0)
  have hq_ne : restrictAffineLine Dp u v ≠ 0 := fun h0 => hDa (by
    rw [intCast_eval_eq_eval_map,
      show (fun q => ((a q : ℤ) : ZMod p)) = u + (1 : ZMod p) • v from
        funext fun q => by simp [v, dir],
      ← eval_restrictAffineLine, h0, Polynomial.eval_zero])
  have hgrid : 2 ^ D.size + m + 1 ≤ p := by
    have h1 : 2 ^ D.size ≤ 2 ^ (m * m + LD) :=
      Nat.pow_le_pow_right two_pos ((size_le_length_encIntArithCode D).trans (Nat.le_add_left _ _))
    have h2 : m + 1 ≤ 2 ^ (m * m + LD) := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right two_pos ((Nat.le_mul_self m).trans (Nat.le_add_right _ LD)))
    rw [pow_add] at hp_lo; omega
  obtain ⟨ts, hts_len, hts_lt, hts_inc, hts_ne⟩ := exists_nonroot_nodes hq_ne
    ((natDegree_restrictAffineLine_le Dp u v).trans
      ((MvPolynomial.totalDegree_map_le _ _).trans (D.totalDegree_polynomial_le_two_pow 0))) hgrid
  let f := linePolyMod A p dir
  let coeffs : List ℕ := (f.coeffsBelow (m + 1)).map ZMod.val
  have hcoeffs_poly : Polynomial.ofCoeffList (coeffs.map (Nat.cast : ℕ → ZMod p)) = f := by
    simpa [coeffs, List.map_map, Function.comp_def] using
      Polynomial.ofCoeffList_coeffsBelow (Nat.lt_succ_of_le (natDegree_linePolyMod_le A p dir))
  have hc0 : coeffs.headD 0 = ZeroOnePermanent A := by
    rw [show coeffs.headD 0 = (f.coeff 0).val by
        simp [coeffs, Polynomial.coeffsBelow, List.range_succ_eq_map],
      Polynomial.coeff_zero_eq_eval_zero, eval_zero_linePolyMod, ZMod.val_natCast_of_lt hperm_lt]
  refine ⟨⟨p, dir, ts, coeffs⟩, ?_, length_encLineCert_le hp_hi (by simp [dir])
    (by simp [dir, ZMod.val_lt]) hts_len.le hts_lt (by simp [coeffs])
    (by simp [coeffs, ZMod.val_lt])⟩
  simp only [lineCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨(hPrime p).mp hp, hp_ge⟩, by simp [coeffs, m]⟩, hc0.symm ▸ hperm_lt⟩, hts_len⟩,
    fun r hr => (List.getD_eq_getElem ts 0 (hts_len.symm ▸ hr)).symm ▸
      hts_lt _ (List.getElem_mem _)⟩, hts_inc⟩, fun r hr => ?_⟩, hc0.symm ▸ hx⟩
  set t := ts.getD r 0
  rw [headD_intModularOutputs_lineInputs A t dir D, headD_intModularOutputs_lineInputs A t dir N]
  have hDne_t : ((MvPolynomial.eval (linePtInt A t dir) (D.polynomial 0) : ℤ) : ZMod p) ≠ 0 := by
    rw [Circuit.eval_polynomial, intCast_eval_eq_eval_map,
      show (fun q => (linePtInt A t dir q : ZMod p)) = u + (t : ZMod p) • v from
        funext fun q => by simp [linePtInt, u, v, tableMatMod],
      ← eval_restrictAffineLine]
    exact hts_ne r hr
  refine ⟨Nat.one_le_iff_ne_zero.mpr (by rwa [ne_eq, ZMod.val_eq_zero]), ?_⟩
  rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val,
    Polynomial.natCast_evalCoeffListMod, hcoeffs_poly, hND, map_mul, Int.cast_mul,
    eval_genericPermanent_line A p t dir]

end Cslib.Circuits.Arithmetic.DivisionInternal
