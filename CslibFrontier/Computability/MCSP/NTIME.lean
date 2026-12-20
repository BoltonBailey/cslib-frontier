/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.MCSP.Basic
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.MCSP.NP
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# MCSP in nondeterministic quasi-linear time

`MCSP.mem_NP` puts MCSP in `NP` with a polynomial verifier. This module proves a near-linear
nondeterministic time bound. For a threshold `s₁` computable in polynomial time from `m` in unary
to unary (for example `fun m => m ^ k`, by `ComputableInPolyTime.unary_pow`), the truth tables of
length `N = 2 ^ m` with a circuit of at most `s₁ m` gates (`Cslib.GapMCSP.yesSet s₁`, the
yes-instances of Gap-MCSP and the language of `MCSP[s₁]`) form a language in
`NTIME (N * (log N + 1) ^ K)` for some exponent `K` that depends on `s₁`
(`Cslib.GapMCSP.exists_yesSet_mem_NTIME_polylog`). The result is original: the argument is the
standard guess-and-verify one, carried out on the library's multi-tape machines with their costs.

**The verifier.** The certificate is a circuit in the format of
`Cslib.Circuits.Boolean.readCertificate`, of length `certLength m (s₁ m)`. The verifier streams the
table once (`Turing.MultiTapeTM.ComputableInTimeAndSpace.foldl_bits_pair_stream_sum`). Its state
holds `m`, `s₁ m`, the certificate, the index `i` of the next table bit and the verdict so far, and
each round compares the circuit at the point numbered `i` with the table bit. At the end it checks
that the table has `2 ^ m` bits and that the certificate is a well-formed circuit.

**Why streaming.** A verifier that looks table bits up, such as `Cslib.MCSP.tableVerifier`, pays
the length of the table for every lookup on a Turing machine, so the natural bound for it is
quadratic in `N`. The stream never copies the table, so the run costs the sum of its rounds. The
state is polylogarithmic in `N` and a round is polynomial in the state, so the run costs
`N * polylog N`.

## Main results

* `Cslib.GapMCSP.exists_yesSet_mem_NTIME_polylog`: `GapMCSP.yesSet s₁ ∈ NTIME` of
  `fun n => (n + 1) * (Nat.log 2 n + 1) ^ K` for some `K`, when `s₁` is polynomial-time in unary.
-/

public section

namespace Cslib.GapMCSP

open Turing Turing.MultiTapeTM Cslib.Complexity Cslib.MCSP Cslib.Circuits Cslib.Circuits.Boolean

/-! ### The streaming verifier -/

/-- The state of the streaming verifier. -/
private structure State where
  /-- The number of inputs `m` of the certified circuit. -/
  arity : ℕ
  /-- The gate budget `s₁ m` of the certificate. -/
  budget : ℕ
  /-- The certificate, in the format of `readCertificate`. -/
  certificate : List Bool
  /-- The index of the next truth table bit. -/
  next : ℕ
  /-- Whether the circuit agreed with every table bit read so far. -/
  agrees : Bool

/-- The state as the tuple of its fields: the arity and the budget in unary, the certificate in
bits, the index in binary and the verdict. -/
private enc_structure encState : State where
  arity : encUnary, budget : encUnary, certificate : encBits, next : encNat, agrees : encBool

/-- The value of the certified circuit at the point numbered `i` (`BitString.lowBits m i`, the
order of truth tables). -/
private def evalAt (st : State) (i : ℕ) : Bool :=
  evalCertificate st.arity st.budget st.certificate (BitString.lowBits st.arity i)

/-- **One round of the stream**: compare the circuit at the current point with the table bit `b`,
and move to the next point. -/
private def step (st : State) (b : Bool) : State :=
  { st with next := st.next + 1, agrees := st.agrees && (evalAt st st.next == b) }

/-- The initial state, from the length `n` of the table and the certificate `w`: the number of
inputs is `log₂ n` and the budget is `s₁` of it. -/
private def init (s₁ : ℕ → ℕ) (n : ℕ) (w : List Bool) : State :=
  ⟨Nat.log 2 n, s₁ (Nat.log 2 n), w, 0, true⟩

/-- Stream the table from a state. -/
private def run (q : State × List Bool) : State := q.2.foldl step q.1

/-- The verdict: every bit agreed, the table has exactly `2 ^ m` bits, and the certificate is a
well-formed circuit with at most `s₁ m` gates. -/
private def final (st : State) : Bool :=
  st.agrees && st.next == 2 ^ st.arity && validCertificate st.arity st.budget st.certificate

/-- **The verifier** for `GapMCSP.yesSet s₁`, on a truth table and a certificate. -/
private def streamVerifier (s₁ : ℕ → ℕ) (p : List Bool × List Bool) : Bool :=
  final (run (init s₁ p.1.length p.2, p.1))

/-- The certificate length: `certLength` for `m = log₂ |x|` inputs and `s₁ m` gates. -/
private def certLen (s₁ : ℕ → ℕ) (x : List Bool) : ℕ :=
  certLength (Nat.log 2 x.length) (s₁ (Nat.log 2 x.length))

/-- **The stream**, in closed form: the index advances by the length of the list, and the verdict
is the conjunction of the comparisons at the points `i, i + 1, …`. -/
private theorem foldl_step (st : State) (l : List Bool) :
    l.foldl step st =
      { st with
        next := st.next + l.length
        agrees := st.agrees && (l.zipIdx st.next).all fun t => evalAt st t.2 == t.1 } := by
  induction l generalizing st with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons, ih]
    simp only [step, evalAt, List.zipIdx_cons, List.all_cons, List.length_cons, Bool.and_assoc]
    congr 1
    omega

private theorem streamVerifier_eq (s₁ : ℕ → ℕ) (x w : List Bool) :
    streamVerifier s₁ (x, w) =
      ((x.zipIdx.all fun t => evalAt (init s₁ x.length w) t.2 == t.1) &&
        (x.length == 2 ^ Nat.log 2 x.length) &&
        validCertificate (Nat.log 2 x.length) (s₁ (Nat.log 2 x.length)) w) := by
  simp only [streamVerifier, run, init, foldl_step, final, Nat.zero_add, Bool.true_and]

/-- **The verifier is correct**: a truth table is in `GapMCSP.yesSet s₁` exactly when some
certificate of length `certLen s₁ x` is accepted. -/
private theorem mem_yesSet_iff (s₁ : ℕ → ℕ) (x : List Bool) :
    x ∈ yesSet s₁ ↔ ∃ w : List Bool, w.length = certLen s₁ x ∧ streamVerifier s₁ (x, w) = true := by
  change (∃ n, ∃ h : x.length = 2 ^ n,
      complexity interpretation
        (single ((truthTable n).symm fun i => x[(i : ℕ)]'(i.isLt.trans_eq h.symm))) ≤ s₁ n) ↔ _
  constructor
  · rintro ⟨n, hn, hf⟩
    have hm : Nat.log 2 x.length = n := by rw [hn, Nat.log_pow Nat.one_lt_two]
    obtain ⟨c, hc, hsize⟩ := exists_computes_size_eq_complexity (I := interpretation)
      (f := single ((truthTable n).symm fun i : Fin (2 ^ n) =>
        x[(i : ℕ)]'(i.isLt.trans_eq hn.symm)))
    obtain ⟨w, hwlen, hvalid, heval⟩ := exists_validCertificate_of_circuit c (hsize ▸ hf)
    refine ⟨w, by rw [certLen, hm, hwlen], ?_⟩
    rw [streamVerifier_eq, hm]
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, hvalid, and_true]
    refine ⟨fun ⟨b, i⟩ ht => ?_, hn⟩
    obtain ⟨hi, rfl⟩ :=
      List.getElem?_eq_some_iff.1 (by simpa using List.mem_zipIdx_iff_getElem?.1 ht)
    set k : Fin (2 ^ n) := ⟨i, hn ▸ hi⟩
    simp only [evalAt, init, hm, show i = (k : ℕ) from rfl, BitString.lowBits_eq_ofFn_equivFin_symm,
      heval, Circuit.computes_single_iff.1 hc, truthTable_symm_apply, Equiv.apply_symm_apply]
  · rintro ⟨w, -, hV⟩
    rw [streamVerifier_eq] at hV
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hV
    obtain ⟨⟨hall, hlen⟩, hvalid⟩ := hV
    obtain ⟨C, hCS, hCeval⟩ := exists_circuit_of_validCertificate hvalid
    refine ⟨Nat.log 2 x.length, hlen,
      complexity_le_iff.2 ⟨C, Circuit.computes_single_iff.2 fun y => ?_, hCS⟩⟩
    set k := BitString.equivFin (Nat.log 2 x.length) y
    have hki : (k : ℕ) < x.length := k.isLt.trans_eq hlen.symm
    have h := hall (x[(k : ℕ)], (k : ℕ))
      (List.mem_zipIdx_iff_getElem?.2 (by simp [List.getElem?_eq_getElem hki]))
    simp only [evalAt, init, BitString.lowBits_eq_ofFn_equivFin_symm, k,
      Equiv.symm_apply_apply] at h
    rw [hCeval, h, truthTable_symm_apply]

/-! ### The machines -/

/-- A polynomial-time function is computable within a fixed power of its input length. -/
private theorem inO_of_polyTime {α β : Type} {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} (h : ComputableInPolyTime f encIn encOut) :
    ∃ d, ComputableInOWithOutput f encIn encOut (fun a => ((encIn a).length + 1) ^ d)
      (fun a => ((encIn a).length + 1) ^ d) :=
  let ⟨d, _, h⟩ := h.exists_degree
  ⟨d, h.inO⟩

variable {s₁ : ℕ → ℕ}

/-- The bound on the states of the stream of the verifier. -/
private def stateBound (q : State × List Bool) : ℕ :=
  2 * q.1.arity + 2 * q.1.budget + 2 * q.1.certificate.length +
    2 * Nat.size (q.1.next + q.2.length) + 5

/-- **The stream of the verifier**, within `|x| · stateBound^d` steps. -/
private theorem run_inO : ∃ d, ComputableInOWithOutput run (encProd encState encBits) encState
    (fun q => (q.2.length + 1) * (stateBound q + 1) ^ d) (fun q => (stateBound q + 1) ^ d) :=
  ComputableInOWithOutput.foldl_bits_pair_of_polyTime (by polytime [step, evalAt]) stateBound
    fun q i _ => by
      rw [foldl_step]
      have := Nat.size_le_size (show q.1.next + (q.2.take i).length ≤ q.1.next + q.2.length by
        simp only [List.length_take]
        omega)
      enc_len [stateBound, encState_apply, encNat_apply, Nat.size_eq_bits_len]

/-! ### The polylogarithmic bound -/

/-- A bound on every short word the verifier handles on a table of length `N`. -/
private def phi (s₁ : ℕ → ℕ) (N : ℕ) : ℕ :=
  4 * Nat.log 2 N + 4 * s₁ (Nat.log 2 N) + 2 * certLength (Nat.log 2 N) (s₁ (Nat.log 2 N)) +
    2 * Nat.size N + 8

/-- **`phi` is polylogarithmic**: a polynomial-time threshold is polynomial in `m = log₂ N`. -/
private theorem phi_le (hs₁ : ComputableInPolyTime s₁ encUnary encUnary) :
    ∃ c e, ∀ N, phi s₁ N ≤ c * (Nat.log 2 N + 1) ^ e := by
  obtain ⟨_, es, _, cs, hcs⟩ := hs₁.exists_degree
  have hlog : DegreeBounded Nat.size (Nat.log 2) 1 :=
    DegreeBounded.self.mono fun N => by
      simpa only [Nat.log2_eq_log_two] using Nat.log2_le_size N
  have hS : DegreeBounded Nat.size (fun N => s₁ (Nat.log 2 N)) (1 * es) :=
    DegreeBounded.comp (size' := id) ⟨cs, fun m => by simpa using hcs m⟩ hlog
  have hsum := (hlog.add_max hS).add_const 1
  have hcert := ((hsum.mul hsum).smul 3).mono fun N =>
    (certLength_le_three_mul_sq _ _).trans_eq (by rw [sq])
  obtain ⟨c, hc⟩ := ((((hlog.smul 4).add_max (hS.smul 4)).add_max (hcert.smul 2)).add_max
    (DegreeBounded.self.smul 2)).add_const 8
  refine ⟨c * 2 ^ _, _, fun N => (hc N).trans <|
    (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (show N.size + 1 ≤ 2 * (Nat.log 2 N + 1) by
      have := Nat.size_le_log_two_add_one N
      omega) _)).trans_eq (by rw [mul_pow, mul_assoc])⟩

/-- **`MCSP[s₁]` is in nondeterministic quasi-linear time.** For a threshold `s₁` computable in
polynomial time from `m` in unary to unary, such as `fun m => m ^ k`
(`ComputableInPolyTime.unary_pow`), the truth tables of length `N = 2 ^ m` with a circuit of at
most `s₁ m` gates form a language in `NTIME (N * (log N + 1) ^ K)` for some `K`, on the library's
multi-tape machines with `encBits`. The exponent `K` depends on `s₁`. This is the language of
`MCSP[s₁]` and the yes-instances of `GapMCSP[s₁, s₂]`. -/
theorem exists_yesSet_mem_NTIME_polylog {s₁ : ℕ → ℕ}
    (hs₁ : ComputableInPolyTime s₁ encUnary encUnary) :
    ∃ K, (yesSet s₁ : Set (List Bool)) ∈
      NTIME encBits fun n => (n + 1) * (Nat.log 2 n + 1) ^ K := by
  obtain ⟨dG, hG⟩ := inO_of_polyTime
    (f := fun n : ℕ => certLength (Nat.log 2 n) (s₁ (Nat.log 2 n)))
    (encIn := encNat) (encOut := encUnary) (by polytime [certLength])
  obtain ⟨dI, hI⟩ := inO_of_polyTime (f := fun q : ℕ × List Bool => init s₁ q.1 q.2)
    (encIn := encProd encNat encBits) (encOut := encState) (by polytime [init])
  obtain ⟨dR, hR⟩ := run_inO
  obtain ⟨dF, hF⟩ := inO_of_polyTime (f := final) (encIn := encState) (encOut := encBool)
    (by polytime [final])
  obtain ⟨c, e, hc⟩ := phi_le hs₁
  have hlen := ComputableInOWithOutput.lengthNat
  have hfst := ComputableInOWithOutput.fst encBits encBits
  have hV := hF.comp (hR.comp ((hI.comp
    ((hlen.comp hfst).prod (ComputableInOWithOutput.snd encBits encBits))).prod hfst))
  rw [show (yesSet s₁ : Set (List Bool)) =
      {x | ∃ w : List Bool, w.length = certLen s₁ x ∧ streamVerifier s₁ (x, w) = true} from
    Set.ext (mem_yesSet_iff s₁)]
  refine ⟨e * (dG + dI + dR + dF + 1), setOf_exists_mem_NTIME (V := streamVerifier s₁)
    (ℓ := certLen s₁) (hG.comp hlen) hV (C := 100 * c ^ (dG + dI + dR + dF + 1)) fun a w hw => ?_⟩
  simp only [Function.comp_apply, length_encProd, encBits_apply]
  have hrun : (encState (run (init s₁ a.length w, a))).length =
      stateBound (init s₁ a.length w, a) := by
    enc_len [run, foldl_step, stateBound, init, encState_apply, encNat_apply, Nat.size_eq_bits_len]
  rw [hrun]
  simp only [stateBound, init, Nat.zero_add, encNat_apply, Nat.size_eq_bits_len, hw, certLen]
  set N := a.length
  set L := certLength (Nat.log 2 N) (s₁ (Nat.log 2 N))
  set B := 2 * Nat.log 2 N + 2 * s₁ (Nat.log 2 N) + 2 * L + 2 * Nat.size N + 5 + 1
  set E := dG + dI + dR + dF + 1
  have hX : phi s₁ N = 4 * Nat.log 2 N + 4 * s₁ (Nat.log 2 N) + 2 * L + 2 * Nat.size N + 8 := rfl
  set Y := phi s₁ N ^ E
  have hX1 : 1 ≤ phi s₁ N := by omega
  have hpow (d : ℕ) (hd : d ≤ E) (u : ℕ) (hu : u ≤ phi s₁ N) : u ^ d ≤ Y :=
    (Nat.pow_le_pow_left hu d).trans (Nat.pow_le_pow_right hX1 hd)
  have := hpow dG (by omega) (Nat.size N + 1) (by omega)
  have := hpow dI (by omega) (2 * Nat.size N + 1 + L + 1) (by omega)
  have := Nat.mul_le_mul_left (N + 1) (hpow dR (by omega) B (by omega))
  have := hpow dF (by omega) B (by omega)
  have : L ≤ Y := (by omega : L ≤ phi s₁ N).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  have : N + 1 ≤ (N + 1) * Y := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hX1)
  have : Y ≤ (N + 1) * Y := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hY : (N + 1) * Y ≤ c ^ E * ((N + 1) * (Nat.log 2 N + 1) ^ (e * E)) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hc N) E)).trans_eq
      (by rw [mul_pow, ← pow_mul, mul_left_comm])
  rw [Nat.mul_assoc 100]
  omega

end Cslib.GapMCSP
