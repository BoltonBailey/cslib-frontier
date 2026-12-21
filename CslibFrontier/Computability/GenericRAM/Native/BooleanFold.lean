/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.GenericRAM.Native.IndexFold
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Streaming local Boolean assignments

The runtime dimension is unary and the current index is binary. The existing `lowBits` decoder
returns exactly that many bits, padding or truncating on arbitrary indices. Its certificate below
is derived from direct native list/bit primitives; no legacy polynomial-time bridge is used.
The assignment list in the correctness specification is not constructed by the streaming loop.

This is the local Boolean-vector component of the enumeration in [OpenAI2026ETH], Lemma 3.2 and
Proposition 3.4, pp. 22–26. It is not a mixed-radix or subset-pair enumerator, and gives no
polynomial-time bound for a whole loop with exponentially many rounds. `certificate_bounds` gives
the loop's explicit bounds instead: when the components are polynomial and every prefix keeps its
accumulator polynomially bounded, the workspace is polynomial and the time is `2 ^ n + 1` times a
polynomial.
-/

@[expose] public section

namespace Cslib.GenericRAM.BooleanFold

open Turing.MultiTapeTM
open Cslib.BitString


/-- The fixed decoder reads its runtime width in unary and its runtime index in binary.
The actual machine has polynomial time and charged workspace in their complete pair encoding. -/
theorem decoder_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => lowBits p.1 p.2)
      (encProd encUnary encNat) encBits := by
  have _ : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2.testBit p.2)
      (encProd (encProd encUnary encNat) encUnary) encBool :=
    ComputableInPolyTime.binary_testBit (by polytime) (by polytime)
  exact ComputableInPolyTime.listToBits.comp (by polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ => (List.range p.1).map fun i => p.2.testBit i)
      (encProd encUnary encNat) (encList encBool))

/-- Bounds selected from the direct fixed decoder machine; the machine is uniform in both
runtime width and index. This is not a separate finite machine for every width. -/
noncomputable def decoder :
    NativeCertificate (fun p : ℕ × ℕ => lowBits p.1 p.2)
      (encProd encUnary encNat) encBits :=
  NativeCertificate.ofPolyTime decoder_polyTime

/-- Both selected decoder resource bounds are polynomial in the full encoded input length. -/
theorem decoder_isPolynomial : decoder.IsPolynomial :=
  NativeCertificate.ofPolyTime_isPolynomial decoder_polyTime

/-- The conceptual sequence of decoded indices is exactly the old materializing enumeration.
Only this specification uses the list of all indices. -/
theorem decoded_range_eq_enumList (n : ℕ) :
    (List.range (2 ^ n)).map (lowBits n) = enumList n := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_map, List.getElem_range, enumList_eq_ofFn, List.getElem_ofFn]
  exact lowBits_eq_ofFn_equivFin_symm n ⟨i, by simpa using hi⟩

/-- Distinct valid indices decode to distinct runtime words. -/
theorem decoder_injective (n : ℕ) :
    Function.Injective (fun j : Fin (2 ^ n) => lowBits n j) := by
  intro i j h
  apply (equivFin n).symm.injective
  exact List.ofFn_inj.mp (by simpa only [lowBits_eq_ofFn_equivFin_symm] using h)

/-- Every runtime word of the declared length is decoded by exactly one valid index. -/
theorem decoder_coverage (n : ℕ) (word : List Bool) (hw : word.length = n) :
    ∃! j : Fin (2 ^ n), lowBits n j = word := by
  have hm : word ∈ enumList n := mem_enumList.mpr hw
  rw [← decoded_range_eq_enumList] at hm
  obtain ⟨j, hj, heq⟩ := List.mem_map.mp hm
  refine ⟨⟨j, List.mem_range.mp hj⟩, heq, ?_⟩
  intro k hk
  exact decoder_injective n (hk.trans heq.symm)

/-- Construct the exponential visit count in binary, in linear time in the unary dimension.
Only `n + 1` output bits are produced; no unary representation of `2 ^ n` is constructed. -/
def clock : NativeCertificate (fun n : ℕ => 2 ^ n) encUnary encNat where
  time n := (encUnary n).length
  space n := (encUnary n).length
  computes := by
    apply ComputableInOWithOutput.of_linear
    apply ComputableInDegree.of_transducer twoPowT
    intro n
    change encNat (2 ^ n) = twoPowT.run () (encUnary n)
    rw [encNat_two_pow, twoPowT_run, encUnary_apply, List.length_replicate]

variable {β : Type}

/-- Retained streaming accumulator of `BooleanFold`, pairing the invariant unary `width` with
the caller's fold accumulator `acc`. -/
@[ext] structure StreamAcc (β : Type) where
  /-- Runtime Boolean-word width, encoded in unary. -/
  width : ℕ
  /-- Caller's running fold accumulator. -/
  acc : β
  deriving DecidableEq, Inhabited

/-- Encoding of `StreamAcc β`, framing unary `width` before the caller's accumulator under `encB`
(`encProd encUnary encB`). -/
enc_structure encStreamAcc (encB : β ↪ List Bool) : StreamAcc β where
  width : encUnary, acc : encB

/-- Decoded Boolean-cube visit `(width, word)` pairing the unary width with the decoded bit word
`word`. -/
@[ext] structure VisitItem where
  /-- Runtime Boolean-word width, encoded in unary. -/
  width : ℕ
  /-- Decoded Boolean word of length `width`. -/
  word : List Bool
  deriving DecidableEq, Inhabited

/-- Encoding of `VisitItem`, framing unary `width` before the raw bit word
(`encProd encUnary encBits`). -/
enc_structure encVisitItem : VisitItem where
  width : encUnary, word : encBits

/-- Input to one `BooleanFold` callback, pairing the decoded `VisitItem` with the caller's running
fold accumulator `acc`. -/
@[ext (flat := false)] structure CallbackInput (β : Type) extends VisitItem where
  /-- Caller's running fold accumulator. -/
  acc : β
  deriving DecidableEq, Inhabited

/-- Encoding of `CallbackInput β`, framing `encVisitItem` before the caller's accumulator under
`encB` (`encProd (encProd encUnary encBits) encB`). -/
enc_structure encCallbackInput (encB : β ↪ List Bool) : CallbackInput β where
  toVisitItem : encVisitItem, acc : encB

/-- Decode the current index, retain the runtime dimension and invoke the full captured body. -/
def visit (body : CallbackInput β → β) (p : ℕ × StreamAcc β) : StreamAcc β :=
  let (j, st) := p
  ⟨st.width, body ⟨⟨st.width, lowBits st.width j⟩, st.acc⟩⟩

/-- A prefix of the streaming assignment traversal, retaining width and captured accumulator. -/
def runPrefix (body : CallbackInput β → β) (n j : ℕ) (initial : β) : ℕ × StreamAcc β :=
  IndexFold.run (visit body) j ⟨n, initial⟩

/-- The whole traversal, including its completed index and retained dimension. -/
def run (body : CallbackInput β → β) (n : ℕ) (initial : β) : ℕ × StreamAcc β :=
  runPrefix body n (2 ^ n) initial

/-- The dimension is preserved at every prefix, independent of the body. -/
@[simp] theorem prefix_width (body : CallbackInput β → β) (n j : ℕ) (initial : β) :
    (runPrefix body n j initial).2.width = n :=
  IndexFold.run_proj_eq_of_step (visit body) StreamAcc.width (fun _ => rfl) j ⟨n, initial⟩

/-- Every prefix visits the decoded words in increasing index order. -/
theorem prefix_accumulator (body : CallbackInput β → β) (n j : ℕ) (initial : β) :
    (runPrefix body n j initial).2.acc =
      (List.range j).foldl (fun acc i => body ⟨⟨n, lowBits n i⟩, acc⟩) initial :=
  IndexFold.run_acc_eq_foldl_range (visit body) StreamAcc.width StreamAcc.acc
    (fun acc i => body ⟨⟨n, lowBits n i⟩, acc⟩) ⟨n, initial⟩ (fun _ => rfl)
    (fun _ _ h => by simp only [visit, h]) j

/-- The streaming traversal agrees with the existing enumeration, hence covers every runtime
word of length `n` exactly once in that enumeration's order. The right side is
specification-only. -/
theorem run_accumulator (body : CallbackInput β → β) (n : ℕ) (initial : β) :
    (run body n initial).2.acc =
      (enumList n).foldl (fun acc word => body ⟨⟨n, word⟩, acc⟩) initial := by
  rw [run, ← decoded_range_eq_enumList]
  exact IndexFold.run_acc_eq_foldl_map (visit body) StreamAcc.width StreamAcc.acc (lowBits n)
    (fun acc word => body ⟨⟨n, word⟩, acc⟩) ⟨n, initial⟩ (fun _ => rfl)
    (fun _ _ h => by simp only [visit, h]) (2 ^ n)

/-- Streaming state `(j, st)` of `runPrefix`: the current index `j` in binary framed before the
retained `StreamAcc β` (`encProd encNat (encStreamAcc encB)`). -/
abbrev encStreamState (encB : β ↪ List Bool) : ℕ × StreamAcc β ↪ List Bool :=
  encProd encNat (encStreamAcc encB)

variable {encB : β ↪ List Bool}

/-- The full live state contains the binary index, retained unary width and accumulator.
No word list or exponential history contributes to this prefix bound. -/
theorem length_prefix_le (body : CallbackInput β → β) (n j B : ℕ) (initial : β)
    (hj : j ≤ 2 ^ n) (hB : (encB (runPrefix body n j initial).2.acc).length ≤ B) :
    (encStreamState encB (runPrefix body n j initial)).length ≤ 4 * n + 4 + B := by
  have hi : (runPrefix body n j initial).1 = j := IndexFold.run_index _ _ _
  have hn := length_encNat_le_of_le_two_pow hj
  enc_len [encStreamAcc_apply, encStreamAccFields, prefix_width, hi] at hB ⊢

/-- The decoded word itself always has the declared runtime dimension, even on arbitrary
indices. This bounds temporary callback input as well as the persistent state. -/
theorem length_callback_input (n j : ℕ) (acc : β) :
    (encCallbackInput encB ⟨⟨n, lowBits n j⟩, acc⟩).length =
      6 * n + 3 + (encB acc).length := by
  enc_len [encCallbackInput_apply, encCallbackInputFields, encVisitItem_apply,
    encVisitItemFields, length_lowBits]

/-- Prepare the complete runtime width/word/captured-accumulator input for one callback. -/
theorem prepare_polyTime :
    ComputableInPolyTime (fun p : ℕ × StreamAcc β =>
      CallbackInput.mk ⟨p.2.width, lowBits p.2.width p.1⟩ p.2.acc)
      (encStreamState encB) (encCallbackInput encB) :=
  encCallbackInput_mk_polyTime encB
    (encVisitItem_mk_polyTime (by fun_prop)
      (decoder_polyTime.comp (g := fun p : ℕ × StreamAcc β => (p.2.width, p.1)) (by fun_prop)))
    (by fun_prop)

/-- Construct the actual native captured callback, retaining width outside the user body.
Only the supplied body's certificate is assumed; decoder/preparation efficiency is proved here. -/
noncomputable def visitCertificate {body : CallbackInput β → β}
    (cb : NativeCertificate body (encCallbackInput encB) encB) :
    NativeCertificate (visit body) (encStreamState encB) (encStreamAcc encB) :=
  ((NativeCertificate.linear ((encStreamAcc_width_inO encB).comp_linear
    (ComputableInOWithOutput.snd encNat (encStreamAcc encB)))).prod
      (cb.comp (NativeCertificate.ofPolyTime prepare_polyTime))).post
    (encStreamAcc_mk_deg encB).inO_one

/-- A polynomial native body gives a polynomial native visit, in the COMPLETE encoded
index/width/captured-state input. This is a per-visit result, not a whole-loop bound. -/
theorem visitCertificate_isPolynomial {body : CallbackInput β → β}
    (cb : NativeCertificate body (encCallbackInput encB) encB)
    (hcb : cb.IsPolynomial) : (visitCertificate cb).IsPolynomial :=
  NativeCertificate.prod_isPolynomial _ _ (NativeCertificate.linear_isPolynomial _)
    (NativeCertificate.comp_isPolynomial cb _ hcb
      (NativeCertificate.ofPolyTime_isPolynomial prepare_polyTime))

/-- A single native machine handles all runtime dimensions. Count construction, initialization,
decoding and captured callback costs are included. The inherited IndexFold bounds retain maximum
live-state/workspace and linear-in-visit-count time; no exponential whole-loop PT claim is made. -/
noncomputable def certificate {α : Type} {encIn : α ↪ List Bool}
    {dimension : α → ℕ} {initial : α → β} {body : CallbackInput β → β}
    (cn : NativeCertificate dimension encIn encUnary)
    (ci : NativeCertificate initial encIn encB)
    (cb : NativeCertificate body (encCallbackInput encB) encB) :
    NativeCertificate (fun a => run body (dimension a) (initial a)) encIn (encStreamState encB) :=
  IndexFold.certificate (clock.comp cn)
    ((cn.prod ci).post (encStreamAcc_mk_deg encB).inO_one) (visitCertificate cb)

/-- The clock is linear in the unary dimension. -/
theorem clock_isPolynomial : clock.IsPolynomial := ⟨.self, .self⟩

/-- **Explicit bounds of a streaming traversal.** Suppose the dimension, the initial state and
the body have polynomial certificates, and every prefix keeps its accumulator within a polynomial
bound `B` in the encoded input length. Then the traversal of all `2 ^ n` words, for `n` the
dimension, uses polynomial workspace, and its time is `2 ^ n + 1` times a polynomial. The
traversal count enters only the time. -/
theorem certificate_bounds {α : Type} {encIn : α ↪ List Bool}
    {dimension : α → ℕ} {initial : α → β} {body : CallbackInput β → β}
    {cn : NativeCertificate dimension encIn encUnary}
    {ci : NativeCertificate initial encIn encB}
    {cb : NativeCertificate body (encCallbackInput encB) encB}
    (hcn : cn.IsPolynomial) (hci : ci.IsPolynomial) (hcb : cb.IsPolynomial)
    {B : α → ℕ} (hB : PolyBounded (fun a => (encIn a).length) B)
    (hstate : ∀ a j, j ≤ 2 ^ dimension a →
      (encB (runPrefix body (dimension a) j (initial a)).2.acc).length ≤ B a) :
    PolyBounded (fun a => (encIn a).length) (certificate cn ci cb).space ∧
      ∃ T : α → ℕ, PolyBounded (fun a => (encIn a).length) T ∧
        ∀ a, (certificate cn ci cb).time a ≤ (2 ^ dimension a + 1) * T a := by
  have hdim : PolyBounded (fun a => (encIn a).length) dimension := by
    simpa only [encUnary_apply, List.length_replicate] using (cn.polyTime hcn).polyBounded_length
  exact IndexFold.certificate_bounds
    (NativeCertificate.comp_isPolynomial _ _ clock_isPolynomial hcn)
    (NativeCertificate.prod_isPolynomial _ _ hcn hci)
    (visitCertificate_isPolynomial cb hcb)
    ((((PolyBounded.const 2).mul hdim).add (.const 1)).add hB)
    (fun a j hj => by
      have := hstate a j hj
      change (encStreamAcc encB (runPrefix body (dimension a) j (initial a)).2).length ≤ _
      enc_len [encStreamAcc_apply, encStreamAccFields, prefix_width])

/-- Monotone polynomial time and workspace envelope for preparing a `BooleanFold` callback input
from a streaming state of encoded length at most `L`. -/
noncomputable def prepareOverhead (encB : β ↪ List Bool) (L : ℕ) : ℕ :=
  polyEnvelope (NativeCertificate.ofPolyTime_isPolynomial (prepare_polyTime (encB := encB))).1 L +
    polyEnvelope (NativeCertificate.ofPolyTime_isPolynomial (prepare_polyTime (encB := encB))).2 L

/-- `prepareOverhead encB` is polynomially bounded. -/
@[fun_prop] theorem polynomiallyBounded_prepareOverhead (encB : β ↪ List Bool) :
    Cslib.PolynomiallyBounded (prepareOverhead encB) := by
  unfold prepareOverhead; fun_prop

/-- `prepareOverhead encB` is monotone. -/
theorem monotone_prepareOverhead (encB : β ↪ List Bool) : Monotone (prepareOverhead encB) :=
  (monotone_polyEnvelope _).add (monotone_polyEnvelope _)

/-- Explicit streaming resource bound for `BooleanFold.run` compiled via
`IndexFold.computableInO_decoded`: time scales with `2 ^ dimension a + 1` while workspace is
independent of the traversal count. -/
theorem computableInO {α : Type} {encIn : α ↪ List Bool}
    {dimension : α → ℕ} {initial : α → β} {body : CallbackInput β → β}
    (cn : NativeCertificate dimension encIn encUnary)
    (ci : NativeCertificate initial encIn encB)
    (cb : NativeCertificate body (encCallbackInput encB) encB)
    {B R Q : α → ℕ}
    (hB : ∀ a j, j ≤ 2 ^ dimension a →
      (encB (runPrefix body (dimension a) j (initial a)).2.acc).length ≤ B a)
    (hR : ∀ a j, j ≤ 2 ^ dimension a →
      cb.time ⟨⟨dimension a, lowBits (dimension a) j⟩,
        (runPrefix body (dimension a) j (initial a)).2.acc⟩ ≤ R a)
    (hQ : ∀ a j, j ≤ 2 ^ dimension a →
      cb.space ⟨⟨dimension a, lowBits (dimension a) j⟩,
        (runPrefix body (dimension a) j (initial a)).2.acc⟩ ≤ Q a) :
    ComputableInOWithOutput (fun a => run body (dimension a) (initial a)) encIn
      (encStreamState encB)
      (fun a => cn.time a + (encIn a).length + ci.time a +
        (2 ^ dimension a + 1) *
          ((dimension a + 2) ^ 2 + B a +
            prepareOverhead encB (4 * dimension a + 4 + B a) + R a))
      (fun a => cn.space a + (encIn a).length + ci.space a +
        (dimension a + 2) + B a +
          prepareOverhead encB (4 * dimension a + 4 + B a) + Q a) := by
  let hp := NativeCertificate.ofPolyTime_isPolynomial (prepare_polyTime (encB := encB))
  let Rv (a : α) := 4 * dimension a + 4 + B a + prepareOverhead encB (4 * dimension a + 4 + B a)
  have hv (a : α) (j : ℕ) (hj : j ≤ 2 ^ dimension a)
      (hst : (encStreamState encB (runPrefix body (dimension a) j (initial a))).length ≤
        2 * (dimension a + 1) + 2 * dimension a + 2 + B a) :
      (visitCertificate cb).time (runPrefix body (dimension a) j (initial a)) ≤ Rv a + R a ∧
        (visitCertificate cb).space (runPrefix body (dimension a) j (initial a)) ≤ Rv a + Q a := by
    have hst' : (encStreamState encB (runPrefix body (dimension a) j (initial a))).length ≤
        4 * dimension a + 4 + B a := by omega
    have hpT := le_polyEnvelope hp.1 _ hst'
    have hpS := le_polyEnvelope hp.2 _ hst'
    have hr := hR a j hj
    have hq := hQ a j hj
    dsimp only [visitCertificate, NativeCertificate.post, NativeCertificate.prod,
      NativeCertificate.linear, NativeCertificate.comp, Function.comp_apply, Rv, prepareOverhead,
      encStreamState] at hst' ⊢
    rw [prefix_width, show (runPrefix body (dimension a) j (initial a)).1 = j from
      IndexFold.run_index _ _ _]
    exact ⟨by omega, by omega⟩
  have hloop := IndexFold.computableInO_decoded (encP := encUnary) (encG := encB)
    StreamAcc.width StreamAcc.acc ((clock.comp cn).congr fun _ => rfl)
    (((cn.prod ci).post (encStreamAcc_mk_deg encB).inO_one).congr fun _ => rfl)
    (visitCertificate cb) (fun _ => rfl)
    (fun s => by enc_len [encStreamAcc_apply, encStreamAccFields])
    (L := fun a => dimension a + 1) (P_len := dimension) (B := B)
    (R := fun a => Rv a + R a) (Q := fun a => Rv a + Q a)
    (fun a => le_of_eq (length_encNat_two_pow (dimension a)))
    (fun a => by simp [encUnary_apply]) hB
    (fun a j hj hst => (hv a j hj hst).1) (fun a j hj hst => (hv a j hj hst).2)
  refine hloop.mono 8 (fun a => ?_) (fun a => ?_)
  · simp only [NativeCertificate.congr_time, NativeCertificate.comp_time,
      NativeCertificate.post_time, NativeCertificate.prod_time, Function.comp_apply, clock,
      encUnary_apply, List.length_replicate]
    have hstep : (dimension a + 1 + 1) ^ 2 + dimension a + B a + (Rv a + R a) ≤
        6 * ((dimension a + 2) ^ 2 + B a +
          prepareOverhead encB (4 * dimension a + 4 + B a) + R a) := by
      rw [show dimension a + 1 + 1 = dimension a + 2 by omega]; dsimp only [Rv]; nlinarith
    have h1 : dimension a ≤ (2 ^ dimension a + 1) *
        ((dimension a + 2) ^ 2 + B a + prepareOverhead encB (4 * dimension a + 4 + B a) + R a) :=
      (by nlinarith : dimension a ≤ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    have hmul := Nat.mul_le_mul_left (2 ^ dimension a + 1) hstep
    rw [Nat.mul_left_comm] at hmul; omega
  · simp only [NativeCertificate.congr_space, NativeCertificate.comp_space,
      NativeCertificate.post_space, NativeCertificate.prod_space, clock,
      encUnary_apply, List.length_replicate]; dsimp only [Rv]; omega

/-- Streaming `BooleanFold.run` under polynomial `dimension`, `initial`, and prefix-accumulator
bound `B`, with arbitrary independent per-visit bounds `R` and `Q`. -/
theorem exists_computableInO_of_visit_bounds {α : Type} {encIn : α ↪ List Bool}
    {dimension : α → ℕ} {initial : α → β} {body : CallbackInput β → β}
    (cn : NativeCertificate dimension encIn encUnary)
    (ci : NativeCertificate initial encIn encB)
    (cb : NativeCertificate body (encCallbackInput encB) encB)
    (hcn : cn.IsPolynomial) (hci : ci.IsPolynomial)
    {R Q B : α → ℕ} (hB_pb : PolyBounded (fun a => (encIn a).length) B)
    (hR : ∀ a j, j ≤ 2 ^ dimension a →
      (visitCertificate cb).time (runPrefix body (dimension a) j (initial a)) ≤ R a)
    (hQ : ∀ a j, j ≤ 2 ^ dimension a →
      (visitCertificate cb).space (runPrefix body (dimension a) j (initial a)) ≤ Q a)
    (hB : ∀ a j, j ≤ 2 ^ dimension a →
      (encB (runPrefix body (dimension a) j (initial a)).2.acc).length ≤ B a) :
    ∃ overhead : α → ℕ,
      PolyBounded (fun a => (encIn a).length) overhead ∧
      ComputableInOWithOutput (fun a => run body (dimension a) (initial a)) encIn
        (encStreamState encB)
        (fun a => (2 ^ dimension a + 1) * (overhead a + R a))
        (fun a => overhead a + Q a) := by
  have hdim : PolyBounded (fun a => (encIn a).length) dimension := by
    simpa only [encUnary_apply, List.length_replicate] using (cn.polyTime hcn).polyBounded_length
  exact IndexFold.exists_computableInO (clock.comp cn)
    ((cn.prod ci).post (encStreamAcc_mk_deg encB).inO_one) (visitCertificate cb)
    (NativeCertificate.comp_isPolynomial _ _ clock_isPolynomial hcn)
    (NativeCertificate.prod_isPolynomial _ _ hcn hci)
    (B := fun a => 2 * dimension a + 1 + B a) (by growth_poly) hR hQ
    (fun a j hj => by
      have := hB a j hj
      change (encStreamAcc encB (runPrefix body (dimension a) j (initial a)).2).length ≤ _
      enc_len [encStreamAcc_apply, encStreamAccFields, prefix_width])

/-- Streaming `BooleanFold.run` under polynomial `dimension`, `initial`, prefix-accumulator bound
`B`, and polynomial callback glue `glueT`/`glueS` plus arbitrary external bounds `R`/`Q`: absorbs
all index decoding, input preparation, and callback glue into a single polynomial `overhead`. -/
theorem exists_computableInO_of_callback_bounds {α : Type} {encIn : α ↪ List Bool}
    {dimension : α → ℕ} {initial : α → β} {body : CallbackInput β → β}
    (cn : NativeCertificate dimension encIn encUnary)
    (ci : NativeCertificate initial encIn encB)
    (cb : NativeCertificate body (encCallbackInput encB) encB)
    (hcn : cn.IsPolynomial) (hci : ci.IsPolynomial)
    {B R Q : α → ℕ} {glueT glueS : CallbackInput β → ℕ}
    (hB_pb : PolyBounded (fun a => (encIn a).length) B)
    (hglueT : PolyBounded (fun q => (encCallbackInput encB q).length) glueT)
    (hglueS : PolyBounded (fun q => (encCallbackInput encB q).length) glueS)
    (hB : ∀ a j, j ≤ 2 ^ dimension a →
      (encB (runPrefix body (dimension a) j (initial a)).2.acc).length ≤ B a)
    (hR : ∀ a j, j ≤ 2 ^ dimension a →
      let q : CallbackInput β :=
        ⟨⟨dimension a, lowBits (dimension a) j⟩, (runPrefix body (dimension a) j (initial a)).2.acc⟩
      cb.time q ≤ glueT q + R a)
    (hQ : ∀ a j, j ≤ 2 ^ dimension a →
      let q : CallbackInput β :=
        ⟨⟨dimension a, lowBits (dimension a) j⟩, (runPrefix body (dimension a) j (initial a)).2.acc⟩
      cb.space q ≤ glueS q + Q a) :
    ∃ overhead : α → ℕ,
      PolyBounded (fun a => (encIn a).length) overhead ∧
      ComputableInOWithOutput (fun a => run body (dimension a) (initial a)) encIn
        (encStreamState encB)
        (fun a => (2 ^ dimension a + 1) * (overhead a + R a))
        (fun a => overhead a + Q a) := by
  have hdim : PolyBounded (fun a => (encIn a).length) dimension := by
    simpa only [encUnary_apply, List.length_replicate] using (cn.polyTime hcn).polyBounded_length
  have hqLen : PolyBounded (fun a => (encIn a).length) (fun a => 6 * dimension a + 3 + B a) := by
    growth_poly
  have hloop := computableInO cn ci cb hB
    (R := fun a => polyEnvelope hglueT (6 * dimension a + 3 + B a) + R a)
    (Q := fun a => polyEnvelope hglueS (6 * dimension a + 3 + B a) + Q a)
    (fun a j hj => (hR a j hj).trans (Nat.add_le_add_right (le_polyEnvelope hglueT _
      (by rw [length_callback_input]; have := hB a j hj; omega)) _))
    (fun a j hj => (hQ a j hj).trans (Nat.add_le_add_right (le_polyEnvelope hglueS _
      (by rw [length_callback_input]; have := hB a j hj; omega)) _))
  refine ⟨fun a => cn.time a + cn.space a + (encIn a).length + ci.time a + ci.space a +
      (dimension a + 2) ^ 2 + (dimension a + 2) + B a +
      prepareOverhead encB (4 * dimension a + 4 + B a) +
      polyEnvelope hglueT (6 * dimension a + 3 + B a) +
      polyEnvelope hglueS (6 * dimension a + 3 + B a),
    by growth_poly [polyBounded_polyEnvelope_comp hglueT hqLen,
      polyBounded_polyEnvelope_comp hglueS hqLen,
      (PolyBounded.of_polynomiallyBounded (fun a => 4 * dimension a + 4 + B a)
        (polynomiallyBounded_prepareOverhead encB)).comp (by growth_poly)],
    hloop.mono_le (fun a => ?_) (fun a => ?_)⟩
  · refine (Nat.add_le_add (Nat.le_mul_of_pos_left _
        (Nat.succ_pos (2 ^ dimension a))) le_rfl).trans ?_
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by dsimp only; omega)
  · dsimp only; omega

end Cslib.GenericRAM.BooleanFold
