/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.NondeterministicSETH.Defs
public import CslibFrontier.Computability.Complexity.FineGrained.NondeterministicSETH.OracleTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Reader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.WordMachines
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayInput
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast

/-!
# Framed certificate stream codec and single-pass linear-time verifier

Internal module for `CslibFrontier.Computability.Complexity.FineGrained.NondeterministicSETH`.
Provides:
* The injective tagged query-log wire format `encodeLog` (`delimit q ++ [true, ans]` per query,
  terminated by `delimit rem ++ [false]`).
* A total linear-time framed-word decoder `decodeFrames` satisfying
  `encList encBits (decodeFrames w) = w ++ [false, false]`, avoiding any finite-state validator.
* Packaged certificate machines `HalfCertMachine` and the single-pass linear-time verifier
  `streamCheckCerts` / `computableInO_streamCheckCerts` built on
  `ComputableInTimeAndSpace.streamFold_sum` and `Turing.MultiTapeTM.frameValueReader`.
-/

public section

namespace Cslib.Complexity.NondeterministicSETH

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Injective tagged query-log encoding -/

/-- Encode the query-answer pairs `qs` (each as `delimit q ++ [true, ans]`), followed by the final
query buffer `rem` and end-of-log marker `[false]`. -/
@[expose] def encodeLog (qs : List (List Bool × Bool)) (rem : List Bool) : List Bool :=
  (qs.flatMap fun qa => delimit qa.1 ++ [true, qa.2]) ++ delimit rem ++ [false]

/-- Empty-query-list equation for `encodeLog`. -/
@[simp]
theorem encodeLog_nil (rem : List Bool) : encodeLog [] rem = delimit rem ++ [false] := rfl

/-- Cons equation for `encodeLog`. -/
@[simp]
theorem encodeLog_cons (q : List Bool) (a : Bool) (qs : List (List Bool × Bool))
    (rem : List Bool) :
    encodeLog ((q, a) :: qs) rem = delimit q ++ [true, a] ++ encodeLog qs rem := by
  simp [encodeLog, List.append_assoc]

/-- A half-delimited prefix `(qbuf.flatMap fun b => [true, b]) ++ suf` with `suf.length ≤ 1` or
`suf = [false, true]` can never equal `encodeLog qs rem`. -/
theorem encodeLog_ne_prefix (qbuf suf : List Bool) (hsuf : suf.length ≤ 1 ∨ suf = [false, true])
    (qs : List (List Bool × Bool)) (rem : List Bool) :
    (qbuf.flatMap fun b => [true, b]) ++ suf ≠ encodeLog qs rem := by
  have h1 (u tail : List Bool) (ht : tail ≠ [] ∧ tail ≠ [true]) :
      (qbuf.flatMap fun b => [true, b]) ++ suf ≠ delimit u ++ tail := by
    induction qbuf generalizing u with
    | nil =>
      intro h
      simp only [List.flatMap_nil, List.nil_append] at h
      rcases hsuf with hle | rfl
      · have hlen := congrArg List.length h
        simp only [List.length_append, length_delimit] at hlen
        have := List.length_pos_iff.mpr ht.1
        omega
      · cases u with
        | nil =>
          simp only [delimit_nil, List.singleton_append, List.cons.injEq] at h
          exact ht.2 h.2.symm
        | cons _ _ => simp [delimit_cons] at h
    | cons b qbuf ih =>
      cases u with
      | nil => simp [delimit_nil]
      | cons b' u =>
        intro h
        simp only [List.flatMap_cons, delimit_cons, List.cons_append, List.nil_append,
          List.cons.injEq] at h
        obtain ⟨_, _, hrest⟩ := h
        exact ih u hrest
  cases qs with
  | nil => exact h1 rem [false] ⟨by decide, by decide⟩
  | cons qa qs' =>
    rw [encodeLog_cons, List.append_assoc]
    exact h1 qa.1 ([true, qa.2] ++ encodeLog qs' rem) ⟨by simp, by simp⟩

/-! ### Total linear-time framed-word decoder via `[false, false]` padding -/

/-- Total decoder of an arbitrary bitstring `w` into framed entries such that
`encList encBits (decodeFrames w) = w ++ [false, false]`. -/
def decodeFrames : List Bool → List (List Bool)
  | [] => [[], []]
  | [true] => [[false]]
  | false :: rest => [] :: decodeFrames rest
  | true :: b :: rest =>
    match decodeFrames rest with
    | [] => [[b]]
    | f :: fs => (b :: f) :: fs

private theorem decodeFrames_ne_nil (w : List Bool) : decodeFrames w ≠ [] := by
  match w with
  | [] => simp [decodeFrames]
  | [true] => simp [decodeFrames]
  | false :: _ => simp [decodeFrames]
  | true :: b :: rest =>
    simp only [decodeFrames]
    cases decodeFrames rest <;> simp

private theorem encList_decodeFrames (w : List Bool) :
    encList encBits (decodeFrames w) = w ++ [false, false] := by
  match w with
  | [] => rfl
  | [true] => rfl
  | false :: rest =>
    simp [decodeFrames, encList_cons, delimit_nil, encList_decodeFrames rest]
  | true :: b :: rest =>
    have ih := encList_decodeFrames rest
    cases h : decodeFrames rest with
    | nil => exact (decodeFrames_ne_nil rest h).elim
    | cons f fs =>
      rw [h, encList_cons, encBits_apply] at ih
      simp [decodeFrames, h, encList_cons, delimit_cons, ih]

/-- `decodeFrames` recovers any `encList encBits ls` up to two trailing empty padding entries. -/
theorem decodeFrames_encList (ls : List (List Bool)) :
    decodeFrames (encList encBits ls) = ls ++ [[], []] :=
  (encList encBits).injective (by
    rw [encList_decodeFrames, encList_append]
    rfl)

/-- `decodeFrames` runs in linear time and space (simply appending `[false, false]`). -/
theorem computableInO_decodeFrames :
    ComputableInOWithOutput decodeFrames encBits (encList encBits)
      (fun w => w.length) (fun w => w.length) :=
  ((ComputableInOWithOutput.id'.bitsAppend'
      (ComputableInOWithOutput.const (encMid := encBits) [false, false])).mono 2
    (fun _ => by enc_len) (fun _ => by enc_len)).of_enc_eq fun w => by
      simpa only [encBits_apply] using encList_decodeFrames w

/-! ### Packaged oracle certificate machines and packing lemmas -/

/-- Packaged deterministic witness-length and verifier machines for one side (`P`) of an oracle
membership proof in `NondetDecidableInTimeO P encB T_B`. -/
structure HalfCertMachine {β : Type} (encB : β ↪ List Bool) (P : Set β) (T_B : β → ℝ) where
  /-- Number of work tapes of the witness-length machine. -/
  kL : ℕ
  /-- Control state type of the witness-length machine. -/
  SL : Type
  /-- Finiteness of `SL`. -/
  [finSL : Finite SL]
  /-- Deterministic machine outputting `List.replicate (ℓ y) true ++ [false]`. -/
  tmL : MultiTapeTM kL Bool SL
  /-- Number of work tapes of the verifier machine. -/
  kV : ℕ
  /-- Control state type of the verifier machine. -/
  SV : Type
  /-- Finiteness of `SV`. -/
  [finSV : Finite SV]
  /-- Deterministic verifier machine. -/
  tmV : MultiTapeTM kV Bool SV
  /-- Witness length function. -/
  ℓ : β → ℕ
  /-- Verifier predicate. -/
  V : β × List Bool → Bool
  /-- Per-instance tick budget for `tmL`. -/
  tL : β → ℕ
  /-- Per-(instance, witness) tick budget for `tmV`. -/
  tV : β × List Bool → ℕ
  /-- Multiplier on `T_B y` in the packed certificate bit-length bound. -/
  cAgg : ℕ
  /-- Additive constant in the packed certificate bit-length bound. -/
  cConst : ℕ
  /-- Either `cAgg = 0` or `T_B` is bounded below by `-1`. -/
  hAgg : cAgg = 0 ∨ ∀ y, -1 ≤ T_B y
  /-- Correctness and runtime bound for `tmL`. -/
  htmL : ∀ y, ∃ s, tmL.ComputesInTimeAndSpace (encB y) (List.replicate (ℓ y) true ++ [false])
    (tL y) s
  /-- Correctness and runtime bound for `tmV`. -/
  htmV : ∀ p, ∃ s, tmV.ComputesInTimeAndSpace (encProd encB encBits p) (encBool (V p)) (tV p) s
  /-- Packed certificate overhead bound in terms of `T_B y`. -/
  hCost : ∀ y w, w.length = ℓ y →
    (4 * w.length + 4 * tL y + 2 * tV (y, w) + 10 : ℝ) ≤ cAgg * T_B y + cConst
  /-- Correctness specification of `(ℓ, V)` for `P`. -/
  hMem : ∀ y, y ∈ P ↔ ∃ w, w.length = ℓ y ∧ V (y, w) = true

/-- Build a `HalfCertMachine` from any `NondetDecidableInTimeO P encB T_B` witness. -/
theorem HalfCertMachine.ofNondetDecidable {β : Type} {encB : β ↪ List Bool} {P : Set β}
    {T_B : β → ℝ} (h : NondetDecidableInTimeO P encB T_B) :
    Nonempty (HalfCertMachine encB P T_B) := by
  obtain ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, cB, hℓ, hV, htB, hMem⟩ := h
  obtain ⟨cLen, hLen⟩ := hℓ.length_le_time
  obtain ⟨cL, ⟨kL, SL, _, tmL, htmL⟩, -⟩ :=
    ((hℓ.of_enc_eq (encC := encBits) fun _ => rfl).bitsAppend'
      (ComputableInOWithOutput.const (encMid := encBits) ([false] : List Bool))).mono
      (T' := fun y => (encB y).length + Tℓ y) (S' := fun y => (encB y).length + Sℓ y)
      4 (fun _ => by omega) (fun _ => by omega)
  obtain ⟨cV, ⟨kV, SV, _, tmV, htmV⟩, -⟩ := hV
  let K := 4 * cLen + 4 * cL + 2 * cV
  refine ⟨⟨kL, SL, tmL, kV, SV, tmV, ℓ, V, fun y => cL * ((encB y).length + Tℓ y + 1),
    fun p => cV * (Tv p + 1), K * cB, K * (cB + 1) + 10, ?_,
    fun y => ⟨_, htmL y⟩, fun p => ⟨_, htmV p⟩, fun y w hw => ?_, hMem⟩⟩
  · by_cases hcB : cB = 0
    · exact Or.inl (by simp [hcB])
    · refine Or.inr fun y => ?_
      have := htB y (List.replicate (ℓ y) false) (List.length_replicate ..)
      have : (0 : ℝ) < cB := by exact_mod_cast Nat.pos_of_ne_zero hcB
      cast_nlinarith
  · have hclen : w.length ≤ cLen * (Tℓ y + 1) := by
      simpa only [hw, encUnary_apply, List.length_replicate] using hLen y
    have h1 : 4 * w.length + 4 * (cL * ((encB y).length + Tℓ y + 1)) + 2 * (cV * (Tv (y, w) + 1)) +
        10 ≤ K * ((encB y).length + Tℓ y + Tv (y, w)) + K + 10 := by
      dsimp only [K]
      nlinarith
    have := htB y w hw
    cast_nlinarith

private theorem runClosedCoins_ofDeterministic_eq_true_imp {k : ℕ} {State : Type}
    {tm : MultiTapeTM k Bool State} {input : List Bool} {b : Bool} {t s : ℕ}
    (htm : tm.ComputesInTimeAndSpace input [b] t s) (coins : List Bool)
    (hres : (MultiTapePTM.ofDeterministic tm).runClosedCoins coins input = [true]) :
    b = true := by
  have hpre := htm.output_runFrom_prefix coins.length
  rw [← MultiTapePTM.runClosedCoins_ofDeterministic tm coins input, hres] at hpre
  exact (List.singleton_inj.mp (hpre.eq_of_length (by simp))).symm

private theorem runClosedCoins_ofDeterministic_eq_unary_false_imp {k : ℕ} {State : Type}
    {tm : MultiTapeTM k Bool State} {input : List Bool} {m m' t s : ℕ}
    (htm : tm.ComputesInTimeAndSpace input (List.replicate m true ++ [false]) t s)
    (coins : List Bool)
    (hres : (MultiTapePTM.ofDeterministic tm).runClosedCoins coins input =
      List.replicate m' true ++ [false]) : m' = m := by
  have hpre := htm.output_runFrom_prefix coins.length
  rw [← MultiTapePTM.runClosedCoins_ofDeterministic tm coins input, hres] at hpre
  have hlen := hpre.length_le
  simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
  by_contra hne
  have hlt : m' < m := by omega
  have hget := hpre.getElem (i := m') (by simp)
  rw [List.getElem_append_right (by simp),
    List.getElem_append_left (by simpa only [List.length_replicate] using hlt)] at hget
  simp at hget

/-- Extract `(query, answer)` from a non-empty certificate entry `ans :: delimit q ++ aux`. -/
def certQueryAns (entry : List Bool) : List Bool × Bool :=
  (undelimit entry.tail, entry.headD false)

/-- Tagged query-answer emission of one certificate entry (`[]` for empty padding entries). -/
def certEmit (entry : List Bool) : List Bool :=
  if entry.isEmpty then [] else delimit (certQueryAns entry).1 ++ [true, (certQueryAns entry).2]

private def mkCertEntry (q : List Bool) (ans : Bool) (aux : List Bool) : List Bool :=
  ans :: (delimit q ++ aux)

private def packCert {β : Type} {encB : β ↪ List Bool} {P : Set β} {T_B : β → ℝ}
    (m : HalfCertMachine encB P T_B) (y : β) (cert : List Bool) : List Bool :=
  delimit cert ++ delimit (List.replicate (m.tL y) false) ++ List.replicate (m.tV (y, cert)) false

private theorem packCert_ok {β : Type} {encB : β ↪ List Bool} {P : Set β} {T_B : β → ℝ}
    (m : HalfCertMachine encB P T_B) (y : β) (cert : List Bool)
    (hcert : cert.length = m.ℓ y ∧ m.V (y, cert) = true) :
    let aux := packCert m y cert
    (MultiTapePTM.ofDeterministic m.tmL).runClosedCoins (undelimit (dropDelimited aux)) (encB y) =
      List.replicate (undelimit aux).length true ++ [false] ∧
    (MultiTapePTM.ofDeterministic m.tmV).runClosedCoins (dropDelimited (dropDelimited aux))
      (delimit (encB y) ++ undelimit aux) = [true] := by
  obtain ⟨_, htmL⟩ := m.htmL y
  obtain ⟨_, htmV⟩ := m.htmV (y, cert)
  simp only [packCert, List.append_assoc, undelimit_delimit_append,
    dropDelimited_delimit_append, MultiTapePTM.runClosedCoins_ofDeterministic,
    List.length_replicate]
  refine ⟨(htmL.runFrom_of_le le_rfl).2.trans (by rw [hcert.1]), ?_⟩
  simpa only [encProd_apply, encBits_apply, encBool_apply, hcert.2] using
    (htmV.runFrom_of_le le_rfl).2

private theorem length_encList_certs_le {β : Type} (encB : β ↪ List Bool)
    (T_B : β → ℝ) (auxOf : List Bool → Bool → List Bool) (C_agg C_q : ℕ)
    (haux : ∀ q ans,
      (2 * (auxOf q ans).length + 6 : ℝ) ≤
        (C_agg : ℝ) * Function.extend encB T_B (fun _ => (0 : ℝ)) q + (2 * C_q : ℝ))
    (qs : List (List Bool × Bool)) :
    ((encList encBits (qs.map fun qa => mkCertEntry qa.1 qa.2 (auxOf qa.1 qa.2))).length : ℝ) ≤
      (C_agg : ℝ) * ((qs.map fun qa => Function.extend encB T_B (fun _ => (0 : ℝ)) qa.1).sum) +
      ((2 * C_q : ℕ) : ℝ) * qs.length +
      4 * ((qs.map fun qa => qa.1.length).sum : ℕ) := by
  induction qs with
  | nil => simp
  | cons qa qs ih =>
    rcases qa with ⟨q₀, a₀⟩
    simp only [List.map_cons, encList_cons, encBits_apply, mkCertEntry, List.length_append,
      length_delimit, List.length_cons, List.sum_cons] at ih ⊢
    have h1 := haux q₀ a₀
    cast_linarith

/-! ### Single-pass linear-time certificate stream checker -/

section CertChecker

variable {kLy kVy kLn kVn : ℕ} {SLy SVy SLn SVn : Type}
  (tmLy : MultiTapeTM kLy Bool SLy) (tmVy : MultiTapeTM kVy Bool SVy)
  (tmLn : MultiTapeTM kLn Bool SLn) (tmVn : MultiTapeTM kVn Bool SVn)

/-- Check one certificate entry (`[]` padding entries pass vacuously; non-empty entries
`ans :: delimit q ++ delimit cert ++ delimit ticksL ++ ticksV` verify `tmL` and `tmV`). -/
noncomputable def verifyOneCert (entry : List Bool) : Bool :=
  if entry.isEmpty then true
  else
    let q := undelimit entry.tail
    let aux := dropDelimited entry.tail
    let cert := undelimit aux
    let rest1 := dropDelimited aux
    let ticksL := undelimit rest1
    let ticksV := dropDelimited rest1
    let check {kL kV : ℕ} {SL SV : Type} (tmL : MultiTapeTM kL Bool SL)
        (tmV : MultiTapeTM kV Bool SV) : Bool :=
      decide ((MultiTapePTM.ofDeterministic tmL).runClosedCoins ticksL q =
        List.replicate cert.length true ++ [false]) &&
      decide ((MultiTapePTM.ofDeterministic tmV).runClosedCoins ticksV (delimit q ++ cert) = [true])
    if entry.headD false then check tmLy tmVy else check tmLn tmVn

/-- Emit the tagged query-answer prefix of all non-empty certificate entries followed by the
aggregate certificate-validity bit. -/
@[expose] noncomputable def streamCheckCerts (certs : List (List Bool)) : List Bool :=
  (certs.flatMap certEmit) ++ [certs.all (verifyOneCert tmLy tmVy tmLn tmVn)]

/-- Trailing `[[], []]` padding entries do not change `streamCheckCerts`. -/
theorem streamCheckCerts_append_nil_nil (certs : List (List Bool)) :
    streamCheckCerts tmLy tmVy tmLn tmVn (certs ++ [[], []]) =
      streamCheckCerts tmLy tmVy tmLn tmVn certs := by
  simp [streamCheckCerts, certEmit, verifyOneCert]

/-- `certs.flatMap certEmit` matches emitting the filtered non-empty `(query, answer)` pairs. -/
theorem flatMap_certEmit_eq (certs : List (List Bool)) :
    certs.flatMap certEmit =
      (certs.filterMap fun e => if e.isEmpty then none else some (certQueryAns e)).flatMap
        fun qa => delimit qa.1 ++ [true, qa.2] := by
  induction certs with
  | nil => rfl
  | cons e cs ih => cases e <;> simp [certEmit, ih]

private theorem computableInO_verifyOneCert [Finite SLy] [Finite SVy] [Finite SLn] [Finite SVn] :
    ComputableInOWithOutput (verifyOneCert tmLy tmVy tmLn tmVn) encBits encBool
      (fun e => e.length) (fun e => e.length) := by
  have c1 {γ₁ γ₂ : Type} {e₁ e₂} {f : γ₁ → γ₂} {g : List Bool → γ₁}
      (hf : ComputableInDegree f e₁ e₂ 1 1) (hg : ComputableInDegree g encBits e₁ 1 1) :=
    (hf.comp hg).mono (d' := 1) (e' := 1)
  have ofFin {γ₁ γ₂ : Type} {e₁ e₂} [Finite γ₁] (f : γ₁ → γ₂) :
      ComputableInDegree f e₁ e₂ 1 1 := (ComputableInDegree.of_finite f).mono
  have htl : ComputableInDegree (List.tail : List Bool → List Bool) encBits encBits 1 1 :=
    (ComputableInDegree.tail (enc₁ := encBool) (enc := encBits)).mono
  let und := Internal.DecoderWords.undelimit_degree
  let drp := Internal.DecoderWords.dropDelimited_degree
  let const1 (w : List Bool) :=
    (ComputableInDegree.const (encIn := encBits) (encMid := encBits) w).mono (d' := 1) (e' := 1)
  have hq := c1 und htl
  have hcert := c1 und (c1 drp htl)
  have hr1 := c1 drp (c1 drp htl)
  have hlenW := (c1 (ComputableInDegree.of_transducer
      (f := fun c : List Bool => List.replicate c.length true)
      (encIn := encBits) (encMid := encBits) (Internal.WordMachines.mapT fun _ => true) fun _ => by
        rw [show (Internal.WordMachines.mapT fun _ => true).q₀ = () from rfl,
          Internal.WordMachines.mapT_run, encBits_apply, encBits_apply, List.map_const']) hcert
    ).bitsAppend (d := 1) (e := 1) (const1 [false]) le_rfl le_rfl
  have hcheck {kL kV : ℕ} {SL SV : Type} [Finite SL] [Finite SV]
      (tmL : MultiTapeTM kL Bool SL) (tmV : MultiTapeTM kV Bool SV) :=
    c1 (ofFin (e₁ := encProd encBool encBool) (e₂ := encBool) fun p => p.1 && p.2)
      ((c1 ComputableInDegree.bitsEq
        ((c1 (MultiTapePTM.computableInDegree_runClosedCoins (.ofDeterministic tmL))
          ((c1 und hr1).prod hq)).prod hlenW)).prod
       (c1 ComputableInDegree.bitsEq
        ((c1 (MultiTapePTM.computableInDegree_runClosedCoins (.ofDeterministic tmV))
          ((c1 drp hr1).prod ((hq.prod hcert).of_enc_eq (encOut := encBits) fun _ => rfl))).prod
          (const1 [true]))))
  exact ((c1 (ofFin (e₁ := encProd encBool (encProd encBool (encProd encBool encBool)))
      (e₂ := encBool) fun (emp, c, x, y) => if emp then true else if c then x else y)
    (((ComputableInDegree.isEmpty (enc₁ := encBool) (enc := encBits)).mono (d' := 1)
      (e' := 1)).prod
      (((ComputableInDegree.headD (enc₁ := encBool) (enc := encBits) false).mono (d' := 1)
        (e' := 1)).prod
        ((hcheck tmLy tmVy).prod (hcheck tmLn tmVn))))).of_enc_eq
    (g := verifyOneCert tmLy tmVy tmLn tmVn) fun _ => rfl).inO_one.mono 1
    (fun _ => by simp) (fun _ => by simp)

private theorem sum_getD_le_length_encList (cs : List (List Bool)) :
    (∑ j ∈ Finset.range cs.length, ((cs[j]?.getD []).length + 1)) ≤
      (encList encBits cs).length := by
  induction cs with
  | nil => simp
  | cons e cs ih =>
    rw [List.length_cons, Finset.sum_range_succ', encList_cons, List.length_append, length_delimit]
    simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem?_cons_succ, encBits_apply]
    omega

private theorem length_streamCheckCerts_le (cs : List (List Bool)) :
    (streamCheckCerts tmLy tmVy tmLn tmVn cs).length ≤ 3 * (encList encBits cs).length + 1 := by
  simp only [streamCheckCerts, List.length_append, List.length_singleton, Nat.add_le_add_iff_right]
  induction cs with
  | nil => simp
  | cons e cs ih =>
    simp only [List.flatMap_cons, List.length_append, encList_cons, encBits_apply, length_delimit,
      certEmit, certQueryAns]
    split_ifs
    · simp only [List.length_nil]
      omega
    · have h1 := length_undelimit_le e.tail
      simp only [List.length_append, length_delimit, List.length_cons, List.length_nil,
        List.length_tail] at h1 ⊢
      omega

private theorem streamFold_checkCerts_eq (v : List Bool → Bool) (b : Bool)
    (cs : List (List Bool)) :
    streamEmit (fun p : Bool × List Bool => p.1 && v p.2) (fun p => certEmit p.2) b cs =
      cs.flatMap certEmit ∧
    cs.foldl (fun s a => s && v a) b = (b && cs.all v) := by
  induction cs generalizing b with
  | nil => simp [streamEmit]
  | cons e cs ih =>
    obtain ⟨he, hf⟩ := ih (b && v e)
    exact ⟨by simp [streamEmit, he], by simp [List.foldl_cons, hf, Bool.and_assoc]⟩

open ComputableInOWithOutput in
private theorem computableInO_certEmit :
    ComputableInOWithOutput (fun p : Bool × List Bool => certEmit p.2)
      (encProd encBool encBits) encBits
      (fun p => (encProd encBool encBits p).length)
      (fun p => (encProd encBool encBits p).length) := by
  have hsnd := snd encBool encBits
  have hbody := (delimit' (undelimit'
      ((ComputableInDegree.tail (enc₁ := encBool) (enc := encBits)).inO_one.comp_linear hsnd)
    )).linAppend (linAppend (const (encMid := encBits) [true])
      (((ComputableInDegree.headD (enc₁ := encBool) (enc := encBits) false).inO_one.comp_linear
        hsnd).of_enc_eq (encC := encBits) (g := fun p : Bool × List Bool => [p.2.headD false])
          fun _ => rfl))
  exact ((((ComputableInDegree.isEmpty (enc₁ := encBool) (enc := encBits)).inO_one.comp_linear
      hsnd).ite (const (encMid := encBits) []) hbody).mono
      (T' := fun p => (encProd encBool encBits p).length)
      (S' := fun p => (encProd encBool encBits p).length) 4
      (fun _ => by split_ifs <;> enc_len) (fun _ => by split_ifs <;> enc_len)).of_enc_eq fun _ =>
        by simp [certEmit, certQueryAns]

/-- Single-pass linear-time computability of `streamCheckCerts` over `encList encBits`. -/
theorem computableInO_streamCheckCerts [Finite SLy] [Finite SVy] [Finite SLn] [Finite SVn] :
    ComputableInOWithOutput (streamCheckCerts tmLy tmVy tmLn tmVn) (encList encBits) encBits
      (fun cs => (encList encBits cs).length) (fun cs => (encList encBits cs).length) := by
  let v := verifyOneCert tmLy tmVy tmLn tmVn
  obtain ⟨cN, hN_ts, -⟩ := ((ComputableInOWithOutput.fst encBool encBits).and'
    ((computableInO_verifyOneCert tmLy tmVy tmLn tmVn).comp_linear
      (ComputableInOWithOutput.snd encBool encBits))).mono
    (T' := fun p => (encProd encBool encBits p).length)
    (S' := fun p => (encProd encBool encBits p).length) 2 (fun _ => by omega) (fun _ => by omega)
  obtain ⟨cE, hE_ts, -⟩ := computableInO_certEmit
  obtain ⟨cI0, hI_ts, -⟩ :=
    ComputableInOWithOutput.const (encIn := encList encBits) (encMid := encBool) true
  obtain ⟨cF0, hF_ts, -⟩ := @ComputableInOWithOutput.id' Bool encBool
  let M : ℕ := cN + cE + 8
  let K : ℕ := 24 * M
  obtain ⟨cS, hS⟩ := ComputableInTimeAndSpace.streamFold_sum (encA := encBits) (encS := encBool)
    (encE := encBits) (encF := encBool) (encIn := encList encBits) (encOut := encBits)
    frameValueReader delimit delimit_ne_nil read_frameValueReader id (fun _ => rfl)
    (init := fun _ => true) (next := fun p => p.1 && v p.2) (emit := fun p => certEmit p.2)
    (finish := id) (g := streamCheckCerts tmLy tmVy tmLn tmVn) hI_ts hN_ts hE_ts hF_ts
    (fun cs => by
      obtain ⟨he, hf⟩ := streamFold_checkCerts_eq v true cs
      simp only [encBits_apply, encBool_apply, streamCheckCerts, streamState, List.take_length,
        id_eq, he, hf, Bool.true_and]
      rfl)
    (roundCost := fun cs j => K * ((cs[j]?.getD []).length + 1))
    (sMax := fun cs => 16 * M * ((encList encBits cs).length + 4))
    (lMax := fun cs => (encList encBits cs).length + 1)
    (fun cs j hj => by
      dsimp only [id_eq] at hj ⊢
      simp only [List.getElem?_eq_getElem hj, Option.getD_some, length_encProd, encBool_apply,
        List.length_singleton, encBits_apply, K, M]
      nlinarith)
    (fun cs j hj => by
      have := length_le_encList_of_mem encBits (List.getElem_mem hj)
      simp only [id_eq, length_encProd, encBool_apply, List.length_singleton,
        encBits_apply, M] at this ⊢
      nlinarith)
    (fun _ _ _ => by simp [encBool_apply])
    (fun cs j hj => by
      have := length_le_encList_of_mem encBits (List.getElem_mem hj)
      simp only [id_eq, encBits_apply] at this ⊢
      omega)
  let B_m : ℕ := 16 * (cI0 + cF0 + K + 8 * M + 8)
  refine ComputableInOWithOutput.of_bounds hS (cS * B_m + 4) (fun cs => by
    have hsum : (∑ j ∈ Finset.range cs.length, K * ((cs[j]?.getD []).length + 1)) ≤
        K * (encList encBits cs).length := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left K (sum_getD_le_length_encList cs)
    simp only [id_eq, encBool_apply, List.length_singleton]
    refine (Nat.mul_le_mul_left cS (m := B_m * ((encList encBits cs).length + 1)) ?_).trans
      (by nlinarith)
    dsimp only [B_m]
    nlinarith) (fun cs => by
    simp only [encBool_apply, List.length_singleton]
    refine (Nat.mul_le_mul_left cS (m := B_m * ((encList encBits cs).length + 1)) ?_).trans
      (by nlinarith)
    dsimp only [B_m]
    nlinarith) (fun cs => by
    have := length_streamCheckCerts_le tmLy tmVy tmLn tmVn cs
    have := Nat.mul_le_mul_right ((encList encBits cs).length + 1) (by omega : 4 ≤ cS * B_m + 4)
    simp only [encBits_apply]
    omega)

end CertChecker

open Classical in
/-- Soundness of `verifyOneCert` on a non-empty entry whose query encodes `y : β`. -/
theorem verifyOneCert_sound {β : Type} {encB : β ↪ List Bool} {B : Set β} {T_B : β → ℝ}
    (my : HalfCertMachine encB B T_B) (mn : HalfCertMachine encB Bᶜ T_B)
    {e : List Bool} {y : β} (he : e.isEmpty = false)
    (hok : verifyOneCert my.tmL my.tmV mn.tmL mn.tmV e = true) (hy : (certQueryAns e).1 = encB y) :
    (certQueryAns e).2 = decide (encB y ∈ encB '' B) := by
  have go {P : Set β} (m : HalfCertMachine encB P T_B) (cert tL tV : List Bool)
      (hL : (MultiTapePTM.ofDeterministic m.tmL).runClosedCoins tL (encB y) =
        List.replicate cert.length true ++ [false])
      (hV : (MultiTapePTM.ofDeterministic m.tmV).runClosedCoins tV (delimit (encB y) ++ cert) =
        [true]) : y ∈ P :=
    let ⟨_, htmL⟩ := m.htmL y
    let ⟨_, htmV⟩ := m.htmV (y, cert)
    (m.hMem y).mpr ⟨cert, runClosedCoins_ofDeterministic_eq_unary_false_imp htmL _ hL,
      runClosedCoins_ofDeterministic_eq_true_imp htmV _ hV⟩
  have hq : undelimit e.tail = encB y := hy
  simp only [verifyOneCert, he, Bool.false_eq_true, ↓reduceIte, hq] at hok
  cases ha : e.headD false
  · simp only [ha, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hnot : y ∉ B := go mn _ _ _ hok.1 hok.2
    simp only [certQueryAns, ha, encB.injective.mem_set_image, hnot, decide_false]
  · simp only [ha, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hmem : y ∈ B := go my _ _ _ hok.1 hok.2
    simp only [certQueryAns, ha, encB.injective.mem_set_image, hmem, decide_true]

open Classical in
/-- Given YES/NO `HalfCertMachine`s for `B`, there exist uniform constants `C_agg ≤ C_q` such that
every truthfully answered query log `qs` admits certificates accepted by `verifyOneCert`, emitting
the exact query log, and obeying the aggregate framed bit-length bound. -/
theorem exists_trace_certs {β : Type} {encB : β ↪ List Bool} {B : Set β} {T_B : β → ℝ}
    (my : HalfCertMachine encB B T_B) (mn : HalfCertMachine encB Bᶜ T_B) :
    ∃ C_agg C_q : ℕ, C_agg ≤ C_q ∧
      ∀ (qs : List (List Bool × Bool)),
        (∀ qa ∈ qs, ∃ y : β, encB y = qa.1 ∧ qa.2 = decide (y ∈ B)) →
        ∃ certs : List (List Bool),
          certs.all (verifyOneCert my.tmL my.tmV mn.tmL mn.tmV) = true ∧
          certs.flatMap certEmit = qs.flatMap (fun qa => delimit qa.1 ++ [true, qa.2]) ∧
          ((encList encBits certs).length : ℝ) ≤
            (C_agg : ℝ) * ((qs.map
              fun qa => Function.extend encB T_B (fun _ => (0 : ℝ)) qa.1).sum) +
            ((2 * C_q : ℕ) : ℝ) * qs.length +
            4 * ((qs.map fun qa => qa.1.length).sum : ℕ) := by
  let C_q := max my.cAgg mn.cAgg + max my.cConst mn.cConst + 6
  let C_agg := if my.cAgg = 0 ∧ mn.cAgg = 0 then 0 else C_q
  have hmode : (C_agg = 0 ∧ my.cAgg = 0 ∧ mn.cAgg = 0) ∨ (C_agg = C_q ∧ ∀ y, -1 ≤ T_B y) := by
    by_cases hz : my.cAgg = 0 ∧ mn.cAgg = 0
    · exact Or.inl ⟨by simp [C_agg, hz], hz⟩
    · refine Or.inr ⟨by simp [C_agg, hz], ?_⟩
      rcases my.hAgg with hy0 | hTB
      · exact mn.hAgg.resolve_left fun hn0 => hz ⟨hy0, hn0⟩
      · exact hTB
  have hbound {P : Set β} (m : HalfCertMachine encB P T_B) (ha : m.cAgg ≤ C_agg)
      (hc : m.cConst ≤ C_q) (y : β) (cert : List Bool) (hcl : cert.length = m.ℓ y) :
      (2 * (packCert m y cert).length + 6 : ℝ) ≤ (C_agg : ℝ) * T_B y + (2 * C_q : ℝ) := by
    have hlen : 2 * (packCert m y cert).length + 6 =
        4 * cert.length + 4 * m.tL y + 2 * m.tV (y, cert) + 10 := by
      dsimp only [packCert]
      enc_len
    have hcost := m.hCost y cert hcl
    rcases hmode with ⟨h0, _, _⟩ | ⟨hCq, hTB⟩
    · rw [show m.cAgg = 0 by omega] at hcost
      rw [h0]
      cast_nlinarith
    · have := hTB y
      cast_nlinarith
  refine ⟨C_agg, C_q, by
    rcases hmode with ⟨h0, _⟩ | ⟨hCq, _⟩ <;> omega, fun qs hvalid => ?_⟩
  let auxOf (q : List Bool) (_ : Bool) : List Bool :=
    if hq : ∃ y : β, encB y = q then
      if hy : hq.choose ∈ B then packCert my hq.choose (Classical.choose ((my.hMem _).mp hy))
      else packCert mn hq.choose (Classical.choose ((mn.hMem _).mp hy))
    else []
  refine ⟨qs.map fun qa => mkCertEntry qa.1 qa.2 (auxOf qa.1 qa.2), ?_, ?_, ?_⟩
  · rw [List.all_eq_true]
    intro entry hentry
    obtain ⟨⟨q, ans⟩, hqa, rfl⟩ := List.mem_map.mp hentry
    obtain ⟨y, hy_eq, hans_eq⟩ := hvalid (q, ans) hqa
    dsimp only at hy_eq hans_eq
    have hq_ex : ∃ y' : β, encB y' = q := ⟨y, hy_eq⟩
    simp only [verifyOneCert, mkCertEntry, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.headD_cons, List.tail_cons, undelimit_delimit_append, dropDelimited_delimit_append,
      auxOf, hq_ex, ↓reduceDIte, encB.injective (hq_ex.choose_spec.trans hy_eq.symm)]
    by_cases hyB : y ∈ B <;>
      simp only [hyB, hans_eq, decide_true, decide_false, ↓reduceDIte, Bool.false_eq_true,
        ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, ← hy_eq]
    · exact packCert_ok my y _ (Classical.choose_spec ((my.hMem y).mp hyB))
    · exact packCert_ok mn y _ (Classical.choose_spec ((mn.hMem y).mp hyB))
  · simp [List.flatMap_map, mkCertEntry, certEmit, certQueryAns]
  · refine length_encList_certs_le encB T_B auxOf C_agg C_q (fun q _ => ?_) qs
    by_cases hq : ∃ y : β, encB y = q
    · rw [← hq.choose_spec, encB.injective.extend_apply]
      simp only [auxOf, hq.choose_spec, hq, ↓reduceDIte]
      by_cases hyB : hq.choose ∈ B <;> simp only [hyB, ↓reduceDIte]
      · exact hbound my (by rcases hmode with ⟨h0, hy0, _⟩ | ⟨hCq, _⟩ <;> omega) (by omega) _ _
          (Classical.choose_spec ((my.hMem _).mp hyB)).1
      · exact hbound mn (by rcases hmode with ⟨h0, _, hn0⟩ | ⟨hCq, _⟩ <;> omega) (by omega) _ _
          (Classical.choose_spec ((mn.hMem _).mp hyB)).1
    · simp only [auxOf, hq, ↓reduceDIte, List.length_nil, Nat.cast_zero, mul_zero, zero_add,
        Function.extend_apply' _ _ _ hq]
      have : 6 ≤ C_q := by omega
      cast_linarith

end Cslib.Complexity.NondeterministicSETH
