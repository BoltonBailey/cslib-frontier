/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Parallel
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Certificate
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Link
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentLiftCert
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Crypto.Protocols.UC.PPT.WordCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict quantum PPT for dependent parallel families

The called component retains the positions of the lent wires. Only its private wires move,
to the even or odd positions after the lent block. The other component keeps its decoded
state. On malformed state words the inactive half is also normalized. On encoded states the
first word is delimited. For a common parameter and request, the additive bit allowance
is twice the left machine's growth allowance plus the right machine's allowance. Each
certificate supplies a polynomial-time unary count of its lent wires.

## Main definitions

`DepQPTCertificate.parallelPair` certifies independent parallel composition with typed ports
and lent registers that depend on the security parameter.

## Main results

`QMachine.IsDepQPTFamily.parallelPair` preserves strict QPT for a pair of closed machines
with growing ports and registers, given a strict QPT certificate for each component.
-/

public noncomputable section
namespace Cslib.Crypto.Protocols.UC.Quantum

open WordCodec

open Cslib Cslib.Quantum Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open QMachine.Parallel (Closed pair rightWires)

@[local grind =]
private def parShift (right : Bool) (L p : ℕ) : ℕ :=
  if p < L then p else L + 2 * (p - L) + right.toNat

private theorem parShift_right {A B L : Type} (a : WirePos A) (b : WirePos B)
    {k : ℕ} (e : L ≃ Fin k) (v : B ⊕ L) :
    ((rightWires A B L).trans (WirePos.frame (WirePos.interleave a b) k e)) v =
      parShift true k (WirePos.frame b k e v) := by
  rcases v with v | v
  · change WirePos.frame (WirePos.interleave a b) k e (.inl (.inr v)) = _
    grind
  · change WirePos.frame (WirePos.interleave a b) k e (.inr v) = _
    grind

private def updateWord (right : Bool) (r : List Bool × List Bool) (other : List Bool) :
    List Bool × List Bool :=
  (r.1, encProd encBits encBits (if right then (other, r.2) else (r.2, other)))

private theorem branch_ppt {X : Type} {input : X ↪ List Bool} (right : Bool)
    {prog : X → FunctionOracleComp (DeviceOperation ⊕
      (DepWordInterface.const WordInterface.empty).Channel) (List Bool × List Bool)}
    {length : X → ℕ} {other : X → List Bool}
    (hprog : IsOraclePPTOn input (encProd encBits encBits) prog)
    (hl : ComputableInPolyTime length input encUnary) (ho : ComputableInPolyTime other input
      encBits) :
    IsOraclePPTOn input (encProd encBits encBits)
      (fun x => (fun r => updateWord right r (other x)) <$>
        ProbOracleComp.simulate (remapQuery (parShift right (length x))) (prog x)) := by
  have hrs := IsOraclePPTOn.simulate_remapQuery hprog (φ := fun x k => parShift right (length x) k)
    (by
      have hlen := hl.comp (fst input encUnary)
      cases right <;> polytime [parShift])
  cases right <;> apply hrs.map_with <;> unfold updateWord <;>
    have hx := ho.comp (fst input (encProd encBits encBits)) <;>
    realize_ppt

variable {n : ℕ} {OA OB : ℕ → Type} {ιA ιB : ℕ → Type}
  {LA : ∀ κ, ιA κ → Type} {LB : ∀ κ, ιB κ → Type} {EA : ∀ κ, ιA κ → Type} {EB : ∀ κ, ιB κ → Type}
  {A : (κ : ℕ) → Finset (Fin n) → Closed (OA κ) (LA κ) (EA κ)}
  {B : (κ : ℕ) → Finset (Fin n) → Closed (OB κ) (LB κ) (EB κ)}
  {iA : DepWordInterface EA} {iB : DepWordInterface EB}
  {ca : ∀ κ, ιA κ → ℕ} {cb : ∀ κ, ιB κ → ℕ}
  {la : ∀ κ q, LA κ q ≃ Fin (ca κ q)} {lb : ∀ κ q, LB κ q ≃ Fin (cb κ q)}

private abbrev pairMachine (A : (κ : ℕ) → Finset (Fin n) → Closed (OA κ) (LA κ) (EA κ))
    (B : (κ : ℕ) → Finset (Fin n) → Closed (OB κ) (LB κ) (EB κ)) :=
  fun κ C => pair (A κ C) (B κ C)

variable (a : DepQPTCertificate A (.const WordInterface.empty) iA
      (cardI := fun _ _ => 0) (fun _ e => e.elim) la)
    (b : DepQPTCertificate B (.const WordInterface.empty) iB
      (cardI := fun _ _ => 0) (fun _ e => e.elim) lb)

private abbrev pairOwn :=
  fun κ => WirePos.interleave (a.own κ) (b.own κ)

private abbrev pairCodec : DepQStateCodec (pairMachine A B) :=
  fun κ C => (a.codec κ C).prod (b.codec κ C)

private abbrev pairHandle :=
  qWordHandleDep (pairMachine A B) (.const WordInterface.empty) (iA.sum iB)
    (cardI := fun _ _ => 0) (fun _ e => e.elim) (DepWordInterface.lendSum la lb)
    (pairOwn a b) (pairCodec a b)

private def normalState (p : PPTParam n) (state : List Bool) : List Bool :=
  (a.codec p.secParam p.corrupted).enc ((a.codec p.secParam p.corrupted).decode state)

private theorem pairLeft_word
    (p : PPTParam n) (ch : iA.Channel) (word state : List Bool) :
    pairHandle a b p (.inl ch, word) state =
      (fun r => updateWord false r (normalState b p (dropDelimited state))) <$>
        ProbOracleComp.simulate (remapQuery (parShift false (ca p.secParam (iA.decodeQuery
          p.secParam ch word))))
          (qWordHandleDep A (.const WordInterface.empty) iA (cardI := fun _ _ => 0)
            (fun _ e => e.elim) la a.own a.codec p (ch, word) (undelimit state)) := by
  let q := iA.decodeQuery p.secParam ch word
  let st := (a.codec p.secParam p.corrupted).decode (undelimit state)
  let other := (b.codec p.secParam p.corrupted).decode (dropDelimited state)
  let prog := ((A p.secParam p.corrupted).handle q).run st
  let pos := WirePos.frame (a.own p.secParam) (ca p.secParam q) (la p.secParam q)
  let dest := WirePos.frame (pairOwn a b p.secParam) (ca p.secParam q) (la p.secParam q)
  let out (r : EA p.secParam q × ((A p.secParam p.corrupted).State × (B p.secParam
    p.corrupted).State)) :=
    (iA.reply p.secParam q r.1, (pairCodec a b p.secParam p.corrupted).enc r.2)
  unfold pairHandle qWordHandleDep qWordHandle
  change out <$> qLowerWith WordInterface.empty _ dest p.replyBound
    ((fun r : EA p.secParam q × (A p.secParam p.corrupted).State => (r.1, r.2, other)) <$>
      ProbOracleComp.simulate (wireMap compWires) prog) =
    _ <$> ProbOracleComp.simulate _ (_ <$> qLowerWith WordInterface.empty _ pos p.replyBound prog)
  simp only [qpt_simps, ProbOracleComp.simulate_map]
  rw [simulate_remapQuery_qLowerWith _ _ pos (compWires.trans dest)
    (parShift false (ca p.secParam q)) (fun v => (outerShift_frame_compWires
      (a.own p.secParam) (b.own p.secParam) _ (la p.secParam q) v).symm)]
  simp only [Functor.map_map]
  rfl

private theorem pairRight_word
    (p : PPTParam n) (ch : iB.Channel) (word state : List Bool) :
    pairHandle a b p (.inr ch, word) state =
      (fun r => updateWord true r (normalState a p (undelimit state))) <$>
        ProbOracleComp.simulate (remapQuery (parShift true (cb p.secParam (iB.decodeQuery
          p.secParam ch word))))
          (qWordHandleDep B (.const WordInterface.empty) iB (cardI := fun _ _ => 0)
            (fun _ e => e.elim) lb b.own b.codec p (ch, word) (dropDelimited state)) := by
  let q := iB.decodeQuery p.secParam ch word
  let st := (b.codec p.secParam p.corrupted).decode (dropDelimited state)
  let other := (a.codec p.secParam p.corrupted).decode (undelimit state)
  let prog := ((B p.secParam p.corrupted).handle q).run st
  let pos := WirePos.frame (b.own p.secParam) (cb p.secParam q) (lb p.secParam q)
  let dest := WirePos.frame (pairOwn a b p.secParam) (cb p.secParam q) (lb p.secParam q)
  let out (r : EB p.secParam q × ((A p.secParam p.corrupted).State × (B p.secParam
    p.corrupted).State)) :=
    (iB.reply p.secParam q r.1, (pairCodec a b p.secParam p.corrupted).enc r.2)
  unfold pairHandle qWordHandleDep qWordHandle
  change out <$> qLowerWith WordInterface.empty _ dest p.replyBound
    ((fun r : EB p.secParam q × (B p.secParam p.corrupted).State => (r.1, other, r.2)) <$>
      ProbOracleComp.simulate (wireMap (rightWires _ _ (LB p.secParam q))) prog) =
    _ <$> ProbOracleComp.simulate _ (_ <$> qLowerWith WordInterface.empty _ pos p.replyBound prog)
  simp only [qpt_simps, ProbOracleComp.simulate_map]
  rw [simulate_remapQuery_qLowerWith _ _ pos _ (parShift true (cb p.secParam q))
    (parShift_right (a.own p.secParam) (b.own p.secParam) (lb p.secParam q))]
  simp only [Functor.map_map]
  rfl

private theorem pairHandle_ppt :
    IsOraclePPTOn (callEnc (ch := (iA.sum iB).Channel) n) (encProd encBits encBits)
      (fun x => pairHandle a b x.param (x.request.channel, x.request.payload) x.stateWord) := by
  let I := callEnc (ch := (iA.sum iB).Channel) n
  let C := Call n (iA.sum iB).Channel
  refine IsOraclePPTOn.finite_cases (tag := fun x : C => x.request.channel)
    (tagEncoding := encFinite (iA.sum iB).Channel)
    (branch := fun ch (x : C) => pairHandle a b x.param (ch, x.request.payload) x.stateWord)
    (input := I) (by realize_ppt [I]) ?_
  rintro (ch | ch)
  · exact (branch_ppt false
      (a.handle.preprocess (input := I)
        (prepare := fun x : C => (x.param, (ch, x.request.payload), undelimit x.stateWord))
        (by realize_ppt [I, encHandlerCall]))
      (a.lendCard.comp (encIn := I) (g := fun x : C => (x.param, ch, x.request.payload))
        (by realize_ppt [I]))
      (b.normalize.comp (encIn := I) (g := fun x : C => (x.param, dropDelimited x.stateWord))
        (by realize_ppt [I]))).of_eq fun x =>
      (pairLeft_word a b x.param ch x.request.payload x.stateWord).symm
  · exact (branch_ppt true
      (b.handle.preprocess (input := I)
        (prepare := fun x : C => (x.param, (ch, x.request.payload), dropDelimited x.stateWord))
        (by realize_ppt [I, encHandlerCall]))
      (b.lendCard.comp (encIn := I) (g := fun x : C => (x.param, ch, x.request.payload))
        (by realize_ppt [I]))
      (a.normalize.comp (encIn := I) (g := fun x : C => (x.param, undelimit x.stateWord))
        (by realize_ppt [I]))).of_eq fun x =>
      (pairRight_word a b x.param ch x.request.payload x.stateWord).symm

private theorem pair_preserve (p : PPTParam n) (req : (iA.sum iB).Channel × List Bool)
    (st : (pairMachine A B p.secParam p.corrupted).State) (out : List Bool × List Bool)
    (hout : out ∈ OracleComp.support
      (pairHandle a b p req ((pairCodec a b p.secParam p.corrupted).enc st))) :
    out.2.length ≤ ((pairCodec a b p.secParam p.corrupted).enc st).length +
      (2 * a.growth p req.2 + b.growth p req.2) := by
  have splitL (u v : List Bool) : undelimit (encProd encBits encBits (u, v)) = u :=
    undelimit_delimit_append _ _
  have splitR (u v : List Bool) : dropDelimited (encProd encBits encBits (u, v)) = v :=
    dropDelimited_delimit_append _ _
  rcases req with ⟨tag, word⟩
  rcases st with ⟨s, t⟩
  let u := (a.codec p.secParam p.corrupted).enc s
  let v := (b.codec p.secParam p.corrupted).enc t
  change out ∈ OracleComp.support
    (pairHandle a b p (tag, word) (encProd encBits encBits (u, v))) at hout
  change out.2.length ≤ (encProd encBits encBits (u, v)).length +
    (2 * a.growth p word + b.growth p word)
  rcases tag with ch | ch
  · rw [pairLeft_word, splitL, splitR, OracleComp.mem_supportWith_map_iff] at hout
    obtain ⟨r, hr, rfl⟩ := hout
    have ha : r.2.length ≤ u.length + a.growth p word :=
      a.preserve p (ch, word) s r (ProbOracleComp.support_simulate_subset _ _ hr)
    have hv : normalState b p v = v :=
      congrArg _ ((b.codec p.secParam p.corrupted).decode_enc t)
    change (encProd encBits encBits (r.2, normalState b p v)).length ≤ _
    enc_len [hv]
  · rw [pairRight_word, splitL, splitR, OracleComp.mem_supportWith_map_iff] at hout
    obtain ⟨r, hr, rfl⟩ := hout
    have hb : r.2.length ≤ v.length + b.growth p word :=
      b.preserve p (ch, word) t r (ProbOracleComp.support_simulate_subset _ _ hr)
    have hu : normalState a p u = u :=
      congrArg _ ((a.codec p.secParam p.corrupted).decode_enc s)
    change (encProd encBits encBits (normalState a p u, r.2)).length ≤ _
    enc_len [hu]

/-- The paired machines keep both codecs and lending orders. -/
def DepQPTCertificate.parallelPair :
    DepQPTCertificate (fun κ C => pair (A κ C) (B κ C))
      (.const WordInterface.empty) (iA.sum iB)
      (cardI := fun _ _ => 0) (fun _ e => e.elim) (DepWordInterface.lendSum la lb) where
  codec := pairCodec a b
  own := pairOwn a b
  init := init_prod (fun p : PPTParam n => a.codec p.secParam p.corrupted)
    (fun p : PPTParam n => b.codec p.secParam p.corrupted) a.init b.init
  handle := (pairHandle_ppt a b).preprocess (callEnc_of_handler n)
  normalize := normalize_prod (fun p : PPTParam n => a.codec p.secParam p.corrupted)
    (fun p : PPTParam n => b.codec p.secParam p.corrupted) a.normalize b.normalize
  lendCard := a.lendCard.sum b.lendCard
  growth p w := 2 * a.growth p w + b.growth p w
  growth_poly := by
    have ha := a.growth_poly
    have hb := b.growth_poly
    growth_poly
  preserve := pair_preserve a b
  elementary κ C q s := by
    rcases q with q | q <;>
      simp only [QMachine.Parallel.pair, StateT.run, OracleComp.queriesSatisfy_map_iff]
    · exact queriesSatisfy_simulate_wireMap _ _ (a.elementary κ C q s.1)
    · exact queriesSatisfy_simulate_wireMap _ _ (b.elementary κ C q s.2)

/-- Combining two closed strict QPT families preserves strict QPT on the sum of their ports. -/
theorem QMachine.IsDepQPTFamily.parallelPair
    (ha : QMachine.IsDepQPTFamily A (.const WordInterface.empty) iA
      (cardI := fun _ _ => 0) (fun _ e => e.elim) la)
    (hb : QMachine.IsDepQPTFamily B (.const WordInterface.empty) iB
      (cardI := fun _ _ => 0) (fun _ e => e.elim) lb) :
    QMachine.IsDepQPTFamily (fun κ C => pair (A κ C) (B κ C))
      (.const WordInterface.empty) (iA.sum iB)
      (cardI := fun _ _ => 0) (fun _ e => e.elim) (DepWordInterface.lendSum la lb) :=
  let ⟨a⟩ := ha
  let ⟨b⟩ := hb
  ⟨a.parallelPair b⟩

end Cslib.Crypto.Protocols.UC.Quantum
