/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme.Verify
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-Level Bulletproofs IPA: Recursive `k`-Round Prover and Completeness

Word-level realization of the `k`-round recursive inner-product argument prover `ipaProve` from
`CslibFrontier/Crypto/Protocols/BulletproofIPA.lean` over any `F : PrimeOrderGroupFamily`,
together with polynomial-time certification and word-level completeness against `ipaVerifyWord`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.ipaProveWord`: scalar-matrix word-level prover producing an
  `IPAProofWord` matching `Protocols.BulletproofIPA.ipaProve`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_ipaProveWord_on`: uniform
  `ComputableInPolyTime` certificate for `ipaProveWord` on valid generator encodings.
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaProveWord_toWord`: exact faithfulness of `ipaProveWord`
  to `Protocols.BulletproofIPA.ipaProve` on canonical word encodings.
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaVerifyWord_ipaProveWord_eq_true`: exact completeness of
  `ipaProveWord` against `ipaVerifyWord` for arbitrary recursion depth `k`.

## Implementation notes

* To avoid repeated group-element re-encoding inside the recursive fold, `ipaProveWord` tracks
  the folded generators `(gRows, hRows)` as explicit `ZMod q` linear combinations of the initial
  generators (initialized to `eyeMod q n`), computes pure-scalar round instructions
  `IPAScalarRound` inside the challenge fold, and evaluates each round's `(L, R)` commitment pair
  once at the end via `ipaEvalScalarRound`.
* Polynomial encoding-length bounds for `ComputableInPolyTime.foldlWith` are tracked cleanly by
  two `Prop`-valued invariant structures, `IPAScalarRoundBounded` and `IPAProveStateBounded`.
* `IPAProveFoldMatches` bundles the three inductive postconditions of `ipaProveWord_fold_aux`
  (round list, `finalA`, `finalB`) as named fields rather than positional conjunction projections.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Turing.MultiTapeTM Protocols.BulletproofIPA
open scoped BigOperators

/-! ## Scalar prover definitions and polynomial-time certification -/

variable (F : PrimeOrderGroupFamily)

/-- Scalar round instructions expressing each round's cross-terms directly in terms of the initial
generators `(gens.g, gens.h, gens.u)`. -/
@[ext] private structure IPAScalarRound where
  /-- Generator-`g` scalars for `L`. -/
  gL : List ℕ
  /-- Generator-`h` scalars for `L`. -/
  hL : List ℕ
  /-- Generator-`u` scalar for `L`. -/
  zL : ℕ
  /-- Generator-`g` scalars for `R`. -/
  gR : List ℕ
  /-- Generator-`h` scalars for `R`. -/
  hR : List ℕ
  /-- Generator-`u` scalar for `R`. -/
  zR : ℕ
  deriving DecidableEq

/-- Bit-string encoding of `IPAScalarRound`. -/
private enc_structure encIPAScalarRound : IPAScalarRound where
  gL : (encList encNat),
  hL : (encList encNat),
  zL : encNat,
  gR : (encList encNat),
  hR : (encList encNat),
  zR : encNat

/-- Pure-scalar intermediate prover state inside the challenge fold. -/
@[ext] private structure IPAProveState where
  /-- Current linear combinations for folded `g` generators over initial `gens.g`. -/
  gRows : List (List ℕ)
  /-- Current linear combinations for folded `h` generators over initial `gens.h`. -/
  hRows : List (List ℕ)
  /-- Current reduced witness `(a, b)`. -/
  w : IPAWitnessWord
  /-- Accumulated scalar round cross-terms in reverse order. -/
  rounds : List IPAScalarRound
  deriving DecidableEq

/-- Bit-string encoding of `IPAProveState`. -/
private enc_structure encIPAProveState : IPAProveState where
  gRows : (encList (encList encNat)),
  hRows : (encList (encList encNat)),
  w : encIPAWitnessWord,
  rounds : (encList encIPAScalarRound)

/-- Scalar `n × n` identity matrix modulo `q` used to track generator weights in `ipaProveWord`. -/
private def eyeMod (q n : ℕ) : List (List ℕ) :=
  (List.range n).map fun i => (List.range n).map fun j => if decide (i = j) then 1 % q else 0

/-- Single accumulator step for `combineRows` modulo `q`. -/
private def combineRowsStep (q : ℕ) (acc : List ℕ) (p : ℕ × List ℕ) : List ℕ :=
  (acc.zip p.2).map fun u => (u.1 + p.1 * u.2) % q

/-- Scalar linear combination `∑ cs[i] • rows[i] mod q` of length-`n` coefficient rows. -/
private def combineRows (q n : ℕ) (cs : List ℕ) (rows : List (List ℕ)) : List ℕ :=
  (cs.zip rows).foldl (combineRowsStep q) (List.replicate n 0)

/-- Fold rows in halves with coefficients `(aCoeff, bCoeff)` modulo `q`. -/
private def foldRows (q aCoeff bCoeff : ℕ) (rows : List (List ℕ)) : List (List ℕ) :=
  let m := rows.length / 2
  ((rows.take m).zip (rows.drop m)).map fun p =>
    (p.1.zip p.2).map fun u => (u.1 * aCoeff + u.2 * bCoeff) % q

/-- Compute the scalar cross-term instruction `(L, R)` for the current folded rows and witness. -/
private def ipaScalarRoundOf (q n : ℕ) (gRows hRows : List (List ℕ))
    (w : IPAWitnessWord) : IPAScalarRound :=
  let m := w.a.length / 2
  let aL := w.a.take m
  let aR := w.a.drop m
  let bL := w.b.take m
  let bR := w.b.drop m
  let gLRows := gRows.take m
  let gRRows := gRows.drop m
  let hLRows := hRows.take m
  let hRRows := hRows.drop m
  { gL := combineRows q n aL gRRows
    hL := combineRows q n bR hLRows
    zL := dotProductNat q aL bR
    gR := combineRows q n aR gLRows
    hR := combineRows q n bL hRRows
    zR := dotProductNat q aR bL }

/-- Evaluate a scalar round instruction `sr` into encoded group commitments `(L, R)`. -/
private def ipaEvalScalarRound (d : F.Desc) (gens : IPAGensWord)
    (sr : IPAScalarRound) : IPARoundWord :=
  let cL := F.add (d, F.add (d, F.groupMsmWord d sr.gL gens.g, F.groupMsmWord d sr.hL gens.h),
    F.smul (d, sr.zL, gens.u))
  let cR := F.add (d, F.add (d, F.groupMsmWord d sr.gR gens.g, F.groupMsmWord d sr.hR gens.h),
    F.smul (d, sr.zR, gens.u))
  ⟨cL, cR⟩

/-- Single scalar-multiplier halving step of `ipaProveWord` on challenge `x`. -/
private def ipaProveWordStep (q n : ℕ) (st : IPAProveState) (x : ℕ) : IPAProveState :=
  let sr := ipaScalarRoundOf q n st.gRows st.hRows st.w
  let xm := x % q
  let xi := invModNat q x
  { gRows := foldRows q xi xm st.gRows
    hRows := foldRows q xm xi st.hRows
    w := ipaFoldWitnessWord q st.w x
    rounds := sr :: st.rounds }

/-- Well-formedness check on input vector lengths and challenge count for `ipaProveWord`. -/
private def ipaProveOkLen (gens : IPAGensWord) (w : IPAWitnessWord) (xs : List ℕ) : Bool :=
  decide (0 < gens.g.length) && decide (gens.g.length = gens.h.length) &&
  decide (w.a.length = gens.g.length) && decide (w.b.length = gens.g.length) &&
  decide (PrimeOrderGroupFamily.pow2Capped gens.g.length xs = gens.g.length)

/-- Initial matrix-multiplier accumulator state for `ipaProveWord`. -/
private def ipaProveInitState (d : F.Desc) (gens : IPAGensWord) (w : IPAWitnessWord) :
    IPAProveState :=
  { gRows := eyeMod (F.order d) gens.g.length
    hRows := eyeMod (F.order d) gens.g.length
    w := ⟨w.a.map (· % F.order d), w.b.map (· % F.order d)⟩
    rounds := [] }

/-- Word-level `k`-round IPA prover matching `ipaProve` on canonical word encodings. -/
def ipaProveWord (d : F.Desc) (gens : IPAGensWord) (w : IPAWitnessWord)
    (xs : List ℕ) : IPAProofWord :=
  let q := F.order d
  let n := gens.g.length
  let xsSafe := if ipaProveOkLen gens w xs then xs else []
  let st := xsSafe.foldl (ipaProveWordStep q n) (F.ipaProveInitState d gens w)
  let rnds := st.rounds.reverse.map (F.ipaEvalScalarRound d gens)
  ⟨rnds, st.w.a.headD 0, st.w.b.headD 0⟩

/-- Length and modulus bounds on every component of an `IPAScalarRound`. -/
private structure IPAScalarRoundBounded (q n : ℕ) (sr : IPAScalarRound) : Prop where
  gL_length : sr.gL.length ≤ n
  hL_length : sr.hL.length ≤ n
  gR_length : sr.gR.length ≤ n
  hR_length : sr.hR.length ≤ n
  gL_lt : ∀ v ∈ sr.gL, v < q
  hL_lt : ∀ v ∈ sr.hL, v < q
  zL_lt : sr.zL < q
  gR_lt : ∀ v ∈ sr.gR, v < q
  hR_lt : ∀ v ∈ sr.hR, v < q
  zR_lt : sr.zR < q

/-- Length and modulus invariants preserved across every step of `ipaProveWordStep`. -/
private structure IPAProveStateBounded (q n nw : ℕ) (st : IPAProveState) : Prop where
  gLen : st.gRows.length ≤ n
  gRows : ∀ r ∈ st.gRows, r.length ≤ n ∧ ∀ v ∈ r, v < q
  hLen : st.hRows.length ≤ n
  hRows : ∀ r ∈ st.hRows, r.length ≤ n ∧ ∀ v ∈ r, v < q
  wBounded : st.w.IsBounded q nw
  rnds : ∀ sr ∈ st.rounds, IPAScalarRoundBounded q n sr

private theorem eyeMod_spec {q n : ℕ} (hq : 0 < q) :
    (eyeMod q n).length = n ∧ ∀ r ∈ eyeMod q n, r.length = n ∧ ∀ v ∈ r, v < q := by
  refine ⟨by simp [eyeMod], ?_⟩
  simp only [eyeMod, List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact fun _ _ => ⟨by simp, fun _ _ => by split_ifs <;> first | exact Nat.mod_lt _ hq | exact hq⟩

private theorem combineRows_foldl_spec {q n : ℕ} (hq : 0 < q) (l : List (ℕ × List ℕ))
    (acc : List ℕ) (hl : acc.length ≤ n) (hv : ∀ v ∈ acc, v < q) :
    (l.foldl (combineRowsStep q) acc).length ≤ n ∧
      ∀ v ∈ l.foldl (combineRowsStep q) acc, v < q := by
  induction l generalizing acc with
  | nil => exact ⟨hl, hv⟩
  | cons p l ih =>
    exact ih _ (by simpa [combineRowsStep] using Or.inl hl)
      (by simp [combineRowsStep, Nat.mod_lt _ hq])

private theorem combineRows_spec {q n : ℕ} (hq : 0 < q) (cs : List ℕ) (rows : List (List ℕ)) :
    (combineRows q n cs rows).length ≤ n ∧ ∀ v ∈ combineRows q n cs rows, v < q :=
  combineRows_foldl_spec hq _ _ (by simp) (by simpa using fun _ => hq)

private theorem foldRows_spec {q n : ℕ} (a b : ℕ) (hq : 0 < q) {rows : List (List ℕ)}
    (hr : rows.length ≤ n) (helems : ∀ r ∈ rows, r.length ≤ n) :
    (foldRows q a b rows).length ≤ n ∧
      ∀ r ∈ foldRows q a b rows, r.length ≤ n ∧ ∀ v ∈ r, v < q := by
  refine ⟨by simpa [foldRows] using Or.inl ((Nat.div_le_self _ _).trans hr), ?_⟩
  simp only [foldRows, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact fun p hp =>
    ⟨by simpa using Or.inl (helems p.1 (List.mem_of_mem_take (List.of_mem_zip hp).1)),
      by simp [Nat.mod_lt _ hq]⟩

private theorem length_encList_nat_bound {l : List ℕ} {m q : ℕ}
    (hl : l.length ≤ m) (hv : ∀ v ∈ l, v < q) :
    (encList encNat l).length ≤ m * (2 * (encNat q).length + 1) :=
  length_encList_le_mul encNat hl fun v hvm => length_encNat_mono (hv v hvm).le

@[fun_prop]
private theorem computableInPolyTime_combineRows {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {n : α → ℕ} {cs : α → List ℕ} {rows : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hn : ComputableInPolyTime n enc encUnary)
    (hcs : ComputableInPolyTime cs enc (encList encNat))
    (hrows : ComputableInPolyTime rows enc (encList (encList encNat))) :
    ComputableInPolyTime (fun a => combineRows (F.order (d a)) (n a) (cs a) (rows a))
      enc (encList encNat) := by
  refine (ComputableInPolyTime.foldlWith (encA := encProd encNat (encList encNat))
    (encB := encList encNat) (encP := F.encDesc)
    (list := fun a => (cs a).zip (rows a)) (init := fun a => List.replicate (n a) 0)
    (step := fun d acc p => combineRowsStep (F.order d) acc p)
    hd (by realize_ppt) (by realize_ppt) (by realize_ppt [combineRowsStep])
    (B := fun a => n a * (2 * (encNat (F.order (d a))).length + 1))
    (by growth_poly [F.computableInPolyTime_order.comp hd]) fun a i _ => ?_).of_enc_eq fun _ => rfl
  have h := combineRows_foldl_spec (n := n a) (F.prime_order (d a)).pos
    (((cs a).zip (rows a)).take i) (List.replicate (n a) 0) (by simp)
    (by simpa using fun _ => (F.prime_order (d a)).pos)
  exact length_encList_nat_bound h.1 h.2

@[fun_prop]
private theorem computableInPolyTime_foldRows {α : Type} {enc : α ↪ List Bool}
    {q aCoeff bCoeff : α → ℕ} {rows : α → List (List ℕ)}
    (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime aCoeff enc encNat)
    (hb : ComputableInPolyTime bCoeff enc encNat)
    (hrows : ComputableInPolyTime rows enc (encList (encList encNat))) :
    ComputableInPolyTime (fun a => foldRows (q a) (aCoeff a) (bCoeff a) (rows a))
      enc (encList (encList encNat)) := by
  realize_ppt [foldRows]

private theorem computableInPolyTime_ipaProveWordStep :
    ComputableInPolyTime
      (fun ⟨⟨⟨d, n⟩, st⟩, x⟩ => ipaProveWordStep (F.order d) n st x)
      (encProd (encProd (encProd F.encDesc encUnary) encIPAProveState) encNat)
      encIPAProveState := by
  realize_ppt [ipaProveWordStep, ipaScalarRoundOf]

private theorem ipaProveWordStep_bounded {q n nw : ℕ} (hq : 0 < q) (st : IPAProveState) (x : ℕ)
    (hst : IPAProveStateBounded q n nw st) :
    IPAProveStateBounded q n nw (ipaProveWordStep q n st x) := by
  have hg' := foldRows_spec (invModNat q x) (x % q) hq hst.gLen fun r h => (hst.gRows r h).1
  have hh' := foldRows_spec (x % q) (invModNat q x) hq hst.hLen fun r h => (hst.hRows r h).1
  have hc {cs rows} := combineRows_spec (n := n) hq cs rows
  exact ⟨hg'.1, hg'.2, hh'.1, hh'.2,
    ipaFoldWitnessWord_isBounded hq st.w x hst.wBounded.a_length hst.wBounded.b_length,
    fun sr hsr => (List.mem_cons.mp hsr).elim (fun h => h ▸ ⟨hc.1, hc.1, hc.1, hc.1, hc.2, hc.2,
      dotProductNat_lt hq _ _, hc.2, hc.2, dotProductNat_lt hq _ _⟩) (hst.rnds sr)⟩

private theorem ipaProveWord_foldl_bounded {q n nw : ℕ} (hq : 0 < q) (l : List ℕ)
    (st : IPAProveState) (hst : IPAProveStateBounded q n nw st) :
    IPAProveStateBounded q n nw (l.foldl (ipaProveWordStep q n) st) ∧
      (l.foldl (ipaProveWordStep q n) st).rounds.length = st.rounds.length + l.length := by
  induction l generalizing st with
  | nil => exact ⟨hst, rfl⟩
  | cons x l ih =>
    obtain ⟨hb, hl⟩ := ih _ (ipaProveWordStep_bounded hq st x hst)
    refine ⟨hb, ?_⟩
    rw [List.foldl_cons, hl]
    simp only [ipaProveWordStep, List.length_cons]
    omega

private theorem length_encIPAScalarRound_le {sr : IPAScalarRound} {n q : ℕ}
    (hsr : IPAScalarRoundBounded q n sr) :
    (encIPAScalarRound sr).length ≤
      16 * (n * (2 * (encNat q).length + 1) + (encNat q).length + 4) := by
  have h1 := length_encList_nat_bound hsr.gL_length hsr.gL_lt
  have h2 := length_encList_nat_bound hsr.hL_length hsr.hL_lt
  have h3 := length_encList_nat_bound hsr.gR_length hsr.gR_lt
  have h4 := length_encList_nat_bound hsr.hR_length hsr.hR_lt
  have hzL := length_encNat_mono hsr.zL_lt.le
  have hzR := length_encNat_mono hsr.zR_lt.le
  enc_len [encIPAScalarRound_apply]

private def ipaProveStateBound (bq n nw rLen : ℕ) : ℕ :=
  16 * (n * (2 * (n * (2 * bq + 1)) + 1) + nw * (2 * bq + 1) +
    rLen * (2 * (16 * (n * (2 * bq + 1) + bq + 4)) + 1) + 16)

private theorem length_encIPAProveState_le {q n nw rLen : ℕ} {st : IPAProveState}
    (hst : IPAProveStateBounded q n nw st) (hr : st.rounds.length ≤ rLen) :
    (encIPAProveState st).length ≤ ipaProveStateBound (encNat q).length n nw rLen := by
  have hgr := length_encList_le_mul (encList encNat) hst.gLen fun r hrm =>
    length_encList_nat_bound (hst.gRows r hrm).1 (hst.gRows r hrm).2
  have hhr := length_encList_le_mul (encList encNat) hst.hLen fun r hrm =>
    length_encList_nat_bound (hst.hRows r hrm).1 (hst.hRows r hrm).2
  have hwa := length_encList_nat_bound hst.wBounded.a_length hst.wBounded.a_lt
  have hwb := length_encList_nat_bound hst.wBounded.b_length hst.wBounded.b_lt
  have hrnds := length_encList_le_mul encIPAScalarRound hr fun sr hsrm =>
    length_encIPAScalarRound_le (hst.rnds sr hsrm)
  unfold ipaProveStateBound
  enc_len [encIPAProveState_apply, encIPAWitnessWord_apply]

private theorem ipaProveWord_init_bounded {q n : ℕ} (hq : 0 < q) (wa wb : List ℕ) :
    IPAProveStateBounded q n (wa.length + wb.length)
      { gRows := eyeMod q n
        hRows := eyeMod q n
        w := ⟨wa.map (· % q), wb.map (· % q)⟩
        rounds := [] } := by
  obtain ⟨hel, hev⟩ := eyeMod_spec (n := n) hq
  exact ⟨hel.le, fun r hr => ⟨(hev r hr).1.le, (hev r hr).2⟩,
    hel.le, fun r hr => ⟨(hev r hr).1.le, (hev r hr).2⟩,
    ⟨by simp, by simp, by simp [Nat.mod_lt _ hq], by simp [Nat.mod_lt _ hq]⟩, by simp⟩

private theorem ipaProveWord_prefix_bound (d : F.Desc) (gens : IPAGensWord)
    (w : IPAWitnessWord) (xs : List ℕ) (i : ℕ) :
    (encIPAProveState (((if ipaProveOkLen gens w xs then xs else []).take i).foldl
        (ipaProveWordStep (F.order d) gens.g.length)
        (F.ipaProveInitState d gens w))).length ≤
      ipaProveStateBound (encNat (F.order d)).length gens.g.length (w.a.length + w.b.length)
        xs.length := by
  obtain ⟨hb, hl⟩ := ipaProveWord_foldl_bounded (F.prime_order d).pos
    ((if ipaProveOkLen gens w xs then xs else []).take i)
    (F.ipaProveInitState d gens w) (ipaProveWord_init_bounded (F.prime_order d).pos w.a w.b)
  refine length_encIPAProveState_le hb ?_
  rw [hl]
  dsimp only [ipaProveInitState, List.length_nil, zero_add]
  split_ifs <;> simp

private theorem computableInPolyTime_ipaProveWord_fold {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {w : α → IPAWitnessWord} {xs : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hw : ComputableInPolyTime w enc encIPAWitnessWord)
    (hxs : ComputableInPolyTime xs enc (encList encNat)) :
    ComputableInPolyTime (fun a => (if ipaProveOkLen (gens a) (w a) (xs a) then xs a else []).foldl
        (ipaProveWordStep (F.order (d a)) (gens a).g.length)
        (F.ipaProveInitState (d a) (gens a) (w a)))
      enc encIPAProveState := by
  refine ComputableInPolyTime.foldlWith (encA := encNat) (encL := encList encNat)
    (encB := encIPAProveState) (encP := encProd F.encDesc encUnary)
    (par := fun a => (d a, (gens a).g.length))
    (list := fun a => if ipaProveOkLen (gens a) (w a) (xs a) then xs a else [])
    (init := fun a => F.ipaProveInitState (d a) (gens a) (w a))
    (step := fun p st x => ipaProveWordStep (F.order p.1) p.2 st x)
    (by realize_ppt) (by realize_ppt [ipaProveOkLen]) (by realize_ppt [ipaProveInitState, eyeMod])
    F.computableInPolyTime_ipaProveWordStep
    (by
      dsimp only [ipaProveStateBound]
      growth_poly [F.computableInPolyTime_order.comp hd])
    fun a i _ => F.ipaProveWord_prefix_bound (d a) (gens a) (w a) (xs a) i

/-- `ipaProveWord` is uniformly computable in polynomial time on valid generator encodings. -/
theorem computableInPolyTime_ipaProveWord_on {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {gens : α → IPAGensWord} {w : α → IPAWitnessWord} {xs : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hgens : ComputableInPolyTime gens enc encIPAGensWord)
    (hw : ComputableInPolyTime w enc encIPAWitnessWord)
    (hxs : ComputableInPolyTime xs enc (encList encNat))
    (hvalid : ∀ a, (gens a).IsValid F (d a)) :
    ComputableInPolyTime (fun a => F.ipaProveWord (d a) (gens a) (w a) (xs a))
      enc encIPAProofWord := by
  have _ := F.computableInPolyTime_ipaProveWord_fold hd hgens hw hxs
  have hmapStep : ComputableInPolyTime
      (fun p : α × IPAScalarRound => F.ipaEvalScalarRound (d p.1) (gens p.1) p.2)
      (encProd enc encIPAScalarRound) encIPARoundWord := by
    let E := encProd enc encIPAScalarRound
    have hmsm {s : IPAScalarRound → List ℕ} {es : IPAGensWord → List (List Bool)}
        (hs : ComputableInPolyTime (fun p : α × IPAScalarRound => s p.2) E (encList encNat))
        (hes : ComputableInPolyTime (fun p : α × IPAScalarRound => es (gens p.1))
          E (encList encBits))
        (hv : ∀ p : α × IPAScalarRound, ∀ e ∈ es (gens p.1), e ∈ Set.range (F.encode (d p.1))) :=
      F.computableInPolyTime_groupMsmWord_on (by realize_ppt) hs hes hv
    have _ := hmsm (s := (·.gL)) (by realize_ppt) (by realize_ppt) fun p => (hvalid p.1).g_mem_range
    have _ := hmsm (s := (·.hL)) (by realize_ppt) (by realize_ppt) fun p => (hvalid p.1).h_mem_range
    have _ := hmsm (s := (·.gR)) (by realize_ppt) (by realize_ppt) fun p => (hvalid p.1).g_mem_range
    have _ := hmsm (s := (·.hR)) (by realize_ppt) (by realize_ppt) fun p => (hvalid p.1).h_mem_range
    realize_ppt [ipaEvalScalarRound]
  realize_ppt [ipaProveWord]

/-! ## Prover correctness and completeness -/

private theorem combineRowsStep_ofFn (q n : ℕ) [NeZero q] (acc r : Fin n → ZMod q)
    (c : ZMod q) :
    combineRowsStep q (List.ofFn fun j => (acc j).val)
        (c.val, List.ofFn fun j => (r j).val) =
      List.ofFn fun j => (acc j + c * r j).val := by
  refine List.ext_getElem (by simp [combineRowsStep]) fun i _ hi => ?_
  simp only [combineRowsStep, List.getElem_map, List.getElem_zip, List.getElem_ofFn,
    ZMod.val_add, ZMod.val_mul, Nat.add_mod_mod]

private theorem combineRows_ofFn (d : F.Desc) {m n : ℕ} (cs : Fin m → ZMod (F.order d))
    (M : Fin m → Fin n → ZMod (F.order d)) :
    combineRows (F.order d) n (List.ofFn fun i => (cs i).val)
        (List.ofFn fun i => List.ofFn fun j => (M i j).val) =
      List.ofFn fun j => (∑ i : Fin m, cs i * M i j).val := by
  have aux : ∀ {m : ℕ} (cs : Fin m → ZMod (F.order d))
      (M : Fin m → Fin n → ZMod (F.order d)) (acc : Fin n → ZMod (F.order d)),
      ((List.ofFn fun i => (cs i).val).zip
        (List.ofFn fun i => List.ofFn fun j => (M i j).val)).foldl
          (combineRowsStep (F.order d)) (List.ofFn fun j => (acc j).val) =
        List.ofFn fun j => (acc j + ∑ i : Fin m, cs i * M i j).val := by
    intro m
    induction m with
    | zero => exact fun _ _ _ => by simp
    | succ _ ih =>
      exact fun cs M acc => by
        rw [List.ofFn_succ, List.ofFn_succ, List.zip_cons_cons, List.foldl_cons,
          combineRowsStep_ofFn, ih]
        simp [Fin.sum_univ_succ, add_assoc]
  simpa [combineRows, ← List.ofFn_const, ZMod.val_zero] using aux cs M 0

private theorem groupMsmWord_combineRows (d : F.Desc) {m n : ℕ}
    (cs : Fin m → ZMod (F.order d)) (M : Fin m → Fin n → ZMod (F.order d))
    (g0 : Fin n → F.Carrier d) (g' : Fin m → F.Carrier d)
    (hM : ∀ i, ∑ j : Fin n, M i j • g0 j = g' i) :
    F.groupMsmWord d (combineRows (F.order d) n (List.ofFn fun i => (cs i).val)
        (List.ofFn fun i => List.ofFn fun j => (M i j).val))
        (List.ofFn fun j => F.encode d (g0 j)) =
      F.encode d (∑ i : Fin m, cs i • g' i) := by
  rw [combineRows_ofFn, F.groupMsmWord_ofFn]
  congr 1
  simp_rw [Finset.sum_smul, ← smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum, hM]

private theorem eyeMod_ofFn (d : F.Desc) (n : ℕ) :
    eyeMod (F.order d) n =
      List.ofFn fun i : Fin n => List.ofFn fun j : Fin n =>
        (if i = j then (1 : ZMod (F.order d)) else 0).val := by
  refine List.ext_getElem (by simp [eyeMod]) fun i _ hi => ?_
  simp only [eyeMod, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  refine List.ext_getElem (by simp) fun j _ hj => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Fin.mk.injEq,
    decide_eq_true_eq]
  split_ifs
  · simpa using (ZMod.val_natCast (n := F.order d) 1).symm
  · exact ZMod.val_zero.symm

private theorem foldRows_ofFn (d : F.Desc) {k n : ℕ}
    (aCoeff bCoeff : ZMod (F.order d))
    (M : Fin (2 ^ (k + 1)) → Fin n → ZMod (F.order d)) :
    foldRows (F.order d) aCoeff.val bCoeff.val
        (List.ofFn fun i => List.ofFn fun j => (M i j).val) =
      List.ofFn fun i : Fin (2 ^ k) => List.ofFn fun j : Fin n =>
        (aCoeff * M (leftIdx i) j + bCoeff * M (rightIdx i) j).val := by
  simp only [foldRows, show (List.ofFn fun i : Fin (2 ^ (k + 1)) =>
      List.ofFn fun j : Fin n => (M i j).val).length / 2 = 2 ^ k by simp [Nat.pow_succ],
    PrimeOrderGroupFamily.take_ofFn_leftIdx, PrimeOrderGroupFamily.drop_ofFn_rightIdx]
  refine List.ext_getElem (by simp) fun i _ hi => ?_
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
  refine List.ext_getElem (by simp) fun j _ hj => ?_
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, ZMod.val_add, ZMod.val_mul,
    Nat.add_mod_mod, Nat.mod_add_mod, mul_comm]

private theorem ipaProveWordStep_round (d : F.Desc) {k n0 : ℕ}
    (gens0 : IPAGens (ZMod (F.order d)) (F.Carrier d) n0)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k + 1)))
    (Mg Mh : Fin (2 ^ (k + 1)) → Fin n0 → ZMod (F.order d))
    (hMg : ∀ i, ∑ j : Fin n0, Mg i j • gens0.g j = gens.g i)
    (hMh : ∀ i, ∑ j : Fin n0, Mh i j • gens0.h j = gens.h i)
    (hU : gens.u = gens0.u)
    (w : IPAWitness (ZMod (F.order d)) (2 ^ (k + 1))) :
    F.ipaEvalScalarRound d (gens0.toWord F d)
        (ipaScalarRoundOf (F.order d) n0
          (List.ofFn fun i => List.ofFn fun j => (Mg i j).val)
          (List.ofFn fun i => List.ofFn fun j => (Mh i j).val)
          w.toWord) =
      IPARound.toWord F d (ipaCrossTerms gens w) := by
  dsimp only [ipaEvalScalarRound, ipaScalarRoundOf]
  rw [show w.toWord.a.length / 2 = 2 ^ k by simp [IPAWitness.toWord, Nat.pow_succ]]
  simp only [IPAGens.toWord, IPAWitness.toWord, ← hU,
    PrimeOrderGroupFamily.take_ofFn_leftIdx, PrimeOrderGroupFamily.drop_ofFn_rightIdx,
    groupMsmWord_combineRows F d _ _ gens0.g _ (fun i => hMg (rightIdx i)),
    groupMsmWord_combineRows F d _ _ gens0.h _ (fun i => hMh (leftIdx i)),
    groupMsmWord_combineRows F d _ _ gens0.g _ (fun i => hMg (leftIdx i)),
    groupMsmWord_combineRows F d _ _ gens0.h _ (fun i => hMh (rightIdx i)),
    IPARound.toWord, F.smul_encode, F.add_encode, dotProductNat_ofFn, ipaCrossTerms]
  rfl

/-- Inductive agreement between the scalar-prover fold state `st` and `ipaProve gens w xs`. -/
private structure IPAProveFoldMatches (d : F.Desc) {n0 k : ℕ}
    (gens0 : IPAGens (ZMod (F.order d)) (F.Carrier d) n0)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k))
    (w : IPAWitness (ZMod (F.order d)) (2 ^ k))
    (xs : Fin k → (ZMod (F.order d))ˣ)
    (acc : List IPAScalarRound) (st : IPAProveState) : Prop where
  rounds_eq : st.rounds.reverse.map (F.ipaEvalScalarRound d (gens0.toWord F d)) =
    acc.reverse.map (F.ipaEvalScalarRound d (gens0.toWord F d)) ++
      List.ofFn fun i => IPARound.toWord F d ((ipaProve gens w xs).rounds i)
  finalA_eq : st.w.a.headD 0 = (ipaProve gens w xs).finalA.val
  finalB_eq : st.w.b.headD 0 = (ipaProve gens w xs).finalB.val

private theorem ipaProveWord_fold_aux (d : F.Desc) {n0 : ℕ}
    (gens0 : IPAGens (ZMod (F.order d)) (F.Carrier d) n0) :
    ∀ {k : ℕ} (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k))
      (Mg Mh : Fin (2 ^ k) → Fin n0 → ZMod (F.order d))
      (_hMg : ∀ i, ∑ j : Fin n0, Mg i j • gens0.g j = gens.g i)
      (_hMh : ∀ i, ∑ j : Fin n0, Mh i j • gens0.h j = gens.h i)
      (_hU : gens.u = gens0.u)
      (w : IPAWitness (ZMod (F.order d)) (2 ^ k))
      (xs : Fin k → (ZMod (F.order d))ˣ) (acc : List IPAScalarRound),
      F.IPAProveFoldMatches d gens0 gens w xs acc
        ((List.ofFn fun i => (xs i).val.val).foldl (ipaProveWordStep (F.order d) n0)
          { gRows := List.ofFn fun i => List.ofFn fun j => (Mg i j).val
            hRows := List.ofFn fun i => List.ofFn fun j => (Mh i j).val
            w := w.toWord
            rounds := acc })
  | 0, _, _, _, _, _, _, _, _, _ =>
    ⟨by simp [ipaProve], by simp [ipaProve, IPAWitness.toWord],
      by simp [ipaProve, IPAWitness.toWord]⟩
  | k + 1, gens, Mg, Mh, hMg, hMh, hU, w, xs, acc => by
    let : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    rw [List.ofFn_succ, List.foldl_cons]
    simp only [ipaProveWordStep, Nat.mod_eq_of_lt (ZMod.val_lt _),
      invModNat_unit_val (F.prime_order d), F.foldRows_ofFn, ipaFoldWitnessWord_toWord]
    have ih := ipaProveWord_fold_aux d gens0 (ipaFoldGenerators gens (xs 0))
      (fun i j => (xs 0)⁻¹.val * Mg (leftIdx i) j + (xs 0).val * Mg (rightIdx i) j)
      (fun i j => (xs 0).val * Mh (leftIdx i) j + (xs 0)⁻¹.val * Mh (rightIdx i) j)
      (fun i => by simp only [ipaFoldGenerators, leftHalf, rightHalf, add_smul,
        Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum, hMg])
      (fun i => by simp only [ipaFoldGenerators, leftHalf, rightHalf, add_smul,
        Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum, hMh])
      hU (ipaFoldWitness w (xs 0)) (fun i => xs i.succ)
      (ipaScalarRoundOf (F.order d) n0 (List.ofFn fun i => List.ofFn fun j => (Mg i j).val)
        (List.ofFn fun i => List.ofFn fun j => (Mh i j).val) w.toWord :: acc)
    refine ⟨?_, ih.finalA_eq, ih.finalB_eq⟩
    rw [ih.rounds_eq, List.reverse_cons, List.map_append, List.map_singleton,
      F.ipaProveWordStep_round d gens0 gens Mg Mh hMg hMh hU w, List.append_assoc,
      List.singleton_append]
    simp only [ipaProve, List.ofFn_succ]
    rfl

/-- `ipaProveWord` agrees identically with `(ipaProve gens w xs).toWord F d`. -/
theorem ipaProveWord_toWord (d : F.Desc) {k : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k))
    (w : IPAWitness (ZMod (F.order d)) (2 ^ k))
    (xs : Fin k → (ZMod (F.order d))ˣ) :
    F.ipaProveWord d (gens.toWord F d) w.toWord (List.ofFn fun i => (xs i).val.val) =
      (ipaProve gens w xs).toWord F d := by
  have hok : ipaProveOkLen (gens.toWord F d) w.toWord (List.ofFn fun i => (xs i).val.val) =
      true := by
    simp [ipaProveOkLen, IPAGens.toWord, IPAWitness.toWord,
      PrimeOrderGroupFamily.pow2Capped_eq_pow (2 ^ k) (List.ofFn fun i : Fin k => (xs i).val.val)
        (by simp)]
  have haux := F.ipaProveWord_fold_aux d gens gens
    (fun i j => if i = j then (1 : ZMod (F.order d)) else 0)
    (fun i j => if i = j then (1 : ZMod (F.order d)) else 0)
    (fun _ => by simp) (fun _ => by simp) rfl w xs []
  dsimp only [ipaProveWord]
  rw [hok]
  simp only [↓reduceIte, ipaProveInitState, show (gens.toWord F d).g.length = 2 ^ k by
      simp [IPAGens.toWord], eyeMod_ofFn,
    show ({ a := w.toWord.a.map (· % F.order d), b := w.toWord.b.map (· % F.order d) } :
      IPAWitnessWord) = w.toWord by simp [IPAWitness.toWord, List.map_ofFn, Function.comp_def,
        Nat.mod_eq_of_lt (ZMod.val_lt _)]]
  exact IPAProofWord.ext (by simpa [IPAProof.toWord] using haux.rounds_eq)
    haux.finalA_eq haux.finalB_eq

/-- Exact completeness of `ipaProveWord` against the membership-checked verifier `ipaVerifyWord`
for every recursion depth `k`. -/
theorem ipaVerifyWord_ipaProveWord_eq_true (cm : CanonicalElemMembership F) (d : F.Desc) {k : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ k))
    (w : IPAWitness (ZMod (F.order d)) (2 ^ k))
    (xs : Fin k → (ZMod (F.order d))ˣ) :
    F.ipaVerifyWord cm d (gens.toWord F d) (F.encode d (ipaCommit gens w))
        (List.ofFn fun i => (xs i).val.val)
        (F.ipaProveWord d (gens.toWord F d) w.toWord (List.ofFn fun i => (xs i).val.val)) =
      true := by
  rw [F.ipaProveWord_toWord d gens w xs, F.ipaVerifyWord_toWord cm d gens (ipaCommit gens w) xs]
  exact ipaVerify_ipaProve_eq_true gens w xs

end Cslib.Crypto.PrimeOrderGroupFamily
