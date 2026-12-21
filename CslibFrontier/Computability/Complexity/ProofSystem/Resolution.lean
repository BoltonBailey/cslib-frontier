/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.ProofSystem.Interpolation
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Logics.Propositional.Resolution.Interpolation.Extraction
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# The Canonical Cook–Reckhow Resolution Proof System

This module packages ground propositional resolution as a canonical Cook–Reckhow refutation system
`Cslib.Logic.PL.Resolution.proofSystem : ProofSystem encCNF UNSAT`, checking forward-ordered
deduplicated resolution certificates (`Cslib.Logic.PL.Resolution.ProofCert`) in polynomial time and
falling back to `[[]]` on malformed strings.

Each resolution step in `validLineAt` checks `List.eraseDups` of `Clause.resolvent` and encodes
premise line indices in binary (`encNat`), so every resolved clause is duplicate-free with encoded
length bounded by `(encCNF φ).length` (`encClause_length_le_of_checkCert`) and every `s`-line
`CNF.IsProof` refutation compiles to an accepted bitstring of length
`O(s * (|encCNF φ| + log s))` (`exists_proof_of_refutableInSize`), avoiding exponential literal
multiplicity blowup on DAG proofs. Conversely, every accepted bitstring yields a `CNF.IsProof`
refutation with polynomially many lines (`isProof_of_checkCert`,
`exists_refutableInSize_of_proofSystem`).

We prove three unconditional structural properties of `Resolution.proofSystem`:
1. **Uniform polynomial-time interpolation** (`proofSystem_hasPolyTimeInterpolation`), extracting
   De Morgan Craig interpolant circuits directly from `ProofCert` lines in polynomial time
   (four gates per line) [Krajíček][Krajicek1997], [Pudlák][Pudlak1997].
2. **Non-uniform feasible interpolation** (`proofSystem_hasFeasibleInterpolation`).
3. **Closure under restrictions** (`proofSystem_closedUnderRestrictions`), bounding restricted
   certificates polynomially via proof restriction (`CNF.IsProof.restrictBy`) and polynomial-size
   deduplicated compilation (`exists_proof_of_refutableInSize`).

## Main definitions

* `Cslib.Logic.PL.Resolution.ResRule`, `Cslib.Logic.PL.Resolution.ResLine`,
  `Cslib.Logic.PL.Resolution.ProofCert`: forward-ordered deduplicated resolution certificates with
  binary (`encNat`) premise indices, `encResRule`, `encResLine`, `encProofCert`, and
  `proofCertDecoder`.
* `Cslib.Logic.PL.Resolution.validLineAt`, `Cslib.Logic.PL.Resolution.checkCert`: polynomial-time
  deduplicating resolution verifier.
* `Cslib.Logic.PL.Resolution.proofSystem`: canonical Cook–Reckhow resolution proof system on
  `UNSAT`.

## Main results

* `Cslib.Logic.PL.Resolution.isProof_of_checkCert`,
  `Cslib.Logic.PL.Resolution.exists_checkCert_of_isProof`: line-count-preserving equivalence between
  accepted deduplicated `ProofCert`s and `CNF.IsProof` refutations, with explicit
  `O(s * (|encCNF φ| + log s))` certificate bit-length bound.
* `Cslib.Logic.PL.Resolution.encClause_length_le_of_checkCert`,
  `Cslib.Logic.PL.Resolution.resolved_clause_length_le_of_checkCert`,
  `Cslib.Logic.PL.Resolution.length_encProofCert_le_of_checkCert`: per-clause and total bit-length
  bounds for all accepted `ProofCert`s.
* `Cslib.Logic.PL.Resolution.exists_proof_of_refutableInSize`,
  `Cslib.Logic.PL.Resolution.exists_refutableInSize_of_proofSystem`: polynomial bit-size
  equivalence between `Resolution.proofSystem` and canonical set-clause `CNF.RefutableInSize`.
* `Cslib.Logic.PL.Resolution.proofSystem_hasPolyTimeInterpolation`,
  `Cslib.Logic.PL.Resolution.proofSystem_hasFeasibleInterpolation`: unconditional uniform and
  non-uniform feasible interpolation for `Resolution.proofSystem` [Krajicek1997], [Pudlak1997].
* `Cslib.Logic.PL.Resolution.proofSystem_closedUnderRestrictions`: unconditional polynomial-size
  closure under arbitrary partial assignments for `Resolution.proofSystem`.

## References

* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
* [P. Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone
  computations*][Pudlak1997]
* [J. A. Robinson, *A machine-oriented logic based on the resolution principle*][Robinson1965]
-/

public section

namespace Cslib.Logic.PL.Resolution

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Complexity.SplitCNFInstance
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Justification for a resolution step deriving a deduplicated clause from two earlier lines on a
pivot variable. -/
@[ext]
structure ResRule where
  /-- 0-based index of the positive-pivot premise line (`(pivot, true) ∈ c₁`). -/
  leftIdx : ℕ
  /-- 0-based index of the negative-pivot premise line (`(pivot, false) ∈ c₂`). -/
  rightIdx : ℕ
  /-- Pivot variable resolved between `leftIdx` and `rightIdx`. -/
  pivot : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `ResRule`, with premise indices `leftIdx`, `rightIdx` and `pivot` all
encoded in binary (`encNat`). -/
enc_structure encResRule : ResRule where
  leftIdx : encNat,
  rightIdx : encNat,
  pivot : encNat

attribute [fun_prop] encResRule_leftIdx_polyTime encResRule_rightIdx_polyTime
  encResRule_pivot_polyTime encResRule_mk_polyTime

/-- One forward-order line of a certified deduplicated resolution derivation. -/
@[ext]
structure ResLine where
  /-- Derived clause at this step. -/
  clause : Clause ℕ
  /-- `none` for an input clause of the formula; `some r` for deduplicated resolution of earlier
  lines `r.leftIdx` and `r.rightIdx` on pivot `r.pivot`. -/
  rule : Option ResRule
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `ResLine`. -/
enc_structure encResLine : ResLine where
  clause : (encClause encNat),
  rule : (encOption encResRule)

attribute [fun_prop] encResLine_clause_polyTime encResLine_rule_polyTime encResLine_mk_polyTime

private def resRuleDecoder : Decoder encResRule :=
  (Decoder.pair .nat (Decoder.pair .nat .nat)).map
    (fun ⟨l, r, v⟩ => ⟨l, r, v⟩) (fun r => (r.leftIdx, r.rightIdx, r.pivot))
    (fun ⟨_, _, _⟩ => rfl) (fun _ => rfl)

private def resLineDecoder : Decoder encResLine :=
  (Decoder.pair (.list (.pair .nat .bool)) (.option resRuleDecoder)).map
    (fun p => ⟨p.1, p.2⟩) (fun l => (l.clause, l.rule))
    (fun ⟨_, _⟩ => rfl) (fun _ => rfl)

/-- Concrete certificate for a resolution refutation: the target CNF formula together with its
forward-ordered deduplicated annotated lines. -/
@[ext]
structure ProofCert where
  /-- Target CNF formula being refuted. -/
  formula : CNF ℕ
  /-- Annotated resolution lines in forward (first-to-last) order. -/
  lines : List ResLine
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `ProofCert`. -/
enc_structure encProofCert : ProofCert where
  formula : encCNF,
  lines : (encList encResLine)

attribute [fun_prop] encProofCert_formula_polyTime encProofCert_lines_polyTime
  encProofCert_mk_polyTime

/-- Total polynomial-time decoder for `encProofCert`. -/
def proofCertDecoder : Decoder encProofCert :=
  (Decoder.pair cnfDecoder (.list resLineDecoder)).map
    (fun p => ⟨p.1, p.2⟩) (fun c => (c.formula, c.lines))
    (fun ⟨_, _⟩ => rfl) (fun _ => rfl)

@[local fun_prop]
private theorem computableInPolyTime_resolvent_nat {α : Type} {enc : α ↪ List Bool}
    {c₁ c₂ : α → Clause ℕ} {v : α → ℕ}
    (hc₁ : ComputableInPolyTime c₁ enc (encClause encNat))
    (hc₂ : ComputableInPolyTime c₂ enc (encClause encNat))
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun a => (c₁ a).resolvent (c₂ a) (v a)) enc (encClause encNat) := by
  unfold Clause.resolvent
  realize_ppt

@[local fun_prop]
private theorem computableInPolyTime_eraseDups_clause {α : Type} {enc : α ↪ List Bool}
    {c : α → Clause ℕ} (hc : ComputableInPolyTime c enc (encClause encNat)) :
    ComputableInPolyTime (fun a => (c a).eraseDups) enc (encClause encNat) :=
  eraseDupsByWithInput hc (ComputableInPolyTime.beq (fst _ _).snd' (snd _ _))

@[local fun_prop]
private theorem computableInPolyTime_getD_resLine {α : Type} {enc : α ↪ List Bool}
    {lines : α → List ResLine} {idx : α → ℕ}
    (hlines : ComputableInPolyTime lines enc (encList encResLine))
    (hidx : ComputableInPolyTime idx enc encNat) :
    ComputableInPolyTime (fun a => (lines a).getD (idx a) default) enc encResLine :=
  listGetD_binary default hlines hidx

@[local fun_prop]
private theorem computableInPolyTime_lt_bin_unary {α : Type} {enc : α ↪ List Bool}
    {i j : α → ℕ} (hi : ComputableInPolyTime i enc encNat)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a => decide (i a < j a)) enc encBool :=
  binary_lt' hi (unary_to_binary.comp hj)

/-- Checks whether `entry` at 0-based position `idx` of `lines` is a valid resolution step from
`φ` and earlier lines `< idx`, deduplicating the resolvent with `List.eraseDups` so literal
multiplicities never blow up along DAG derivations. -/
@[expose] def validLineAt (φ : CNF ℕ) (lines : List ResLine) (entry : ResLine) (idx : ℕ) : Bool :=
  match entry.rule with
  | none => decide (entry.clause ∈ φ)
  | some r =>
    let c₁ := (lines.getD r.leftIdx default).clause
    let c₂ := (lines.getD r.rightIdx default).clause
    decide (r.leftIdx < idx) && decide (r.rightIdx < idx) &&
      decide ((r.pivot, true) ∈ c₁) && decide ((r.pivot, false) ∈ c₂) &&
      decide ((c₁.resolvent c₂ r.pivot).eraseDups = entry.clause)

/-- Polynomial-time validity test for a resolution refutation certificate `ProofCert`. -/
@[expose] def checkCert (cert : ProofCert) : Bool :=
  (cert.lines.zipIdx.all fun p => validLineAt cert.formula cert.lines p.1 p.2) &&
    cert.lines.any fun entry => entry.clause.isEmpty

@[fun_prop]
theorem computableInPolyTime_checkCert :
    ComputableInPolyTime checkCert encProofCert encBool := by
  unfold checkCert validLineAt
  realize_ppt

/-! ### Soundness, literal invariants, and polynomial bit-length bounds -/

private theorem validLineAt_of_mem_zipIdx {φ : CNF ℕ} {lines : List ResLine}
    (h : ∀ p ∈ lines.zipIdx, validLineAt φ lines p.1 p.2 = true) {k : ℕ}
    (hk : k < lines.length) : validLineAt φ lines lines[k] k = true :=
  h (lines[k], k) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk))

/-- Every accepted deduplicated `ProofCert` yields a valid `CNF.IsProof` refutation of
`cert.formula` with the exact same number of lines. -/
theorem isProof_of_checkCert {cert : ProofCert} (h : checkCert cert = true) :
    ∃ ls : List (Clause ℕ),
      cert.formula.IsProof ls ∧ [] ∈ ls ∧ ls.length = cert.lines.length := by
  simp only [checkCert, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨hall, entry₀, hentry₀, hempty₀⟩ := h
  have hraw : ∀ k (hk : k ≤ cert.lines.length),
      ∃ (raw : List (Clause ℕ)) (hlen : raw.length = k), cert.formula.IsProof raw.reverse ∧
        ∀ j (hj : j < k), ∀ l, l ∈ raw[j]'(by omega) ↔ l ∈ (cert.lines[j]'(by omega)).clause := by
    intro k hk
    induction k with
    | zero => exact ⟨[], rfl, .nil, fun _ hj => by omega⟩
    | succ k ih =>
      obtain ⟨raw, hlen, hpf, hspec⟩ := ih (by omega)
      have hklt : k < cert.lines.length := by omega
      have hv := validLineAt_of_mem_zipIdx hall hklt
      have hstep : ∃ c, cert.formula.IsProof (c :: raw.reverse) ∧
          ∀ l, l ∈ c ↔ l ∈ cert.lines[k].clause := by
        unfold validLineAt at hv
        cases hrule : cert.lines[k].rule with
        | none =>
          exact ⟨cert.lines[k].clause, hpf.mem (by simpa [hrule] using hv), fun _ => Iff.rfl⟩
        | some r =>
          simp only [hrule, Bool.and_eq_true, decide_eq_true_eq] at hv
          obtain ⟨⟨⟨⟨hi₁, hi₂⟩, hv₁⟩, hv₂⟩, hres⟩ := hv
          simp only [List.getD_eq_getElem _ _ (hi₁.trans hklt),
            List.getD_eq_getElem _ _ (hi₂.trans hklt)] at hv₁ hv₂ hres
          refine ⟨(raw[r.leftIdx]'(by omega)).resolvent (raw[r.rightIdx]'(by omega)) r.pivot,
            hpf.resolvent r.pivot (List.mem_reverse.2 (List.getElem_mem _))
              (List.mem_reverse.2 (List.getElem_mem _))
              ((hspec _ hi₁ _).2 hv₁) ((hspec _ hi₂ _).2 hv₂), fun l => ?_⟩
          rw [← hres, List.mem_eraseDups, Clause.mem_resolvent, Clause.mem_resolvent,
            hspec _ hi₁, hspec _ hi₂]
      obtain ⟨c, hpf', hiff⟩ := hstep
      refine ⟨raw ++ [c], by simp [hlen], by simpa using hpf', fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
      · simpa only [List.getElem_append_left (hlen ▸ hlt)] using hspec j hlt
      · simpa only [← hlen, List.getElem_append_right le_rfl, Nat.sub_self,
          List.getElem_cons_zero] using hiff
  obtain ⟨raw, hlen, hpf, hspec⟩ := hraw cert.lines.length le_rfl
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.1 hentry₀
  exact ⟨raw.reverse, hpf, List.mem_reverse.2 <|
    (List.eq_nil_iff_forall_not_mem.2 fun l hl =>
      List.not_mem_nil (List.isEmpty_iff.1 hempty₀ ▸ hkeq ▸ (hspec k hk l).1 hl)) ▸
    List.getElem_mem (by omega), by simp [hlen]⟩

private theorem literal_mem_cnf_of_validLines {φ : CNF ℕ} {lines : List ResLine}
    (hval : ∀ p ∈ lines.zipIdx, validLineAt φ lines p.1 p.2 = true) :
    ∀ k (hk : k < lines.length), ∀ l ∈ lines[k].clause, ∃ d ∈ φ, l ∈ d := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk l hl
    have hv := validLineAt_of_mem_zipIdx hval hk
    unfold validLineAt at hv
    cases hrule : lines[k].rule with
    | none => exact ⟨lines[k].clause, by simpa [hrule] using hv, hl⟩
    | some r =>
      simp only [hrule, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨hi₁, hi₂⟩, -⟩, -⟩, hres⟩ := hv
      rw [← hres, List.mem_eraseDups, Clause.mem_resolvent] at hl
      rcases hl with ⟨hl₁, -⟩ | ⟨hl₂, -⟩
      · exact ih r.leftIdx hi₁ (hi₁.trans hk) l (List.getD_eq_getElem _ _ (hi₁.trans hk) ▸ hl₁)
      · exact ih r.rightIdx hi₂ (hi₂.trans hk) l (List.getD_eq_getElem _ _ (hi₂.trans hk) ▸ hl₂)

/-- Every resolved line in an accepted `ProofCert` is duplicate-free and has length at most twice
the number of distinct variables of `cert.formula`. -/
theorem resolved_clause_length_le_of_checkCert {cert : ProofCert} (h : checkCert cert = true)
    {e : ResLine} (he : e ∈ cert.lines) (hr : e.rule.isSome = true) :
    e.clause.Nodup ∧ e.clause.length ≤ 2 * cert.formula.vars.toFinset.card := by
  have hall := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).1
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
  have hv := validLineAt_of_mem_zipIdx hall hk
  unfold validLineAt at hv
  cases hrule : cert.lines[k].rule with
  | none => simp [hrule] at hr
  | some r =>
    simp only [hrule, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hnodup : cert.lines[k].clause.Nodup := hv.2 ▸ List.nodup_eraseDups
    have hsub : cert.lines[k].clause.toFinset ⊆
        cert.formula.vars.toFinset.image (·, true) ∪
          cert.formula.vars.toFinset.image (·, false) := fun ⟨v, b⟩ hl => by
      obtain ⟨d, hd, hld⟩ :=
        literal_mem_cnf_of_validLines hall k hk (v, b) (List.mem_toFinset.1 hl)
      cases b <;> simpa using List.mem_toFinset.2 (CNF.mem_vars.2 ⟨d, hd, _, hld⟩)
    refine ⟨hnodup, ?_⟩
    rw [← List.toFinset_card_of_nodup hnodup, Nat.two_mul]
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

/-- Every line (input or resolved) in an accepted `ProofCert` has encoded clause length at most
`(encCNF cert.formula).length`. -/
theorem encClause_length_le_of_checkCert {cert : ProofCert} (h : checkCert cert = true)
    {e : ResLine} (he : e ∈ cert.lines) :
    (encClause encNat e.clause).length ≤ (encCNF cert.formula).length := by
  have hall := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).1
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
  have hv := validLineAt_of_mem_zipIdx hall hk
  unfold validLineAt at hv
  cases hrule : cert.lines[k].rule with
  | none =>
    exact SizedListEncoding.length_elem_le (encA := encClause encNat)
      (encL := encList (encClause encNat)) cert.formula _ (by simpa [hrule] using hv)
  | some r =>
    simp only [hrule, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hn : cert.lines[k].clause.Nodup := hv.2 ▸ List.nodup_eraseDups
    let w : Literal ℕ → ℕ := fun l => (encProd encNat encBool l).length
    have hsub : cert.lines[k].clause.toFinset ⊆ cert.formula.flatten.toFinset := fun l hl =>
      List.mem_toFinset.2 (List.mem_flatten.2
        (literal_mem_cnf_of_validLines hall k hk l (List.mem_toFinset.1 hl)))
    have hsum : (cert.lines[k].clause.map w).sum ≤ (cert.formula.flatten.map w).sum := by
      rw [← List.sum_toFinset w hn]
      refine (Finset.sum_le_sum_of_subset hsub).trans ?_
      rw [← List.toFinset_dedup, List.sum_toFinset w (List.nodup_dedup _)]
      exact (cert.formula.flatten.dedup_sublist.map w).sum_le_sum fun _ _ => Nat.zero_le _
    have hcard : cert.lines[k].clause.length ≤ cert.formula.flatten.length :=
      List.toFinset_card_of_nodup hn ▸ (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
    have hflat : 2 * (cert.formula.flatten.map w).sum + cert.formula.flatten.length ≤
        (encCNF cert.formula).length := by
      induction cert.formula with
      | nil => simp
      | cons d ψ ih =>
        simp only [List.flatten_cons, List.map_append, List.sum_append, List.length_append,
          encCNF, encList_cons, length_delimit, Cslib.Encoding.length_encList, w] at ih ⊢
        omega
    simp only [encClause, Cslib.Encoding.length_encList]
    dsimp only [w] at hsum hflat
    omega

/-- **Bit-length bound for accepted `ProofCert`s**: any `s`-line accepted deduplicated certificate
for `φ` has encoded bit-length `O(s * (|encCNF φ| + log s))`, preventing exponential literal
multiplicity blowup on DAG resolution proofs. -/
theorem length_encProofCert_le_of_checkCert {cert : ProofCert} (h : checkCert cert = true) :
    (encProofCert cert).length ≤
      2 * (encCNF cert.formula).length + 1 +
        cert.lines.length *
          (6 * (encCNF cert.formula).length + 8 * cert.lines.length.size + 9) := by
  have hall := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).1
  set N := (encCNF cert.formula).length
  set s := cert.lines.length
  have hline_bound : ∀ e ∈ cert.lines, (encResLine e).length ≤ 3 * N + 4 * s.size + 4 := by
    intro e he
    have hc_le : (encClause encNat e.clause).length ≤ N := encClause_length_le_of_checkCert h he
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 he
    have hv := validLineAt_of_mem_zipIdx hall hidx
    unfold validLineAt at hv
    cases hrule : cert.lines[idx].rule with
    | none => enc_len [encResLine_apply, hrule, encOption_none]
    | some r =>
      simp only [hrule, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨hl, hr⟩, hpiv⟩, -⟩, -⟩ := hv
      have hl_len : (encNat r.leftIdx).length ≤ s.size := by
        simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (hl.trans hidx).le
      have hr_len : (encNat r.rightIdx).length ≤ s.size := by
        simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (hr.trans hidx).le
      have hpiv_len : (encNat r.pivot).length ≤ N :=
        (show (encNat r.pivot).length ≤ (encProd encNat encBool (r.pivot, true)).length by
          enc_len).trans
          ((SizedListEncoding.length_elem_le (encA := encProd encNat encBool)
            (encL := encList (encProd encNat encBool)) _ _
            (List.getD_eq_getElem _ _ (hl.trans hidx) ▸ hpiv)).trans
            (encClause_length_le_of_checkCert h (List.getElem_mem (hl.trans hidx))))
      enc_len [encResLine_apply, hrule, encOption_some, encResRule_apply]
  have hlist_le : (encList encResLine cert.lines).length ≤ s * (6 * N + 8 * s.size + 9) :=
    (length_encList_le encResLine cert.lines hline_bound).trans_eq (by ring)
  enc_len [encProofCert_apply]

/-! ### Completeness and polynomial bit-size compilation -/

private theorem forall_zipIdx_validLineAt_append {φ : CNF ℕ} {lines : List ResLine}
    {e : ResLine} (hold : ∀ p ∈ lines.zipIdx, validLineAt φ lines p.1 p.2 = true)
    (hnew : validLineAt φ (lines ++ [e]) e lines.length = true) :
    ∀ p ∈ (lines ++ [e]).zipIdx, validLineAt φ (lines ++ [e]) p.1 p.2 = true := by
  rintro ⟨pe, idx⟩ hp
  obtain ⟨-, hlt_app, hpe⟩ := List.mem_zipIdx hp
  simp only [Nat.zero_add, Nat.sub_zero, List.length_append, List.length_singleton] at hlt_app hpe
  rw [hpe]
  dsimp only
  rcases Nat.lt_succ_iff_lt_or_eq.1 hlt_app with hlt | rfl
  · rw [List.getElem_append_left hlt]
    have hv := validLineAt_of_mem_zipIdx hold hlt
    unfold validLineAt at hv ⊢
    cases hrule : lines[idx].rule with
    | none => simpa [hrule] using hv
    | some r =>
      simp only [hrule, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
      rw [List.getD_append _ _ _ _ (hv.1.1.1.1.trans hlt),
        List.getD_append _ _ _ _ (hv.1.1.1.2.trans hlt)]
      exact hv
  · simpa only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] using hnew

private theorem exists_validLines_of_isProof {φ : CNF ℕ} :
    ∀ {ls : List (Clause ℕ)}, φ.IsProof ls →
      ∃ lines : List ResLine,
        List.Forall₂ (fun e c => ∀ l, l ∈ e.clause ↔ l ∈ c) lines ls.reverse ∧
          ∀ p ∈ lines.zipIdx, validLineAt φ lines p.1 p.2 = true := by
  intro ls h
  induction h with
  | nil => exact ⟨[], .nil, by simp⟩
  | @mem ls₀ c _ hc ih =>
    obtain ⟨lines, hfor, hval⟩ := ih
    exact ⟨lines ++ [⟨c, none⟩],
      List.reverse_cons.symm ▸
        hfor.recOn (.cons (fun _ => Iff.rfl) .nil) fun h1 _ ih => .cons h1 ih,
      forall_zipIdx_validLineAt_append hval (by simp [validLineAt, hc])⟩
  | @resolvent ls₀ c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
    obtain ⟨lines, hfor, hval⟩ := ih
    obtain ⟨i₁, hi₁, hc₁_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 h₁)
    obtain ⟨i₂, hi₂, hc₂_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 h₂)
    have hi₁' : i₁ < lines.length := hfor.length_eq.symm ▸ hi₁
    have hi₂' : i₂ < lines.length := hfor.length_eq.symm ▸ hi₂
    have hiff₁ : ∀ l, l ∈ lines[i₁].clause ↔ l ∈ c₁ := by
      simpa only [List.get_eq_getElem, hc₁_eq] using hfor.get hi₁' hi₁
    have hiff₂ : ∀ l, l ∈ lines[i₂].clause ↔ l ∈ c₂ := by
      simpa only [List.get_eq_getElem, hc₂_eq] using hfor.get hi₂' hi₂
    let newE : ResLine :=
      ⟨(lines[i₁].clause.resolvent lines[i₂].clause v).eraseDups, some ⟨i₁, i₂, v⟩⟩
    refine ⟨lines ++ [newE], ?_, forall_zipIdx_validLineAt_append hval ?_⟩
    · rw [List.reverse_cons]
      exact hfor.recOn (.cons (fun l => by simp [newE, Clause.mem_resolvent, hiff₁, hiff₂]) .nil)
        fun h1 _ ih => .cons h1 ih
    · simp only [newE, validLineAt, List.getD_append _ _ _ _ hi₁', List.getD_append _ _ _ _ hi₂',
        List.getD_eq_getElem _ _ hi₁', List.getD_eq_getElem _ _ hi₂', hi₁', hi₂',
        (hiff₁ _).2 hv₁, (hiff₂ _).2 hv₂, decide_true, Bool.and_self]

/-- **Polynomial-size compilation of `CNF.IsProof` into `ProofCert`**: every `s`-line `CNF.IsProof`
refutation of `φ` compiles into an accepted deduplicated `ProofCert` with the exact same number of
lines, matching literal sets on every line, and encoded bit-length
`O(s * (|encCNF φ| + log s))`. -/
theorem exists_checkCert_of_isProof {φ : CNF ℕ} {ls : List (Clause ℕ)}
    (h : φ.IsProof ls) (hnil : [] ∈ ls) :
    ∃ lines : List ResLine,
      lines.length = ls.length ∧
      List.Forall₂ (fun e c => ∀ l, l ∈ e.clause ↔ l ∈ c) lines ls.reverse ∧
      checkCert ⟨φ, lines⟩ = true ∧
      (encProofCert ⟨φ, lines⟩).length ≤
        2 * (encCNF φ).length + 1 +
          ls.length * (6 * (encCNF φ).length + 8 * ls.length.size + 9) := by
  obtain ⟨lines, hfor, hval⟩ := exists_validLines_of_isProof h
  have hlen : lines.length = ls.length := by simpa only [List.length_reverse] using hfor.length_eq
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 hnil)
  have hk' : k < lines.length := hfor.length_eq.symm ▸ hk
  have hempty : lines[k].clause = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
    have hiffk : ∀ l', l' ∈ lines[k].clause ↔ l' ∈ ls.reverse[k] := by
      simpa only [List.get_eq_getElem] using hfor.get hk' hk
    exact List.not_mem_nil (hkeq ▸ (hiffk l).1 hl)
  have hck : checkCert ⟨φ, lines⟩ = true := by
    simp only [checkCert, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
    exact ⟨hval, lines[k], List.getElem_mem hk', List.isEmpty_iff.2 hempty⟩
  exact ⟨lines, hlen, hfor, hck, by simpa only [hlen] using length_encProofCert_le_of_checkCert hck⟩

/-- Evaluates a decoded `ProofCert` to the refuted formula if `checkCert` accepts, else `[[]]`. -/
@[expose] def evalCert (cert : ProofCert) : CNF ℕ :=
  if checkCert cert then cert.formula else [[]]

/-- **The canonical Cook–Reckhow Resolution proof system** on `UNSAT`: decodes `π` into a
deduplicated `ProofCert`, checks every resolution step in polynomial time, and falls back to `[[]]`
on invalid certificates. -/
def proofSystem : ProofSystem encCNF UNSAT where
  toFun π := evalCert (proofCertDecoder.decode π)
  computable :=
    (computableInPolyTime_checkCert.comp proofCertDecoder.computableInPolyTime).ite'
      (encProofCert_formula_polyTime proofCertDecoder.computableInPolyTime)
      (const [[]])
  range_eq := by
    refine Set.Subset.antisymm ?_ fun φ hφ => ?_
    · rintro _ ⟨π, rfl⟩
      dsimp only [evalCert]
      split_ifs with h
      · obtain ⟨_, hproof, hnil, -⟩ := isProof_of_checkCert h
        exact (hproof.derives hnil).not_satisfiable
      · exact empty_clause_mem_UNSAT
    · obtain ⟨_, ls, hproof, hnil, _⟩ := CNF.exists_refutableInSize_iff_not_satisfiable.2 hφ
      obtain ⟨lines, -, -, hck, -⟩ := exists_checkCert_of_isProof hproof hnil
      refine ⟨encProofCert ⟨φ, lines⟩, ?_⟩
      simp only [evalCert, proofCertDecoder.decode_enc, hck, ↓reduceIte]

/-- Evaluates `Resolution.proofSystem` on any proof string `π`. -/
theorem proofSystem_apply (π : List Bool) :
    proofSystem π = evalCert (proofCertDecoder.decode π) := by
  rw [proofSystem]

/-- **Polynomial bit-size compilation into `Resolution.proofSystem`**: every `s`-line `CNF.IsProof`
refutation (`φ.RefutableInSize s`) compiles to an accepted proof string `π` of bit-length
`O(s * (|encCNF φ| + log s))`, proving `Resolution.proofSystem` is polynomially bit-size equivalent
to canonical set-clause Cook–Reckhow Resolution. -/
theorem exists_proof_of_refutableInSize {φ : CNF ℕ} {s : ℕ} (h : φ.RefutableInSize s) :
    ∃ π : List Bool,
      proofSystem π = φ ∧
      π.length ≤ 2 * (encCNF φ).length + 1 + s * (6 * (encCNF φ).length + 8 * s.size + 9) := by
  obtain ⟨ls, hproof, hnil, hlen⟩ := h
  obtain ⟨lines, -, -, hck, hbit⟩ := exists_checkCert_of_isProof hproof hnil
  exact ⟨encProofCert ⟨φ, lines⟩,
    by simp only [proofSystem_apply, proofCertDecoder.decode_enc, evalCert, hck, ↓reduceIte],
    hbit.trans (Nat.add_le_add_left (Nat.mul_le_mul hlen
      (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_left 8 (Nat.size_le_size hlen)) _) _)) _)⟩

/-- **Reverse polynomial equivalence for `Resolution.proofSystem`**: there is a fixed polynomial
`q` such that every proof string `π` yields a `CNF.IsProof` refutation of `proofSystem π` with at
most `q(|π|)` lines. -/
theorem exists_refutableInSize_of_proofSystem :
    ∃ q : Polynomial ℕ, ∀ π : List Bool, (proofSystem π).RefutableInSize (q.eval π.length) := by
  obtain ⟨qDec, hqDec⟩ :=
    proofCertDecoder.computableInPolyTime.polyBounded_length.exists_polynomial
  refine ⟨qDec + 1, fun π => ?_⟩
  let cert := proofCertDecoder.decode π
  rw [proofSystem_apply, evalCert]
  simp only [Polynomial.eval_add, Polynomial.eval_one]
  split_ifs with hck
  · obtain ⟨ls, hpf, hnil, hlen⟩ := isProof_of_checkCert hck
    have h1 :=
      SizedListEncoding.length_le (encA := encResLine) (encL := encList encResLine) cert.lines
    have h2 : (encList encResLine cert.lines).length ≤ (encProofCert cert).length := by
      enc_len [encProofCert_apply]
    exact ⟨ls, hpf, hnil, (hlen ▸ h1.trans h2).trans ((hqDec π).trans (Nat.le_succ _))⟩
  · exact ⟨[[]], CNF.IsProof.nil.mem List.mem_cons_self, List.mem_cons_self, by simp⟩

/-! ### Direct polynomial-time interpolation from deduplicated `ProofCert`s -/

private def activeCert (cert : ProofCert) : ProofCert :=
  if checkCert cert then cert else ⟨[[]], [⟨[], none⟩]⟩

private def certLineGates (n : ℕ) (A : CNF (ℕ ⊕ ℕ)) (entry : ResLine) (k : ℕ) :
    List (Boolean.Op × List ℕ) :=
  entry.rule.elim
    (if decide (entry.clause.relabel natToSplitVar ∈ A.relabel (Sum.map id Sum.inl)) then
      List.replicate 4 (.const false, [])
    else
      List.replicate 4 (.const true, []))
    fun r =>
      if decide (r.leftIdx < k) && decide (r.rightIdx < k) then
        Interpolant.resolventGates (n + 4 * k) (n + 4 * r.leftIdx + 3) (n + 4 * r.rightIdx + 3)
          (natToSplitVar r.pivot)
      else
        List.replicate 4 (.const false, [])

private def certInterpolantCode (I : SplitCNFInstance) (cert : ProofCert) :
    List (Boolean.Op × List ℕ) × List ℕ :=
  let ls := (activeCert cert).lines
  (ls.zipIdx.flatMap fun p => certLineGates I.shared I.left p.1 p.2,
    [Interpolant.outputWire I.shared (ls.map ResLine.clause)])

private theorem computableInPolyTime_sumMap_inl :
    ComputableInPolyTime (Sum.map id Sum.inl : ℕ ⊕ ℕ → ℕ ⊕ (ℕ ⊕ ℕ))
      (encSum encNat encNat) encSplitVar := by
  rw [show (Sum.map id Sum.inl : ℕ ⊕ ℕ → ℕ ⊕ (ℕ ⊕ ℕ)) =
      Sum.elim Sum.inl (fun y => Sum.inr (Sum.inl y)) from
        funext fun | .inl _ => rfl | .inr _ => rfl]
  fun_prop

private theorem computableInPolyTime_resolventGates :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × (ℕ ⊕ (ℕ ⊕ ℕ))) =>
        Interpolant.resolventGates p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encNat encNat) (encProd encNat encSplitVar))
      (encList Boolean.encGate) := by
  have heq : ∀ b x y (u : ℕ ⊕ (ℕ ⊕ ℕ)), Interpolant.resolventGates b x y u =
      u.elim
        (fun i => [(.not, [i]), (.and, [b, x]), (.and, [i, y]), (.or, [b + 1, b + 2])])
        (fun yz => yz.elim
          (fun _ => [(.const false, []), (.const false, []), (.const false, []), (.or, [x, y])])
          (fun _ =>
            [(.const false, []), (.const false, []), (.const false, []), (.and, [x, y])])) :=
    fun _ _ _ => by rintro (_ | _ | _) <;> rfl
  simp only [heq]
  realize_ppt

private theorem computableInPolyTime_certInterpolantCode :
    ComputableInPolyTime (fun p : SplitCNFInstance × ProofCert => certInterpolantCode p.1 p.2)
      (encProd encSplitCNF encProofCert) Boolean.encCode := by
  have hrelC := Clause.computableInPolyTime_relabel computableInPolyTime_natToSplitVar
  have hrelA := CNF.computableInPolyTime_relabel computableInPolyTime_sumMap_inl
  have hrg := computableInPolyTime_resolventGates
  unfold certInterpolantCode activeCert certLineGates Interpolant.outputWire
    Interpolant.outputWireOf
  realize_ppt

private theorem length_certLineGates (n : ℕ) (A : CNF (ℕ ⊕ ℕ)) (entry : ResLine) (k : ℕ) :
    (certLineGates n A entry k).length = 4 := by
  unfold certLineGates
  cases entry.rule <;> dsimp only [Option.elim_none, Option.elim_some] <;> split_ifs <;>
    simp [Interpolant.length_resolventGates]

private theorem isCodeFrom_resolventGates4 {n m w₁ w₂ : ℕ} {v : ℕ ⊕ (ℕ ⊕ ℕ)}
    (h₁ : w₁ < n + m) (h₂ : w₂ < n + m) (hv : ∀ i, v = .inl i → i < n) :
    Program.IsCodeFrom Boolean.signature n m (Interpolant.resolventGates (n + m) w₁ w₂ v) := by
  rcases v with i | _ | _
  · have hi := hv i rfl
    refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, trivial⟩ <;> simp <;> omega
  all_goals
    refine ⟨⟨rfl, by simp⟩, ⟨rfl, by simp⟩, ⟨rfl, by simp⟩, ⟨rfl, ?_⟩, trivial⟩
    simp
    omega

private theorem evalCode_resolventGates {vals : List Bool} {w₁ w₂ : ℕ} {v : ℕ ⊕ (ℕ ⊕ ℕ)}
    (h₁ : w₁ < vals.length) (h₂ : w₂ < vals.length) (hv : ∀ i, v = .inl i → i < vals.length) :
    (evalCode Boolean.interpretation false vals
      (Interpolant.resolventGates vals.length w₁ w₂ v)).getD (vals.length + 3) false =
      v.elim
        (fun i => (!vals.getD i false && vals.getD w₁ false) ||
          (vals.getD i false && vals.getD w₂ false))
        (Sum.elim (fun _ => vals.getD w₁ false || vals.getD w₂ false)
          (fun _ => vals.getD w₁ false && vals.getD w₂ false)) := by
  rcases v with i | _ | _
  · have hi := hv i rfl
    dsimp only [Interpolant.resolventGates]
    simp [evalCode, evalCodeStep, Boolean.interpretation, hi, h₁, h₂,
      show vals.length < vals.length + 1 by omega, show vals.length + 2 < vals.length + 3 by omega,
      show w₁ < vals.length + 1 by omega, show i < vals.length + 2 by omega,
      show w₂ < vals.length + 2 by omega]
  all_goals
    dsimp only [Interpolant.resolventGates, Interpolant.padGate]
    simp [evalCode, evalCodeStep, Boolean.interpretation, h₁, h₂,
      show w₁ < vals.length + 3 by omega, show w₂ < vals.length + 3 by omega]

private theorem ofCode_certInterpolantCode {I : SplitCNFInstance} {cert : ProofCert}
    (hsb : I.SharedBounded) (hck : checkCert cert = true) (hform : cert.formula = I.toCNF) :
    ∃ C : Circuit Boolean.signature I.shared 1,
      Circuit.ofCode I.shared 1
        (cert.lines.zipIdx.flatMap fun p => certLineGates I.shared I.left p.1 p.2,
          [Interpolant.outputWire I.shared (cert.lines.map ResLine.clause)]) = some C ∧
      I.left.IsInterpolant I.right fun a => C.eval Boolean.interpretation (fun i => a i) 0 := by
  have hid : I.toCNF.relabel natToSplitVar = I.left.appendShared I.right := by
    simp [SplitCNFInstance.toCNF, CNF.relabel, Clause.relabel, Function.comp_def, Prod.map]
  simp only [checkCert, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hck
  obtain ⟨hall, entry₀, hentry₀, hempty₀⟩ := hck
  rw [hform] at hall
  have hshared_lt : ∀ k (hk : k < cert.lines.length), ∀ l ∈ cert.lines[k].clause,
      ∀ i, natToSplitVar l.1 = .inl i → i < I.shared := fun k hk l hl i hi => by
    obtain ⟨d, hd, hld⟩ := literal_mem_cnf_of_validLines hall k hk l hl
    have hmem : (.inl i, l.2) ∈ d.relabel natToSplitVar := hi ▸ List.mem_map.2 ⟨l, hld, rfl⟩
    have hd_app : d.relabel natToSplitVar ∈ I.left.appendShared I.right :=
      hid ▸ List.mem_map_of_mem (f := Clause.relabel natToSplitVar) hd
    rcases List.mem_append.1 hd_app with hd' | hd' <;> obtain ⟨e, he, hde⟩ := List.mem_map.1 hd' <;>
      obtain ⟨⟨j | _, _⟩, hve, hv⟩ := List.mem_map.1 (hde ▸ hmem) <;> cases hv
    · exact hsb.1 e he j _ hve
    · exact hsb.2 e he j _ hve
  let G (m : ℕ) :=
    (cert.lines.take m).zipIdx.flatMap fun p => certLineGates I.shared I.left p.1 p.2
  let E (m : ℕ) (a : ℕ → Bool) :=
    evalCode Boolean.interpretation false (List.ofFn fun i : Fin I.shared => a i) (G m)
  have hprefix : ∀ m (hm : m ≤ cert.lines.length), (G m).length = 4 * m ∧
      Program.IsCodeFrom Boolean.signature I.shared 0 (G m) ∧
      ∀ k (hk : k < m), ∃ c : Clause (ℕ ⊕ (ℕ ⊕ ℕ)),
        (∀ l, l ∈ c ↔ l ∈ (cert.lines[k]'(by omega)).clause.relabel natToSplitVar) ∧
        I.left.IsInterpolantAt I.right c fun a => (E m a).getD (I.shared + 4 * k + 3) false := by
    intro m hm
    induction m with
    | zero => exact ⟨rfl, trivial, fun _ hk => by omega⟩
    | succ m ih =>
      have hmlt : m < cert.lines.length := by omega
      obtain ⟨hGlen, hGcode, hGinv⟩ := ih (by omega)
      have hGstep : G (m + 1) = G m ++ certLineGates I.shared I.left cert.lines[m] m := by
        dsimp only [G]
        rw [List.take_succ_eq_append_getElem hmlt, List.zipIdx_append, List.flatMap_append]
        simp [List.length_take_of_le hmlt.le]
      have hlen_vals (a) : (E m a).length = I.shared + 4 * m := by
        simp only [E, length_evalCode, List.length_ofFn, hGlen]
      have heval_step (a) : E (m + 1) a = evalCode Boolean.interpretation false (E m a)
          (certLineGates I.shared I.left cert.lines[m] m) := by
        dsimp only [E]
        rw [hGstep, evalCode_append]
      have hv := validLineAt_of_mem_zipIdx hall hmlt
      unfold validLineAt at hv
      have ⟨hcode_m, hinv_m⟩ : Program.IsCodeFrom Boolean.signature I.shared (4 * m)
          (certLineGates I.shared I.left cert.lines[m] m) ∧
          ∃ c, (∀ l, l ∈ c ↔ l ∈ cert.lines[m].clause.relabel natToSplitVar) ∧
            I.left.IsInterpolantAt I.right c fun a =>
              (E (m + 1) a).getD (I.shared + 4 * m + 3) false := by
        cases hrule : cert.lines[m].rule with
        | none =>
          rw [hrule, decide_eq_true_eq] at hv
          simp only [heval_step, certLineGates, hrule, Option.elim_none]
          refine ⟨by split_ifs <;>
            exact ⟨⟨rfl, by simp⟩, ⟨rfl, by simp⟩, ⟨rfl, by simp⟩, ⟨rfl, by simp⟩, trivial⟩, ?_⟩
          have hconst (b : Bool) (a) : (evalCode Boolean.interpretation false (E m a)
              (List.replicate 4 (.const b, []))).getD (I.shared + 4 * m + 3) false = b := by
            simp [evalCode, evalCodeStep, Boolean.interpretation, hlen_vals]
          by_cases hcA :
              cert.lines[m].clause.relabel natToSplitVar ∈ I.left.relabel (Sum.map id Sum.inl)
          · obtain ⟨d, hd, hdeq⟩ := List.mem_map.1 hcA
            exact ⟨d.relabel (Sum.map id Sum.inl), fun _ => by rw [hdeq],
              by simpa only [hcA, decide_true, ↓reduceIte, hconst]
                using CNF.isInterpolantAt_relabel_inl hd⟩
          · have hmem_app : cert.lines[m].clause.relabel natToSplitVar ∈
                I.left.appendShared I.right :=
              hid ▸ List.mem_map_of_mem (f := Clause.relabel natToSplitVar) hv
            obtain ⟨d, hd, hdeq⟩ := List.mem_map.1 ((List.mem_append.1 hmem_app).resolve_left hcA)
            exact ⟨d.relabel (Sum.map id Sum.inr), fun _ => by rw [hdeq],
              by simpa only [hcA, decide_false, Bool.false_eq_true, ↓reduceIte, hconst]
                using CNF.isInterpolantAt_relabel_inr hd⟩
        | some r =>
          simp only [hrule, Bool.and_eq_true, decide_eq_true_eq] at hv
          obtain ⟨⟨⟨⟨h₁, h₂⟩, hp₁⟩, -⟩, hres⟩ := hv
          simp only [List.getD_eq_getElem _ _ (h₁.trans hmlt),
            List.getD_eq_getElem _ _ (h₂.trans hmlt)] at hp₁ hres
          simp only [heval_step, certLineGates, hrule, Option.elim_some, h₁, h₂, decide_true,
            Bool.and_self, ↓reduceIte]
          refine ⟨isCodeFrom_resolventGates4 (by omega) (by omega)
            (hshared_lt r.leftIdx (h₁.trans hmlt) _ hp₁), ?_⟩
          obtain ⟨c₁, hiff₁, hi₁⟩ := hGinv r.leftIdx h₁
          obtain ⟨c₂, hiff₂, hi₂⟩ := hGinv r.rightIdx h₂
          refine ⟨c₁.resolvent c₂ (natToSplitVar r.pivot), fun ⟨v, b⟩ => by
            simp [← hres, Clause.mem_resolvent, hiff₁, hiff₂, Clause.relabel,
              ← splitVarToNat_injective.eq_iff], ?_⟩
          have hev (a) := evalCode_resolventGates (vals := E m a)
            (w₁ := I.shared + 4 * r.leftIdx + 3) (w₂ := I.shared + 4 * r.rightIdx + 3)
            (v := natToSplitVar r.pivot) ((hlen_vals a).symm ▸ by omega)
            ((hlen_vals a).symm ▸ by omega) fun i hi =>
              (hlen_vals a).symm ▸ (hshared_lt _ (h₁.trans hmlt) _ hp₁ i hi).trans_le (by omega)
          simp only [hlen_vals] at hev
          rcases hpiv : natToSplitVar r.pivot with i | j | k' <;>
            simp only [hpiv, Sum.elim_inl, Sum.elim_inr] at hev
          · have hi := hshared_lt _ (h₁.trans hmlt) _ hp₁ i hpiv
            have hget (a) : (E m a).getD i false = a i := by
              rw [getD_evalCode_of_lt _ _ _ _ (by simpa using hi)]
              simp [hi]
            simpa only [hev, hget] using hi₁.resolvent_inl i hi₂
          · simpa only [hev] using hi₁.resolvent_inr_inl j hi₂
          · simpa only [hev] using hi₁.resolvent_inr_inr k' hi₂
      refine ⟨by rw [hGstep, List.length_append, hGlen, length_certLineGates, Nat.mul_succ], ?_,
        fun k hk => ?_⟩
      · rw [hGstep, Program.isCodeFrom_append, Nat.zero_add, hGlen]
        exact ⟨hGcode, hcode_m⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
        · obtain ⟨c, hiff, hci⟩ := hGinv k hlt
          have hget (a) : (E (m + 1) a).getD (I.shared + 4 * k + 3) false =
              (E m a).getD (I.shared + 4 * k + 3) false := by
            rw [heval_step, getD_evalCode_of_lt _ _ _ _ ((hlen_vals a).symm ▸ by omega)]
          exact ⟨c, hiff, by simpa only [hget] using hci⟩
        · exact hinv_m
  obtain ⟨hGlen, hGcode, hGinv⟩ := hprefix cert.lines.length le_rfl
  simp only [G, E, List.take_length] at hGlen hGcode hGinv
  set k := ((cert.lines.map ResLine.clause).map List.isEmpty).idxOf true with hk_def
  have hk_lt : k < cert.lines.length := by
    simpa only [List.length_map] using List.idxOf_lt_length_of_mem
      (List.mem_map.2 ⟨entry₀.clause, List.mem_map_of_mem hentry₀, hempty₀⟩)
  set code := (cert.lines.zipIdx.flatMap fun p => certLineGates I.shared I.left p.1 p.2,
    [Interpolant.outputWire I.shared (cert.lines.map ResLine.clause)])
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.1 <|
    (Circuit.isSome_ofCode_iff (σ := Boolean.signature) (n := I.shared) (m := 1) (code := code)).2
      ⟨hGcode, rfl, by
        simp only [code, Interpolant.outputWire, Interpolant.outputWireOf, List.mem_singleton,
          forall_eq, hGlen, ← hk_def]
        omega⟩
  have hCcode := Circuit.code_of_ofCode_eq_some hC
  have hout : (C.outputs 0).toNat = I.shared + 4 * k + 3 :=
    (List.cons.inj <| by
      simpa only [Circuit.code, code, Interpolant.outputWire, Interpolant.outputWireOf,
        List.ofFn_succ, List.ofFn_zero, ← hk_def] using congrArg Prod.snd hCcode).1
  obtain ⟨c, hciff, hci⟩ := hGinv k hk_lt
  have hc_nil : c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
    have := List.getElem_idxOf (xs := (cert.lines.map ResLine.clause).map List.isEmpty)
      (x := true) (by simpa only [List.length_map] using hk_lt)
    simp only [List.getElem_map, ← hk_def, List.isEmpty_iff] at this
    simpa [this, Clause.relabel] using (hciff l).1 hl
  exact ⟨C, hC, by simpa only [Circuit.eval_eq_getD C Boolean.interpretation false, hout,
    hCcode, code] using (hc_nil ▸ hci).isInterpolant⟩

/-- **Unconditional polynomial-time interpolation for `Resolution.proofSystem`**
[Krajicek1997], [Pudlak1997]: `Resolution.proofSystem` extracts De Morgan interpolant circuits
directly from deduplicated `ProofCert`s in polynomial time (four gates per line). -/
theorem proofSystem_hasPolyTimeInterpolation : proofSystem.HasPolyTimeInterpolation := by
  refine ⟨fun p => certInterpolantCode p.1 (proofCertDecoder.decode p.2),
    computableInPolyTime_certInterpolantCode.comp
      ((fst encSplitCNF encBits).prod (proofCertDecoder.computableInPolyTime.comp (snd _ _))),
    fun I π hsb hπ =>
      ofCode_certInterpolantCode hsb (cert := activeCert (proofCertDecoder.decode π)) ?_ ?_⟩
  · unfold activeCert
    split_ifs with h
    · exact h
    · decide
  · rw [proofSystem_apply, evalCert] at hπ
    unfold activeCert
    split_ifs at hπ ⊢ <;> exact hπ

/-- **Unconditional feasible interpolation for `Resolution.proofSystem`**
[Krajicek1997], [Pudlak1997]. -/
theorem proofSystem_hasFeasibleInterpolation : proofSystem.HasFeasibleInterpolation :=
  proofSystem_hasPolyTimeInterpolation.hasFeasibleInterpolation

/-! ### Closure under restrictions for `Resolution.proofSystem` -/

/-- **Unconditional closure under restrictions for `Resolution.proofSystem`**: restricting a
certified resolution refutation by any partial assignment `ρ : ℕ → Option Bool` yields a valid
deduplicated `ProofCert` of `(proofSystem π).restrictBy ρ` of length bounded by a fixed polynomial
in `|π|`. -/
theorem proofSystem_closedUnderRestrictions : proofSystem.ClosedUnderRestrictions := by
  obtain ⟨qDec, hqDec⟩ :=
    proofCertDecoder.computableInPolyTime.polyBounded_length.exists_polynomial
  refine ⟨.C 14 * qDec ^ 2 + .C 11 * qDec + .C 1 + .X, fun ρ π => ?_⟩
  set cert := proofCertDecoder.decode π with hcert
  by_cases hck : checkCert cert = true
  · obtain ⟨ls, hproof, hnil, hlen_ls⟩ := isProof_of_checkCert hck
    obtain ⟨ls', hproof', hsub, ks, hks, -, hF⟩ := hproof.restrictBy ρ
    obtain ⟨c₀, hc₀, hsub₀⟩ := hsub [] hnil (by simp)
    obtain ⟨π', hπ'_eq, hπ'_len⟩ := exists_proof_of_refutableInSize
      ⟨ls', hproof', List.sublist_nil.1 hsub₀ ▸ hc₀, hF.length_eq.le.trans hks.length_le⟩
    refine ⟨π', by simp [hπ'_eq, proofSystem_apply, evalCert, ← hcert, hck], ?_⟩
    set M := (encProofCert cert).length
    have hform_le : (encCNF (cert.formula.restrictBy ρ)).length ≤ M :=
      ((length_encList_map_le _ _ fun _ _ =>
        length_encList_sublist _ List.filter_sublist).trans
        (length_encList_sublist _ List.filter_sublist)).trans
        (show (encCNF cert.formula).length ≤ (encProofCert cert).length by
          enc_len [encProofCert_apply, encCNF, encClause])
    have hls_M : ls.length ≤ M :=
      (hlen_ls ▸ SizedListEncoding.length_le (encA := encResLine)
        (encL := encList encResLine) cert.lines).trans
        (show (encList encResLine cert.lines).length ≤ (encProofCert cert).length by
          enc_len [encProofCert_apply])
    have hsize_le : ls.length.size ≤ M := (Nat.size_le.2 Nat.lt_two_pow_self).trans hls_M
    have hM_le : M ≤ qDec.eval π.length := hqDec π
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    nlinarith
  · exact ⟨π, by simp [proofSystem_apply, evalCert, ← hcert, hck, CNF.restrictBy],
      by simp [Polynomial.eval_add, Polynomial.eval_X]⟩

end Cslib.Logic.PL.Resolution
