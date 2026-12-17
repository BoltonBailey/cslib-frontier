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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Foundations.Data.List.EraseDups
import CslibFrontier.Logics.Propositional.CNF.PolyTime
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
  have hvalid : ComputableInPolyTime
      (fun q : ProofCert × (ResLine × ℕ) =>
        let ⟨cert, ⟨entry, idx⟩⟩ := q
        validLineAt cert.formula cert.lines entry idx)
      (encProd encProofCert (encProd encResLine encUnary)) encBool := by
    unfold validLineAt
    realize_ppt
  unfold checkCert
  exact bool_and' (allWithInput (by realize_ppt) hvalid) (by realize_ppt)

/-! ### Soundness, literal invariants, and polynomial bit-length bounds -/

private theorem exists_rawClauses_prefix {φ : CNF ℕ} {lines : List ResLine}
    (hval : ∀ p ∈ lines.zipIdx, validLineAt φ lines p.1 p.2 = true) :
    ∀ k (hk : k ≤ lines.length),
      ∃ (raw : List (Clause ℕ)) (hlen : raw.length = k),
        φ.IsProof raw.reverse ∧
        ∀ j (hj : j < k),
          (∀ l, l ∈ raw[j]'(by omega) ↔ l ∈ (lines[j]'(by omega)).clause) ∧
          match (lines[j]'(by omega)).rule with
          | none => raw[j]'(by omega) = (lines[j]'(by omega)).clause ∧
              (lines[j]'(by omega)).clause ∈ φ
          | some r =>
            ∃ (h₁ : r.leftIdx < j) (h₂ : r.rightIdx < j),
              (r.pivot, true) ∈ raw[r.leftIdx]'(by omega) ∧
              (r.pivot, false) ∈ raw[r.rightIdx]'(by omega) ∧
              raw[j]'(by omega) =
                (raw[r.leftIdx]'(by omega)).resolvent (raw[r.rightIdx]'(by omega)) r.pivot := by
  intro k hk
  induction k with
  | zero => exact ⟨[], rfl, .nil, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    have hklt : k < lines.length := Nat.lt_of_succ_le hk
    obtain ⟨raw, hlen, hpf, hspec⟩ := ih (Nat.le_of_lt hklt)
    have hv := hval (lines[k], k)
      (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hklt))
    unfold validLineAt at hv
    cases hrule : lines[k].rule with
    | none =>
      rw [hrule, decide_eq_true_eq] at hv
      let raw' := raw ++ [lines[k].clause]
      have hlen' : raw'.length = k + 1 := by simp [raw', hlen]
      refine ⟨raw', hlen', ?_, fun j hj => ?_⟩
      · simpa only [raw', List.reverse_append, List.reverse_singleton, List.singleton_append]
          using hpf.mem hv
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | hj_eq
        · have hget (i : ℕ) (hi : i < k) : raw'[i]'(by omega) = raw[i]'(by omega) :=
            List.getElem_append_left (by omega)
          obtain ⟨hiff, hmatch⟩ := hspec j hlt
          refine ⟨by simpa only [hget j hlt] using hiff, ?_⟩
          cases hrule_j : (lines[j]'(by omega)).rule with
          | none =>
            rw [hrule_j] at hmatch
            simpa only [hget j hlt] using hmatch
          | some r =>
            rw [hrule_j] at hmatch
            obtain ⟨h₁, h₂, hp₁, hp₂, heq⟩ := hmatch
            exact ⟨h₁, h₂, by simpa only [hget _ (h₁.trans hlt)] using hp₁,
              by simpa only [hget _ (h₂.trans hlt)] using hp₂,
              by simpa only [hget j hlt, hget _ (h₁.trans hlt), hget _ (h₂.trans hlt)] using heq⟩
        · subst hj_eq
          have hlast : raw'[j]'(by omega) = lines[j].clause := by
            simp [raw', hlen]
          refine ⟨fun _ => by simp only [hlast], ?_⟩
          rw [hrule]
          exact ⟨hlast, hv⟩
    | some r =>
      rw [hrule] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨hi₁, hi₂⟩, hv₁⟩, hv₂⟩, hres⟩ := hv
      have hi₁_lt : r.leftIdx < lines.length := hi₁.trans hklt
      have hi₂_lt : r.rightIdx < lines.length := hi₂.trans hklt
      have hc₁_eq : (lines.getD r.leftIdx default).clause = lines[r.leftIdx].clause := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁_lt, Option.getD_some]
      have hc₂_eq : (lines.getD r.rightIdx default).clause = lines[r.rightIdx].clause := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂_lt, Option.getD_some]
      rw [hc₁_eq] at hv₁ hres
      rw [hc₂_eq] at hv₂ hres
      have hiff₁ := (hspec r.leftIdx hi₁).1
      have hiff₂ := (hspec r.rightIdx hi₂).1
      have hr₁ : (r.pivot, true) ∈ raw[r.leftIdx]'(by omega) := (hiff₁ _).2 hv₁
      have hr₂ : (r.pivot, false) ∈ raw[r.rightIdx]'(by omega) := (hiff₂ _).2 hv₂
      let newC := (raw[r.leftIdx]'(by omega)).resolvent (raw[r.rightIdx]'(by omega)) r.pivot
      let raw' := raw ++ [newC]
      have hlen' : raw'.length = k + 1 := by simp [raw', hlen]
      have hget (i : ℕ) (hi : i < k) : raw'[i]'(by omega) = raw[i]'(by omega) :=
        List.getElem_append_left (by omega)
      refine ⟨raw', hlen', ?_, fun j hj => ?_⟩
      · have hm₁ : raw[r.leftIdx]'(by omega) ∈ raw.reverse :=
          List.mem_reverse.2 (List.getElem_mem (by omega))
        have hm₂ : raw[r.rightIdx]'(by omega) ∈ raw.reverse :=
          List.mem_reverse.2 (List.getElem_mem (by omega))
        simpa only [raw', newC, List.reverse_append, List.reverse_singleton, List.singleton_append]
          using hpf.resolvent r.pivot hm₁ hm₂ hr₁ hr₂
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | hj_eq
        · obtain ⟨hiff, hmatch⟩ := hspec j hlt
          refine ⟨by simpa only [hget j hlt] using hiff, ?_⟩
          cases hrule_j : (lines[j]'(by omega)).rule with
          | none =>
            rw [hrule_j] at hmatch
            simpa only [hget j hlt] using hmatch
          | some r' =>
            rw [hrule_j] at hmatch
            obtain ⟨h₁, h₂, hp₁, hp₂, heq⟩ := hmatch
            exact ⟨h₁, h₂, by simpa only [hget _ (h₁.trans hlt)] using hp₁,
              by simpa only [hget _ (h₂.trans hlt)] using hp₂,
              by simpa only [hget j hlt, hget _ (h₁.trans hlt), hget _ (h₂.trans hlt)] using heq⟩
        · subst hj_eq
          have hlast : raw'[j]'(by omega) = newC := by simp [raw', hlen]
          refine ⟨fun l => ?_, ?_⟩
          · rw [hlast, ← hres, List.mem_eraseDups, Clause.mem_resolvent, Clause.mem_resolvent,
              hiff₁, hiff₂]
          · rw [hrule]
            exact ⟨hi₁, hi₂, by simpa only [hget _ hi₁] using hr₁,
              by simpa only [hget _ hi₂] using hr₂,
              by rw [hlast, hget _ hi₁, hget _ hi₂]⟩

/-- Every accepted deduplicated `ProofCert` yields a valid `CNF.IsProof` refutation of
`cert.formula` with the exact same number of lines. -/
theorem isProof_of_checkCert {cert : ProofCert} (h : checkCert cert = true) :
    ∃ ls : List (Clause ℕ),
      cert.formula.IsProof ls ∧ [] ∈ ls ∧ ls.length = cert.lines.length := by
  simp only [checkCert, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨hall, entry₀, hentry₀, hempty₀⟩ := h
  obtain ⟨raw, hlen, hpf, hspec⟩ := exists_rawClauses_prefix hall cert.lines.length le_rfl
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.1 hentry₀
  have hrawk : raw[k]'(by omega) = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
    have hl' := (hspec k hk).1 l |>.1 hl
    rw [hkeq, List.isEmpty_iff.1 hempty₀] at hl'
    exact List.not_mem_nil hl'
  refine ⟨raw.reverse, hpf, ?_, by simp only [List.length_reverse, hlen]⟩
  exact List.mem_reverse.2 (hrawk ▸ List.getElem_mem (by omega))

private theorem length_encList_eq_sum {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    (encList enc l).length = (l.map fun a => 2 * (enc a).length + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_delimit, List.map_cons, List.sum_cons, ih]

private theorem sum_map_eq_sum_toFinset {α : Type*} [DecidableEq α] (f : α → ℕ)
    {l : List α} (hn : l.Nodup) : (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (mt List.mem_toFinset.1 hn.1), ih hn.2]

private theorem sum_toFinset_le_sum_map {α : Type*} [DecidableEq α] (f : α → ℕ) (l : List α) :
    ∑ a ∈ l.toFinset, f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha]; omega
    · rw [Finset.sum_insert ha]; omega

private theorem length_encClause_le_encCNF_of_nodup {φ : CNF ℕ} {c : Clause ℕ}
    (hn : c.Nodup) (hsub : ∀ l ∈ c, ∃ d ∈ φ, l ∈ d) :
    (encClause encNat c).length ≤ (encCNF φ).length := by
  let w : Literal ℕ → ℕ := fun l => 2 * (encProd encNat encBool l).length + 1
  have hsub_flat : c.toFinset ⊆ φ.flatten.toFinset := fun l hl =>
    List.mem_toFinset.2 (List.mem_flatten.2 (hsub l (List.mem_toFinset.1 hl)))
  have h1 : (encClause encNat c).length ≤ (φ.flatten.map w).sum := by
    rw [encClause, length_encList_eq_sum, sum_map_eq_sum_toFinset w hn]
    exact (Finset.sum_le_sum_of_subset hsub_flat).trans (sum_toFinset_le_sum_map w φ.flatten)
  have h2 : ∀ ψ : CNF ℕ, (ψ.flatten.map w).sum ≤ (encCNF ψ).length := by
    intro ψ
    induction ψ with
    | nil => simp
    | cons d ψ ih =>
      simp only [List.flatten_cons, List.map_append, List.sum_append, encCNF,
        encList_cons, List.length_append, length_delimit] at ih ⊢
      have hd : (d.map w).sum = (encList (encProd encNat encBool) d).length :=
        (length_encList_eq_sum (encProd encNat encBool) d).symm
      omega
  exact h1.trans (h2 φ)

private theorem literal_mem_cnf_of_validLines {φ : CNF ℕ} {lines : List ResLine}
    (hval : ∀ p ∈ lines.zipIdx, validLineAt φ lines p.1 p.2 = true) :
    ∀ k (hk : k < lines.length), ∀ l ∈ lines[k].clause, ∃ d ∈ φ, l ∈ d := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk l hl
    have hv := hval (lines[k], k)
      (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk))
    unfold validLineAt at hv
    cases hrule : lines[k].rule with
    | none =>
      rw [hrule, decide_eq_true_eq] at hv
      exact ⟨lines[k].clause, hv, hl⟩
    | some r =>
      rw [hrule] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨hi₁, hi₂⟩, -⟩, -⟩, hres⟩ := hv
      have hi₁_lt : r.leftIdx < lines.length := hi₁.trans hk
      have hi₂_lt : r.rightIdx < lines.length := hi₂.trans hk
      rw [← hres, List.mem_eraseDups, Clause.mem_resolvent] at hl
      rcases hl with ⟨hl₁, -⟩ | ⟨hl₂, -⟩
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁_lt,
          Option.getD_some] at hl₁
        exact ih r.leftIdx hi₁ hi₁_lt l hl₁
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂_lt,
          Option.getD_some] at hl₂
        exact ih r.rightIdx hi₂ hi₂_lt l hl₂

/-- Every resolved line in an accepted `ProofCert` is duplicate-free and has length at most twice
the number of distinct variables of `cert.formula`. -/
theorem resolved_clause_length_le_of_checkCert {cert : ProofCert} (h : checkCert cert = true)
    {e : ResLine} (he : e ∈ cert.lines) (hr : e.rule.isSome = true) :
    e.clause.Nodup ∧ e.clause.length ≤ 2 * cert.formula.vars.toFinset.card := by
  have hall := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).1
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
  have hv := hall (cert.lines[k], k)
    (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk))
  unfold validLineAt at hv
  cases hrule : cert.lines[k].rule with
  | none => simp [hrule] at hr
  | some r =>
    rw [hrule] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    have hnodup : cert.lines[k].clause.Nodup := hv.2 ▸ List.nodup_eraseDups
    have hsub : cert.lines[k].clause.toFinset ⊆
        cert.formula.vars.toFinset.image (·, true) ∪
          cert.formula.vars.toFinset.image (·, false) := by
      rintro ⟨v, b⟩ hl
      obtain ⟨d, hd, hld⟩ :=
        literal_mem_cnf_of_validLines hall k hk (v, b) (List.mem_toFinset.1 hl)
      have hv_mem : v ∈ cert.formula.vars.toFinset :=
        List.mem_toFinset.2 (CNF.mem_vars.2 ⟨d, hd, b, hld⟩)
      cases b <;> simpa using hv_mem
    refine ⟨hnodup, ?_⟩
    rw [← List.toFinset_card_of_nodup hnodup]
    calc cert.lines[k].clause.toFinset.card
        ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 2 * cert.formula.vars.toFinset.card := by
        rw [Nat.two_mul]
        exact Nat.add_le_add Finset.card_image_le Finset.card_image_le

/-- Every line (input or resolved) in an accepted `ProofCert` has encoded clause length at most
`(encCNF cert.formula).length`. -/
theorem encClause_length_le_of_checkCert {cert : ProofCert} (h : checkCert cert = true)
    {e : ResLine} (he : e ∈ cert.lines) :
    (encClause encNat e.clause).length ≤ (encCNF cert.formula).length := by
  have hall := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).1
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
  have hv := hall (cert.lines[k], k)
    (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk))
  unfold validLineAt at hv
  cases hrule : cert.lines[k].rule with
  | none =>
    rw [hrule, decide_eq_true_eq] at hv
    exact SizedListEncoding.length_elem_le (encA := encClause encNat)
      (encL := encList (encClause encNat)) cert.formula _ hv
  | some r =>
    rw [hrule] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact length_encClause_le_encCNF_of_nodup (hv.2 ▸ List.nodup_eraseDups)
      (literal_mem_cnf_of_validLines hall k hk)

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
    have hc_le : (encClause encNat e.clause).length ≤ N :=
      encClause_length_le_of_checkCert h he
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 he
    have hv := hall (cert.lines[idx], idx)
      (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hidx))
    unfold validLineAt at hv
    cases hrule : cert.lines[idx].rule with
    | none => enc_len [encResLine_apply, hrule, encOption_none]
    | some r =>
      rw [hrule] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨⟨⟨hl, hr⟩, hpiv⟩, -⟩, -⟩ := hv
      have hl_lt : r.leftIdx < s := hl.trans hidx
      have hr_lt : r.rightIdx < s := hr.trans hidx
      have hl_len : (encNat r.leftIdx).length ≤ s.size := by
        simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hl_lt.le
      have hr_len : (encNat r.rightIdx).length ≤ s.size := by
        simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hr_lt.le
      have hpiv_in : (r.pivot, true) ∈ cert.lines[r.leftIdx].clause := by
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl_lt,
          Option.getD_some] using hpiv
      have hpiv_len : (encNat r.pivot).length ≤ N := by
        have h1 : (encNat r.pivot).length ≤ (encProd encNat encBool (r.pivot, true)).length := by
          enc_len
        exact h1.trans ((SizedListEncoding.length_elem_le (encA := encProd encNat encBool)
          (encL := encList (encProd encNat encBool)) _ _ hpiv_in).trans
          (encClause_length_le_of_checkCert h (List.getElem_mem hl_lt)))
      enc_len [encResLine_apply, hrule, encOption_some, encResRule_apply]
  have hlist_le : (encList encResLine cert.lines).length ≤
      s * (6 * N + 8 * s.size + 9) := by
    have h1 := length_encList_le encResLine cert.lines hline_bound
    have h2 : 2 * (3 * N + 4 * s.size + 4) + 1 = 6 * N + 8 * s.size + 9 := by omega
    rwa [h2] at h1
  enc_len [encProofCert_apply]

/-! ### Completeness and polynomial bit-size compilation -/

private theorem validLineAt_append_singleton {φ : CNF ℕ} {lines : List ResLine}
    {newEntry : ResLine} {p : ResLine × ℕ} (hlt : p.2 < lines.length)
    (hold : validLineAt φ lines p.1 p.2 = true) :
    validLineAt φ (lines ++ [newEntry]) p.1 p.2 = true := by
  rcases p with ⟨⟨pe_c, pe_r⟩, idx⟩
  dsimp only at hlt hold ⊢
  unfold validLineAt at hold ⊢
  cases pe_r with
  | none => exact hold
  | some r =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hold ⊢
    obtain ⟨⟨⟨⟨hj₁, hj₂⟩, hu₁⟩, hu₂⟩, hres⟩ := hold
    have hd₁ : (lines ++ [newEntry]).getD r.leftIdx default = lines.getD r.leftIdx default := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hj₁.trans hlt)]
    have hd₂ : (lines ++ [newEntry]).getD r.rightIdx default = lines.getD r.rightIdx default := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hj₂.trans hlt)]
    rw [hd₁, hd₂]
    exact ⟨⟨⟨⟨hj₁, hj₂⟩, hu₁⟩, hu₂⟩, hres⟩

private theorem forall_zipIdx_validLineAt_append {φ : CNF ℕ} {lines : List ResLine}
    {e : ResLine} (hold : ∀ p ∈ lines.zipIdx, validLineAt φ lines p.1 p.2 = true)
    (hnew : validLineAt φ (lines ++ [e]) e lines.length = true) :
    ∀ p ∈ (lines ++ [e]).zipIdx, validLineAt φ (lines ++ [e]) p.1 p.2 = true := by
  rintro ⟨pe, idx⟩ hp
  have hsome : (lines ++ [e])[idx]? = some pe := List.mem_zipIdx_iff_getElem?.1 hp
  have hp_lt : idx < (lines ++ [e]).length := by
    by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hsome; cases hsome
  rw [List.getElem?_eq_getElem hp_lt, Option.some.injEq] at hsome
  subst hsome
  by_cases hlt : idx < lines.length
  · rw [List.getElem_append_left hlt]
    exact validLineAt_append_singleton hlt
      (hold (lines[idx], idx) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hlt)))
  · have heq : idx = lines.length := by
      simp only [List.length_append, List.length_singleton] at hp_lt; omega
    simpa only [heq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
      using hnew

private theorem forall₂_append_singleton {α β : Type*} {R : α → β → Prop}
    {as : List α} {bs : List β} {a : α} {b : β}
    (h : List.Forall₂ R as bs) (hab : R a b) :
    List.Forall₂ R (as ++ [a]) (bs ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons h1 _ ih => exact .cons h1 ih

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
    refine ⟨lines ++ [⟨c, none⟩], ?_,
      forall_zipIdx_validLineAt_append hval (by simp only [validLineAt, decide_eq_true_eq, hc])⟩
    rw [List.reverse_cons]
    exact forall₂_append_singleton hfor fun _ => Iff.rfl
  | @resolvent ls₀ c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
    obtain ⟨lines, hfor, hval⟩ := ih
    obtain ⟨i₁, hi₁, hc₁_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 h₁)
    obtain ⟨i₂, hi₂, hc₂_eq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 h₂)
    have hlen : lines.length = ls₀.reverse.length := hfor.length_eq
    have hi₁' : i₁ < lines.length := hlen.symm ▸ hi₁
    have hi₂' : i₂ < lines.length := hlen.symm ▸ hi₂
    have hiff₁ : ∀ l, l ∈ lines[i₁].clause ↔ l ∈ c₁ := by
      simpa only [List.get_eq_getElem, hc₁_eq] using hfor.get hi₁' hi₁
    have hiff₂ : ∀ l, l ∈ lines[i₂].clause ↔ l ∈ c₂ := by
      simpa only [List.get_eq_getElem, hc₂_eq] using hfor.get hi₂' hi₂
    have hv₁' : (v, true) ∈ lines[i₁].clause := (hiff₁ _).2 hv₁
    have hv₂' : (v, false) ∈ lines[i₂].clause := (hiff₂ _).2 hv₂
    let newE : ResLine :=
      ⟨(lines[i₁].clause.resolvent lines[i₂].clause v).eraseDups, some ⟨i₁, i₂, v⟩⟩
    refine ⟨lines ++ [newE], ?_, forall_zipIdx_validLineAt_append hval ?_⟩
    · rw [List.reverse_cons]
      refine forall₂_append_singleton hfor fun l => ?_
      simp only [newE, List.mem_eraseDups, Clause.mem_resolvent, hiff₁, hiff₂]
    · have hd₁ : ((lines ++ [newE]).getD i₁ default).clause = lines[i₁].clause := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi₁',
          List.getElem?_eq_getElem hi₁', Option.getD_some]
      have hd₂ : ((lines ++ [newE]).getD i₂ default).clause = lines[i₂].clause := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi₂',
          List.getElem?_eq_getElem hi₂', Option.getD_some]
      simp only [newE, validLineAt, hd₁, hd₂, hi₁', hi₂', hv₁', hv₂', decide_true, Bool.and_self]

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
  have hlen : lines.length = ls.length := by
    simpa only [List.length_reverse] using hfor.length_eq
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.1 (List.mem_reverse.2 hnil)
  have hk' : k < lines.length := hfor.length_eq.symm ▸ hk
  have hempty : lines[k].clause = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
    have hiffk : ∀ l', l' ∈ lines[k].clause ↔ l' ∈ ls.reverse[k] := by
      simpa only [List.get_eq_getElem] using hfor.get hk' hk
    have hl' := (hiffk l).1 hl
    rw [hkeq] at hl'
    exact List.not_mem_nil hl'
  have hck : checkCert ⟨φ, lines⟩ = true := by
    simp only [checkCert, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
    exact ⟨hval, lines[k], List.getElem_mem hk', List.isEmpty_iff.2 hempty⟩
  refine ⟨lines, hlen, hfor, hck, ?_⟩
  simpa only [hlen] using length_encProofCert_le_of_checkCert hck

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
      dsimp only [evalCert]
      simp only [proofCertDecoder.decode_enc, hck, ↓reduceIte]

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
  refine ⟨encProofCert ⟨φ, lines⟩, ?_, ?_⟩
  · simp only [proofSystem_apply, proofCertDecoder.decode_enc, evalCert, hck, ↓reduceIte]
  · have hsz : ls.length.size ≤ s.size := Nat.size_le_size hlen
    have hmul : ls.length * (6 * (encCNF φ).length + 8 * ls.length.size + 9) ≤
        s * (6 * (encCNF φ).length + 8 * s.size + 9) :=
      Nat.mul_le_mul hlen (by omega)
    omega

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
    have hlines_le : cert.lines.length ≤ (encProofCert cert).length := by
      have h1 : cert.lines.length ≤ (encList encResLine cert.lines).length :=
        SizedListEncoding.length_le (encA := encResLine) (encL := encList encResLine) cert.lines
      have h2 : (encList encResLine cert.lines).length ≤ (encProofCert cert).length := by
        enc_len [encProofCert_apply]
      exact h1.trans h2
    exact ⟨ls, hpf, hnil, (hlen ▸ hlines_le).trans ((hqDec π).trans (Nat.le_succ _))⟩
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

private structure CertGateIn where
  inst : SplitCNFInstance
  entry : ResLine
  idx : ℕ

private enc_structure encCertGateIn : CertGateIn where
  inst : encSplitCNF,
  entry : encResLine,
  idx : encUnary

attribute [local fun_prop] encCertGateIn_inst_polyTime encCertGateIn_entry_polyTime
  encCertGateIn_idx_polyTime encCertGateIn_mk_polyTime

private theorem computableInPolyTime_sumMap_inl :
    ComputableInPolyTime (Sum.map id Sum.inl : ℕ ⊕ ℕ → ℕ ⊕ (ℕ ⊕ ℕ))
      (encSum encNat encNat) encSplitVar := by
  have heq : (Sum.map id Sum.inl : ℕ ⊕ ℕ → ℕ ⊕ (ℕ ⊕ ℕ)) =
      Sum.elim Sum.inl (fun y => Sum.inr (Sum.inl y)) := by
    funext x; cases x <;> rfl
  rw [heq]
  fun_prop

private theorem computableInPolyTime_resolventGates {α : Type} {enc : α ↪ List Bool}
    {base w₁ w₂ : α → ℕ} {v : α → ℕ ⊕ (ℕ ⊕ ℕ)}
    (hbase : ComputableInPolyTime base enc encNat)
    (hw₁ : ComputableInPolyTime w₁ enc encNat)
    (hw₂ : ComputableInPolyTime w₂ enc encNat)
    (hv : ComputableInPolyTime v enc encSplitVar) :
    ComputableInPolyTime
      (fun a => Interpolant.resolventGates (base a) (w₁ a) (w₂ a) (v a))
      enc (encList Boolean.encGate) := by
  have heq : ∀ b x y (u : ℕ ⊕ (ℕ ⊕ ℕ)), Interpolant.resolventGates b x y u =
      u.elim
        (fun i => [(.not, [i]), (.and, [b, x]), (.and, [i, y]), (.or, [b + 1, b + 2])])
        (fun yz => yz.elim
          (fun _ => [(.const false, []), (.const false, []), (.const false, []), (.or, [x, y])])
          (fun _ =>
            [(.const false, []), (.const false, []), (.const false, []), (.and, [x, y])])) :=
    fun _ _ _ u => by rcases u with _ | _ | _ <;> rfl
  simp only [heq]
  realize_ppt

private theorem computableInPolyTime_certLineGates :
    ComputableInPolyTime
      (fun g : CertGateIn => certLineGates g.inst.shared g.inst.left g.entry g.idx)
      encCertGateIn (encList Boolean.encGate) := by
  have hrelC := Clause.computableInPolyTime_relabel computableInPolyTime_natToSplitVar
  have hrelA := CNF.computableInPolyTime_relabel computableInPolyTime_sumMap_inl
  have hnone : ComputableInPolyTime
      (fun g : CertGateIn =>
        if decide (g.entry.clause.relabel natToSplitVar ∈ g.inst.left.relabel (Sum.map id Sum.inl))
        then List.replicate 4 (Boolean.Op.const false, ([] : List ℕ))
        else List.replicate 4 (Boolean.Op.const true, ([] : List ℕ)))
      encCertGateIn (encList Boolean.encGate) := by
    realize_ppt
  have hsome : ComputableInPolyTime
      (fun p : CertGateIn × ResRule =>
        if decide (p.2.leftIdx < p.1.idx) && decide (p.2.rightIdx < p.1.idx) then
          Interpolant.resolventGates (p.1.inst.shared + 4 * p.1.idx)
            (p.1.inst.shared + 4 * p.2.leftIdx + 3)
            (p.1.inst.shared + 4 * p.2.rightIdx + 3)
            (natToSplitVar p.2.pivot)
        else List.replicate 4 (.const false, []))
      (encProd encCertGateIn encResRule) (encList Boolean.encGate) := by
    have hcond : ComputableInPolyTime
        (fun p : CertGateIn × ResRule =>
          decide (p.2.leftIdx < p.1.idx) && decide (p.2.rightIdx < p.1.idx))
        (encProd encCertGateIn encResRule) encBool := by
      realize_ppt
    have hshBin : ComputableInPolyTime (fun p : CertGateIn × ResRule => p.1.inst.shared)
        (encProd encCertGateIn encResRule) encNat :=
      unary_to_binary.comp (by realize_ppt)
    have hkBin : ComputableInPolyTime (fun p : CertGateIn × ResRule => p.1.idx)
        (encProd encCertGateIn encResRule) encNat :=
      unary_to_binary.comp (by realize_ppt)
    have hbase : ComputableInPolyTime
        (fun p : CertGateIn × ResRule => p.1.inst.shared + 4 * p.1.idx)
        (encProd encCertGateIn encResRule) encNat :=
      binary_add' hshBin (binary_mul' (const 4) hkBin)
    have hw₁ : ComputableInPolyTime
        (fun p : CertGateIn × ResRule => p.1.inst.shared + 4 * p.2.leftIdx + 3)
        (encProd encCertGateIn encResRule) encNat :=
      binary_add' (binary_add' hshBin (binary_mul' (const 4) (by realize_ppt))) (const 3)
    have hw₂ : ComputableInPolyTime
        (fun p : CertGateIn × ResRule => p.1.inst.shared + 4 * p.2.rightIdx + 3)
        (encProd encCertGateIn encResRule) encNat :=
      binary_add' (binary_add' hshBin (binary_mul' (const 4) (by realize_ppt))) (const 3)
    have hv : ComputableInPolyTime (fun p : CertGateIn × ResRule => natToSplitVar p.2.pivot)
        (encProd encCertGateIn encResRule) encSplitVar :=
      computableInPolyTime_natToSplitVar.comp (by realize_ppt)
    exact hcond.ite (computableInPolyTime_resolventGates hbase hw₁ hw₂ hv) (const _)
  unfold certLineGates
  exact optionElimWithInput (by realize_ppt) hnone hsome

private theorem computableInPolyTime_certInterpolantCode :
    ComputableInPolyTime (fun p : SplitCNFInstance × ProofCert => certInterpolantCode p.1 p.2)
      (encProd encSplitCNF encProofCert) Boolean.encCode := by
  have hact : ComputableInPolyTime (fun p : SplitCNFInstance × ProofCert => (activeCert p.2).lines)
      (encProd encSplitCNF encProofCert) (encList encResLine) := by
    unfold activeCert
    realize_ppt
  have hstep : ComputableInPolyTime
      (fun q : (SplitCNFInstance × ProofCert) × (ResLine × ℕ) =>
        let ⟨⟨inst, _⟩, ⟨entry, idx⟩⟩ := q
        certLineGates inst.shared inst.left entry idx)
      (encProd (encProd encSplitCNF encProofCert) (encProd encResLine encUnary))
      (encList Boolean.encGate) := by
    refine computableInPolyTime_certLineGates.comp
      (g := fun q : (SplitCNFInstance × ProofCert) × (ResLine × ℕ) =>
        let ⟨⟨inst, _⟩, ⟨entry, idx⟩⟩ := q
        ⟨inst, entry, idx⟩) ?_
    exact encCertGateIn_mk_polyTime
      ((fst encSplitCNF encProofCert).comp (fst _ _))
      ((fst encResLine encUnary).comp (snd _ _))
      ((snd encResLine encUnary).comp (snd _ _))
  have hgates : ComputableInPolyTime
      (fun p : SplitCNFInstance × ProofCert =>
        ((activeCert p.2).lines.zipIdx.flatMap fun r => certLineGates p.1.shared p.1.left r.1 r.2))
      (encProd encSplitCNF encProofCert) (encList Boolean.encGate) :=
    flatMapWithInput ((zipIdx encResLine).comp hact) hstep
  have houtUnary : ComputableInPolyTime
      (fun p : SplitCNFInstance × ProofCert =>
        Interpolant.outputWire p.1.shared ((activeCert p.2).lines.map ResLine.clause))
      (encProd encSplitCNF encProofCert) encUnary := by
    unfold Interpolant.outputWire Interpolant.outputWireOf
    realize_ppt
  have hout : ComputableInPolyTime
      (fun p : SplitCNFInstance × ProofCert =>
        [Interpolant.outputWire p.1.shared ((activeCert p.2).lines.map ResLine.clause)])
      (encProd encSplitCNF encProofCert) (encList encNat) :=
    cons' (unary_to_binary.comp houtUnary) (const [])
  exact hgates.prod hout

private theorem length_certLineGates (n : ℕ) (A : CNF (ℕ ⊕ ℕ)) (entry : ResLine) (k : ℕ) :
    (certLineGates n A entry k).length = 4 := by
  unfold certLineGates
  cases entry.rule with
  | none =>
    simp only [Option.elim_none]
    split_ifs <;> rfl
  | some r =>
    simp only [Option.elim_some]
    split_ifs <;> simp [Interpolant.length_resolventGates]

private theorem isCodeFrom_replicate_const4 (b : Bool) (n m : ℕ) :
    Program.IsCodeFrom Boolean.signature n m (List.replicate 4 (Boolean.Op.const b, [])) :=
  ⟨⟨rfl, by simp⟩, ⟨rfl, by simp⟩, ⟨rfl, by simp⟩, ⟨rfl, by simp⟩, trivial⟩

private theorem isCodeFrom_resolventGates4 {n m w₁ w₂ : ℕ} {v : ℕ ⊕ (ℕ ⊕ ℕ)}
    (h₁ : w₁ < n + m) (h₂ : w₂ < n + m) (hv : ∀ i, v = .inl i → i < n) :
    Program.IsCodeFrom Boolean.signature n m (Interpolant.resolventGates (n + m) w₁ w₂ v) := by
  rcases v with i | _ | _
  · have hi := hv i rfl
    refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, trivial⟩ <;> (simp; omega)
  all_goals exact ⟨⟨rfl, by simp⟩, ⟨rfl, by simp⟩, ⟨rfl, by simp⟩, ⟨rfl, by simp; omega⟩, trivial⟩

private def certWireValue (n : ℕ) (G : List (Boolean.Op × List ℕ)) (w : ℕ) (a : ℕ → Bool) : Bool :=
  (evalCode Boolean.interpretation false (List.ofFn fun i : Fin n => a i) G).getD w false

private theorem certWireValue_append_of_lt {n : ℕ} {G G' : List (Boolean.Op × List ℕ)} {w : ℕ}
    (hw : w < n + G.length) (a : ℕ → Bool) :
    certWireValue n (G ++ G') w a = certWireValue n G w a := by
  unfold certWireValue
  rw [evalCode_append]
  obtain ⟨t, ht⟩ :=
    prefix_evalCode Boolean.interpretation false
      (evalCode Boolean.interpretation false (List.ofFn fun i : Fin n => a i) G) G'
  rw [← ht, List.getD_append _ _ _ _ (by simpa using hw)]

private theorem certWireValue_input {n : ℕ} {G : List (Boolean.Op × List ℕ)} {i : ℕ}
    (hi : i < n) (a : ℕ → Bool) : certWireValue n G i a = a i := by
  unfold certWireValue
  obtain ⟨t, ht⟩ :=
    prefix_evalCode Boolean.interpretation false (List.ofFn fun i : Fin n => a i) G
  rw [← ht, List.getD_append _ _ _ _ (by simpa using hi)]
  simp [hi]

private theorem certWireValue_block {n : ℕ} {G blk : List (Boolean.Op × List ℕ)}
    (hcode : Program.IsCodeFrom Boolean.signature n 0 (G ++ blk)) {j : ℕ} {op : Boolean.Op}
    {args : List ℕ} (hg : blk[j]? = some (op, args)) (a : ℕ → Bool) :
    certWireValue n (G ++ blk) (n + G.length + j) a =
      Boolean.interpretation op fun k =>
        args[k.val]?.elim false fun v => certWireValue n (G ++ blk) v a := by
  have hg' : (G ++ blk)[G.length + j]? = some (op, args) := by
    rw [List.getElem?_append_right (by omega)]
    simpa using hg
  have h := getD_evalCode Boolean.interpretation false (List.ofFn fun i : Fin n => a i)
    (by simpa using hcode) hg'
  unfold certWireValue
  rw [Nat.add_assoc]
  simpa only [List.length_ofFn] using h

private theorem certWireValue_block_two (j : ℕ) (op : Boolean.Op) {n : ℕ}
    {G blk : List (Boolean.Op × List ℕ)} {w₁ w₂ : ℕ}
    (hcode : Program.IsCodeFrom Boolean.signature n 0 (G ++ blk))
    (hg : blk[j]? = some (op, [w₁, w₂])) (hw₁ : w₁ < n + G.length) (hw₂ : w₂ < n + G.length)
    (a : ℕ → Bool) :
    certWireValue n (G ++ blk) (n + G.length + j) a =
      Boolean.interpretation op fun k =>
        [certWireValue n G w₁ a, certWireValue n G w₂ a][k.val]?.getD false := by
  rw [certWireValue_block hcode hg a]
  congr 1; funext k
  match k.val with
  | 0 => exact certWireValue_append_of_lt hw₁ a
  | 1 => exact certWireValue_append_of_lt hw₂ a
  | _ + 2 => rfl

private theorem wireValue_replicate_const4 (b : Bool) {n : ℕ}
    {G : List (Boolean.Op × List ℕ)}
    (hcode : Program.IsCodeFrom Boolean.signature n 0
      (G ++ List.replicate 4 (Boolean.Op.const b, []))) :
    certWireValue n (G ++ List.replicate 4 (Boolean.Op.const b, [])) (n + G.length + 3) =
      fun _ => b := by
  funext a
  exact certWireValue_block hcode (j := 3) (op := .const b) (args := []) rfl a

private theorem isInterpolantAt_resolventGates4 {n : ℕ} {A B : CNF (ℕ ⊕ ℕ)}
    {G : List (Boolean.Op × List ℕ)} {w₁ w₂ : ℕ} {c₁ c₂ : Clause (ℕ ⊕ (ℕ ⊕ ℕ))}
    {v : ℕ ⊕ (ℕ ⊕ ℕ)} (hw₁ : w₁ < n + G.length) (hw₂ : w₂ < n + G.length)
    (hv : ∀ i, v = .inl i → i < n)
    (hcode : Program.IsCodeFrom Boolean.signature n 0
      (G ++ Interpolant.resolventGates (n + G.length) w₁ w₂ v))
    (hg₁ : A.IsInterpolantAt B c₁ (certWireValue n G w₁))
    (hg₂ : A.IsInterpolantAt B c₂ (certWireValue n G w₂)) :
    A.IsInterpolantAt B (c₁.resolvent c₂ v)
      (certWireValue n (G ++ Interpolant.resolventGates (n + G.length) w₁ w₂ v)
        (n + G.length + 3)) := by
  rcases v with i | j | k
  · have hi := hv i rfl
    convert hg₁.resolvent_inl i hg₂ using 1
    funext a
    have e₀ := certWireValue_block hcode (j := 0) (op := .not) (args := [i]) rfl a
    have e₁ := certWireValue_block hcode (j := 1) (op := .and) (args := [n + G.length, w₁]) rfl a
    have e₂ := certWireValue_block hcode (j := 2) (op := .and) (args := [i, w₂]) rfl a
    have e₃ := certWireValue_block hcode (j := 3) (op := .or)
      (args := [n + G.length + 1, n + G.length + 2]) rfl a
    simp only [Nat.add_zero] at e₀
    rw [e₃]
    simp only [Boolean.interpretation, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.elim, Fin.isValue, Fin.val_zero, Fin.val_one] at e₀ e₁ e₂ e₃ ⊢
    rw [e₁, e₂, e₀, certWireValue_input hi, certWireValue_append_of_lt hw₁,
      certWireValue_append_of_lt hw₂]
  · convert hg₁.resolvent_inr_inl j hg₂ using 1
    exact funext (certWireValue_block_two 3 .or hcode rfl hw₁ hw₂)
  · convert hg₁.resolvent_inr_inr k hg₂ using 1
    exact funext (certWireValue_block_two 3 .and hcode rfl hw₁ hw₂)

private theorem ofCode_certInterpolantCode {I : SplitCNFInstance} {cert : ProofCert}
    (hsb : I.SharedBounded) (hck : checkCert cert = true) (hform : cert.formula = I.toCNF) :
    ∃ C : Circuit Boolean.signature I.shared 1,
      Circuit.ofCode I.shared 1
        (cert.lines.zipIdx.flatMap fun p => certLineGates I.shared I.left p.1 p.2,
          [Interpolant.outputWire I.shared (cert.lines.map ResLine.clause)]) = some C ∧
      I.left.IsInterpolant I.right fun a => C.eval Boolean.interpretation (fun i => a i) 0 := by
  have hid : I.toCNF.relabel natToSplitVar = I.left.appendShared I.right := by
    simp only [SplitCNFInstance.toCNF, CNF.relabel, List.map_map]
    refine (List.map_congr_left fun c _ => ?_).trans (List.map_id _)
    simp only [Function.comp_apply, Clause.relabel, List.map_map]
    refine (List.map_congr_left fun l _ => ?_).trans (List.map_id _)
    rcases l with ⟨v, b⟩
    simp only [Function.comp_apply, Prod.map, id_eq, natToSplitVar_splitVarToNat]
  simp only [checkCert, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hck
  obtain ⟨hall, entry₀, hentry₀, hempty₀⟩ := hck
  rw [hform] at hall
  obtain ⟨raw, hraw_len, hraw_pf, hraw_spec⟩ :=
    exists_rawClauses_prefix hall cert.lines.length le_rfl
  have hshared_lt : ∀ k (hk : k < cert.lines.length), ∀ i b,
      (.inl i, b) ∈ (raw[k]'(by omega)).relabel natToSplitVar → i < I.shared := by
    intro k hk i b hl
    have hrel_pf : (I.left.appendShared I.right).IsProof
        (raw.reverse.map (Clause.relabel natToSplitVar)) :=
      hid ▸ hraw_pf.relabel natToSplitVar_injective
    exact hrel_pf.shared_lt hsb.1 hsb.2 _
      (List.mem_map_of_mem (List.mem_reverse.2 (List.getElem_mem (by omega)))) i b hl
  let Gprefix (m : ℕ) :=
    (cert.lines.take m).zipIdx.flatMap fun p => certLineGates I.shared I.left p.1 p.2
  have hprefix : ∀ m (hm : m ≤ cert.lines.length),
      (Gprefix m).length = 4 * m ∧
      Program.IsCodeFrom Boolean.signature I.shared 0 (Gprefix m) ∧
      ∀ k (hk : k < m),
        I.left.IsInterpolantAt I.right ((raw[k]'(by omega)).relabel natToSplitVar)
          (certWireValue I.shared (Gprefix m) (I.shared + 4 * k + 3)) := by
    intro m hm
    induction m with
    | zero => exact ⟨rfl, trivial, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    | succ m ih =>
      have hmlt : m < cert.lines.length := Nat.lt_of_succ_le hm
      obtain ⟨hGlen, hGcode, hGinv⟩ := ih (Nat.le_of_lt hmlt)
      have hGstep : Gprefix (m + 1) =
          Gprefix m ++ certLineGates I.shared I.left cert.lines[m] m := by
        dsimp only [Gprefix]
        rw [List.take_succ_eq_append_getElem hmlt, List.zipIdx_append, List.flatMap_append]
        simp [List.length_take_of_le (Nat.le_of_lt hmlt)]
      have hlen' : (Gprefix (m + 1)).length = 4 * (m + 1) := by
        rw [hGstep, List.length_append, hGlen, length_certLineGates]; omega
      have hblk_code : Program.IsCodeFrom Boolean.signature I.shared (Gprefix m).length
          (certLineGates I.shared I.left cert.lines[m] m) := by
        rw [hGlen]
        have hspec_m := (hraw_spec m hmlt).2
        unfold certLineGates
        cases hrule : cert.lines[m].rule with
        | none =>
          simp only [Option.elim_none]
          split_ifs <;> exact isCodeFrom_replicate_const4 _ _ _
        | some r =>
          rw [hrule] at hspec_m
          obtain ⟨h₁, h₂, hp₁, -, -⟩ := hspec_m
          simp only [Option.elim_some, h₁, h₂, decide_true, Bool.and_self, ↓reduceIte]
          refine isCodeFrom_resolventGates4 (by omega) (by omega) fun i hi => ?_
          exact hshared_lt r.leftIdx (h₁.trans hmlt) i true
            (hi ▸ List.mem_map.2 ⟨(r.pivot, true), hp₁, rfl⟩)
      have hcode' : Program.IsCodeFrom Boolean.signature I.shared 0 (Gprefix (m + 1)) := by
        rw [hGstep, Program.isCodeFrom_append, Nat.zero_add]
        exact ⟨hGcode, hblk_code⟩
      refine ⟨hlen', hcode', fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | hk_eq
      · have hval : certWireValue I.shared (Gprefix (m + 1)) (I.shared + 4 * k + 3) =
            certWireValue I.shared (Gprefix m) (I.shared + 4 * k + 3) := funext fun a => by
          rw [hGstep]
          exact certWireValue_append_of_lt (by omega) a
        rw [hval]
        exact hGinv k hlt
      · subst hk_eq
        have hspec_m := (hraw_spec k hmlt).2
        rw [hGstep, show I.shared + 4 * k + 3 = I.shared + (Gprefix k).length + 3 by omega]
        cases hrule : cert.lines[k].rule with
        | none =>
          rw [hrule] at hspec_m
          obtain ⟨hraw_eq, hmem_toCNF⟩ := hspec_m
          have hmem_app : cert.lines[k].clause.relabel natToSplitVar ∈
              I.left.appendShared I.right := by
            rw [← hid]
            exact List.mem_map_of_mem hmem_toCNF
          have hgates_eq : certLineGates I.shared I.left cert.lines[k] k =
              if decide (cert.lines[k].clause.relabel natToSplitVar ∈
                I.left.relabel (Sum.map id Sum.inl)) then
                List.replicate 4 (.const false, [])
              else List.replicate 4 (.const true, []) := by
            simp only [certLineGates, hrule, Option.elim_none]
          rw [hGstep, hgates_eq] at hcode'
          rw [hgates_eq, hraw_eq]
          by_cases hcA :
              cert.lines[k].clause.relabel natToSplitVar ∈ I.left.relabel (Sum.map id Sum.inl)
          · simp only [hcA, decide_true, ↓reduceIte] at hcode' ⊢
            rw [wireValue_replicate_const4 false hcode']
            obtain ⟨d, hd, hdeq⟩ := List.mem_map.1 hcA
            exact hdeq ▸ CNF.isInterpolantAt_relabel_inl hd
          · simp only [hcA, decide_false, Bool.false_eq_true, ↓reduceIte] at hcode' ⊢
            rw [wireValue_replicate_const4 true hcode']
            have hcB : cert.lines[k].clause.relabel natToSplitVar ∈
                I.right.relabel (Sum.map id Sum.inr) :=
              (List.mem_append.1 hmem_app).resolve_left hcA
            obtain ⟨d, hd, hdeq⟩ := List.mem_map.1 hcB
            exact hdeq ▸ CNF.isInterpolantAt_relabel_inr hd
        | some r =>
          rw [hrule] at hspec_m
          obtain ⟨h₁, h₂, hp₁, -, hraw_eq⟩ := hspec_m
          have hgates_eq : certLineGates I.shared I.left cert.lines[k] k =
              Interpolant.resolventGates (I.shared + (Gprefix k).length)
                (I.shared + 4 * r.leftIdx + 3) (I.shared + 4 * r.rightIdx + 3)
                (natToSplitVar r.pivot) := by
            simp only [certLineGates, hrule, Option.elim_some, h₁, h₂, decide_true, Bool.and_self,
              ↓reduceIte, hGlen]
          rw [hGstep, hgates_eq] at hcode'
          rw [hgates_eq, hraw_eq, Clause.relabel_resolvent natToSplitVar_injective]
          exact isInterpolantAt_resolventGates4 (by omega) (by omega)
            (fun i hi => hshared_lt r.leftIdx (h₁.trans hmlt) i true
              (hi ▸ List.mem_map.2 ⟨(r.pivot, true), hp₁, rfl⟩))
            hcode' (hGinv r.leftIdx h₁) (hGinv r.rightIdx h₂)
  obtain ⟨hGlen, hGcode, hGinv⟩ := hprefix cert.lines.length le_rfl
  have hGfull : Gprefix cert.lines.length =
      cert.lines.zipIdx.flatMap fun p => certLineGates I.shared I.left p.1 p.2 := by
    simp [Gprefix]
  rw [hGfull] at hGlen hGcode hGinv
  set k := ((cert.lines.map ResLine.clause).map List.isEmpty).idxOf true with hk_def
  have hk_lt : k < cert.lines.length := by
    have hmem_true : true ∈ (cert.lines.map ResLine.clause).map List.isEmpty :=
      List.mem_map.2 ⟨entry₀.clause, List.mem_map_of_mem hentry₀, hempty₀⟩
    simpa only [List.length_map] using List.idxOf_lt_length_of_mem hmem_true
  have hck_empty : cert.lines[k].clause = [] := List.isEmpty_iff.1 <| by
    have hget := List.getElem_idxOf
      (xs := (cert.lines.map ResLine.clause).map List.isEmpty) (x := true)
      (by simpa only [List.length_map] using hk_lt)
    simpa only [List.getElem_map, ← hk_def] using hget
  have hrawk_empty : raw[k]'(by omega) = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
    have hl' := ((hraw_spec k hk_lt).1 l).1 hl
    rw [hck_empty] at hl'
    exact List.not_mem_nil hl'
  set code := (cert.lines.zipIdx.flatMap fun p => certLineGates I.shared I.left p.1 p.2,
    [Interpolant.outputWire I.shared (cert.lines.map ResLine.clause)])
  have hsome :
      (Circuit.ofCode I.shared 1 code : Option (Circuit Boolean.signature I.shared 1)).isSome := by
    rw [Circuit.isSome_ofCode_iff]
    refine ⟨hGcode, rfl, ?_⟩
    simp only [code, Interpolant.outputWire, Interpolant.outputWireOf, List.mem_singleton,
      forall_eq, hGlen, ← hk_def]
    omega
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.1 hsome
  have hCcode := Circuit.code_of_ofCode_eq_some hC
  refine ⟨C, hC, ?_⟩
  have hout : (C.outputs 0).toNat = I.shared + 4 * k + 3 := by
    have := congrArg Prod.snd hCcode
    simp only [Circuit.code, code, Interpolant.outputWire, Interpolant.outputWireOf,
      List.ofFn_succ, List.ofFn_zero, ← hk_def] at this
    exact (List.cons.inj this).1
  have hinv := hGinv k hk_lt
  rw [hrawk_empty, show Clause.relabel natToSplitVar ([] : Clause ℕ) = [] from rfl] at hinv
  convert hinv.isInterpolant using 2 with a
  rw [Circuit.eval_eq_getD C Boolean.interpretation false, hout, hCcode]
  dsimp only [code]
  rfl

/-- **Unconditional polynomial-time interpolation for `Resolution.proofSystem`**
[Krajicek1997], [Pudlak1997]: `Resolution.proofSystem` extracts De Morgan interpolant circuits
directly from deduplicated `ProofCert`s in polynomial time (four gates per line). -/
theorem proofSystem_hasPolyTimeInterpolation : proofSystem.HasPolyTimeInterpolation := by
  let extract : SplitCNFInstance × List Bool → List (Boolean.Op × List ℕ) × List ℕ := fun p =>
    certInterpolantCode p.1 (proofCertDecoder.decode p.2)
  have hextract : ComputableInPolyTime extract (encProd encSplitCNF encBits) Boolean.encCode :=
    computableInPolyTime_certInterpolantCode.comp
      ((fst encSplitCNF encBits).prod (proofCertDecoder.computableInPolyTime.comp (snd _ _)))
  refine ⟨extract, hextract, fun I π hsb hπ => ?_⟩
  rw [proofSystem_apply] at hπ
  set cert := proofCertDecoder.decode π
  have hact_ck : checkCert (activeCert cert) = true := by
    unfold activeCert
    split_ifs with h
    · exact h
    · decide
  have hact_form : (activeCert cert).formula = I.toCNF := by
    unfold activeCert
    unfold evalCert at hπ
    split_ifs at hπ ⊢ <;> exact hπ
  exact ofCode_certInterpolantCode hsb hact_ck hact_form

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
    have hnil' : [] ∈ ls' := List.sublist_nil.1 hsub₀ ▸ hc₀
    have hlen' : ls'.length ≤ ls.length := by
      have := hF.length_eq
      have := hks.length_le
      omega
    obtain ⟨π', hπ'_eq, hπ'_len⟩ :=
      exists_proof_of_refutableInSize ⟨ls', hproof', hnil', hlen'⟩
    refine ⟨π', ?_, ?_⟩
    · rw [hπ'_eq, proofSystem_apply, evalCert, ← hcert]
      simp only [hck, ↓reduceIte]
    · set M := (encProofCert cert).length
      have hM_le : M ≤ qDec.eval π.length := hqDec π
      have hform_le : (encCNF (cert.formula.restrictBy ρ)).length ≤ M := by
        have hcert_f : (encCNF cert.formula).length ≤ M := by
          dsimp only [M]; enc_len [encProofCert_apply]
        have hflt : (encCNF (cert.formula.restrictBy ρ)).length ≤ (encCNF cert.formula).length := by
          unfold CNF.restrictBy encCNF
          exact (length_encList_map_le _ _ fun _ _ =>
            length_encList_sublist _ List.filter_sublist).trans
            (length_encList_sublist _ List.filter_sublist)
        exact hflt.trans hcert_f
      have hls_M : ls.length ≤ M := by
        have hlines_M : (encList encResLine cert.lines).length ≤ M := by
          dsimp only [M]; enc_len [encProofCert_apply]
        exact (hlen_ls ▸ SizedListEncoding.length_le (encA := encResLine)
          (encL := encList encResLine) cert.lines).trans hlines_M
      have hsize_le : ls.length.size ≤ M :=
        (Nat.size_le.2 Nat.lt_two_pow_self).trans hls_M
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      nlinarith
  · refine ⟨π, ?_, ?_⟩
    · simp only [proofSystem_apply, evalCert, ← hcert, hck, CNF.restrictBy]
      rfl
    · simp only [Polynomial.eval_add, Polynomial.eval_X]
      omega

end Cslib.Logic.PL.Resolution
