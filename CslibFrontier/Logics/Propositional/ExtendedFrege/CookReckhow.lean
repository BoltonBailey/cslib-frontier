/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.ProofSystem
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Logics.Propositional.CNF.Encoding
public import CslibFrontier.Logics.Propositional.ExtendedFrege.Conjectures
public import CslibFrontier.Logics.Propositional.PropositionEncoding
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Problems.SAT.Units
import CslibFrontier.Computability.Complexity.ProofSystem.Optimal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime

/-!
# Frege and Extended Frege as Cook–Reckhow proof systems

Following Cook and Reckhow [CookReckhow1979] and Krajíček [Krajicek2019], this module packages the
Hilbert-style Frege calculus (`Cslib.Logic.PL.Frege.IsProof`) and Extended Frege calculus
(`Cslib.Logic.PL.EF.IsProof`) over `ℕ`-indexed atoms as concrete Cook–Reckhow proof systems
`ProofSystem encCNF UNSAT` (`Cslib.Logic.PL.Frege.proofSystem`, `Cslib.Logic.PL.EF.proofSystem`).

## Certificate verification and atom compaction

1. **Refutation certificates** (`Cslib.Logic.PL.RefutationCertificate`,
   `Cslib.Logic.PL.encRefutationCertificate`, `Cslib.Logic.PL.refutationCertificateDecoder`): a
   certificate pairs `formula : CNF ℕ` with `lines : List (Proposition ℕ)`, encoded via
   `encProposition` (`CslibFrontier.Logics.Propositional.PropositionEncoding`).
   Polynomial-time Boolean checkers (`checkFrege`, `checkEF`) decide
   `Frege.IsProof (formula.map Clause.toFormula) lines ∧ ⊥ ∈ lines` and
   `EF.IsProof (formula.map Clause.toFormula) ⊥ lines ∧ ⊥ ∈ lines` directly on the decoded
   certificate, outputting `formula` when valid and the fixed unsatisfiable CNF `[[]]` otherwise.
2. **Atom compaction**: any `Frege` or `EF` refutation `L` of `φ.map Clause.toFormula` with
   `Frege.proofSize L ≤ S` has at most `S` atom occurrences outside `φ.vars`. Injectively renaming
   non-`φ` atoms above `maxVar(φ)` preserves `Frege.IsProof`, `EF.IsProof`, `⊥ ∈ L`, and
   `Frege.proofSize` while bounding every atom's binary encoding length by
   `(encCNF φ).length + Frege.proofSize L + 1`. Consequently, Cook–Reckhow polynomial boundedness of
   `Frege.proofSystem` and `EF.proofSystem` is equivalent to `Frege.SymbolPolynomiallyBounded` and
   `EF.PolynomiallyBounded`.

## Main definitions

* `Cslib.Logic.PL.RefutationCertificate`, `Cslib.Logic.PL.encRefutationCertificate`,
  `Cslib.Logic.PL.refutationCertificateDecoder`: certificate record, `enc_structure` encoding, and
  total decoder.
* `Cslib.Logic.PL.checkFrege`, `Cslib.Logic.PL.checkEF`: polynomial-time Boolean checkers for
  Frege and Extended Frege refutation certificates.
* `Cslib.Logic.PL.Frege.proofSystem`, `Cslib.Logic.PL.EF.proofSystem`: Frege and Extended Frege as
  `ProofSystem encCNF UNSAT` [CookReckhow1979].
* `Cslib.Logic.PL.FregeNotSimulatesExtendedFrege`,
  `Cslib.Logic.PL.FregeNotPSimulatesExtendedFrege`: the conjectures that Frege does not simulate
  (or p-simulate) Extended Frege [CookReckhow1979], [Krajicek2019].

## Main results

* `Cslib.Logic.PL.EF.proofSystem_psimulates_frege`: `EF.proofSystem` p-simulates
  `Frege.proofSystem`.
* `Cslib.Logic.PL.Frege.proofSystem_polynomiallyBounded_iff`,
  `Cslib.Logic.PL.EF.proofSystem_polynomiallyBounded_iff`: equivalence between Cook–Reckhow
  polynomial bit-length boundedness and polynomial symbol-size boundedness.
* `Cslib.Logic.PL.FregeNotSimulatesExtendedFrege.frege_superpolynomialSymbolLowerBound`:
  separating Frege from Extended Frege implies superpolynomial Frege symbol-size lower bounds.

## References

* [S. A. Cook, R. A. Reckhow, *The relative efficiency of propositional proof
  systems*][CookReckhow1979]
* [J. Krajíček, *The Cook-Reckhow definition*][Krajicek2019]
-/

public section

namespace Cslib.Logic.PL

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Polynomial-time `Clause.toFormula` translation -/

private theorem imps_bot_eq_foldl_reverse (Δ : List (Proposition ℕ)) :
    Frege.Formula.imps Δ ⊥ =
      Δ.reverse.foldl (fun acc δ => Proposition.imp δ acc) Proposition.falsum := by
  induction Δ with
  | nil => rfl
  | cons δ rest ih =>
    rw [Frege.Formula.imps_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ← ih]

private theorem computableInPolyTime_imps_bot :
    ComputableInPolyTime (fun Δ : List (Proposition ℕ) => Frege.Formula.imps Δ ⊥)
      (encList encProposition) encProposition := by
  rw [funext imps_bot_eq_foldl_reverse]
  have hrev := listReverse encProposition
  refine foldlWithInput_of_bounded_growth (encIn := encList encProposition)
    (encA := encProposition) (encL := encList encProposition) (encB := encProposition)
    (list := List.reverse) (init := fun _ => Proposition.falsum)
    (step := fun _ acc δ => Proposition.imp δ acc)
    (const Proposition.falsum) ⟨hrev, by polytime, inferInstance, inferInstance⟩
    (growth := fun Δ => (encList encProposition Δ.reverse).length + 7)
    ⟨by have := hrev.polyBounded_length; growth_poly,
      fun Δ acc δ hδ => by
        have hmem := length_le_encList_of_mem encProposition hδ
        rw [length_encProposition_imp]
        omega⟩

@[fun_prop]
private theorem computableInPolyTime_negFormula :
    ComputableInPolyTime (Literal.negFormula (V := ℕ)) (encProd encNat encBool) encProposition := by
  unfold Literal.negFormula Proposition.neg Frege.Formula.var
  fun_prop

/-- Translating a `Clause ℕ` to its `Proposition ℕ` implication formula is polynomial-time. -/
@[fun_prop]
theorem Clause.computableInPolyTime_toFormula :
    ComputableInPolyTime (Clause.toFormula (V := ℕ)) (encClause encNat) encProposition :=
  computableInPolyTime_imps_bot.comp
    ((ComputableInPolyTime.map computableInPolyTime_negFormula).comp
      (ComputableInPolyTime.dedup (encA := encProd encNat encBool) id'))

/-! ### Polynomial-time verification of `Frege.IsProof` and `EF.IsProof` -/

/-- A candidate refutation certificate: a `CNF ℕ` formula together with a list of propositional
derivation lines (listed from conclusion to premises, matching `Frege.IsProof` and
`EF.IsProof`). -/
@[ext]
structure RefutationCertificate where
  /-- The CNF formula being refuted. -/
  formula : CNF ℕ
  /-- The derivation lines, ordered from last line to first. -/
  lines : List (Proposition ℕ)
  deriving DecidableEq

/-- Framed `encCNF` followed by `encList encProposition`, encoding `RefutationCertificate`. -/
enc_structure encRefutationCertificate : RefutationCertificate where
  formula : encCNF,
  lines : (encList encProposition)

attribute [fun_prop] encRefutationCertificate_formula_polyTime
  encRefutationCertificate_lines_polyTime encRefutationCertificate_mk_polyTime

/-- Total polynomial-time decoder for `encRefutationCertificate`. -/
def refutationCertificateDecoder : Decoder encRefutationCertificate :=
  (Decoder.pair cnfDecoder (Decoder.list propositionDecoder)).map
    (fun p => ⟨p.1, p.2⟩) (fun c => (c.formula, c.lines))
    (fun ⟨_, _⟩ => rfl) (fun _ => rfl)

private def isAxiomBool (χ : Proposition ℕ) : Bool :=
  let aK := χ.leftSub
  let r := χ.rightSub
  let bK := r.leftSub
  let aS := aK.leftSub
  let bAnd := aK.rightSub
  let bS := bAnd.leftSub
  let cS := bAnd.rightSub
  let bOrL := r.rightSub
  let bOrElim := bK.leftSub
  decide (χ = .imp aK (.imp bK aK)) ||
    decide (χ = .imp (.imp aS (.imp bS cS)) (.imp (.imp aS bS) (.imp aS cS))) ||
    decide (χ = .imp (Proposition.neg (Proposition.neg r)) r) ||
    decide (χ = .imp (.and aS bAnd) aS) ||
    decide (χ = .imp (.and aS bAnd) bAnd) ||
    decide (χ = .imp aK (.imp bK (.and aK bK))) ||
    decide (χ = .imp aK (.or aK bOrL)) ||
    decide (χ = .imp aK (.or bK aK)) ||
    decide (χ = .imp (.imp aS bAnd) (.imp (.imp bOrElim bAnd) (.imp (.or aS bOrElim) bAnd)))

private theorem isAxiomBool_eq_true_iff {χ : Proposition ℕ} :
    isAxiomBool χ = true ↔ Frege.IsAxiom χ := by
  simp only [isAxiomBool, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> rw [h]
    · exact .k _ _
    · exact .s _ _ _
    · exact .dne _
    · exact .andElimL _ _
    · exact .andElimR _ _
    · exact .andIntro _ _
    · exact .orIntroL _ _
    · exact .orIntroR _ _
    · exact .orElim _ _ _
  · intro h
    cases h with
    | k φ ψ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl)))))))
    | s φ ψ ξ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))))
    | dne φ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))))
    | andElimL φ ψ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
    | andElimR φ ψ => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
    | andIntro φ ψ => exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
    | orIntroL φ ψ => exact Or.inl (Or.inl (Or.inr rfl))
    | orIntroR φ ψ => exact Or.inl (Or.inr rfl)
    | orElim φ ψ ξ => exact Or.inr rfl

@[fun_prop]
private theorem computableInPolyTime_isAxiomBool :
    ComputableInPolyTime isAxiomBool encProposition encBool := by
  unfold isAxiomBool Proposition.neg
  fun_prop

private def isFregeStepBool (φ : CNF ℕ) (earlier : List (Proposition ℕ))
    (χ : Proposition ℕ) : Bool :=
  φ.any (fun c => decide (χ = c.toFormula)) ||
    isAxiomBool χ ||
    earlier.any (fun α => decide (Proposition.imp α χ ∈ earlier))

private def isExtStepBool (φ : CNF ℕ) (earlier : List (Proposition ℕ))
    (χ : Proposition ℕ) : Bool :=
  let v := χ.leftSub.leftSub.atomVal
  let rhs := χ.leftSub.rightSub
  decide (χ = Frege.Formula.iff (.atom v) rhs) &&
    decide (v ∉ rhs.atoms) &&
    decide (v ∉ φ.vars) &&
    earlier.all (fun ξ => decide (v ∉ ξ.atoms))

private def isEFStepBool (φ : CNF ℕ) (earlier : List (Proposition ℕ))
    (χ : Proposition ℕ) : Bool :=
  isFregeStepBool φ earlier χ || isExtStepBool φ earlier χ

private theorem isFregeStepBool_eq_true_iff {φ : CNF ℕ} {earlier : List (Proposition ℕ)}
    {χ : Proposition ℕ} :
    isFregeStepBool φ earlier χ = true ↔
      χ ∈ φ.map Clause.toFormula ∨ Frege.IsAxiom χ ∨
        ∃ α ∈ earlier, Proposition.imp α χ ∈ earlier := by
  simp only [isFregeStepBool, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq,
    isAxiomBool_eq_true_iff, List.mem_map, eq_comm (a := χ), or_assoc]

private theorem isExtStepBool_eq_true_iff {φ : CNF ℕ} {earlier : List (Proposition ℕ)}
    {χ : Proposition ℕ} :
    isExtStepBool φ earlier χ = true ↔
      ∃ (v : ℕ) (rhs : Proposition ℕ),
        χ = Frege.Formula.iff (.atom v) rhs ∧
        v ∉ rhs.atoms ∧
        (∀ γ ∈ φ.map Clause.toFormula, v ∉ γ.atoms) ∧
        (∀ ξ ∈ earlier, v ∉ ξ.atoms) := by
  simp only [isExtStepBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨hχ, hvrhs⟩, hvφ⟩, hvL⟩
    refine ⟨χ.leftSub.leftSub.atomVal, χ.leftSub.rightSub, hχ, hvrhs,
      fun γ hγ hvγ => hvφ (CNF.exists_mem_atoms_map_toFormula.1 ⟨γ, hγ, hvγ⟩), hvL⟩
  · rintro ⟨v, rhs, rfl, hvrhs, hvΓ, hvL⟩
    have hv : (Frege.Formula.iff (.atom v) rhs).leftSub.leftSub.atomVal = v := rfl
    have hrhs : (Frege.Formula.iff (.atom v) rhs).leftSub.rightSub = rhs := rfl
    rw [hv, hrhs]
    refine ⟨⟨⟨rfl, hvrhs⟩, fun hvφ => ?_⟩, hvL⟩
    obtain ⟨γ, hγ, hvγ⟩ := CNF.exists_mem_atoms_map_toFormula.2 hvφ
    exact hvΓ γ hγ hvγ

private def checkLinesRec (step : List (Proposition ℕ) → Proposition ℕ → Bool) :
    List (Proposition ℕ) → Bool
  | [] => true
  | χ :: rest => step rest χ && checkLinesRec step rest

private theorem all_zipIdx_eq_checkLinesRec
    (step : List (Proposition ℕ) → Proposition ℕ → Bool) :
    ∀ (lines full : List (Proposition ℕ)) (k : ℕ), full.drop k = lines →
      (lines.zipIdx k).all (fun p => step (full.drop (p.2 + 1)) p.1) =
        checkLinesRec step lines
  | [], _, _, _ => rfl
  | χ :: rest, full, k, hdrop => by
    have hnext : full.drop (k + 1) = rest := by
      rw [List.drop_add_one_eq_tail_drop, hdrop]
      rfl
    simp only [List.zipIdx_cons, List.all_cons, checkLinesRec, hnext,
      all_zipIdx_eq_checkLinesRec step rest full (k + 1) hnext]

private theorem checkLinesRec_frege_iff (φ : CNF ℕ) (L : List (Proposition ℕ)) :
    checkLinesRec (isFregeStepBool φ) L = true ↔
      Frege.IsProof (φ.map Clause.toFormula) L := by
  induction L with
  | nil => simp only [checkLinesRec, true_iff]; exact .nil
  | cons χ rest ih =>
    simp only [checkLinesRec, Bool.and_eq_true, isFregeStepBool_eq_true_iff, ih]
    constructor
    · rintro ⟨hstep, hrest⟩
      rcases hstep with hhyp | hax | ⟨α, hα, himp⟩
      · exact hrest.hyp hhyp
      · exact hrest.ax hax
      · exact hrest.mp hα himp
    · intro h
      cases h with
      | hyp hrest hhyp => exact ⟨Or.inl hhyp, hrest⟩
      | ax hrest hax => exact ⟨Or.inr (Or.inl hax), hrest⟩
      | mp hrest hα himp => exact ⟨Or.inr (Or.inr ⟨_, hα, himp⟩), hrest⟩

private theorem checkLinesRec_ef_iff (φ : CNF ℕ) (L : List (Proposition ℕ)) :
    checkLinesRec (isEFStepBool φ) L = true ↔
      EF.IsProof (φ.map Clause.toFormula) ⊥ L := by
  induction L with
  | nil => simp only [checkLinesRec, true_iff]; exact .nil
  | cons χ rest ih =>
    simp only [checkLinesRec, Bool.and_eq_true, isEFStepBool, Bool.or_eq_true,
      isFregeStepBool_eq_true_iff, isExtStepBool_eq_true_iff, ih]
    constructor
    · rintro ⟨hstep | ⟨v, rhs, rfl, hvrhs, hvΓ, hvL⟩, hrest⟩
      · rcases hstep with hhyp | hax | ⟨α, hα, himp⟩
        · exact hrest.hyp hhyp
        · exact hrest.ax hax
        · exact hrest.mp hα himp
      · exact hrest.ext hvrhs hvΓ (by simp [Proposition.atoms]) hvL
    · intro h
      cases h with
      | hyp hrest hhyp => exact ⟨Or.inl (Or.inl hhyp), hrest⟩
      | ax hrest hax => exact ⟨Or.inl (Or.inr (Or.inl hax)), hrest⟩
      | mp hrest hα himp => exact ⟨Or.inl (Or.inr (Or.inr ⟨_, hα, himp⟩)), hrest⟩
      | ext hrest hvrhs hvΓ _ hvL => exact ⟨Or.inr ⟨_, _, rfl, hvrhs, hvΓ, hvL⟩, hrest⟩

/-- Boolean checker verifying that a `RefutationCertificate` is a valid canonical Frege refutation.
-/
def checkFrege (cert : RefutationCertificate) : Bool :=
  (cert.lines.zipIdx.all fun p =>
    isFregeStepBool cert.formula (cert.lines.drop (p.2 + 1)) p.1) &&
    decide ((⊥ : Proposition ℕ) ∈ cert.lines)

/-- Boolean checker verifying that a `RefutationCertificate` is a valid Extended Frege refutation.
-/
def checkEF (cert : RefutationCertificate) : Bool :=
  (cert.lines.zipIdx.all fun p =>
    isEFStepBool cert.formula (cert.lines.drop (p.2 + 1)) p.1) &&
    decide ((⊥ : Proposition ℕ) ∈ cert.lines)

/-- `checkFrege` accepts a certificate iff its lines form a valid Frege refutation of `formula`. -/
theorem checkFrege_eq_true_iff (cert : RefutationCertificate) :
    checkFrege cert = true ↔
      Frege.IsProof (cert.formula.map Clause.toFormula) cert.lines ∧
        (⊥ : Proposition ℕ) ∈ cert.lines := by
  simp only [checkFrege, Bool.and_eq_true, decide_eq_true_eq,
    all_zipIdx_eq_checkLinesRec (isFregeStepBool cert.formula) cert.lines cert.lines 0 rfl,
    checkLinesRec_frege_iff]

/-- `checkEF` accepts a certificate iff its lines form a valid Extended Frege refutation of
`formula`. -/
theorem checkEF_eq_true_iff (cert : RefutationCertificate) :
    checkEF cert = true ↔
      EF.IsProof (cert.formula.map Clause.toFormula) ⊥ cert.lines ∧
        (⊥ : Proposition ℕ) ∈ cert.lines := by
  simp only [checkEF, Bool.and_eq_true, decide_eq_true_eq,
    all_zipIdx_eq_checkLinesRec (isEFStepBool cert.formula) cert.lines cert.lines 0 rfl,
    checkLinesRec_ef_iff]

private theorem computableInPolyTime_isFregeStep :
    ComputableInPolyTime
      (fun q : RefutationCertificate × (Proposition ℕ × ℕ) =>
        isFregeStepBool q.1.formula (q.1.lines.drop (q.2.2 + 1)) q.2.1)
      (encProd encRefutationCertificate (encProd encProposition encUnary)) encBool := by
  polytime [isFregeStepBool]

/-- `checkFrege` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_checkFrege :
    ComputableInPolyTime checkFrege encRefutationCertificate encBool := by
  unfold checkFrege
  have hlines := encRefutationCertificate_lines_polyTime id'
  have hzip : ComputableInPolyTime (fun cert : RefutationCertificate => cert.lines.zipIdx)
      encRefutationCertificate (encList (encProd encProposition encUnary)) :=
    (zipIdx encProposition).comp hlines
  exact bool_and' (allWith computableInPolyTime_isFregeStep id' hzip) (decide_mem hlines (const ⊥))

/-- `checkEF` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_checkEF :
    ComputableInPolyTime checkEF encRefutationCertificate encBool := by
  unfold checkEF isEFStepBool
  let encQ := encProd encRefutationCertificate (encProd encProposition encUnary)
  have hlines := encRefutationCertificate_lines_polyTime id'
  have hzip : ComputableInPolyTime (fun cert : RefutationCertificate => cert.lines.zipIdx)
      encRefutationCertificate (encList (encProd encProposition encUnary)) :=
    (zipIdx encProposition).comp hlines
  have hext : ComputableInPolyTime
      (fun q : RefutationCertificate × (Proposition ℕ × ℕ) =>
        isExtStepBool q.1.formula (q.1.lines.drop (q.2.2 + 1)) q.2.1) encQ encBool := by
    polytime [isExtStepBool, Frege.Formula.iff]
  exact bool_and'
    (allWith (bool_or' computableInPolyTime_isFregeStep hext) id' hzip)
    (decide_mem hlines (const ⊥))

/-! ### `Frege.proofSystem`, `EF.proofSystem`, and p-simulation -/

private def mkRefutationProofSystem (check : RefutationCertificate → Bool)
    (hcheck : ComputableInPolyTime check encRefutationCertificate encBool)
    (hsound : ∀ cert, check cert = true → cert.formula ∈ UNSAT)
    (hcomplete : ∀ φ ∈ UNSAT, ∃ L, check ⟨φ, L⟩ = true) :
    ProofSystem encCNF UNSAT where
  toFun π :=
    let cert := refutationCertificateDecoder.decode π
    if check cert then cert.formula else [[]]
  computable :=
    (hcheck.comp refutationCertificateDecoder.computableInPolyTime).ite'
      (encRefutationCertificate_formula_polyTime refutationCertificateDecoder.computableInPolyTime)
      (const [[]])
  range_eq := by
    refine Set.Subset.antisymm ?_ fun φ hφ => ?_
    · rintro _ ⟨π, rfl⟩
      dsimp only
      split_ifs with h
      · exact hsound _ h
      · exact fun ⟨_, hsat⟩ => by simp at hsat
    · obtain ⟨L, hchk⟩ := hcomplete φ hφ
      exact ⟨encRefutationCertificate ⟨φ, L⟩, by
        simp only [refutationCertificateDecoder.decode_enc, hchk, ↓reduceIte]⟩

/-- **Frege as a Cook–Reckhow proof system** for `UNSAT` [CookReckhow1979]: decodes a
`RefutationCertificate` and outputs its `CNF ℕ` formula when its lines form a valid Frege
refutation of `formula.map Clause.toFormula`, or `[[]]` otherwise. -/
def Frege.proofSystem : ProofSystem encCNF UNSAT :=
  mkRefutationProofSystem checkFrege computableInPolyTime_checkFrege
    (fun cert h =>
      let ⟨hL, hbot⟩ := (checkFrege_eq_true_iff cert).1 h
      CNF.exists_frege_refutation_iff_not_satisfiable.1 ⟨_, hL, hbot⟩)
    (fun φ hφ =>
      let ⟨L, hL, hbot⟩ := CNF.exists_frege_refutation_iff_not_satisfiable.2 hφ
      ⟨L, (checkFrege_eq_true_iff ⟨φ, L⟩).2 ⟨hL, hbot⟩⟩)

/-- **Extended Frege (`EF`) as a Cook–Reckhow proof system** for `UNSAT` [CookReckhow1979]: decodes
a `RefutationCertificate` and outputs its `CNF ℕ` formula when its lines form a valid Extended
Frege refutation of `formula.map Clause.toFormula`, or `[[]]` otherwise. -/
def EF.proofSystem : ProofSystem encCNF UNSAT :=
  mkRefutationProofSystem checkEF computableInPolyTime_checkEF
    (fun cert h =>
      let ⟨hL, hbot⟩ := (checkEF_eq_true_iff cert).1 h
      CNF.exists_ef_refutation_iff_not_satisfiable.1 ⟨_, hL, hbot⟩)
    (fun φ hφ =>
      let ⟨L, hL, hbot⟩ := CNF.exists_ef_refutation_iff_not_satisfiable.2 hφ
      ⟨L, (checkEF_eq_true_iff ⟨φ, L⟩).2 ⟨hL, hbot⟩⟩)

/-- Unfolding `Frege.proofSystem` on a proof bit-string. -/
theorem Frege.proofSystem_apply (π : List Bool) :
    Frege.proofSystem π =
      let cert := refutationCertificateDecoder.decode π
      if checkFrege cert then cert.formula else [[]] := by
  rw [Frege.proofSystem, mkRefutationProofSystem]

/-- Unfolding `EF.proofSystem` on a proof bit-string. -/
theorem EF.proofSystem_apply (π : List Bool) :
    EF.proofSystem π =
      let cert := refutationCertificateDecoder.decode π
      if checkEF cert then cert.formula else [[]] := by
  rw [EF.proofSystem, mkRefutationProofSystem]

/-- Encoding a valid Frege refutation `(φ, L)` produces a `Frege.proofSystem` proof of `φ`. -/
theorem Frege.proofSystem_encRefutationCertificate {φ : CNF ℕ} {L : List (Proposition ℕ)}
    (hL : Frege.IsProof (φ.map Clause.toFormula) L) (hbot : (⊥ : Proposition ℕ) ∈ L) :
    Frege.proofSystem (encRefutationCertificate ⟨φ, L⟩) = φ := by
  rw [Frege.proofSystem_apply]
  have hchk : checkFrege ⟨φ, L⟩ = true := (checkFrege_eq_true_iff _).2 ⟨hL, hbot⟩
  simp only [refutationCertificateDecoder.decode_enc, hchk, ↓reduceIte]

/-- Encoding a valid Extended Frege refutation `(φ, L)` produces an `EF.proofSystem` proof of
`φ`. -/
theorem EF.proofSystem_encRefutationCertificate {φ : CNF ℕ} {L : List (Proposition ℕ)}
    (hL : EF.IsProof (φ.map Clause.toFormula) ⊥ L) (hbot : (⊥ : Proposition ℕ) ∈ L) :
    EF.proofSystem (encRefutationCertificate ⟨φ, L⟩) = φ := by
  rw [EF.proofSystem_apply]
  have hchk : checkEF ⟨φ, L⟩ = true := (checkEF_eq_true_iff _).2 ⟨hL, hbot⟩
  simp only [refutationCertificateDecoder.decode_enc, hchk, ↓reduceIte]

private theorem ef_proofSystem_nil : EF.proofSystem [] = [[]] := by
  rw [EF.proofSystem_apply]
  have hlines : (refutationCertificateDecoder.decode []).lines = [] := by
    simp [refutationCertificateDecoder, Decoder.map, Decoder.pair, Decoder.list,
      Cslib.Encoding.dropDelimited]
  have hchk : checkEF (refutationCertificateDecoder.decode []) = false := by
    simp [checkEF, hlines]
  simp only [hchk, Bool.false_eq_true, ↓reduceIte]

/-- **Extended Frege p-simulates Frege** [CookReckhow1979]: valid `Frege.proofSystem` proof words
are accepted unchanged by `EF.proofSystem`, and invalid words map in polynomial time to `[]`. -/
theorem EF.proofSystem_psimulates_frege : EF.proofSystem.PSimulates Frege.proofSystem := by
  let t : List Bool → List Bool := fun π =>
    if checkFrege (refutationCertificateDecoder.decode π) then π else []
  have ht : ComputableInPolyTime t encBits encBits :=
    (computableInPolyTime_checkFrege.comp refutationCertificateDecoder.computableInPolyTime).ite'
      id' (const [])
  refine ⟨t, ht, fun π => ?_⟩
  dsimp only [t]
  split_ifs with hF
  · obtain ⟨hL, hbot⟩ := (checkFrege_eq_true_iff _).1 hF
    have hE : checkEF (refutationCertificateDecoder.decode π) = true :=
      (checkEF_eq_true_iff _).2 ⟨hL.toEF ⊥, hbot⟩
    rw [EF.proofSystem_apply, Frege.proofSystem_apply]
    simp only [hE, hF, ↓reduceIte]
  · rw [ef_proofSystem_nil, Frege.proofSystem_apply]
    simp only [hF, Bool.false_eq_true, ↓reduceIte]

/-! ### Atom compaction and polynomial-boundedness equivalence -/

private theorem length_atoms_le_size (F : Proposition ℕ) : F.atoms.length ≤ F.size := by
  induction F with
  | atom _ | falsum => simp [Proposition.atoms, Proposition.size]
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [Proposition.atoms, Proposition.size, List.length_append]
    omega

private theorem length_flatMap_atoms_le_proofSize (L : List (Proposition ℕ)) :
    (L.flatMap Proposition.atoms).length ≤ Frege.proofSize L := by
  induction L with
  | nil => simp
  | cons F rest ih =>
    have hF := length_atoms_le_size F
    simp only [List.flatMap_cons, List.length_append, Frege.proofSize_cons]
    omega

private theorem length_encList_encProposition_le {L : List (Proposition ℕ)} {B : ℕ}
    (hB : ∀ F ∈ L, ∀ v ∈ F.atoms, (encNat v).length ≤ B) :
    (encList encProposition L).length ≤ (4 * B + 15) * Frege.proofSize L := by
  induction L with
  | nil => simp
  | cons F rest ih =>
    have hF := length_encProposition_le_of_atoms (hB F List.mem_cons_self)
    have hrest := ih fun G hG => hB G (List.mem_cons_of_mem _ hG)
    have hpos := Frege.Formula.one_le_size F
    simp only [encList_cons, length_delimit, List.length_append, Frege.proofSize_cons]
    calc 2 * (encProposition F).length + 1 + (encList encProposition rest).length
        ≤ 2 * ((2 * B + 7) * F.size) + F.size + (4 * B + 15) * Frege.proofSize rest := by omega
      _ = (4 * B + 15) * (F.size + Frege.proofSize rest) := by ring

private def compactAtomFn (φ : CNF ℕ) (pool : List ℕ) (v : ℕ) : ℕ :=
  let B := φ.vars.toFinset.sup id + 1
  if v ∈ φ.vars then v
  else if v ∈ pool then B + pool.idxOf v
  else B + pool.length + v

private theorem compactAtomFn_injective (φ : CNF ℕ) (pool : List ℕ) :
    Function.Injective (compactAtomFn φ pool) := by
  intro u v heq
  dsimp only [compactAtomFn] at heq
  have hlt : ∀ w ∈ φ.vars, w < φ.vars.toFinset.sup id + 1 := fun w hw =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (List.mem_toFinset.2 hw))
  by_cases huφ : u ∈ φ.vars <;> by_cases hvφ : v ∈ φ.vars
  · simp only [huφ, hvφ, ↓reduceIte] at heq; exact heq
  · simp only [huφ, hvφ, ↓reduceIte] at heq
    have := hlt u huφ; split_ifs at heq <;> omega
  · simp only [huφ, hvφ, ↓reduceIte] at heq
    have := hlt v hvφ; split_ifs at heq <;> omega
  · simp only [huφ, hvφ, ↓reduceIte] at heq
    by_cases hup : u ∈ pool <;> by_cases hvp : v ∈ pool
    · simp only [hup, hvp, ↓reduceIte] at heq
      have hidx : pool.idxOf u = pool.idxOf v := by omega
      have hget_u : pool[pool.idxOf u]? = some u := List.getElem?_idxOf hup
      have hget_v : pool[pool.idxOf v]? = some v := List.getElem?_idxOf hvp
      exact Option.some.inj (hget_u.symm.trans (hidx ▸ hget_v))
    · simp only [hup, hvp, ↓reduceIte] at heq
      have := List.idxOf_lt_length_of_mem hup; omega
    · simp only [hup, hvp, ↓reduceIte] at heq
      have := List.idxOf_lt_length_of_mem hvp; omega
    · simp only [hup, hvp, ↓reduceIte] at heq; omega

private theorem map_subst_compactAtomFn_clauses (φ : CNF ℕ) (pool : List ℕ) :
    (φ.map Clause.toFormula).map (Proposition.subst (Frege.Formula.var ∘ compactAtomFn φ pool)) =
      φ.map Clause.toFormula := by
  conv_rhs => rw [← List.map_id (φ.map Clause.toFormula)]
  refine List.map_congr_left fun γ hγ => ?_
  have heq : γ.subst (Frege.Formula.var ∘ compactAtomFn φ pool) = γ.subst Frege.Formula.var :=
    Frege.subst_congr fun v hv => by
      have hvφ : v ∈ φ.vars := CNF.exists_mem_atoms_map_toFormula.1 ⟨γ, hγ, hv⟩
      simp only [Function.comp_apply, compactAtomFn, hvφ, ↓reduceIte]
  rw [heq, Frege.subst_var, id_eq]

private theorem length_encNat_compactAtomFn_le (φ : CNF ℕ) (L : List (Proposition ℕ))
    {v : ℕ} (hv : v ∈ L.flatMap Proposition.atoms) :
    (encNat (compactAtomFn φ (L.flatMap Proposition.atoms) v)).length ≤
      (encCNF φ).length + Frege.proofSize L + 1 := by
  dsimp only [compactAtomFn]
  by_cases hvφ : v ∈ φ.vars
  · simp only [hvφ, ↓reduceIte]
    exact (SAT.length_encNat_le_of_mem_vars hvφ).trans (by omega)
  · simp only [hvφ, hv, ↓reduceIte]
    simp only [encNat_apply, Nat.size_eq_bits_len]
    refine Nat.size_le.2 ?_
    have hM : φ.vars.toFinset.sup id < 2 ^ (encCNF φ).length :=
      (Finset.sup_lt_iff (Nat.two_pow_pos _)).2 fun u hu => by
        have hlen := SAT.length_encNat_le_of_mem_vars (List.mem_toFinset.1 hu)
        simp only [encNat_apply, Nat.size_eq_bits_len] at hlen
        exact Nat.size_le.1 hlen
    have hidx : (L.flatMap Proposition.atoms).idxOf v < Frege.proofSize L :=
      (List.idxOf_lt_length_of_mem hv).trans_le (length_flatMap_atoms_le_proofSize L)
    have hpowS : Frege.proofSize L < 2 ^ Frege.proofSize L := Nat.lt_two_pow_self
    have h1 : 2 ^ (encCNF φ).length ≤ 2 ^ ((encCNF φ).length + Frege.proofSize L) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ Frege.proofSize L ≤ 2 ^ ((encCNF φ).length + Frege.proofSize L) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.pow_succ]
    omega

private theorem proofSize_le_length_encList_encProposition (L : List (Proposition ℕ)) :
    Frege.proofSize L ≤ (encList encProposition L).length := by
  calc Frege.proofSize L
      = (L.map Proposition.size).sum := rfl
    _ ≤ (L.map fun F => (encProposition F).length).sum :=
        List.sum_le_sum fun F _ => F.size_le_length_encProposition
    _ ≤ (encList encProposition L).length := sum_length_le_length_encList encProposition L

private theorem length_encRefutationCertificate_compact_le (φ : CNF ℕ)
    (L : List (Proposition ℕ)) {s : ℕ} (hsize : Frege.proofSize L ≤ s) :
    (encRefutationCertificate
        ⟨φ, L.map (Proposition.subst
          (Frege.Formula.var ∘ compactAtomFn φ (L.flatMap Proposition.atoms)))⟩).length ≤
      2 * (encCNF φ).length + 1 + (4 * ((encCNF φ).length + s + 1) + 15) * s := by
  let f := compactAtomFn φ (L.flatMap Proposition.atoms)
  have hB : ∀ F' ∈ L.map (Proposition.subst (Frege.Formula.var ∘ f)), ∀ w ∈ F'.atoms,
      (encNat w).length ≤ (encCNF φ).length + Frege.proofSize L + 1 := by
    intro F' hF' w hw
    obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hF'
    obtain ⟨v, hv, hvw⟩ := (Frege.mem_atoms_subst_iff _ F w).1 hw
    simp only [Function.comp_apply, Proposition.atoms, List.mem_singleton] at hvw
    exact hvw ▸ length_encNat_compactAtomFn_le φ L (List.mem_flatMap.2 ⟨F, hF, hv⟩)
  have hlenL' := length_encList_encProposition_le hB
  rw [Frege.proofSize_map_var] at hlenL'
  simp only [encRefutationCertificate_apply, encRefutationCertificateFields, length_encProd]
  have hsub2 : 4 * ((encCNF φ).length + Frege.proofSize L + 1) + 15 ≤
      4 * ((encCNF φ).length + s + 1) + 15 := by omega
  exact (Nat.add_le_add_left hlenL' _).trans
    (Nat.add_le_add_left (Nat.mul_le_mul hsub2 hsize) _)

private theorem proofSystem_polynomiallyBounded_iff_of_checker
    {P : ProofSystem encCNF UNSAT} {check : RefutationCertificate → Bool}
    {Valid : CNF ℕ → List (Proposition ℕ) → Prop}
    (hP : ∀ π, P π = let cert := refutationCertificateDecoder.decode π
      if check cert then cert.formula else [[]])
    (hcheck : ∀ cert, check cert = true ↔
      Valid cert.formula cert.lines ∧ (⊥ : Proposition ℕ) ∈ cert.lines)
    (hnil : Valid [[]] [⊥])
    (hcomp : ∀ {φ : CNF ℕ} {L : List (Proposition ℕ)} {s : ℕ},
      Valid φ L → (⊥ : Proposition ℕ) ∈ L → Frege.proofSize L ≤ s →
      ∃ π : List Bool, P π = φ ∧
        π.length ≤ 2 * (encCNF φ).length + 1 + (4 * ((encCNF φ).length + s + 1) + 15) * s) :
    P.PolynomiallyBounded ↔
      ∃ p : Polynomial ℕ, ∀ φ ∈ UNSAT,
        ∃ L, Valid φ L ∧ (⊥ : Proposition ℕ) ∈ L ∧
          Frege.proofSize L ≤ p.eval (encCNF φ).length := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨c, d, hdec⟩ :=
      refutationCertificateDecoder.computableInPolyTime.polyBounded_length.exists_le
    refine ⟨.C c * (p + 1) ^ d + 1, fun φ hφ => ?_⟩
    by_cases hφnil : φ = [[]]
    · subst hφnil
      refine ⟨[⊥], hnil, List.mem_cons_self, ?_⟩
      simp only [Frege.proofSize_cons, Frege.proofSize_nil, Proposition.size, Polynomial.eval_add,
        Polynomial.eval_one]
      omega
    · obtain ⟨π, hπ, hlen⟩ := hp φ hφ
      rw [hP π] at hπ
      dsimp only at hπ
      split_ifs at hπ with hchk
      · subst hπ
        obtain ⟨hL, hbot⟩ := (hcheck _).1 hchk
        refine ⟨_, hL, hbot, ?_⟩
        have h1 := proofSize_le_length_encList_encProposition
          (refutationCertificateDecoder.decode π).lines
        have h2 := encRefutationCertificate_lines_length_le (refutationCertificateDecoder.decode π)
        have h3 := hdec π
        simp only [encBits_apply] at h3
        have h4 : c * (π.length + 1) ^ d ≤
            (.C c * (p + 1) ^ d : Polynomial ℕ).eval
              (encCNF (refutationCertificateDecoder.decode π).formula).length := by
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_add, Polynomial.eval_one]
          exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d)
        simp only [Polynomial.eval_add, Polynomial.eval_one]
        exact (h1.trans (h2.trans (h3.trans h4))).trans (Nat.le_add_right _ 1)
      · exact absurd hπ.symm hφnil
  · rintro ⟨p, hp⟩
    let q : Polynomial ℕ := 2 * .X + 1 + (4 * (.X + p + 1) + 15) * p
    refine ⟨q, fun φ hφ => ?_⟩
    obtain ⟨L, hL, hbot, hsize⟩ := hp φ hφ
    obtain ⟨π, hπ, hlen⟩ := hcomp hL hbot hsize
    refine ⟨π, hπ, hlen.trans_eq ?_⟩
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_one, Polynomial.eval_X]

/-- Every Frege refutation of `φ.map Clause.toFormula` of symbol size at most `s` compiles via atom
compaction into a `Frege.proofSystem` bit-string proof of length at most
`2 * (encCNF φ).length + 1 + (4 * ((encCNF φ).length + s + 1) + 15) * s`. -/
theorem Frege.exists_proofSystem_of_symbolSize {φ : CNF ℕ} {L : List (Proposition ℕ)} {s : ℕ}
    (hL : Frege.IsProof (φ.map Clause.toFormula) L) (hbot : (⊥ : Proposition ℕ) ∈ L)
    (hsize : Frege.proofSize L ≤ s) :
    ∃ π : List Bool, Frege.proofSystem π = φ ∧
      π.length ≤ 2 * (encCNF φ).length + 1 + (4 * ((encCNF φ).length + s + 1) + 15) * s := by
  let f := compactAtomFn φ (L.flatMap Proposition.atoms)
  have hL' : Frege.IsProof (φ.map Clause.toFormula)
      (L.map (Proposition.subst (Frege.Formula.var ∘ f))) := by
    simpa only [f, map_subst_compactAtomFn_clauses] using hL.subst (Frege.Formula.var ∘ f)
  exact ⟨encRefutationCertificate ⟨φ, L.map (Proposition.subst (Frege.Formula.var ∘ f))⟩,
    Frege.proofSystem_encRefutationCertificate hL' (List.mem_map_of_mem hbot),
    length_encRefutationCertificate_compact_le φ L hsize⟩

/-- **Cook–Reckhow polynomial boundedness of `Frege.proofSystem` is equivalent to
`Frege.SymbolPolynomiallyBounded`** [CookReckhow1979]. -/
theorem Frege.proofSystem_polynomiallyBounded_iff :
    Frege.proofSystem.PolynomiallyBounded ↔ Frege.SymbolPolynomiallyBounded :=
  proofSystem_polynomiallyBounded_iff_of_checker
    Frege.proofSystem_apply checkFrege_eq_true_iff
    (Frege.IsProof.nil.hyp (by simp [Clause.toFormula_nil]))
    Frege.exists_proofSystem_of_symbolSize

/-- Every Extended Frege refutation of `φ.map Clause.toFormula` of symbol size at most `s` compiles
via atom compaction into an `EF.proofSystem` bit-string proof of length at most
`2 * (encCNF φ).length + 1 + (4 * ((encCNF φ).length + s + 1) + 15) * s`. -/
theorem EF.exists_proofSystem_of_refutableInSize {φ : CNF ℕ} {s : ℕ}
    (h : EF.RefutableInSize (φ.map Clause.toFormula) s) :
    ∃ π : List Bool, EF.proofSystem π = φ ∧
      π.length ≤ 2 * (encCNF φ).length + 1 + (4 * ((encCNF φ).length + s + 1) + 15) * s := by
  obtain ⟨L, hL, hbot, hsize⟩ := EF.derivableInSize_iff_of_infinite.1 h
  let f := compactAtomFn φ (L.flatMap Proposition.atoms)
  have hL' : EF.IsProof (φ.map Clause.toFormula) ⊥
      (L.map (Proposition.subst (Frege.Formula.var ∘ f))) := by
    simpa only [f, map_subst_compactAtomFn_clauses, Frege.subst_falsum] using
      hL.mapAtoms (compactAtomFn_injective φ (L.flatMap Proposition.atoms))
  exact ⟨encRefutationCertificate ⟨φ, L.map (Proposition.subst (Frege.Formula.var ∘ f))⟩,
    EF.proofSystem_encRefutationCertificate hL' (List.mem_map_of_mem hbot),
    length_encRefutationCertificate_compact_le φ L hsize⟩

/-- **Cook–Reckhow polynomial boundedness of `EF.proofSystem` is equivalent to
`EF.PolynomiallyBounded`** [CookReckhow1979]. -/
theorem EF.proofSystem_polynomiallyBounded_iff :
    EF.proofSystem.PolynomiallyBounded ↔ EF.PolynomiallyBounded := by
  refine (proofSystem_polynomiallyBounded_iff_of_checker
    (Valid := fun φ L => EF.IsProof (φ.map Clause.toFormula) ⊥ L)
    EF.proofSystem_apply checkEF_eq_true_iff
    ((Frege.IsProof.nil.hyp (by simp [Clause.toFormula_nil])).toEF ⊥)
    fun hL hbot hsize => EF.exists_proofSystem_of_refutableInSize
      (hL.derivableInSize hbot hsize)).trans ?_
  exact exists_congr fun p => forall₂_congr fun _ _ => EF.derivableInSize_iff_of_infinite.symm

/-! ### Consequences for `Frege` vs. `Extended Frege` -/

/-- **Frege does not simulate Extended Frege**, as a hypothesis [CookReckhow1979],
[Krajicek2019]: no polynomial bounds the `Frege.proofSystem` proof bit-length needed to translate
arbitrary `EF.proofSystem` refutations. -/
@[expose] def FregeNotSimulatesExtendedFrege : Prop :=
  ¬Frege.proofSystem.Simulates EF.proofSystem

/-- **Frege does not p-simulate Extended Frege**, as a hypothesis [CookReckhow1979],
[Krajicek2019]. -/
@[expose] def FregeNotPSimulatesExtendedFrege : Prop :=
  ¬Frege.proofSystem.PSimulates EF.proofSystem

/-- **Separating Frege from Extended Frege implies superpolynomial Frege symbol-size lower bounds**:
if Frege were polynomially bounded in symbol size, `Frege.proofSystem` would be polynomially
bounded, hence optimal, and would therefore simulate `EF.proofSystem`. -/
theorem FregeNotSimulatesExtendedFrege.frege_superpolynomialSymbolLowerBound
    (h : FregeNotSimulatesExtendedFrege) : Frege.SuperpolynomialSymbolLowerBound :=
  fun hF => h ((Frege.proofSystem_polynomiallyBounded_iff.2 hF).isOptimal EF.proofSystem)

end Cslib.Logic.PL
