/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Sumcheck
public import CslibFrontier.Crypto.Protocols.BCS.ROM.Protocol
public import CslibFrontier.Crypto.Protocols.Ligero.IOP
import CslibFrontier.Crypto.Protocols.BCS.ROM.VerifyBounds
import CslibFrontier.Probability.PMF.UniformBound

/-!
# Composed `(μ + 3)`-Round Sumcheck + Full Ligero `PublicCoinIOP` and Completeness

Constructs the composed `(μ + 3)`-round `PublicCoinIOP` (`composedSumcheckLigeroIOP`) combining a
commit-first Ligero witness tableau with a `μ`-round Sumcheck reduction:
* **Round `0`**: Prover commits the Ligero column oracle `π₀` (fixing the UDR-extracted witness
  `V = ligeroExtractFromTable α k hnd e π₀` *before* Sumcheck begins).
* **Rounds `1 .. μ`**: Prover sends degree-`≤ dSc` Sumcheck univariate polynomials `g_i` and
  verifier samples uniform field challenges `ρ_i : F`.
* **Round `μ + 1`**: Verifier samples `rRep` Ligero affine batching triples `(cLdt, cDot, cQuad)`
  for the derived full Ligero instance `x.derivedLigero ρ claim_μ`.
* **Round `μ + 2`**: Prover sends `(pLdt, pDot, pQuad)` and verifier samples `t` shared extension
  column queries strictly inside `Fin n ↪ Fin (2 ^ d)` (rejecting Merkle padding leaves).

Proves blinded completeness over arbitrary valid masks (and `IOPCompleteness` with `zeroBlinding`),
Merkle padding-leaf rejection, and discharges `bcsVerifyROM` Merkle query cost directly to
`q_V = (μ + 1 + t) * (L_path + 1)`.

## Main definitions

* `Cslib.Crypto.Protocols.Ligero.ComposedStmt`, `composedRel`: composed Sumcheck + full Ligero
  statement and challenge-independent witness satisfaction relation.
* `Cslib.Crypto.Protocols.Ligero.ComposedOracleSym`, `ComposedChal`: finite oracle alphabet and
  challenge space (`Fintype`, `DecidableEq`, `Nonempty`).
* `Cslib.Crypto.Protocols.Ligero.composedSumcheckLigeroIOP`, `composedIopExtract`: composed
  `(μ + 3)`-round `PublicCoinIOP` and straight-line Round-0 extractor.
* `Cslib.Crypto.Protocols.Ligero.scTraceFold`, `scPolyOfSym`: deterministic Sumcheck trace
  folding helpers shared with round-by-round soundness.

## Main results

* `Cslib.Crypto.Protocols.Ligero.composedSumcheckLigeroIOP_queries_no_padding`: Merkle padding-leaf
  rejection for all Round-0 queries.
* `Cslib.Crypto.Protocols.Ligero.composedSumcheckLigeroIOP_verify_cost`: concrete verifier Merkle
  query bound `q_V = (μ + 1 + t) * (L_path + 1)` for proofs with `op.path.length ≤ L_path`.
* `Cslib.Crypto.Protocols.Ligero.composedSumcheckLigeroIOP_complete_of_masks`,
  `composedSumcheckLigeroIOP_complete`: perfect blinded completeness and `IOPCompleteness`.

## References

* [C. Lund, L. Fortnow, H. Karloff, N. Nisan, *Algebraic Methods for Interactive Proof
  Systems*][LundFortnowKarloffNisan1992], J. ACM, 1992 (locator not verified).
* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016],
  TCC 2016 (locator not verified).
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Version 1.2 (2026-03-25), Chapter 23, Section 23.1 (IOP definition and Definitions 23.1.1-23.1.3,
  printed pp. 257-258 / PDF pp. 273-274) and Chapter 25, Section 25.1 (Construction 25.1.1,
  printed pp. 274-275 / PDF pp. 290-291).
* [S. Ames, C. Hazay, Y. Ishai, M. Venkitasubramaniam, *Ligero: Lightweight Sublinear Arguments
  Without a Trusted Setup*][AmesHazayIshaiVenkitasubramaniam2017], CCS 2017, Sections 4.1–4.2
  (step toward #643).
-/

public section

namespace Cslib.Crypto.Protocols.Ligero

open Finset Cslib.Code Cslib.Crypto.Protocols.BCS Cslib.Probability.PMF

/-! ### Composed `(μ + 3)`-Round Sumcheck + Full Ligero IOP -/

section ComposedDef

/-- Public statement for the composed `(μ + 3)`-round Sumcheck + full Ligero protocol:
a witness-dependent `μ`-variate Sumcheck polynomial `scPoly V` of individual degree `≤ dSc`,
claimed hypercube sum `claimedSum`, base witness constraint `baseRel`, and derived full Ligero
statement `derivedLigero ρ claim_μ` binding `eval ρ (scPoly V) = claim_μ` and `baseRel V`. -/
structure ComposedStmt (F : Type) [Field F] (μ dSc m nLin nQuad w n k : ℕ) (α : Fin n → F) where
  /-- Sumcheck polynomial determined by the RS-encoded witness matrix `V`. -/
  scPoly : (Fin m → Fin n → F) → MvPolynomial (Fin μ) F
  /-- Individual variable degree bound `≤ dSc` for any RS-encoded witness `V`. -/
  hScDeg : ∀ V, (∀ row, V row ∈ reedSolomon α k) → ∀ j : Fin μ, (scPoly V).degreeOf j ≤ dSc
  /-- Public claimed Boolean-hypercube sum `∑_{b ∈ {0,1}^μ} scPoly V b`. -/
  claimedSum : F
  /-- Challenge-independent circuit / witness constraint checked by the derived Ligero stage. -/
  baseRel : (Fin m → Fin n → F) → Prop
  /-- Derived full Ligero system induced by Sumcheck challenges `ρ` and claim `claim_μ`. -/
  derivedLigero : (Fin μ → F) → F → LigeroFullStmt F m nLin nQuad w n k α
  /-- Soundness binding: satisfying `derivedLigero ρ claim_μ` implies `baseRel V` AND binds the
  Sumcheck final evaluation `eval ρ (scPoly V) = claim_μ`. -/
  hBind : ∀ V ρ claim_μ, ligeroFullRel (derivedLigero ρ claim_μ) V →
    baseRel V ∧ MvPolynomial.eval ρ (scPoly V) = claim_μ
  /-- Completeness compatibility: any witness satisfying RS encoding, claimed sum, and `baseRel`
  satisfies `derivedLigero ρ (eval ρ (scPoly V))` for every Sumcheck challenge vector `ρ`. -/
  hComplete : ∀ V, (∀ row, V row ∈ reedSolomon α k) →
    Cslib.Interactive.Sumcheck.partialSum (scPoly V) Fin.elim0 = claimedSum → baseRel V →
    ∀ ρ : Fin μ → F, ligeroFullRel (derivedLigero ρ (MvPolynomial.eval ρ (scPoly V))) V

/-- Challenge-independent target relation for `composedSumcheckLigeroIOP`:
`V` is `RS[α, k]`-encoded, its Sumcheck polynomial sums to `x.claimedSum` over `{0, 1}^μ`, and
`V` satisfies `x.baseRel`. -/
@[expose] def composedRel {F : Type} [Field F] {μ dSc m nLin nQuad w n k : ℕ} {α : Fin n → F}
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α) (V : Fin m → Fin n → F) : Prop :=
  (∀ row : Fin m, V row ∈ reedSolomon α k) ∧
  Cslib.Interactive.Sumcheck.partialSum (x.scPoly V) Fin.elim0 = x.claimedSum ∧
  x.baseRel V

/-- Finite oracle symbol alphabet for the composed `(μ + 3)`-round IOP:
Round `0` commits `colSym`, Rounds `1..μ` commit degree-`≤ dSc` Sumcheck polynomials `scPolySym`,
Round `μ + 1` commits `syncSym`, and Round `μ + 2` commits `respSym`. -/
inductive ComposedOracleSym (F : Type) (dSc m n rRep : ℕ) where
  /-- Round-0 Ligero column symbol (witness + `3 * rRep` blinding rows). -/
  | colSym (c : LigeroColSym F m rRep)
  /-- Sumcheck round univariate polynomial coefficients (`natDegree ≤ dSc`). -/
  | scPolySym (g : Fin (dSc + 1) → F)
  /-- Round-(μ + 1) synchronization symbol before Ligero batching challenges. -/
  | syncSym
  /-- Round-(μ + 2) Ligero response symbol `(pLdt, pDot, pQuad)`. -/
  | respSym (r : LigeroRespSym F n rRep)
  deriving DecidableEq

/-- `Fintype` instance for `ComposedOracleSym`. -/
instance instFintypeComposedOracleSym {F : Type} [Fintype F] {dSc m n rRep : ℕ} :
    Fintype (ComposedOracleSym F dSc m n rRep) :=
  Fintype.ofEquiv ((LigeroColSym F m rRep ⊕ (Fin (dSc + 1) → F)) ⊕ (Unit ⊕ LigeroRespSym F n rRep))
    { toFun := fun
        | Sum.inl (Sum.inl c) => .colSym c
        | Sum.inl (Sum.inr g) => .scPolySym g
        | Sum.inr (Sum.inl ()) => .syncSym
        | Sum.inr (Sum.inr r) => .respSym r
      invFun := fun
        | .colSym c => Sum.inl (Sum.inl c)
        | .scPolySym g => Sum.inl (Sum.inr g)
        | .syncSym => Sum.inr (Sum.inl ())
        | .respSym r => Sum.inr (Sum.inr r)
      left_inv := fun
        | Sum.inl (Sum.inl _) => rfl
        | Sum.inl (Sum.inr _) => rfl
        | Sum.inr (Sum.inl ()) => rfl
        | Sum.inr (Sum.inr _) => rfl
      right_inv := fun
        | .colSym _ => rfl
        | .scPolySym _ => rfl
        | .syncSym => rfl
        | .respSym _ => rfl }

/-- Unified public-coin challenge type for the composed `(μ + 3)`-round IOP:
each round samples a Sumcheck field element `scChal`, `rRep` Ligero batching triples `ligRep`,
and `t` column indices `colQuery` (consuming only the component belonging to that round). -/
structure ComposedChal (F : Type) (m nLin nQuad n rRep t : ℕ) where
  /-- Sumcheck field challenge `ρ_i : F` (consumed in Rounds `1..μ`). -/
  scChal : F
  /-- `rRep` Ligero batching triples (consumed in Round `μ + 1`). -/
  ligRep : Fin rRep → LigeroRepChal F m nLin nQuad
  /-- `t` shared extension column indices (consumed in Round `μ + 2`). -/
  colQuery : Fin t → Fin n
  deriving DecidableEq

/-- `Fintype` instance for `ComposedChal`. -/
instance instFintypeComposedChal {F : Type} [Fintype F] {m nLin nQuad n rRep t : ℕ} :
    Fintype (ComposedChal F m nLin nQuad n rRep t) :=
  Fintype.ofEquiv (F × ((Fin rRep → LigeroRepChal F m nLin nQuad) × (Fin t → Fin n)))
    { toFun := fun | (a, (b, q)) => ⟨a, b, q⟩
      invFun := fun c => (c.scChal, (c.ligRep, c.colQuery))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- `Nonempty` instance for `ComposedChal`. -/
instance instNonemptyComposedChal {F : Type} [Nonempty F] {m nLin nQuad n rRep t : ℕ}
    [NeZero n] : Nonempty (ComposedChal F m nLin nQuad n rRep t) :=
  ⟨⟨Classical.arbitrary F, fun _ => Classical.arbitrary _, fun _ => ⟨0, NeZero.pos n⟩⟩⟩

/-- Marginal probability on `c.scChal` under uniform `ComposedChal`. -/
theorem toOuterMeasure_composedChal_sc {F : Type} [Fintype F] [Nonempty F]
    {m nLin nQuad n rRep t : ℕ} [NeZero n] (S : Set F) :
    (uniformOfFintype (ComposedChal F m nLin nQuad n rRep t)).toOuterMeasure {c | c.scChal ∈ S} =
      (uniformOfFintype F).toOuterMeasure S :=
  let e : ComposedChal F m nLin nQuad n rRep t ≃
      F × ((Fin rRep → LigeroRepChal F m nLin nQuad) × (Fin t → Fin n)) :=
    { toFun := fun c => (c.scChal, (c.ligRep, c.colQuery))
      invFun := fun | (a, (b, q)) => ⟨a, b, q⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  toOuterMeasure_uniformOfFintype_fst e (· ∈ S)

/-- Marginal probability on `c.ligRep` under uniform `ComposedChal`. -/
theorem toOuterMeasure_composedChal_rep {F : Type} [Fintype F] [Nonempty F]
    {m nLin nQuad n rRep t : ℕ} [NeZero n] (S : Set (Fin rRep → LigeroRepChal F m nLin nQuad)) :
    (uniformOfFintype (ComposedChal F m nLin nQuad n rRep t)).toOuterMeasure {c | c.ligRep ∈ S} =
      (uniformOfFintype (Fin rRep → LigeroRepChal F m nLin nQuad)).toOuterMeasure S :=
  let e : ComposedChal F m nLin nQuad n rRep t ≃
      (Fin rRep → LigeroRepChal F m nLin nQuad) × (F × (Fin t → Fin n)) :=
    { toFun := fun c => (c.ligRep, (c.scChal, c.colQuery))
      invFun := fun | (b, (a, q)) => ⟨a, b, q⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  toOuterMeasure_uniformOfFintype_fst e (· ∈ S)

/-- Marginal probability on `c.colQuery` under uniform `ComposedChal`. -/
theorem toOuterMeasure_composedChal_col {F : Type} [Fintype F] [Nonempty F]
    {m nLin nQuad n rRep t : ℕ} [NeZero n] (S : Set (Fin t → Fin n)) :
    (uniformOfFintype (ComposedChal F m nLin nQuad n rRep t)).toOuterMeasure {c | c.colQuery ∈ S} =
      (uniformOfFintype (Fin t → Fin n)).toOuterMeasure S :=
  let e : ComposedChal F m nLin nQuad n rRep t ≃
      (Fin t → Fin n) × (F × (Fin rRep → LigeroRepChal F m nLin nQuad)) :=
    { toFun := fun c => (c.colQuery, (c.scChal, c.ligRep))
      invFun := fun | (q, (a, b)) => ⟨a, b, q⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  toOuterMeasure_uniformOfFintype_fst e (· ∈ S)

/-- Project a composed Round-0 oracle table to a `LigeroOracleSym` table for reuse of
`ligeroExtractFromTable`, `ligeroRepBadSet`, and `passingColsOfResp`. -/
@[expose] def projLigeroTable {F : Type} [Zero F] {dSc m n rRep d : ℕ}
    (π₀ : OracleTable d (ComposedOracleSym F dSc m n rRep)) :
    OracleTable d (LigeroOracleSym F m n rRep) :=
  fun idx =>
    match π₀ idx with
    | .colSym c => Sum.inl c
    | _ => Sum.inl
        { uLdt := fun _ => 0, uDot := fun _ => 0, uQuad := fun _ => 0, uWit := fun _ => 0 }

/-- Computable straight-line witness extractor for `composedSumcheckLigeroIOP`: decodes Round `0`
(`oracles 0`) in the UDR without rewinding. -/
@[expose] def composedIopExtract {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep : ℕ} {α : Fin n → F} (hnd : n ≤ 2 ^ d) (e : ℕ)
    (_x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (oracles : Fin (μ + 3) → OracleTable d (ComposedOracleSym F dSc m n rRep)) :
    Fin m → Fin n → F :=
  ligeroExtractFromTable α k hnd e (projLigeroTable (oracles ⟨0, by omega⟩))

/-- Fold Sumcheck round polynomials and challenges to obtain `(allChecksOk, currentClaim)`. -/
@[expose] def scTraceFold {F : Type} [Semiring F] [DecidableEq F] {dSc : ℕ}
    (curClaim : F) : List (Option (Fin (dSc + 1) → F) × F) → Bool × F
  | [] => (true, curClaim)
  | (none, _) :: _ => (false, 0)
  | (some g, ρ) :: rest =>
      let p := Polynomial.ofFn (dSc + 1) g
      if p.eval 0 + p.eval 1 = curClaim then scTraceFold (p.eval ρ) rest else (false, 0)

/-- Appending one Sumcheck round `(g?, ρ)` to `scTraceFold`. -/
theorem scTraceFold_append {F : Type} [Semiring F] [DecidableEq F] {dSc : ℕ} :
    ∀ (steps : List (Option (Fin (dSc + 1) → F) × F)) (init : F)
      (step : Option (Fin (dSc + 1) → F) × F),
      scTraceFold init (steps ++ [step]) =
        match scTraceFold init steps with
        | (false, _) => (false, 0)
        | (true, cur) =>
            match step with
            | (none, _) => (false, 0)
            | (some g, ρ) =>
                let p := Polynomial.ofFn (dSc + 1) g
                if p.eval 0 + p.eval 1 = cur then (true, p.eval ρ) else (false, 0)
  | [], init, (none, _) => rfl
  | [], init, (some g, ρ) => rfl
  | (none, _) :: _, _, _ => rfl
  | (some g, ρ) :: rest, init, step => by
      dsimp only [List.cons_append, scTraceFold]
      by_cases h : (Polynomial.ofFn (dSc + 1) g).eval 0 +
          (Polynomial.ofFn (dSc + 1) g).eval 1 = init
      · simp only [h, ↓reduceIte]
        exact scTraceFold_append rest _ step
      · simp only [h, ↓reduceIte]

/-- Extract the optional Sumcheck polynomial from a single composed oracle symbol. -/
@[expose] def scPolyOfSym {F : Type} {dSc m n rRep : ℕ} :
    ComposedOracleSym F dSc m n rRep → Option (Fin (dSc + 1) → F)
  | .scPolySym g => some g
  | _ => none

/-- **Composed `(μ + 3)`-Round Sumcheck + Full Ligero `PublicCoinIOP`**:
Round `0` commits the Ligero tableau (`masks`), Rounds `1..μ` run degree-`≤ dSc` Sumcheck,
Round `μ + 1` receives `rRep` Ligero batching challenges for `derivedLigero ρ claim_μ`, and
Round `μ + 2` sends `(pLdt, pDot, pQuad)` checked at `t` columns strictly in `[0, n)`. -/
@[expose] noncomputable def composedSumcheckLigeroIOP {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep t : ℕ} (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep := zeroBlinding F n rRep) :
    PublicCoinIOP (μ + 3) d (ComposedStmt F μ dSc m nLin nQuad w n k α) (Fin m → Fin n → F)
      (ComposedOracleSym F dSc m n rRep) (ComposedChal F m nLin nQuad n rRep t) where
  proveRound j x wit prev :=
    if h0 : j.val = 0 then
      fun idx =>
        if h : idx.val < n then
          let colIdx : Fin n := ⟨idx.val, h⟩
          .colSym
            { uLdt := fun r => masks.uLdt r colIdx
              uDot := fun r => masks.uDot r colIdx
              uQuad := fun r => masks.uQuad r colIdx
              uWit := fun row => wit row colIdx }
        else .syncSym
    else if hsc : j.val ≤ μ then
      let rVec : Fin (j.val - 1) → F := fun idx =>
        (prev ⟨idx.val + 1, by omega⟩).scChal
      let g := Polynomial.toFn (dSc + 1) (Cslib.Interactive.Sumcheck.roundPoly (x.scPoly wit) rVec)
      fun _ => .scPolySym g
    else if hsync : j.val = μ + 1 then
      fun _ => .syncSym
    else
      let ρ : Fin μ → F := fun idx => (prev ⟨idx.val + 1, by omega⟩).scChal
      let xLig := x.derivedLigero ρ (MvPolynomial.eval ρ (x.scPoly wit))
      let cRep := (prev ⟨μ + 1, by omega⟩).ligRep
      fun _ => .respSym (ligeroHonestResp xLig wit masks cRep)
  queries _ chals :=
    (List.ofFn fun i : Fin μ => (⟨i.val + 1, by omega⟩, ⟨0, Nat.two_pow_pos d⟩)) ++
    [(⟨μ + 2, by omega⟩, ⟨0, Nat.two_pow_pos d⟩)] ++
    (List.ofFn fun q : Fin t =>
      (⟨0, by omega⟩, ⟨((chals ⟨μ + 2, by omega⟩).colQuery q).val,
        lt_of_lt_of_le ((chals ⟨μ + 2, by omega⟩).colQuery q).isLt hnd⟩))
  decide x chals ans :=
    if hlen : ans.length = μ + 1 + t then
      let scSteps : List (Option (Fin (dSc + 1) → F) × F) :=
        List.ofFn fun i : Fin μ =>
          (scPolyOfSym (ans[i.val]'(by omega)), (chals ⟨i.val + 1, by omega⟩).scChal)
      let scRes := scTraceFold x.claimedSum scSteps
      if !scRes.1 then false
      else
        match ans[μ]'(by omega) with
        | .respSym resp =>
          let ρ : Fin μ → F := fun i => (chals ⟨i.val + 1, by omega⟩).scChal
          let xLig := x.derivedLigero ρ scRes.2
          let cRep := (chals ⟨μ + 1, by omega⟩).ligRep
          let qIdx := (chals ⟨μ + 2, by omega⟩).colQuery
          @decide (ligeroRespValid xLig cRep resp) (Classical.propDecidable _) &&
            @decide (∀ q : Fin t,
              match ans[μ + 1 + q.val]'(by omega) with
              | .colSym col => ligeroColCheck xLig cRep resp col (qIdx q)
              | _ => False) (Classical.propDecidable _)
        | _ => false
    else false

/-- **Merkle padding-leaf rejection** for `composedSumcheckLigeroIOP`: every Round-0 query
has index strictly less than `n`. -/
theorem composedSumcheckLigeroIOP_queries_no_padding {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep t : ℕ} (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (chals : Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t) {idx : Fin (2 ^ d)}
    (hmem : (⟨0, by omega⟩, idx) ∈ (composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m)
      (nLin := nLin) (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t)
      α hnd masks).queries x chals) :
    idx.val < n := by
  simp only [composedSumcheckLigeroIOP, List.mem_append, List.mem_ofFn, List.mem_singleton,
    Prod.mk.injEq] at hmem
  rcases hmem with (⟨i, hi⟩ | ⟨h0, _⟩) | ⟨q, hq⟩
  · exfalso
    have hval : i.val + 1 = 0 := congrArg Fin.val hi.1
    omega
  · exfalso
    have hval : 0 = μ + 2 := congrArg Fin.val h0
    omega
  · have hidx : idx = ⟨((chals ⟨μ + 2, by omega⟩).colQuery q).val,
        lt_of_lt_of_le ((chals ⟨μ + 2, by omega⟩).colQuery q).isLt hnd⟩ := hq.2.symm
    rw [hidx]
    exact ((chals ⟨μ + 2, by omega⟩).colQuery q).isLt

/-- Exact query list length of `composedSumcheckLigeroIOP`: `μ + 1 + t`. -/
theorem composedSumcheckLigeroIOP_queries_length {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep t : ℕ} (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (chals : Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t) :
    ((composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin) (nQuad := nQuad)
      (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks).queries x chals).length =
      μ + 1 + t := by
  simp only [composedSumcheckLigeroIOP, List.length_append, List.length_ofFn, List.length_singleton]

/-- **Concrete verifier Merkle query bound**: for any BCS proof whose openings have
authentication path length `≤ L_path`, `bcsVerifyROM` makes at most `(μ + 1 + t) * (L_path + 1)`
Merkle hash queries (discharging the verifier cost hypothesis directly without assumptions). -/
theorem composedSumcheckLigeroIOP_verify_cost {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep t L_path : ℕ} (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep)
    (encSym : ComposedOracleSym F dSc m n rRep → List Bool)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α)
    (prf : BCSProof (μ + 3) (ComposedOracleSym F dSc m n rRep))
    (hops : ∀ op ∈ prf.openings, op.path.length ≤ L_path) :
    Cslib.OracleComp.IsCostBounded bcsMTCost
      (bcsVerifyROM (composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
        (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks) encSym x prf)
      ((μ + 1 + t) * (L_path + 1)) :=
  isCostBounded_bcsMTCost_bcsVerifyROM_of_queries_le _ encSym x prf
    (fun chals => le_of_eq (composedSumcheckLigeroIOP_queries_length α hnd masks x chals))
    hops

private theorem scTraceFold_honest {F : Type} [Field F] [DecidableEq F] {μ dSc : ℕ}
    (P : MvPolynomial (Fin μ) F) (hdeg : ∀ j : Fin μ, P.degreeOf j ≤ dSc) (ρ : Fin μ → F) :
    ∀ (m : ℕ) (hm : m ≤ μ),
      scTraceFold (Cslib.Interactive.Sumcheck.partialSum P Fin.elim0)
        (List.ofFn fun i : Fin m =>
          (some (Polynomial.toFn (dSc + 1) (Cslib.Interactive.Sumcheck.roundPoly P
            (fun j : Fin i.val => ρ ⟨j.val, by omega⟩))), ρ ⟨i.val, by omega⟩)) =
        (true, Cslib.Interactive.Sumcheck.partialSum P (fun j : Fin m => ρ ⟨j.val, by omega⟩))
  | 0, _ => by
      simp only [List.ofFn_zero, scTraceFold]
      exact congrArg (true, ·) (congrArg _ (Subsingleton.elim _ _))
  | m + 1, hm => by
      rw [List.ofFn_succ_last, scTraceFold_append]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      rw [scTraceFold_honest P hdeg ρ m (by omega)]
      set rPref : Fin m → F := fun j => ρ ⟨j.val, by omega⟩
      have hndeg : (Cslib.Interactive.Sumcheck.roundPoly P rPref).natDegree ≤ dSc :=
        Cslib.Interactive.Sumcheck.natDegree_roundPoly_le dSc P hdeg (by omega) rPref
      dsimp only
      rw [Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le hndeg),
        Cslib.Interactive.Sumcheck.roundPoly_eval_zero_add_one P (by omega) rPref]
      simp only [↓reduceIte, Cslib.Interactive.Sumcheck.eval_roundPoly_eq]
      congr 2
      funext j
      by_cases hj : j.val < m
      · rw [show j = Fin.castSucc ⟨j.val, hj⟩ from Fin.ext rfl, Fin.snoc_castSucc]
        rfl
      · rw [show j = Fin.last m from Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega),
          Fin.snoc_last]
        rfl

/-- **Perfect blinded completeness** of `composedSumcheckLigeroIOP` for any blinding masks `masks`
valid across derived Ligero statements (e.g. `zeroBlinding` or any shared valid masks). -/
theorem composedSumcheckLigeroIOP_complete_of_masks {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep t : ℕ} (α : Fin n → F) (hnd : n ≤ 2 ^ d)
    (masks : LigeroBlinding F n rRep)
    (x : ComposedStmt F μ dSc m nLin nQuad w n k α) (V : Fin m → Fin n → F)
    (hV : composedRel x V)
    (hmasks : ∀ ρ : Fin μ → F,
      ValidLigeroMasks (x.derivedLigero ρ (MvPolynomial.eval ρ (x.scPoly V))) masks)
    (chals : Fin (μ + 3) → ComposedChal F m nLin nQuad n rRep t) :
    iopVerify (composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
        (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks)
      x chals
      (iopProverOracles (composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
        (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks)
        x V chals) = true := by
  rcases hV with ⟨hVrs, hVsum, hVbase⟩
  let iop := composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
    (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd masks
  set ρ : Fin μ → F := fun i => (chals ⟨i.val + 1, by omega⟩).scChal
  set xLig := x.derivedLigero ρ (MvPolynomial.eval ρ (x.scPoly V))
  set cRep := (chals ⟨μ + 1, by omega⟩).ligRep
  set qIdx := (chals ⟨μ + 2, by omega⟩).colQuery
  let scAns : List (ComposedOracleSym F dSc m n rRep) := List.ofFn fun i : Fin μ =>
    .scPolySym (Polynomial.toFn (dSc + 1) (Cslib.Interactive.Sumcheck.roundPoly (x.scPoly V)
      (fun j : Fin i.val => ρ ⟨j.val, by omega⟩)))
  let respAns : ComposedOracleSym F dSc m n rRep := .respSym (ligeroHonestResp xLig V masks cRep)
  let colAns : List (ComposedOracleSym F dSc m n rRep) := List.ofFn fun q : Fin t => .colSym
    ⟨fun r => masks.uLdt r (qIdx q), fun r => masks.uDot r (qIdx q),
      fun r => masks.uQuad r (qIdx q), fun row => V row (qIdx q)⟩
  have hAns : iopAnswers iop x chals (iopProverOracles iop x V chals) =
      scAns ++ [respAns] ++ colAns := by
    simp only [iopAnswers, iop, composedSumcheckLigeroIOP, List.map_append, List.map_ofFn,
      List.map_cons, List.map_nil, Function.comp_def, iopProverOracles, prefixChallenges]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun i => ?_)) ?_)
      (congrArg List.ofFn (funext fun q => by simp only [(qIdx q).isLt, ↓reduceDIte, qIdx]))
    · simp only [show ¬ (i.val + 1 = 0) by omega, show i.val + 1 ≤ μ by omega, ↓reduceDIte]
      rfl
    · simp only [show ¬ (μ + 2 = 0) by omega, show ¬ (μ + 2 ≤ μ) by omega,
        show ¬ (μ + 2 = μ + 1) by omega, ↓reduceDIte]
      rfl
  have hScLen : scAns.length = μ := List.length_ofFn
  have h12Len : (scAns ++ [respAns]).length = μ + 1 := by
    simp only [List.length_append, hScLen, List.length_singleton]
  have hlen : (scAns ++ [respAns] ++ colAns).length = μ + 1 + t := by
    simp only [List.length_append, h12Len, List.length_ofFn, colAns]
  have hfold : scTraceFold x.claimedSum (List.ofFn fun i : Fin μ =>
      (scPolyOfSym ((scAns ++ [respAns] ++ colAns)[i.val]'(by omega)),
        (chals ⟨i.val + 1, by omega⟩).scChal)) = (true, MvPolynomial.eval ρ (x.scPoly V)) := by
    rw [← hVsum, ← Cslib.Interactive.Sumcheck.partialSum_self (x.scPoly V) ρ,
      ← scTraceFold_honest (x.scPoly V) (x.hScDeg V hVrs) ρ μ le_rfl]
    refine congrArg (scTraceFold _) (congrArg List.ofFn (funext fun i => ?_))
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
    simp only [scAns, List.getElem_ofFn, scPolyOfSym]
    rfl
  have hresp : (scAns ++ [respAns] ++ colAns)[μ]'(by omega) =
      .respSym (ligeroHonestResp xLig V masks cRep) := by
    rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
    simp only [hScLen, Nat.sub_self, List.getElem_singleton, respAns]
  rw [iopVerify, hAns]
  dsimp only [composedSumcheckLigeroIOP]
  rw [dite_eq_left_of_eq_true (eq_true hlen), hfold]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hresp, Bool.and_eq_true,
    decide_eq_true_eq]
  refine ⟨ligeroHonestResp_valid xLig (x.hComplete V hVrs hVsum hVbase ρ) (hmasks ρ) cRep,
    fun q => ?_⟩
  rw [List.getElem_append_right (by omega)]
  simp only [h12Len, Nat.add_sub_cancel_left, colAns, List.getElem_ofFn]
  intro r
  refine ⟨?_, rfl, rfl⟩
  simp only [ligeroHonestResp, affineComb, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, cRep, qIdx, Fin.eta]

/-- **Perfect `IOPCompleteness`** of `composedSumcheckLigeroIOP` with `zeroBlinding`. -/
theorem composedSumcheckLigeroIOP_complete {F : Type} [Field F] [DecidableEq F]
    {μ dSc m nLin nQuad w n k d rRep t : ℕ} (α : Fin n → F) (hnd : n ≤ 2 ^ d) :
    IOPCompleteness (composedSumcheckLigeroIOP (μ := μ) (dSc := dSc) (m := m) (nLin := nLin)
        (nQuad := nQuad) (w := w) (k := k) (rRep := rRep) (t := t) α hnd)
      composedRel :=
  fun x V hV chals =>
    composedSumcheckLigeroIOP_complete_of_masks α hnd (zeroBlinding F n rRep) x V hV
      (fun _ => validLigeroMasks_zero _) chals

-- Checked non-vacuity witness (`μ = 1`, `dSc = 1`, `m = 1`, `n = 2`, `k = 1`, `d = 1`) over any
-- field `F`: constructs a concrete `ComposedStmt`, shows `composedRel` admits a valid witness `V`
-- and rejects an invalid witness `V'`, verifies honest blinded `composedSumcheckLigeroIOP`
-- acceptance for a nonzero mask, and checks exact Round-0 `composedIopExtract` recovery.
private example {F : Type} [Field F] [DecidableEq F]
    (chals : Fin 4 → ComposedChal F 1 1 0 2 1 2) :
    let α : Fin 2 → F := ![0, 1]
    let hconst (a : F) : (fun _ : Fin 2 => a) ∈ reedSolomon α 1 :=
      mem_reedSolomon.mpr ⟨Polynomial.C a, lt_of_le_of_lt Polynomial.degree_C_le (by decide),
        funext fun _ => Polynomial.eval_C⟩
    let derived (ρ : Fin 1 → F) (claim : F) : LigeroFullStmt F 1 1 0 1 2 1 α :=
      { A := fun _ _ _ => ρ 0, hA := fun _ _ => hconst (ρ 0), b := fun _ => claim,
        xRow := Fin.elim0, yRow := Fin.elim0, zRow := Fin.elim0,
        slotEval := fun _ => LinearMap.proj (0 : Fin 2) }
    let x : ComposedStmt F 1 1 1 1 0 1 2 1 α :=
      { scPoly := fun V => MvPolynomial.C (V 0 0) * MvPolynomial.X (0 : Fin 1)
        hScDeg := fun V _ j => by
          fin_cases j
          exact (MvPolynomial.degreeOf_mul_le 0 _ _).trans <| by
            rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]; simp
        claimedSum := 1
        baseRel := fun _ => True
        derivedLigero := derived
        hBind := fun V ρ claim hRel => ⟨trivial, by
          have hc := hRel.2.1 0
          simp only [derived, LigeroFullStmt.verTarget, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton, LinearMap.proj_apply] at hc
          simpa only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm] using hc⟩
        hComplete := fun V hVrs _ _ ρ => ⟨hVrs, fun c => by
          fin_cases c
          simp only [derived, LigeroFullStmt.verTarget, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton, LinearMap.proj_apply, map_mul,
            MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm],
          fun q => Fin.elim0 q⟩ }
    let V : Fin 1 → Fin 2 → F := fun _ _ => 1
    let V' : Fin 1 → Fin 2 → F := fun _ _ => 0
    let masks : LigeroBlinding F 2 1 :=
      { uLdt := fun _ _ => 1, uDot := fun _ _ => 0, uQuad := fun _ _ => 0 }
    let hnd : 2 ≤ 2 ^ 1 := by decide
    let iop := composedSumcheckLigeroIOP (μ := 1) (dSc := 1) (m := 1) (nLin := 1) (nQuad := 0)
      (w := 1) (k := 1) (rRep := 1) (t := 2) α hnd masks
    masks.uLdt 0 0 ≠ (zeroBlinding F 2 1).uLdt 0 0 ∧
      composedRel x V ∧ ¬ composedRel x V' ∧
      iopVerify iop x chals (iopProverOracles iop x V chals) = true ∧
      composedIopExtract hnd 0 x (iopProverOracles iop x V chals) = V := by
  intro α hconst derived x V V' masks hnd iop
  have hα : Function.Injective α := fun i j hij => by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij zero_ne_one
    · exact absurd hij.symm zero_ne_one
    · rfl
  have hpsum (a : F) :
      Cslib.Interactive.Sumcheck.partialSum
        (MvPolynomial.C a * MvPolynomial.X (0 : Fin 1)) Fin.elim0 = a := by
    unfold Cslib.Interactive.Sumcheck.partialSum Cslib.Interactive.Sumcheck.point
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
      (fun b : Bool => a * if b then 1 else 0) fun f => by
        simp only [Equiv.funUnique_apply, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
          Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]; rfl,
      Fintype.sum_bool]
    simp only [↓reduceIte, mul_one, Bool.false_eq_true, mul_zero, add_zero]
  have hV : composedRel x V := ⟨fun _ => hconst 1, hpsum 1, trivial⟩
  have hV' : ¬ composedRel x V' := fun h => zero_ne_one ((hpsum 0).symm.trans h.2.1)
  have hmasks :
      ∀ ρ, ValidLigeroMasks (x.derivedLigero ρ (MvPolynomial.eval ρ (x.scPoly V))) masks :=
    fun _ => ⟨fun _ => hconst 1, fun _ => ⟨Submodule.zero_mem _, map_zero _⟩,
      fun _ => ⟨Submodule.zero_mem _, fun _ => map_zero _⟩⟩
  refine ⟨one_ne_zero, hV, hV',
    composedSumcheckLigeroIOP_complete_of_masks α hnd masks x V hV hmasks chals, ?_⟩
  refine ligeroExtractFromTable_eq_of_agreement hα (by decide : 2 * 0 + 1 ≤ 2) hnd _
    (D' := Finset.univ) (by decide) (fun _ => hconst 1) fun i _ j => ?_
  simp only [witOfTable, colOfTable, projLigeroTable, iopProverOracles, iop,
    composedSumcheckLigeroIOP, ↓reduceDIte, i.isLt]

end ComposedDef

end Cslib.Crypto.Protocols.Ligero
