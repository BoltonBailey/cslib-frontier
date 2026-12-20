/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.TreewidthSeparator
public import CslibFrontier.Computability.Circuit.ValiantSeriesParallel
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
public import CslibFrontier.Computability.Complexity.FineGrained.NondeterministicSETH
import CslibFrontier.Computability.Circuit.Encoding.Check
import CslibFrontier.Computability.Circuit.Encoding.PartialDecoder
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineNondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Satisfiable
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Size
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.WitnessLanguage
import CslibFrontier.Computability.Complexity.FineGrained.BoundedTreewidthCircuitLB.BranchCompile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional `E^NP` Lower Bounds for Linear-Size, Treewidth, and Valiant SP Circuits

Results after [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] Theorem 1 connecting refutations
of `NETH` and `NSETH` to `E^NP` circuit lower bounds via cut-bounded witness-circuit compilation
and sub-`2 ^ n` nondeterministic simulation.

## Main results

* `Cslib.Complexity.exists_mem_ENP_notMem_linearSize_of_not_NETH`: `¬NETH` implies there exists
  `L ∈ ENP encBits` outside `LinearSize (fullInterpretation (k := 2))` (infinitely-often
  non-membership on full-binary `B₂` gate count).
* `Cslib.Complexity.exists_mem_ENP_notMem_deMorgan_linearSize_of_not_NETH`: the same conditional
  implication on De Morgan circuits (`Cslib.Circuits.Boolean.SIZE`).
* `Cslib.Complexity.exists_mem_ENP_notMem_boundedTreewidthLinearSize_of_not_NSETH`: `¬NSETH` implies
  there exists a single `L ∈ ENP encBits` outside `BoundedTreewidthLinearSize _ tw` for every
  constant undirected gate-graph treewidth `tw`.
* `Cslib.Complexity.exists_mem_ENP_notMem_duffinSeriesParallelLinearSize_of_not_NSETH`:
  specialization at `tw = 2` to Duffin two-terminal series-parallel (`IsSeriesParallel`) gate
  graphs.
* `Cslib.Complexity.exists_mem_ENP_notMem_valiantSPLinearSize_of_not_NSETH`: `¬NSETH` implies there
  exists `L ∈ ENP encBits` outside `ValiantSPLinearSize (fullInterpretation (k := 2))`
  ([CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016], Theorem 1 part (2)), covering all
  linear-size `B₂` circuits admitting a not-necessarily-injective non-crossing level labeling on
  all input and gate wires.

## Model notes

* **Premise status:** Both `NETH` and `NSETH` are refuted on `main` (establishing `¬NETH` and
  `¬NSETH`) via `Cslib.Complexity.CountingNativeEndpoint.not_ETH` / `not_SETH` (from the
  non-peer-reviewed fast-counting chain for [OpenAI2026ETH]); these conditional implications
  themselves do not depend on that root.
* **Bounded-treewidth vs. Valiant series-parallel (VSP):** `BoundedTreewidthLinearSize` /
  `DuffinSeriesParallelLinearSize` (undirected gate-graph treewidth) and `ValiantSPLinearSize`
  (non-injective non-crossing level labelings on all input and gate wires) are incomparable circuit
  classes; both conditional `¬NSETH` lower bounds are proved here via the shared cut-bounded CNF
  and `NTIME` simulation pipeline.
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM Filter Cslib.Logic.PL Cslib.Circuits
open Cslib.Complexity.CookLevin.Quasilinear Cslib.Complexity.BoundedTreewidthCircuitLB

/-! ### Header decoding, budget certificates, and stream verification -/

private def partialDecoderHeader :
    PartialDecoder (encProd encFullCode (encList encNat)) :=
  PartialDecoder.pair
    (Circuit.partialDecoderCode partialDecoderFullOp2)
    (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat))

private def witnessSizeBudget (spec : PackedSpec) (c_W : ℕ) (x : List Bool) : ℕ :=
  c_W * (2 * x.length + 1 + packedWidthR (spec.layout x) spec.D.pairs.length + 1) + 2

private structure CutBudgetCfg where
  spec : PackedSpec
  K_dep : ℕ
  K_chk : ℕ
  C_cut : ℕ
  D_cut : ℕ
  c_W : ℕ

private def CutBudgetCfg.sizeBudget (cfg : CutBudgetCfg) (x : List Bool) : ℕ :=
  witnessSizeBudget cfg.spec cfg.c_W x

private def CutBudgetCfg.cutBudget (cfg : CutBudgetCfg) (x : List Bool) : ℕ :=
  (cfg.sizeBudget x / cfg.D_cut) * cfg.C_cut

private def CutBudgetCfg.headerCap (cfg : CutBudgetCfg) (x : List Bool) : ℕ :=
  let s := cfg.sizeBudget x
  let cap := cfg.cutBudget x
  let r := packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length
  2 * ((s + 1) * (40 + 22 * (Nat.size (r + s) + 1))) + 1 +
    cap * (2 * (Nat.size s + 1) + 1)

private def CutBudgetCfg.headerToCNFs (cfg : CutBudgetCfg)
    (x hdr : List Bool) : Option (List (CNF ℕ)) :=
  match partialDecoderHeader.decode hdr with
  | none => none
  | some (code, cut) =>
    let r := packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length
    if codeCheck (fullSignature 2 Bool) r code.1 &&
        decide (code.2.length = 1) &&
        decide (code.2.getD 0 0 < r + code.1.length) &&
        decide (code.1.length ≤ cfg.sizeBudget x) &&
        decide (cut.length ≤ cfg.cutBudget x) &&
        cut.all (fun c => decide (c < code.1.length)) &&
        (buildDepTable cfg.K_dep cfg.K_chk r code.1 cut).1 then
      some (allBranchCNFsOfSpec cfg.K_dep cfg.K_chk cfg.spec x code cut)
    else none

private theorem validRawFullCode_iff (r : ℕ) (code : FullCode) :
    (codeCheck (fullSignature 2 Bool) r code.1 && decide (code.2.length = 1) &&
        decide (code.2.getD 0 0 < r + code.1.length)) = true ↔
      (Circuit.ofCode (σ := fullSignature 2 Bool) r 1 code).isSome := by
  rw [Circuit.isSome_ofCode_iff, Bool.and_eq_true, Bool.and_eq_true, codeCheck_eq_true_iff]
  rcases code.2 with _ | ⟨a, _ | _⟩ <;> simp

section HeaderPolyTime

private theorem computableInPolyTime_witnessBudgets (cfg : CutBudgetCfg) :
    ComputableInPolyTime cfg.sizeBudget encBits encUnary ∧
    ComputableInPolyTime cfg.cutBudget encBits encUnary ∧
    ComputableInPolyTime cfg.headerCap encBits encUnary := by
  have hr := computableInPolyTime_packedWidthR cfg.spec
  have hs : ComputableInPolyTime cfg.sizeBudget encBits encUnary := by
    polytime [CutBudgetCfg.sizeBudget, witnessSizeBudget]
  have hcut : ComputableInPolyTime cfg.cutBudget encBits encUnary := by
    have hdiv : ComputableInPolyTime (fun x => cfg.sizeBudget x / cfg.D_cut) encBits encUnary :=
      ((ComputableInPolyTime.unary_div_const cfg.D_cut).comp hs).of_enc_eq fun _ => rfl
    polytime [CutBudgetCfg.cutBudget]
  have hsz_rs : ComputableInPolyTime
      (fun x => Nat.size (packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length +
        cfg.sizeBudget x)) encBits encUnary :=
    (ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp (by polytime))).of_enc_eq fun _ => rfl
  have hsz_s : ComputableInPolyTime (fun x => Nat.size (cfg.sizeBudget x)) encBits encUnary :=
    (ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp hs)).of_enc_eq fun _ => rfl
  have hcap : ComputableInPolyTime cfg.headerCap encBits encUnary := by
    polytime [CutBudgetCfg.headerCap]
  exact ⟨hs, hcut, hcap⟩

private theorem computableInPolyTime_headerCheck {γ : Type} {encIn : γ ↪ List Bool}
    (cfg : CutBudgetCfg) {x : γ → List Bool} {code : γ → FullCode} {cut : γ → List ℕ}
    (hx : ComputableInPolyTime x encIn encBits)
    (hcode : ComputableInPolyTime code encIn encFullCode)
    (hcut : ComputableInPolyTime cut encIn (encList encNat)) :
    ComputableInPolyTime
      (fun a =>
        let r := packedWidthR (cfg.spec.layout (x a)) cfg.spec.D.pairs.length
        codeCheck (fullSignature 2 Bool) r (code a).1 &&
          decide ((code a).2.length = 1) &&
          decide ((code a).2.getD 0 0 < r + (code a).1.length) &&
          decide ((code a).1.length ≤ cfg.sizeBudget (x a)) &&
          decide ((cut a).length ≤ cfg.cutBudget (x a)) &&
          (cut a).all (fun c => decide (c < (code a).1.length)) &&
          (buildDepTable cfg.K_dep cfg.K_chk r (code a).1 (cut a)).1)
      encIn encBool := by
  have hgates : ComputableInPolyTime (fun a => (code a).1) encIn (encList encFullGate) :=
    ((ComputableInPolyTime.fst _ _).comp hcode).of_enc_eq fun _ => rfl
  have houts : ComputableInPolyTime (fun a => (code a).2) encIn (encList encNat) :=
    ((ComputableInPolyTime.snd _ _).comp hcode).of_enc_eq fun _ => rfl
  have hr : ComputableInPolyTime
      (fun a => packedWidthR (cfg.spec.layout (x a)) cfg.spec.D.pairs.length) encIn encUnary :=
    ((computableInPolyTime_packedWidthR cfg.spec).comp hx).of_enc_eq fun _ => rfl
  have hck := Circuits.computableInPolyTime_codeCheck computableInPolyTime_arityFullOp2 hr hgates
  have hout0 : ComputableInPolyTime (fun a => (code a).2.getD 0 0) encIn encNat :=
    ComputableInPolyTime.listGetD_binary (i := fun _ : γ => 0) 0 houts (by polytime)
  obtain ⟨hs_pt, hcut_pt, _⟩ := computableInPolyTime_witnessBudgets cfg
  have hdepOk : ComputableInPolyTime
      (fun a => (buildDepTable cfg.K_dep cfg.K_chk
        (packedWidthR (cfg.spec.layout (x a)) cfg.spec.D.pairs.length) (code a).1 (cut a)).1)
      encIn encBool :=
    ((ComputableInPolyTime.fst encBool _).comp
      (computableInPolyTime_buildDepTable cfg.K_dep cfg.K_chk hr hgates hcut)).of_enc_eq
      fun _ => rfl
  have hglen : ComputableInPolyTime (fun a => (code a).1.length) encIn encUnary :=
    (ComputableInPolyTime.length encFullGate).comp hgates
  have hglenB : ComputableInPolyTime (fun a => (code a).1.length) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hglen
  have hall := ComputableInPolyTime.allWith
    (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd encIn encNat)
      (hglenB.comp (ComputableInPolyTime.fst encIn encNat)))
    ComputableInPolyTime.id' hcut
  have hc3 := ComputableInPolyTime.binary_lt' hout0
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.unary_add' hr hglen))
  have hc4 : ComputableInPolyTime (fun a => decide ((code a).1.length ≤ cfg.sizeBudget (x a)))
      encIn encBool :=
    (ComputableInPolyTime.unary_le.comp (hglen.prod (hs_pt.comp hx))).of_enc_eq fun _ => rfl
  have hc5 : ComputableInPolyTime (fun a => decide ((cut a).length ≤ cfg.cutBudget (x a)))
      encIn encBool :=
    (ComputableInPolyTime.unary_le.comp
      (((ComputableInPolyTime.length encNat).comp hcut).prod (hcut_pt.comp hx))).of_enc_eq
      fun _ => rfl
  polytime

private theorem computableInPolyTime_headerToCNFs (cfg : CutBudgetCfg) :
    ComputableInPolyTime (fun p : List Bool × List Bool => cfg.headerToCNFs p.1 p.2)
      (encProd encBits encBits) (encOption (encList encCNF)) := by
  let encP := encProd encBits encBits
  let encH := encProd encFullCode (encList encNat)
  have hdec : ComputableInPolyTime
      (fun p : List Bool × List Bool => partialDecoderHeader.decode p.2) encP (encOption encH) :=
    (partialDecoderHeader.computable.comp (ComputableInPolyTime.snd _ _)).of_enc_eq fun _ => rfl
  have hxQ := (ComputableInPolyTime.fst encBits encBits).comp (ComputableInPolyTime.fst encP encH)
  have hcodeQ := (ComputableInPolyTime.fst encFullCode (encList encNat)).comp
    (ComputableInPolyTime.snd encP encH)
  have hcutQ := (ComputableInPolyTime.snd encFullCode (encList encNat)).comp
    (ComputableInPolyTime.snd encP encH)
  have hcond := computableInPolyTime_headerCheck cfg hxQ hcodeQ hcutQ
  have hcnfs := computableInPolyTime_allBranchCNFsOfSpec cfg.K_dep cfg.K_chk cfg.spec
    hxQ hcodeQ hcutQ
  have hsome := (by polytime : ComputableInPolyTime Option.some
    (encList encCNF) (encOption (encList encCNF))).comp hcnfs
  let bodyFn : (List Bool × List Bool) → (FullCode × List ℕ) → Option (List (CNF ℕ))
    | (x, _), (code, cut) =>
      let r := packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length
      if codeCheck (fullSignature 2 Bool) r code.1 &&
          decide (code.2.length = 1) &&
          decide (code.2.getD 0 0 < r + code.1.length) &&
          decide (code.1.length ≤ cfg.sizeBudget x) &&
          decide (cut.length ≤ cfg.cutBudget x) &&
          cut.all (fun c => decide (c < code.1.length)) &&
          (buildDepTable cfg.K_dep cfg.K_chk r code.1 cut).1 then
        some (allBranchCNFsOfSpec cfg.K_dep cfg.K_chk cfg.spec x code cut)
      else none
  have hbody : ComputableInPolyTime (fun q : (List Bool × List Bool) × (FullCode × List ℕ) =>
      bodyFn q.1 q.2) (encProd encP encH) (encOption (encList encCNF)) :=
    (hcond.ite hsome (ComputableInPolyTime.const none)).of_enc_eq fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  exact (hdec.optionElimWithInput (ComputableInPolyTime.const none) hbody).of_enc_eq
    fun ⟨x, hdr⟩ => by
      dsimp only [CutBudgetCfg.headerToCNFs, Function.comp_apply]
      cases partialDecoderHeader.decode hdr with
      | none => rfl
      | some hc =>
        rcases hc with ⟨code, cut⟩
        rfl

end HeaderPolyTime

private theorem headerToCNFs_sound (cfg : CutBudgetCfg) (hK1 : 1 ≤ cfg.K_dep)
    (hK : cfg.K_dep ≤ cfg.K_chk) (x hdr : List Bool) (cnfs : List (CNF ℕ))
    (hsome : cfg.headerToCNFs x hdr = some cnfs) :
    (∀ φ ∈ cnfs, (∀ cl ∈ φ, cl.length ≤ cfg.K_chk + 1) ∧
      φ.numVars ≤ (cfg.spec.layout x).τ + 3 * cfg.cutBudget x) ∧
    ((∀ φ ∈ cnfs, φ ∉ KSAT (cfg.K_chk + 1)) →
      (packedFormula (cfg.spec.layout x) cfg.spec.D (x[·]?)).Satisfiable) := by
  unfold CutBudgetCfg.headerToCNFs at hsome
  rcases hdec : partialDecoderHeader.decode hdr with _ | ⟨code, cut⟩
  · simp only [hdec] at hsome
    cases hsome
  · simp only [hdec] at hsome
    split_ifs at hsome with hcond
    obtain rfl := Option.some.inj hsome
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨hck, hlen1⟩, houtLt⟩, hsz⟩, hcutLen⟩, hcutAll⟩, hdepOk⟩
    have hisSome :
        (Circuit.ofCode (σ := fullSignature 2 Bool)
          (packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length) 1 code).isSome = true :=
      (validRawFullCode_iff (packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length) code).mp
        (by simp only [hck, hlen1, houtLt, decide_true, Bool.and_self])
    obtain ⟨W, hof⟩ := Option.isSome_iff_exists.mp hisSome
    have hcode_eq : W.code = code := Circuit.code_of_ofCode_eq_some hof
    subst hcode_eq
    have hlen_W : W.code.1.length = W.size := Circuit.length_code_fst W
    have hcut_lt : ∀ c ∈ cut, c < W.size := fun c hc => hlen_W ▸ hcutAll c hc
    obtain ⟨hbd, hequiv⟩ :=
      allBranchCNFsOfSpec_spec cfg.K_dep cfg.K_chk hK1 hK cfg.spec x W cut hcut_lt hdepOk
    refine ⟨fun φ hφ => ⟨(hbd φ hφ).1, (hbd φ hφ).2.trans (by omega)⟩, fun hno => ?_⟩
    exact ⟨fun v => W.eval (fullInterpretation (k := 2))
      (natToBitString (packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length) v) 0,
      hequiv.mpr hno⟩

private theorem headerToCNFs_complete (cfg : CutBudgetCfg) (hK1 : 1 ≤ cfg.K_dep)
    (hK : cfg.K_dep ≤ cfg.K_chk) (x : List Bool)
    (W : Circuit (fullSignature 2 Bool)
      (packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length) 1)
    (Cut : Finset (Fin W.size))
    (hW_sz : W.size ≤ cfg.sizeBudget x)
    (hCut_card : Cut.card ≤ cfg.cutBudget x)
    (hres_bd : ∀ w : Wire (packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length) W.size,
      (residualWireDep W Cut w).card ≤ cfg.K_dep)
    (hchk_bd : ∀ j : Fin W.size, j ∈ Cut → (gateCheckWireDep W Cut j).card ≤ cfg.K_chk)
    (hsat : (packedFormula (cfg.spec.layout x) cfg.spec.D (x[·]?)).eval
      (fun v => W.eval (fullInterpretation (k := 2))
        (natToBitString (packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length) v) 0) = true) :
    ∃ hdr cnfs, hdr.length ≤ cfg.headerCap x ∧
      cfg.headerToCNFs x hdr = some cnfs ∧
      ∀ φ ∈ cnfs, φ ∉ KSAT (cfg.K_chk + 1) := by
  let cut : List ℕ := Cut.toList.map Fin.val
  have hcut_iff : ∀ j : Fin W.size, j.val ∈ cut ↔ j ∈ Cut := fun j => by
    simp only [cut, List.mem_map, Finset.mem_toList]
    exact ⟨fun ⟨k, hk, hkj⟩ => (Fin.ext hkj) ▸ hk, fun hj => ⟨j, hj, rfl⟩⟩
  have hcut_lt : ∀ c ∈ cut, c < W.size := fun c hc => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc
    exact j.isLt
  have hdep_ok :=
    (buildDepTable_fst_eq_true_iff cfg.K_dep cfg.K_chk hK1 hK W cut Cut hcut_iff).mpr
      ⟨hres_bd, hchk_bd⟩
  let hdr : List Bool := encProd encFullCode (encList encNat) (W.code, cut)
  have hhdr_len : hdr.length ≤ cfg.headerCap x := by
    have h1 := length_encCode_fullOp2_le W hW_sz
    have h2 : (encList encNat cut).length ≤
        cfg.cutBudget x * (2 * (Nat.size (cfg.sizeBudget x) + 1) + 1) :=
      (length_encList_le encNat cut (b := Nat.size (cfg.sizeBudget x) + 1) fun c hc => by
        rw [length_encNat_eq_size]
        exact (Nat.size_le_size ((hcut_lt c hc).le.trans hW_sz)).trans (Nat.le_succ _)).trans
        (Nat.mul_le_mul_right _ ((by simp [cut] : cut.length = Cut.card).trans_le hCut_card))
    dsimp only [hdr, CutBudgetCfg.headerCap]
    rw [length_encProd]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h1) 1) h2
  have hsome : cfg.headerToCNFs x hdr =
      some (allBranchCNFsOfSpec cfg.K_dep cfg.K_chk cfg.spec x W.code cut) := by
    have hvalCode :=
      (validRawFullCode_iff (packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length) W.code).mpr
        (by simp [Circuit.ofCode_code])
    have hlen_W := Circuit.length_code_fst W
    simp only [CutBudgetCfg.headerToCNFs, hdr, partialDecoderHeader.decode_enc, hvalCode,
      Bool.true_and, ite_eq_left_iff, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    intro hne
    exact absurd ⟨⟨⟨hlen_W.trans_le hW_sz,
      (by simp [cut] : cut.length = Cut.card).trans_le hCut_card⟩,
      fun c hc => hlen_W ▸ hcut_lt c hc⟩, hdep_ok⟩ hne
  exact ⟨hdr, allBranchCNFsOfSpec cfg.K_dep cfg.K_chk cfg.spec x W.code cut, hhdr_len, hsome,
    (allBranchCNFsOfSpec_spec cfg.K_dep cfg.K_chk hK1 hK cfg.spec x W cut hcut_lt hdep_ok).2.mp
      hsat⟩

/-! ### Linear-time stream verifier over `List (CNF ℕ)` -/

private def verifyStreamStep (ℓ_u : CNF ℕ → ℕ) (V_u : CNF ℕ × List Bool → Bool)
    (st : Bool × List Bool) (φ : CNF ℕ) : Bool × List Bool :=
  if st.1 then
    let u := undelimit st.2
    if u.length = ℓ_u φ then
      if V_u (φ, u) then (true, dropDelimited st.2) else (false, [])
    else (false, [])
  else (false, [])

private theorem foldl_verifyStreamStep_length_le (ℓ_u : CNF ℕ → ℕ) (V_u : CNF ℕ × List Bool → Bool)
    (cnfs : List (CNF ℕ)) (st : Bool × List Bool) :
    (cnfs.foldl (verifyStreamStep ℓ_u V_u) st).2.length ≤ st.2.length := by
  induction cnfs generalizing st with
  | nil => exact le_rfl
  | cons φ rest ih =>
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    dsimp only [verifyStreamStep]
    split_ifs <;> first | exact length_dropDelimited_le st.2 | exact Nat.zero_le _

private theorem foldl_verifyStreamStep_sound (ℓ_u : CNF ℕ → ℕ) (V_u : CNF ℕ × List Bool → Bool)
    (cnfs : List (CNF ℕ)) (st : Bool × List Bool)
    (h : (cnfs.foldl (verifyStreamStep ℓ_u V_u) st).1 = true) :
    st.1 = true ∧ ∀ φ ∈ cnfs, ∃ u : List Bool, u.length = ℓ_u φ ∧ V_u (φ, u) = true := by
  induction cnfs generalizing st with
  | nil => exact ⟨h, fun _ h => nomatch h⟩
  | cons φ rest ih =>
    rw [List.foldl_cons] at h
    obtain ⟨hstep, hrest⟩ := ih _ h
    dsimp only [verifyStreamStep] at hstep
    split_ifs at hstep with h1 h2 h3
    refine ⟨h1, fun ψ hψ => ?_⟩
    rcases List.mem_cons.mp hψ with rfl | hψ'
    · exact ⟨undelimit st.2, h2, h3⟩
    · exact hrest ψ hψ'

private theorem foldl_verifyStreamStep_complete (ℓ_u : CNF ℕ → ℕ) (V_u : CNF ℕ × List Bool → Bool)
    (cnfs : List (CNF ℕ)) (certs : CNF ℕ → List Bool)
    (hcerts : ∀ φ ∈ cnfs, (certs φ).length = ℓ_u φ ∧ V_u (φ, certs φ) = true) (pad : List Bool) :
    (cnfs.foldl (verifyStreamStep ℓ_u V_u)
      (true, cnfs.flatMap (fun φ => delimit (certs φ)) ++ pad)).1 = true := by
  induction cnfs with
  | nil => rfl
  | cons φ rest ih =>
    rw [List.flatMap_cons, List.append_assoc, List.foldl_cons]
    obtain ⟨hlen, hV⟩ := hcerts φ List.mem_cons_self
    have hstep : verifyStreamStep ℓ_u V_u
        (true, delimit (certs φ) ++ (rest.flatMap (fun ψ => delimit (certs ψ)) ++ pad)) φ =
        (true, rest.flatMap (fun ψ => delimit (certs ψ)) ++ pad) := by
      simp only [verifyStreamStep, ↓reduceIte, undelimit_delimit_append, hlen, hV,
        dropDelimited_delimit_append]
    rw [hstep]
    exact ih fun ψ hψ => hcerts ψ (List.mem_cons_of_mem φ hψ)

private theorem computableInO_space_le_time {α β : Type*} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} {T S : α → ℕ}
    (h : ComputableInOWithOutput f encIn encOut T S) : ComputableInOWithOutput f encIn encOut T T :=
      by
  obtain ⟨c, hts, _⟩ := h
  obtain ⟨k, hlin⟩ := hts.exists_space_linear
  refine ComputableInOWithOutput.of_bounds hlin ((k + 1) * c + k + 1)
    (fun a => Nat.mul_le_mul_right _ (by nlinarith))
    (fun a => by
      have h1 : k * (c * (T a + 1)) + k ≤ (k * c + k) * (T a + 1) := by nlinarith
      exact h1.trans (Nat.mul_le_mul_right _ (by nlinarith)))
    fun a => (hlin.length_le a).trans (Nat.mul_le_mul_right _ (by nlinarith))

private theorem exists_lin_bound_encNat_pair {T S : ℕ × ℕ → ℕ}
    (hT : PolyBounded (fun p => (encProd encNat encNat p).length) T)
    (hS : PolyBounded (fun p => (encProd encNat encNat p).length) S) :
    ∃ K : ℕ, ∀ a b : ℕ, T (a, b) ≤ K * (a + b + 1) ∧ S (a, b) ≤ K * (a + b + 1) := by
  obtain ⟨Ct, dt, hTt⟩ := hT.exists_le
  obtain ⟨Cs, ds, hSs⟩ := hS.exists_le
  let D := max dt ds
  obtain ⟨C_sz, hC_sz⟩ := exists_pow_length_encNat_le D
  refine ⟨(Ct + Cs) * (3 ^ D * C_sz), fun a b => ?_⟩
  have hpair : (encProd encNat encNat (a, b)).length + 1 ≤ 3 * ((encNat (max a b)).length + 1) := by
    have ha := Nat.size_le_size (le_max_left a b)
    have hb := Nat.size_le_size (le_max_right a b)
    enc_len [length_encNat_eq_size]
  have hpow : ((encProd encNat encNat (a, b)).length + 1) ^ D ≤ 3 ^ D * C_sz * (a + b + 1) := calc
    _ ≤ (3 * ((encNat (max a b)).length + 1)) ^ D := by gcongr
    _ = 3 ^ D * ((encNat (max a b)).length + 1) ^ D := Nat.mul_pow _ _ _
    _ ≤ 3 ^ D * (C_sz * (max a b + 1)) := by gcongr; exact hC_sz (max a b)
    _ ≤ 3 ^ D * C_sz * (a + b + 1) := by rw [Nat.mul_assoc]; gcongr; omega
  have h1 : T (a, b) ≤ (Ct + Cs) * ((encProd encNat encNat (a, b)).length + 1) ^ D :=
    (hTt (a, b)).trans (Nat.mul_le_mul (Nat.le_add_right Ct Cs)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dt ds)))
  have h2 : S (a, b) ≤ (Ct + Cs) * ((encProd encNat encNat (a, b)).length + 1) ^ D :=
    (hSs (a, b)).trans (Nat.mul_le_mul (Nat.le_add_left Cs Ct)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right dt ds)))
  exact ⟨h1.trans ((Nat.mul_le_mul_left _ hpow).trans_eq (by ring)),
    h2.trans ((Nat.mul_le_mul_left _ hpow).trans_eq (by ring))⟩

attribute [local irreducible] ComputableInOWithOutput in
private theorem computableInO_delim_comp {α : Type} {encIn : α ↪ List Bool}
    {g : α → List Bool} (hg : ComputableInOWithOutput g encIn encBits
      (fun a => (encIn a).length) (fun a => (encIn a).length))
    (hlen : ∀ a, (g a).length ≤ (encIn a).length) :
    ComputableInOWithOutput (fun a => undelimit (g a)) encIn encBits
      (fun a => (encIn a).length) (fun a => (encIn a).length) ∧
    ComputableInOWithOutput (fun a => dropDelimited (g a)) encIn encBits
      (fun a => (encIn a).length) (fun a => (encIn a).length) := by
  refine ⟨((ComputableInOWithOutput.of_linear (.of_undelimit (f := undelimit) (encIn := encBits)
      (encMid := encBits) fun _ => rfl)).comp hg).mono 2 (fun a => ?_) (fun a => ?_),
    ((ComputableInOWithOutput.of_linear (.of_dropDelimited (f := dropDelimited) (encIn := encBits)
      (encMid := encBits) fun _ => rfl)).comp hg).mono 2 (fun a => ?_) (fun a => ?_)⟩
  all_goals
    have := hlen a
    simp only [encBits_apply]
    omega

private def CutBudgetCfg.optCnfsOfHeader (cfg : CutBudgetCfg)
    (p : List Bool × List Bool) : Option (List (CNF ℕ)) :=
  if (undelimit p.2).length ≤ cfg.headerCap p.1 then
    cfg.headerToCNFs p.1 (undelimit p.2)
  else none

private def CutBudgetCfg.verifyHeaderAndStream (cfg : CutBudgetCfg)
    (ℓ_u : CNF ℕ → ℕ) (V_u : CNF ℕ × List Bool → Bool) (p : List Bool × List Bool) : Bool :=
  if (cfg.optCnfsOfHeader p).isSome then
    (((cfg.optCnfsOfHeader p).getD []).foldl
      (verifyStreamStep ℓ_u V_u) (true, dropDelimited p.2)).1
  else false

attribute [local irreducible] ComputableInOWithOutput in
private theorem computableInO_verifyStreamStep
    {ℓ_u : CNF ℕ → ℕ} {V_u : CNF ℕ × List Bool → Bool}
    {Tℓ Sℓ : CNF ℕ → ℕ} {Tv Sv : CNF ℕ × List Bool → ℕ}
    (hℓ_u : ComputableInOWithOutput ℓ_u encCNF encUnary Tℓ Sℓ)
    (hV_u : ComputableInOWithOutput V_u (encProd encCNF encBits) encBool Tv Sv) :
    ∃ K_st : ℕ,
      ComputableInOWithOutput
        (fun q : (Bool × List Bool) × CNF ℕ => verifyStreamStep ℓ_u V_u q.1 q.2)
        (encProd (encProd encBool encBits) encCNF) (encProd encBool encBits)
        (fun ⟨(_, rem), φ⟩ => K_st * (rem.length + (encCNF φ).length + Tℓ φ + ℓ_u φ +
          (if (undelimit rem).length = ℓ_u φ then Tv (φ, undelimit rem) else 0) + 1))
        (fun ⟨(_, rem), φ⟩ => K_st * (rem.length + (encCNF φ).length + Tℓ φ + ℓ_u φ +
          (if (undelimit rem).length = ℓ_u φ then Tv (φ, undelimit rem) else 0) + 1)) := by
  let St := Bool × List Bool
  let encSt := encProd encBool encBits
  let StepIn := St × CNF ℕ
  let encStep := encProd encSt encCNF
  have hst := ComputableInOWithOutput.fst encSt encCNF
  have hφ := ComputableInOWithOutput.snd encSt encCNF
  have hacc := (ComputableInOWithOutput.fst encBool encBits).comp_linear hst
  have hrest := (ComputableInOWithOutput.snd encBool encBits).comp_linear hst
  obtain ⟨hu, hdrop⟩ := computableInO_delim_comp hrest fun q => by
    have h1 := length_le_encProd_left encSt encCNF q
    have h2 := length_le_encProd_right encBool encBits q.1
    simp only [encBits_apply] at h2
    exact h2.trans h1
  have huLenBin := ComputableInOWithOutput.lengthNat.comp hu
  have hℓBin := ComputableInOWithOutput.unaryToNat.comp ((computableInO_space_le_time hℓ_u).comp hφ)
  have heqNat_pt : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
      (encProd encNat encNat) encBool := by polytime
  obtain ⟨Teq, Seq, hTeq, hSeq, heqNatO⟩ := heqNat_pt.exists_computableInO
  obtain ⟨K_eq, hTeq_lin⟩ := exists_lin_bound_encNat_pair hTeq hSeq
  have hstepO := (hacc.ite ((heqNatO.comp (huLenBin.prod hℓBin)).ite
    (((computableInO_space_le_time hV_u).comp (hφ.prod hu)).ite
      ((ComputableInOWithOutput.const (encMid := encBool) true).prod hdrop)
      (ComputableInOWithOutput.const (false, ([] : List Bool))))
    (ComputableInOWithOutput.const (false, ([] : List Bool))))
    (ComputableInOWithOutput.const (false, ([] : List Bool)))).of_enc_eq
    (g := fun q : StepIn => verifyStreamStep ℓ_u V_u q.1 q.2)
    fun q => congrArg encSt
      (by simp only [verifyStreamStep, decide_eq_true_eq, Function.comp_apply])
  refine ⟨K_eq + 50, hstepO.mono_le (fun ⟨⟨acc, rem⟩, φ⟩ => ?_) (fun ⟨⟨acc, rem⟩, φ⟩ => ?_)⟩
  all_goals
    have hstep_len : (encProd encSt encCNF ((acc, rem), φ)).length =
        2 * rem.length + (encCNF φ).length + 7 := by enc_len [encSt]
    have hunf_le := length_undelimit_le rem
    obtain ⟨hT_q, hS_q⟩ := hTeq_lin (undelimit rem).length (ℓ_u φ)
    have hmul := Nat.mul_le_mul_left K_eq
      (by omega : (undelimit rem).length + ℓ_u φ + 1 ≤ rem.length + ℓ_u φ + 1)
    dsimp only [Function.comp_apply]
    simp only [decide_eq_true_eq]
    split_ifs <;> nlinarith only [hstep_len, hunf_le, hT_q.trans hmul, hS_q.trans hmul]

attribute [local irreducible] ComputableInOWithOutput in
private theorem computableInO_optCnfsOfHeader (cfg : CutBudgetCfg) :
    ∃ (Ccap_v dcap_v K_opt : ℕ) (E_max P_opt : ℕ → ℕ)
      (T_opt S_opt : List Bool × List Bool → ℕ),
      PolynomiallyBounded E_max ∧ (∀ {a b}, a ≤ b → E_max a ≤ E_max b) ∧
      PolynomiallyBounded P_opt ∧ (∀ {a b}, a ≤ b → P_opt a ≤ P_opt b) ∧
      (∀ x, cfg.headerCap x ≤ Ccap_v * (x.length + 1) ^ dcap_v) ∧
      (∀ x hdr cnfs, hdr.length ≤ cfg.headerCap x →
        cfg.headerToCNFs x hdr = some cnfs → (encList encCNF cnfs).length ≤ E_max x.length) ∧
      (∀ p, (encList encCNF ((cfg.optCnfsOfHeader p).getD [])).length ≤ E_max p.1.length) ∧
      ComputableInOWithOutput cfg.optCnfsOfHeader
        (encProd encBits encBits) (encOption (encList encCNF)) T_opt S_opt ∧
      (∀ p, T_opt p ≤ P_opt p.1.length + K_opt * p.2.length) := by
  have hcomp_hdr := computableInPolyTime_headerToCNFs cfg
  obtain ⟨Th, Sh, hTh, _, hhdrO⟩ := hcomp_hdr.exists_computableInO
  obtain ⟨Ch_t, dh_t, hTh_le⟩ := hTh.exists_le
  obtain ⟨_, d_out, hdeg_hdr⟩ := hcomp_hdr.exists_degree
  obtain ⟨Ch_o, hCh_o⟩ := hdeg_hdr.2
  obtain ⟨_, _, hcap_pt⟩ := computableInPolyTime_witnessBudgets cfg
  obtain ⟨Tcap, Scap, hTcap, _, hcapO⟩ := hcap_pt.exists_computableInO
  obtain ⟨Ccap_t, dcap_t, hTcap_le⟩ := hTcap.exists_le
  obtain ⟨Ccap_v, dcap_v, hcap_val⟩ := hcap_pt.polyBounded.exists_le
  let encXW := encProd encBits encBits
  have hxXW := ComputableInOWithOutput.fst encBits encBits
  have hwXW := ComputableInOWithOutput.snd encBits encBits
  obtain ⟨hhdrXW, _⟩ := computableInO_delim_comp hwXW fun p => by
    simpa only [encBits_apply] using length_le_encProd_right encBits encBits p
  have hleNat_pt : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
      (encProd encNat encNat) encBool := by polytime
  obtain ⟨Tle, Sle, hTle, hSle, hleNatO⟩ := hleNat_pt.exists_computableInO
  obtain ⟨K_le, hTle_lin⟩ := exists_lin_bound_encNat_pair hTle hSle
  have hoptO := ((hleNatO.comp ((ComputableInOWithOutput.lengthNat.comp hhdrXW).prod
      (ComputableInOWithOutput.unaryToNat.comp (hcapO.comp hxXW)))).ite
    (hhdrO.comp (hxXW.prod hhdrXW))
    (ComputableInOWithOutput.const (encMid := encOption (encList encCNF)) none)).of_enc_eq
    (g := cfg.optCnfsOfHeader) fun p => congrArg (encOption (encList encCNF))
      (by simp only [CutBudgetCfg.optCnfsOfHeader, decide_eq_true_eq, Function.comp_apply])
  let H_poly (n : ℕ) : ℕ := 2 * n + 1 + Ccap_v * (n + 1) ^ dcap_v
  let E_max (n : ℕ) : ℕ := Ch_o * (H_poly n + 1) ^ d_out + 1
  let P_opt (n : ℕ) : ℕ :=
    8 * (2 * n + 1) + Ccap_t * (n + 1) ^ dcap_t + (K_le + 1) * (Ccap_v * (n + 1) ^ dcap_v + 1) +
      Ch_t * (H_poly n + 1) ^ dh_t + 4
  have hH_poly : PolynomiallyBounded H_poly := by
    dsimp only [H_poly]
    fun_prop
  have hcap_le_x (x : List Bool) : cfg.headerCap x ≤ Ccap_v * (x.length + 1) ^ dcap_v := by
    simpa only [encBits_apply] using hcap_val x
  have hhdr_enc_le (x hdr : List Bool) (hle : hdr.length ≤ cfg.headerCap x) :
      (encProd encBits encBits (x, hdr)).length ≤ H_poly x.length := by
    have hc := hcap_le_x x
    enc_len [H_poly]
  have hhdr_cnfs (x hdr : List Bool) (cnfs : List (CNF ℕ))
      (hle : hdr.length ≤ cfg.headerCap x) (hsome : cfg.headerToCNFs x hdr = some cnfs) :
      (encList encCNF cnfs).length ≤ E_max x.length := by
    have h1 := hCh_o (x, hdr)
    dsimp only at h1
    rw [hsome, encOption_some, List.length_cons] at h1
    have h2 := hhdr_enc_le x hdr hle
    have h3 : (encList encCNF cnfs).length + 1 ≤ Ch_o * (H_poly x.length + 1) ^ d_out :=
      h1.trans (by gcongr)
    dsimp only [E_max]
    omega
  refine ⟨Ccap_v, dcap_v, K_le + 8, E_max, P_opt, _, _,
    by
      dsimp only [E_max]
      fun_prop,
    fun hab => by
      dsimp only [E_max, H_poly]
      gcongr,
    by
      dsimp only [P_opt]
      fun_prop,
    fun hab => by
      dsimp only [P_opt, H_poly]
      gcongr,
    hcap_le_x, hhdr_cnfs, fun p => ?_, hoptO, fun p => ?_⟩
  · cases hc : cfg.optCnfsOfHeader p with
    | none => simp [encList_nil, E_max]
    | some cs =>
      dsimp only [CutBudgetCfg.optCnfsOfHeader] at hc
      split_ifs at hc with hle
      exact hhdr_cnfs p.1 (undelimit p.2) cs hle hc
  · let n := p.1.length
    have hxw : (encXW p).length = 2 * n + 1 + p.2.length := by
      simp only [encXW, n, length_encProd, encBits_apply]
    have hunf := length_undelimit_le p.2
    have hTcap_bd : Tcap p.1 ≤ Ccap_t * (n + 1) ^ dcap_t := by
      simpa only [encBits_apply] using hTcap_le p.1
    have hcap_bd : cfg.headerCap p.1 ≤ Ccap_v * (n + 1) ^ dcap_v := hcap_le_x p.1
    have hTle_bd : Tle ((undelimit p.2).length, cfg.headerCap p.1) ≤
        K_le * (p.2.length + (Ccap_v * (n + 1) ^ dcap_v + 1)) :=
      (hTle_lin _ _).1.trans (Nat.mul_le_mul_left K_le (by omega))
    have hTh_if :
        (if decide ((undelimit p.2).length ≤ cfg.headerCap p.1) = true
          then (encXW p).length + (encXW p).length + Th (p.1, undelimit p.2)
          else (encXW p).length) ≤
        2 * (encXW p).length + Ch_t * (H_poly n + 1) ^ dh_t := by
      split_ifs with hle
      · have h2 := hhdr_enc_le p.1 (undelimit p.2) (of_decide_eq_true hle)
        have h3 : Th (p.1, undelimit p.2) ≤ Ch_t * (H_poly n + 1) ^ dh_t :=
          (hTh_le _).trans (by gcongr)
        omega
      · omega
    dsimp only [Function.comp_apply, P_opt, encXW] at hxw hTh_if ⊢
    nlinarith only [hxw, hunf, hTcap_bd, hcap_bd, hTle_bd, hTh_if]

private theorem verifyHeaderAndStream_T_unsat_le (cfg : CutBudgetCfg)
    (hK1 : 1 ≤ cfg.K_dep) (hK : cfg.K_dep ≤ cfg.K_chk)
    {δ : ℝ} (hδ : 0 ≤ δ) {e_u c_u : ℕ} {E_max : ℕ → ℕ}
    {ℓ_u : CNF ℕ → ℕ} {Tℓ : CNF ℕ → ℕ} {Tv : CNF ℕ × List Bool → ℕ}
    (ht_u : ∀ (a : CNF ℕ) (w : List Bool), w.length = ℓ_u a →
      ((encCNF a).length + Tℓ a + Tv (a, w) : ℝ) ≤
        c_u * (2 ^ (δ * (a.numVars : ℝ)) * (((encCNF a).length : ℝ) + 1) ^ e_u) + c_u)
    {x hdr : List Bool} {cnfs : List (CNF ℕ)}
    (henc : (encList encCNF cnfs).length ≤ E_max x.length)
    (hsome : cfg.headerToCNFs x hdr = some cnfs)
    {φ : CNF ℕ} (hφ : φ ∈ cnfs) {u : List Bool} (hu : u.length = ℓ_u φ) :
    (encCNF φ).length + Tℓ φ + Tv (φ, u) ≤
      ⌈(c_u : ℝ) * ((2 : ℝ) ^ (δ *
        (((cfg.spec.layout x).τ + 3 * cfg.cutBudget x : ℕ) : ℝ)) *
        ((E_max x.length : ℝ) + 1) ^ e_u) + c_u⌉₊ := by
  have hnv : (φ.numVars : ℝ) ≤ (((cfg.spec.layout x).τ + 3 * cfg.cutBudget x : ℕ) : ℝ) := by
    exact_mod_cast ((headerToCNFs_sound cfg hK1 hK x hdr cnfs hsome).1 φ hφ).2
  have hlen_φ : ((encCNF φ).length : ℝ) ≤ (E_max x.length : ℝ) := by
    exact_mod_cast (length_le_encList_of_mem encCNF hφ).trans henc
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  refine Nat.cast_le (α := ℝ) |>.mp (le_trans ?_ (Nat.le_ceil _))
  push_cast at hnv ⊢
  exact (ht_u φ u hu).trans (by gcongr)

private theorem verifyHeaderAndStream_fold_mul_le {K_st c_ℓ_len lenW E T lenCs encCs : ℕ}
    (hlen : lenCs ≤ E) (henc : encCs ≤ E) :
    (lenCs + 1) * (K_st * (lenW + E + (c_ℓ_len + 2) * (T + 1) + 1) + (lenW + 3) + encCs) ≤
      (K_st * (c_ℓ_len + 3) + 4) * (E + 1) * (lenW + E + T + 1) := by
  have h1 : lenW + E + (c_ℓ_len + 2) * (T + 1) + 1 ≤ (c_ℓ_len + 3) * (lenW + E + T + 1) := by
    nlinarith
  have h2 := Nat.mul_le_mul_left K_st h1
  have hR : K_st * (lenW + E + (c_ℓ_len + 2) * (T + 1) + 1) + (lenW + 3) + encCs ≤
      (K_st * (c_ℓ_len + 3) + 4) * (lenW + E + T + 1) := by nlinarith only [h2, henc]
  exact (Nat.mul_le_mul (Nat.add_le_add_right hlen 1) hR).trans_eq (by ring)

private theorem verifyHeaderAndStream_fold_step_le (cfg : CutBudgetCfg)
    (K_st c_ℓ_len : ℕ) {E_max T_unsat : List Bool → ℕ}
    {ℓ_u : CNF ℕ → ℕ} {V_u : CNF ℕ × List Bool → Bool}
    {Tℓ : CNF ℕ → ℕ} {Tv : CNF ℕ × List Bool → ℕ}
    (hℓ_len : ∀ φ, (encUnary (ℓ_u φ)).length ≤ c_ℓ_len * (Tℓ φ + 1))
    (hcnfs_enc_bd : ∀ p, (encList encCNF ((cfg.optCnfsOfHeader p).getD [])).length ≤ E_max p.1)
    (hT_unsat_hdr : ∀ (x hdr : List Bool) (cnfs : List (CNF ℕ)),
      hdr.length ≤ cfg.headerCap x →
      cfg.headerToCNFs x hdr = some cnfs →
      ∀ φ ∈ cnfs, ∀ u : List Bool, u.length = ℓ_u φ →
        (encCNF φ).length + Tℓ φ + Tv (φ, u) ≤ T_unsat x)
    (p : List Bool × List Bool) (i : ℕ)
    (hi : i < ((cfg.optCnfsOfHeader p).getD []).length) :
    let st :=
      (((cfg.optCnfsOfHeader p).getD []).take i).foldl
        (verifyStreamStep ℓ_u V_u) (true, dropDelimited p.2)
    let φ := ((cfg.optCnfsOfHeader p).getD [])[i]'hi
    K_st * (st.2.length + (encCNF φ).length + Tℓ φ + ℓ_u φ +
      (if (undelimit st.2).length = ℓ_u φ then Tv (φ, undelimit st.2) else 0) + 1) ≤
      K_st * (p.2.length + E_max p.1 + (c_ℓ_len + 2) * (T_unsat p.1 + 1) + 1) := by
  intro st φ
  have hφ : φ ∈ (cfg.optCnfsOfHeader p).getD [] := List.getElem_mem hi
  have hst_len := (foldl_verifyStreamStep_length_le ℓ_u V_u
    (((cfg.optCnfsOfHeader p).getD []).take i)
    (true, dropDelimited p.2)).trans (length_dropDelimited_le p.2)
  have hφ_len := (length_le_encList_of_mem encCNF hφ).trans (hcnfs_enc_bd p)
  have hopt_T (u : List Bool) (hu : u.length = ℓ_u φ) :
      (encCNF φ).length + Tℓ φ + Tv (φ, u) ≤ T_unsat p.1 := by
    clear_value φ
    cases hc : cfg.optCnfsOfHeader p with
    | none =>
      rw [hc] at hφ
      exact nomatch hφ
    | some cs =>
      rw [hc, Option.getD_some] at hφ
      dsimp only [CutBudgetCfg.optCnfsOfHeader] at hc
      split_ifs at hc with hle
      exact hT_unsat_hdr p.1 (undelimit p.2) cs hle hc φ hφ u hu
  have hTℓ_le : Tℓ φ ≤ T_unsat p.1 := by
    have := hopt_T (List.replicate (ℓ_u φ) false) List.length_replicate
    omega
  have hℓ_le : ℓ_u φ ≤ c_ℓ_len * (T_unsat p.1 + 1) := by
    have h2 : ℓ_u φ ≤ c_ℓ_len * (Tℓ φ + 1) := by
      simpa only [encUnary_apply, List.length_replicate] using hℓ_len φ
    exact h2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hTℓ_le 1))
  have hTv_if :
      (if (undelimit st.2).length = ℓ_u φ then Tv (φ, undelimit st.2) else 0) ≤ T_unsat p.1 := by
    split_ifs with heq
    · have := hopt_T (undelimit st.2) heq
      omega
    · exact Nat.zero_le _
  exact Nat.mul_le_mul_left K_st (by nlinarith)

attribute [local irreducible] ComputableInOWithOutput in
private theorem computableInO_verifyHeaderAndStream (cfg : CutBudgetCfg)
    (hK1 : 1 ≤ cfg.K_dep) (hK : cfg.K_dep ≤ cfg.K_chk)
    {δ : ℝ} (hδ : 0 ≤ δ) {e_u c_u : ℕ}
    {ℓ_u : CNF ℕ → ℕ} {V_u : CNF ℕ × List Bool → Bool}
    {Tℓ Sℓ : CNF ℕ → ℕ} {Tv Sv : CNF ℕ × List Bool → ℕ}
    (hℓ_u : ComputableInOWithOutput ℓ_u encCNF encUnary Tℓ Sℓ)
    (hV_u : ComputableInOWithOutput V_u (encProd encCNF encBits) encBool Tv Sv)
    (ht_u : ∀ (a : CNF ℕ) (w : List Bool), w.length = ℓ_u a →
      ((encCNF a).length + Tℓ a + Tv (a, w) : ℝ) ≤
        c_u * (2 ^ (δ * (a.numVars : ℝ)) * (((encCNF a).length : ℝ) + 1) ^ e_u) + c_u) :
    ∃ (Ccap_v dcap_v c_ℓ_len C_ver : ℕ) (E_max P_ver : ℕ → ℕ)
      (T_ver S_ver : List Bool × List Bool → ℕ),
      PolynomiallyBounded E_max ∧ (∀ {a b}, a ≤ b → E_max a ≤ E_max b) ∧
      PolynomiallyBounded P_ver ∧ (∀ {a b}, a ≤ b → P_ver a ≤ P_ver b) ∧
      (∀ x, cfg.headerCap x ≤ Ccap_v * (x.length + 1) ^ dcap_v) ∧
      (∀ x hdr cnfs, hdr.length ≤ cfg.headerCap x →
        cfg.headerToCNFs x hdr = some cnfs → (encList encCNF cnfs).length ≤ E_max x.length) ∧
      (∀ x hdr cnfs, hdr.length ≤ cfg.headerCap x →
        cfg.headerToCNFs x hdr = some cnfs →
        ∀ φ ∈ cnfs, ℓ_u φ ≤ c_ℓ_len *
          (⌈(c_u : ℝ) *
            ((2 : ℝ) ^ (δ * (((cfg.spec.layout x).τ + 3 * cfg.cutBudget x : ℕ) : ℝ)) *
            ((E_max x.length : ℝ) + 1) ^ e_u) + c_u⌉₊ + 1)) ∧
      ComputableInOWithOutput (cfg.verifyHeaderAndStream ℓ_u V_u)
        (encProd encBits encBits) encBool T_ver S_ver ∧
      (∀ p : List Bool × List Bool,
        T_ver p ≤ P_ver p.1.length + C_ver * (E_max p.1.length + 1) *
          (p.2.length + E_max p.1.length +
            ⌈(c_u : ℝ) *
              ((2 : ℝ) ^ (δ * (((cfg.spec.layout p.1).τ + 3 * cfg.cutBudget p.1 : ℕ) : ℝ)) *
              ((E_max p.1.length : ℝ) + 1) ^ e_u) + c_u⌉₊ + 1)) := by
  obtain ⟨c_ℓ_len, hℓ_len⟩ := hℓ_u.length_le_time
  obtain ⟨Ccap_v, dcap_v, K_opt, E_max, P_opt, T_opt, S_opt, hE_poly, hE_mono, hP_opt_poly,
    hP_opt_mono, hcap_le_x, hhdr_cnfs, hcnfs_enc_bd, hoptO, hT_opt_le⟩ :=
    computableInO_optCnfsOfHeader cfg
  obtain ⟨K_st, hstepO⟩ := computableInO_verifyStreamStep hℓ_u hV_u
  let encXW := encProd encBits encBits
  let encSt := encProd encBool encBits
  obtain ⟨_, hustrXW⟩ :=
    computableInO_delim_comp (ComputableInOWithOutput.snd encBits encBits) fun p => by
    simpa only [encBits_apply] using length_le_encProd_right encBits encBits p
  obtain ⟨Toe, Soe, hToe, _, hoptGetDO⟩ :=
    (by polytime : ComputableInPolyTime (fun o : Option (List (CNF ℕ)) => o.getD [])
      (encOption (encList encCNF)) (encList encCNF)).exists_computableInO
  obtain ⟨Coe_t, doe_t, hToe_le⟩ := hToe.exists_le
  let T_unsat (x : List Bool) : ℕ :=
    ⌈(c_u : ℝ) * ((2 : ℝ) ^ (δ * (((cfg.spec.layout x).τ + 3 * cfg.cutBudget x : ℕ) : ℝ)) *
      ((E_max x.length : ℝ) + 1) ^ e_u) + c_u⌉₊
  have hT_unsat_hdr (x hdr : List Bool) (cnfs : List (CNF ℕ))
      (hle : hdr.length ≤ cfg.headerCap x) (hsome : cfg.headerToCNFs x hdr = some cnfs)
      (φ : CNF ℕ) (hφ : φ ∈ cnfs) (u : List Bool) (hu : u.length = ℓ_u φ) :
      (encCNF φ).length + Tℓ φ + Tv (φ, u) ≤ T_unsat x :=
    verifyHeaderAndStream_T_unsat_le cfg hK1 hK hδ ht_u (hhdr_cnfs x hdr cnfs hle hsome) hsome
      hφ hu
  have hℓ_bd_hdr (x hdr : List Bool) (cnfs : List (CNF ℕ))
      (hle : hdr.length ≤ cfg.headerCap x) (hsome : cfg.headerToCNFs x hdr = some cnfs)
      (φ : CNF ℕ) (hφ : φ ∈ cnfs) : ℓ_u φ ≤ c_ℓ_len * (T_unsat x + 1) := by
    have h1 := hT_unsat_hdr x hdr cnfs hle hsome φ hφ
      (List.replicate (ℓ_u φ) false) List.length_replicate
    have h2 : ℓ_u φ ≤ c_ℓ_len * (Tℓ φ + 1) := by
      simpa only [encUnary_apply, List.length_replicate] using hℓ_len φ
    exact h2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (by omega) 1))
  let R_fold (p : List Bool × List Bool) : ℕ :=
    K_st * (p.2.length + E_max p.1.length + (c_ℓ_len + 2) * (T_unsat p.1 + 1) + 1)
  have hfold_step := verifyHeaderAndStream_fold_step_le cfg K_st c_ℓ_len
    (E_max := fun x => E_max x.length) (T_unsat := T_unsat) (V_u := V_u)
    hℓ_len hcnfs_enc_bd hT_unsat_hdr
  have hfoldO :=
    ComputableInOWithOutput.foldl (encA := encCNF) (encL := encList encCNF) (encB := encSt)
    (list := fun p : List Bool × List Bool => (cfg.optCnfsOfHeader p).getD [])
    (init := fun p => (true, dropDelimited p.2)) (step := verifyStreamStep ℓ_u V_u)
    (hoptGetDO.comp hoptO)
      ((ComputableInOWithOutput.const (encMid := encBool) true).prod hustrXW) hstepO
    (R := R_fold) (Q := R_fold) (B := fun p => p.2.length + 3) hfold_step hfold_step fun p i _ => by
      have hst := (foldl_verifyStreamStep_length_le ℓ_u V_u
        (((cfg.optCnfsOfHeader p).getD []).take i)
        (true, dropDelimited p.2)).trans (length_dropDelimited_le p.2)
      enc_len [encSt]
  have hV_mainO := (((ComputableInDegree.isSome (encList encCNF)).inO_one.comp hoptO).ite
    hfoldO.fst' (ComputableInOWithOutput.const (encMid := encBool) false)).of_enc_eq
    (g := cfg.verifyHeaderAndStream ℓ_u V_u) fun p =>
      congrArg encBool (by simp only [CutBudgetCfg.verifyHeaderAndStream, Function.comp_apply])
  let P_ver (n : ℕ) : ℕ :=
    2 * P_opt n + 4 * (2 * n + 1) + E_max n + Coe_t * (E_max n + 2) ^ doe_t + 6
  let C_ver : ℕ := 2 * K_opt + K_st * (c_ℓ_len + 3) + 12
  refine ⟨Ccap_v, dcap_v, c_ℓ_len, C_ver, E_max, P_ver, _, _, hE_poly, hE_mono,
    by
      dsimp only [P_ver]
      fun_prop,
    fun hab => by
      have := hP_opt_mono hab
      have := hE_mono hab
      dsimp only [P_ver]
      gcongr,
    hcap_le_x, hhdr_cnfs, hℓ_bd_hdr, hV_mainO, fun p => ?_⟩
  let n := p.1.length
  have hxw : (encXW p).length = 2 * n + 1 + p.2.length := by
    simp only [encXW, n, length_encProd, encBits_apply]
  have hTopt := hT_opt_le p
  have hopt_enc : (encOption (encList encCNF) (cfg.optCnfsOfHeader p)).length ≤ E_max n + 1 := by
    have hc := hcnfs_enc_bd p
    cases h : cfg.optCnfsOfHeader p with
    | none => simp [encOption_none]
    | some cs =>
      rw [h, Option.getD_some] at hc
      rw [encOption_some, List.length_cons]
      dsimp only [n]
      omega
  have hToe_bd : Toe (cfg.optCnfsOfHeader p) ≤ Coe_t * (E_max n + 2) ^ doe_t :=
    (hToe_le _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hopt_enc 1) _))
  have hcnfs_len := (SizedListEncoding.length_le (encA := encCNF) (encL := encList encCNF)
    ((cfg.optCnfsOfHeader p).getD [])).trans (hcnfs_enc_bd p)
  have hfold_mul := verifyHeaderAndStream_fold_mul_le (K_st := K_st) (c_ℓ_len := c_ℓ_len)
    (lenW := p.2.length) (T := T_unsat p.1) hcnfs_len (hcnfs_enc_bd p)
  have hlin_mul : 2 * (K_opt * p.2.length) + 8 * p.2.length ≤
      (2 * K_opt + 8) * (E_max n + 1) * (p.2.length + E_max n + T_unsat p.1 + 1) := by
    have h1 : p.2.length ≤ (E_max n + 1) * (p.2.length + E_max n + T_unsat p.1 + 1) := by nlinarith
    have := Nat.mul_le_mul_left (2 * K_opt + 8) h1
    linarith
  have hC_split : C_ver * (E_max n + 1) * (p.2.length + E_max n + T_unsat p.1 + 1) =
      (2 * K_opt + 8) * (E_max n + 1) * (p.2.length + E_max n + T_unsat p.1 + 1) +
      (K_st * (c_ℓ_len + 3) + 4) * (E_max n + 1) * (p.2.length + E_max n + T_unsat p.1 + 1) := by
    dsimp only [C_ver]
    ring
  change _ ≤ _
  dsimp only [Function.comp_apply, P_ver, n, T_unsat, R_fold] at *
  rw [show (encProd encBits encBits p).length = (encXW p).length from rfl]
  split_ifs <;> omega

/-! ### Unified `NTIME` simulation step from cut-bounded witness circuits -/

private theorem T_unsat_rpow_le {M C₀ c_u e_u : ℕ} {δ : ℝ} (hM : 4 ≤ M)
    {V n E : ℕ} (hrate : δ * (V : ℝ) ≤ (1 - 2 / (M : ℝ)) * (n : ℝ) + C₀) :
    ((⌈(c_u : ℝ) * ((2 : ℝ) ^ (δ * (V : ℝ)) * ((E : ℝ) + 1) ^ e_u) + c_u⌉₊ : ℕ) : ℝ) ≤
      (((c_u * 2 ^ C₀ + c_u + 1) * (E + 1) ^ e_u + 1 : ℕ) : ℝ) *
        (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (n : ℝ)) := by
  have hpow_le : (2 : ℝ) ^ (δ * (V : ℝ)) ≤
      (2 : ℝ) ^ C₀ * (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_comm]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hrate
  have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (n : ℝ)) :=
    Real.one_le_rpow (by norm_num) <| mul_nonneg
      (sub_nonneg.mpr ((div_le_one (by cast_linarith)).mpr (by cast_linarith))) (Nat.cast_nonneg _)
  have hE_ge1 : (1 : ℝ) ≤ ((E : ℝ) + 1) ^ e_u :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) E])
  have hceil_le := (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ (c_u : ℝ) * ((2 : ℝ) ^ (δ * (V : ℝ)) * ((E : ℝ) + 1) ^ e_u) + c_u)).le
  have hstep1 : (c_u : ℝ) * ((2 : ℝ) ^ (δ * (V : ℝ)) * ((E : ℝ) + 1) ^ e_u) ≤
      (c_u : ℝ) * ((2 : ℝ) ^ C₀ * (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (n : ℝ)) *
        ((E : ℝ) + 1) ^ e_u) := by gcongr
  have hstep2 : (c_u : ℝ) + 1 ≤
      ((c_u : ℝ) + 1) * ((E : ℝ) + 1) ^ e_u * (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (n : ℝ)) := by
    have := one_le_mul_of_one_le_of_one_le hE_ge1 h2pow_ge1
    nlinarith [Nat.cast_nonneg (α := ℝ) c_u]
  cast_nlinarith

private theorem poly_mul_rpow_le_two_pow {M Q₀ n : ℕ} (hM : 4 ≤ M)
    {P : ℕ → ℕ} (hP_mono : ∀ {a b}, a ≤ b → P a ≤ P b)
    (hQ₀ : ∀ q ≥ Q₀, P (2 * M * (q + 1)) < 2 ^ q) (hn : 2 * M * Q₀ ≤ n) :
    (P n : ℝ) * (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (n : ℝ)) ≤ ((2 ^ (n - n / M) : ℕ) : ℝ) := by
  have hq_ge : Q₀ ≤ n / (2 * M) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hn)
  have hP_lt : P n ≤ 2 ^ (n / M) :=
    ((hP_mono (Nat.lt_mul_div_succ n (by omega : 0 < 2 * M)).le).trans (hQ₀ _ hq_ge).le).trans
      (Nat.pow_le_pow_right Nat.one_lt_two.le (Nat.div_le_div_left (by omega) (by omega)))
  have hexp_le : (1 - 2 / (M : ℝ)) * (n : ℝ) + ((n / M : ℕ) : ℝ) ≤ ((n - n / M : ℕ) : ℝ) := by
    have hdivR : ((n / M : ℕ) : ℝ) ≤ (n : ℝ) / (M : ℝ) := Nat.cast_div_le
    rw [Nat.cast_sub (Nat.div_le_self n M)]
    have : (1 - 2 / (M : ℝ)) * (n : ℝ) = (n : ℝ) - 2 * ((n : ℝ) / (M : ℝ)) := by ring
    linarith
  calc (P n : ℝ) * (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (n : ℝ))
      ≤ ((2 ^ (n / M) : ℕ) : ℝ) * (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (n : ℝ)) := by gcongr
    _ = (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (n : ℝ) + ((n / M : ℕ) : ℝ)) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_comm, Real.rpow_natCast]; norm_cast
    _ ≤ (2 : ℝ) ^ ((n - n / M : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    _ = ((2 ^ (n - n / M) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast

private theorem poly_mul_two_pow_sub_le {M Q₀ n : ℕ} (hM : 4 ≤ M)
    {P : ℕ → ℕ} (hP_mono : ∀ {a b}, a ≤ b → P a ≤ P b)
    (hQ₀ : ∀ q ≥ Q₀, P (2 * M * (q + 1)) < 2 ^ q) (hn : 2 * M * Q₀ ≤ n) :
    P n * 2 ^ (n - n / M) ≤ 2 ^ (n - n / (2 * M)) := by
  have hq_ge : Q₀ ≤ n / (2 * M) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hn)
  have hP_lt : P n ≤ 2 ^ (n / (2 * M)) :=
    (hP_mono (Nat.lt_mul_div_succ n (by omega : 0 < 2 * M)).le).trans (hQ₀ _ hq_ge).le
  have hsum_exp : (n - n / M) + n / (2 * M) ≤ n - n / (2 * M) := by
    have hdiv2 : n / (2 * M) = (n / M) / 2 := by rw [Nat.mul_comm 2 M, ← Nat.div_div_eq_div_mul]
    have hle_n : n / M ≤ n := Nat.div_le_self n M
    omega
  calc P n * 2 ^ (n - n / M)
      ≤ 2 ^ (n / (2 * M)) * 2 ^ (n - n / M) := by gcongr
    _ = 2 ^ ((n - n / M) + n / (2 * M)) := by rw [mul_comm, ← pow_add]
    _ ≤ 2 ^ (n - n / (2 * M)) := Nat.pow_le_pow_right Nat.one_lt_two.le hsum_exp

private theorem verifyHeaderAndStream_complete_on_ge (cfg : CutBudgetCfg)
    (M Ccap_v dcap_v c_ℓ_len : ℕ)
    (hK1 : 1 ≤ cfg.K_dep) (hK : cfg.K_dep ≤ cfg.K_chk) (hM : 4 ≤ M)
    {ℓ_u : CNF ℕ → ℕ} {V_u : CNF ℕ × List Bool → Bool} {E_max P_unsat : ℕ → ℕ}
    {T_unsat : List Bool → ℕ}
    (hspec_u : ∀ φ : CNF ℕ, φ ∉ KSAT (cfg.K_chk + 1) ↔
      ∃ u : List Bool, u.length = ℓ_u φ ∧ V_u (φ, u) = true)
    (hcap_val : ∀ x, cfg.headerCap x ≤ Ccap_v * (x.length + 1) ^ dcap_v)
    (hhdr_cnfs_enc : ∀ x hdr cnfs, hdr.length ≤ cfg.headerCap x →
      cfg.headerToCNFs x hdr = some cnfs → (encList encCNF cnfs).length ≤ E_max x.length)
    (hℓ_bd_hdr : ∀ x hdr cnfs, hdr.length ≤ cfg.headerCap x →
      cfg.headerToCNFs x hdr = some cnfs → ∀ φ ∈ cnfs, ℓ_u φ ≤ c_ℓ_len * (T_unsat x + 1))
    (hT_rpow : ∀ x, ((T_unsat x : ℕ) : ℝ) ≤
      (P_unsat x.length : ℝ) * (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ)))
    {x : List Bool}
    (hwit_le : ((2 * (Ccap_v * (x.length + 1) ^ dcap_v) + 1 +
        E_max x.length * (2 * c_ℓ_len * (P_unsat x.length + 1) + 1) + P_unsat x.length : ℕ) : ℝ) *
      (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ)) ≤ ((2 ^ (x.length - x.length / M) : ℕ) : ℝ))
    (W : Circuit (fullSignature 2 Bool)
      (packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length) 1)
    (Cut : Finset (Fin W.size))
    (hW_sz : W.size ≤ cfg.sizeBudget x)
    (hCut_card : Cut.card ≤ cfg.cutBudget x)
    (hres_bd : ∀ w : Wire (packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length) W.size,
      (residualWireDep W Cut w).card ≤ cfg.K_dep)
    (hchk_bd : ∀ j : Fin W.size, j ∈ Cut → (gateCheckWireDep W Cut j).card ≤ cfg.K_chk)
    (hsat : (packedFormula (cfg.spec.layout x) cfg.spec.D (x[·]?)).eval
      (fun v => W.eval (fullInterpretation (k := 2))
        (natToBitString (packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length) v) 0) = true) :
    ∃ w : List Bool, w.length = 2 ^ (x.length - x.length / M) ∧
      cfg.verifyHeaderAndStream ℓ_u V_u (x, w) = true := by
  classical
  obtain ⟨hdr, cnfs, hhdr_le, hhdr_some, hunsat⟩ :=
    headerToCNFs_complete cfg hK1 hK x W Cut hW_sz hCut_card hres_bd hchk_bd hsat
  have hex_cert : ∀ φ ∈ cnfs, ∃ u : List Bool, u.length = ℓ_u φ ∧ V_u (φ, u) = true :=
    fun φ hφ => (hspec_u φ).mp (hunsat φ hφ)
  let certs (φ : CNF ℕ) : List Bool := if h : φ ∈ cnfs then Classical.choose (hex_cert φ h) else []
  have hcerts_spec (φ : CNF ℕ) (hφ : φ ∈ cnfs) :
      (certs φ).length = ℓ_u φ ∧ V_u (φ, certs φ) = true := by
    simp only [certs, hφ, ↓reduceDIte]
    exact Classical.choose_spec (hex_cert φ hφ)
  let stream := cnfs.flatMap fun φ => delimit (certs φ)
  let w_core := delimit hdr ++ stream
  have hcnfs_len' : cnfs.length ≤ E_max x.length :=
    (SizedListEncoding.length_le (encA := encCNF) (encL := encList encCNF) cnfs).trans
      (hhdr_cnfs_enc x hdr cnfs hhdr_le hhdr_some)
  have hstream_le : stream.length ≤ E_max x.length * (2 * c_ℓ_len * (T_unsat x + 1) + 1) := by
    refine (List.length_flatMap_le fun φ hφ => ?_).trans (Nat.mul_le_mul_right _ hcnfs_len')
    rw [length_delimit, (hcerts_spec φ hφ).1]
    have h2ℓ := Nat.mul_le_mul_left 2 (hℓ_bd_hdr x hdr cnfs hhdr_le hhdr_some φ hφ)
    rw [← Nat.mul_assoc] at h2ℓ
    omega
  have hwcore_le : w_core.length ≤ 2 ^ (x.length - x.length / M) := by
    have hcap := hcap_val x
    have hlen_core : w_core.length ≤ 2 * (Ccap_v * (x.length + 1) ^ dcap_v) + 1 +
        E_max x.length * (2 * c_ℓ_len * (T_unsat x + 1) + 1) := by dsimp only [w_core]; enc_len
    set e : ℝ := (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ))
    have h2ge1 : (1 : ℝ) ≤ e := Real.one_le_rpow (by norm_num) <| mul_nonneg
      (sub_nonneg.mpr ((div_le_one (by cast_linarith)).mpr (by cast_linarith))) (Nat.cast_nonneg _)
    have hT_r := hT_rpow x
    have hcast : ((w_core.length : ℕ) : ℝ) ≤
        2 * ((Ccap_v : ℝ) * ((x.length : ℝ) + 1) ^ dcap_v) + 1 +
        (E_max x.length : ℝ) * (2 * (c_ℓ_len : ℝ) * ((T_unsat x : ℝ) + 1) + 1) := by
      exact_mod_cast hlen_core
    have hE_part : (E_max x.length : ℝ) * (2 * (c_ℓ_len : ℝ) * ((T_unsat x : ℝ) + 1) + 1) ≤
        (E_max x.length : ℝ) * ((2 * (c_ℓ_len : ℝ) * ((P_unsat x.length : ℝ) + 1) + 1) * e) := by
      gcongr
      nlinarith [Nat.cast_nonneg (α := ℝ) c_ℓ_len, Nat.cast_nonneg (α := ℝ) (P_unsat x.length)]
    have hcap_mul := le_mul_of_one_le_right
      (by positivity : (0 : ℝ) ≤ 2 * ((Ccap_v : ℝ) * ((x.length : ℝ) + 1) ^ dcap_v) + 1) h2ge1
    have hPu_nn : (0 : ℝ) ≤ (P_unsat x.length : ℝ) * e := by positivity
    have hR : ((w_core.length : ℕ) : ℝ) ≤
        ((2 * (Ccap_v * (x.length + 1) ^ dcap_v) + 1 +
          E_max x.length * (2 * c_ℓ_len * (P_unsat x.length + 1) + 1) +
          P_unsat x.length : ℕ) : ℝ) * e := by cast_linarith
    exact_mod_cast hR.trans hwit_le
  let pad := List.replicate (2 ^ (x.length - x.length / M) - w_core.length) false
  refine ⟨w_core ++ pad, by rw [List.length_append, List.length_replicate]; omega, ?_⟩
  have hw_eq' : w_core ++ pad = delimit hdr ++ (stream ++ pad) := List.append_assoc ..
  have hopt_w : cfg.optCnfsOfHeader (x, w_core ++ pad) = some cnfs := by
    simp only [CutBudgetCfg.optCnfsOfHeader, hw_eq', undelimit_delimit_append, hhdr_le, ↓reduceIte,
      hhdr_some]
  simp only [CutBudgetCfg.verifyHeaderAndStream, hopt_w, Option.isSome_some, ↓reduceIte,
    Option.getD_some]
  rw [hw_eq', dropDelimited_delimit_append]
  exact foldl_verifyStreamStep_complete ℓ_u V_u cnfs certs hcerts_spec pad

private theorem mem_NTIME_large_time_bound {M C_small C_lt2 Clt dlt Cexp_t dexp_t C_ver : ℕ}
    {E_max P_ver P_run : ℕ → ℕ} {Tlt Texp : List Bool → ℕ} {T_ver : List Bool × List Bool → ℕ}
    {T_unsat : List Bool → ℕ} (hM : 4 ≤ M)
    (hP_run_def : ∀ n, P_run n =
      4 * n + 4 + Cexp_t * (n + 1) ^ dexp_t + P_ver n + C_ver * (E_max n + 1) * (E_max n + 3) + 4)
    (hC_lt2 : ∀ q, 2 * Clt * (2 * q + 1 + 1) ^ dlt + 1 ≤ C_lt2 * 2 ^ q)
    {x w : List Bool} (hw_eq : w.length = 2 ^ (x.length - x.length / M))
    (hTlt_le : Tlt x ≤ Clt * (x.length + 1) ^ dlt)
    (hTexp_bd : Texp x ≤ Cexp_t * (x.length + 1) ^ dexp_t)
    (hTunsat : T_unsat x ≤ 2 ^ (x.length - x.length / M))
    (hTver_x : T_ver (x, w) ≤ P_ver x.length + C_ver * (E_max x.length + 1) *
      (w.length + E_max x.length + T_unsat x + 1))
    (hPrun_le : P_run x.length * 2 ^ (x.length - x.length / M) ≤
      2 ^ (x.length - x.length / (2 * M))) :
    let n := x.length
    n + (Tlt x + (Texp x + (n - n / M + 1) * 2 ^ (n - n / M))) +
      (2 * n + 1 + 2 ^ (n - n / M)) +
      (Tlt x + T_ver (x, w)) ≤ (C_small + C_lt2 + 4) * 2 ^ (n - n / (2 * M)) := by
  intro n
  have h2ge1 : 1 ≤ 2 ^ (n - n / M) := Nat.one_le_two_pow
  have hTver_bd :
      T_ver (x, w) ≤ (P_ver n + C_ver * (E_max n + 1) * (E_max n + 3)) * 2 ^ (n - n / M) := by
    rw [hw_eq] at hTver_x
    have hP := Nat.le_mul_of_pos_right (P_ver n) h2ge1
    have hE := Nat.le_mul_of_pos_right (E_max n) h2ge1
    have h2 : C_ver * (E_max n + 1) * (2 ^ (n - n / M) + E_max n + T_unsat x + 1) ≤
        C_ver * (E_max n + 1) * ((E_max n + 3) * 2 ^ (n - n / M)) := by gcongr; linarith
    linarith
  have hTlt_bd : 2 * Tlt x ≤ C_lt2 * 2 ^ (n - n / (2 * M)) := by
    have hpow := Nat.pow_le_pow_left (by omega : n + 1 ≤ 2 * (n / 2) + 1 + 1) dlt
    have hdiv2 : n / 2 ≤ n - n / (2 * M) := by
      have := Nat.div_le_div_left (a := n) (by omega : 2 ≤ 2 * M) (by omega : 0 < 2); omega
    have h1 : 2 * Tlt x ≤ 2 * Clt * (2 * (n / 2) + 1 + 1) ^ dlt + 1 := by nlinarith
    exact (h1.trans (hC_lt2 (n / 2))).trans (by gcongr)
  have hsub_mul :=
    Nat.mul_le_mul_right (2 ^ (n - n / M)) (Nat.add_le_add_right (Nat.sub_le n (n / M)) 1)
  have hsmall_mul := Nat.le_mul_of_pos_right (3 * n + 1 + Cexp_t * (n + 1) ^ dexp_t) h2ge1
  have hbase_le :
      n + Texp x + (n - n / M + 1) * 2 ^ (n - n / M) + (2 * n + 1 + 2 ^ (n - n / M)) +
        T_ver (x, w) ≤ P_run n * 2 ^ (n - n / M) := by rw [hP_run_def]; nlinarith
  have h2tot : 1 ≤ 2 ^ (n - n / (2 * M)) := Nat.one_le_two_pow
  nlinarith only [hbase_le, hPrun_le, hTlt_bd, h2tot]

private theorem mem_NTIME_cutBounded_lang_eq {H : Set (List Bool)} (cfg : CutBudgetCfg)
    (hH_iff : ∀ x, x ∈ H ↔ (packedFormula (cfg.spec.layout x) cfg.spec.D (x[·]?)).Satisfiable)
    (M M₀ Ccap_v dcap_v c_ℓ_len : ℕ)
    (hK1 : 1 ≤ cfg.K_dep) (hK : cfg.K_dep ≤ cfg.K_chk) (hM : 4 ≤ M)
    {E_max P_unsat : ℕ → ℕ} {T_unsat : List Bool → ℕ}
    {ℓ_u : CNF ℕ → ℕ} {V_u : CNF ℕ × List Bool → Bool} {isSmall : List Bool → Bool}
    (hisSmall_iff : ∀ x, x.length < M₀ → (isSmall x = true ↔ x ∈ H))
    (hspec_u : ∀ φ, φ ∉ KSAT (cfg.K_chk + 1) ↔
      ∃ u : List Bool, u.length = ℓ_u φ ∧ V_u (φ, u) = true)
    (hcap_val : ∀ x, cfg.headerCap x ≤ Ccap_v * (x.length + 1) ^ dcap_v)
    (hhdr_cnfs_enc : ∀ x hdr cnfs, hdr.length ≤ cfg.headerCap x →
      cfg.headerToCNFs x hdr = some cnfs → (encList encCNF cnfs).length ≤ E_max x.length)
    (hℓ_bd_hdr : ∀ x hdr cnfs, hdr.length ≤ cfg.headerCap x →
      cfg.headerToCNFs x hdr = some cnfs → ∀ φ ∈ cnfs, ℓ_u φ ≤ c_ℓ_len * (T_unsat x + 1))
    (hT_unsat_rpow : ∀ x, (T_unsat x : ℝ) ≤
      (P_unsat x.length : ℝ) * (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ)))
    (hwit_2pow : ∀ x : List Bool, M₀ ≤ x.length →
      (((2 * (Ccap_v * (x.length + 1) ^ dcap_v) + 1 +
          E_max x.length * (2 * c_ℓ_len * (P_unsat x.length + 1) + 1) +
          P_unsat x.length : ℕ) : ℝ)) *
        (2 : ℝ) ^ ((1 - 2 / (M : ℝ)) * (x.length : ℝ)) ≤
        ((2 ^ (x.length - x.length / M) : ℕ) : ℝ))
    (hwit : ∀ x ∈ H,
      ∃ (W : Circuit (fullSignature 2 Bool)
            (packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length) 1)
          (Cut : Finset (Fin W.size)),
        W.size ≤ cfg.sizeBudget x ∧
        Cut.card ≤ cfg.cutBudget x ∧
        (∀ w : Wire (packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length) W.size,
          (residualWireDep W Cut w).card ≤ cfg.K_dep) ∧
        (∀ j : Fin W.size, j ∈ Cut → (gateCheckWireDep W Cut j).card ≤ cfg.K_chk) ∧
        (packedFormula (cfg.spec.layout x) cfg.spec.D (x[·]?)).eval
          (fun v => W.eval (fullInterpretation (k := 2))
            (natToBitString (packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length) v) 0) =
          true) :
    {x : List Bool | ∃ w : List Bool,
      w.length = (if x.length < M₀ then 0 else 2 ^ (x.length - x.length / M)) ∧
      (if x.length < M₀ then isSmall x
        else cfg.verifyHeaderAndStream ℓ_u V_u (x, w)) = true} = H := by
  ext x
  simp only [Set.mem_ofPred_eq]
  by_cases hlt : x.length < M₀
  · simp only [hlt, ↓reduceIte]
    exact ⟨fun ⟨_, _, h⟩ => (hisSmall_iff x hlt).mp h,
      fun hxH => ⟨[], rfl, (hisSmall_iff x hlt).mpr hxH⟩⟩
  · simp only [hlt, ↓reduceIte]
    refine ⟨fun ⟨w, _, hVm⟩ => ?_, fun hxH => ?_⟩
    · dsimp only [CutBudgetCfg.verifyHeaderAndStream] at hVm
      split_ifs at hVm with hsome
      obtain ⟨cnfs, hcnfs⟩ := Option.isSome_iff_exists.mp hsome
      have hhdr_some : cfg.headerToCNFs x (undelimit w) = some cnfs := by
        dsimp only [CutBudgetCfg.optCnfsOfHeader] at hcnfs
        split_ifs at hcnfs
        exact hcnfs
      rw [hcnfs, Option.getD_some] at hVm
      have ⟨_, hcerts⟩ := foldl_verifyStreamStep_sound ℓ_u V_u cnfs (true, dropDelimited w) hVm
      exact (hH_iff x).mpr ((headerToCNFs_sound cfg hK1 hK x
        (undelimit w) cnfs hhdr_some).2 fun φ hφ => (hspec_u φ).mpr (hcerts φ hφ))
    · obtain ⟨W, Cut, hW_sz, hCut_card, hres_bd, hchk_bd, hsat⟩ := hwit x hxH
      exact verifyHeaderAndStream_complete_on_ge cfg M Ccap_v dcap_v c_ℓ_len hK1 hK hM hspec_u
        hcap_val hhdr_cnfs_enc hℓ_bd_hdr hT_unsat_rpow (hwit_2pow x (Nat.le_of_not_lt hlt))
        W Cut hW_sz hCut_card hres_bd hchk_bd hsat

private theorem mem_NTIME_small_cutoff_O (H : Set (List Bool)) (M₀ : ℕ) :
    ∃ (isSmall : List Bool → Bool) (Tsm Ssm Tlt Slt : List Bool → ℕ)
      (Clt dlt Csm dsm C_lt2 : ℕ),
      (∀ x : List Bool, x.length < M₀ → (isSmall x = true ↔ x ∈ H)) ∧
      ComputableInOWithOutput isSmall encBits encBool Tsm Ssm ∧
      ComputableInOWithOutput
        (fun x : List Bool => decide (x.length < M₀)) encBits encBool Tlt Slt ∧
      (∀ x, Tlt x ≤ Clt * (x.length + 1) ^ dlt) ∧
      (∀ x, Tsm x ≤ Csm * (x.length + 1) ^ dsm) ∧
      (∀ q, 2 * Clt * (2 * q + 1 + 1) ^ dlt + 1 ≤ C_lt2 * 2 ^ q) := by
  classical
  let smallList : List (List Bool) :=
    ((List.range M₀).flatMap BitString.enumList).filter fun y => decide (y ∈ H)
  let isSmall (x : List Bool) : Bool := smallList.any fun y => decide (x = y)
  have hisSmall_iff (x : List Bool) (hx : x.length < M₀) : isSmall x = true ↔ x ∈ H := by
    simp only [isSmall, smallList, List.any_eq_true, List.mem_filter, List.mem_flatMap,
      List.mem_range, BitString.mem_enumList, decide_eq_true_eq]
    exact ⟨fun ⟨_, ⟨_, hy⟩, hxy⟩ => hxy ▸ hy, fun hxH => ⟨x, ⟨⟨x.length, hx, rfl⟩, hxH⟩, rfl⟩⟩
  obtain ⟨Tsm, Ssm, hTsm, _, hisSmallO⟩ :=
    (ComputableInPolyTime.anyConst (encIn := encBits) smallList fun y _ =>
      ComputableInPolyTime.decide_eq' ComputableInPolyTime.id'
        (ComputableInPolyTime.const y)).exists_computableInO
  obtain ⟨Tlt, Slt, hTlt, _, hltM0O⟩ :=
    (by polytime :
      ComputableInPolyTime (fun x : List Bool => decide (x.length < M₀)) encBits encBool
    ).exists_computableInO
  obtain ⟨Clt, dlt, hTlt_le⟩ := hTlt.exists_le
  obtain ⟨Csm, dsm, hTsm_le⟩ := hTsm.exists_le
  obtain ⟨C_lt2, hC_lt2⟩ := ((by fun_prop :
      PolynomiallyBounded (fun n => 2 * Clt * (n + 1) ^ dlt + 1)).comp
    (show PolynomiallyBounded (fun q => 2 * q + 1) by fun_prop)).exists_le_mul_two_pow
  exact ⟨isSmall, Tsm, Ssm, Tlt, Slt, Clt, dlt, Csm, dsm, C_lt2, hisSmall_iff, hisSmallO, hltM0O,
    fun x => by simpa only [encBits_apply] using hTlt_le x,
    fun x => by simpa only [encBits_apply] using hTsm_le x,
    fun q => by simpa only [Function.comp_apply] using hC_lt2 q⟩

private theorem computableInPolyTime_sub_div (M : ℕ) :
    ComputableInPolyTime (fun x : List Bool => x.length - x.length / M) encBits encUnary := by
  have hdiv : ComputableInPolyTime (fun x : List Bool => x.length / M) encBits encUnary :=
    ((ComputableInPolyTime.unary_div_const M).comp (by polytime)).of_enc_eq fun _ => rfl
  polytime

attribute [local irreducible] ComputableInOWithOutput in
private theorem mem_NTIME_of_cutBounded_witness
    {H : Set (List Bool)} (cfg : CutBudgetCfg)
    (hH_iff : ∀ x, x ∈ H ↔ (packedFormula (cfg.spec.layout x) cfg.spec.D (x[·]?)).Satisfiable)
    (M : ℕ) (hK1 : 1 ≤ cfg.K_dep) (hK : cfg.K_dep ≤ cfg.K_chk) (hM : 4 ≤ M)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hKSAT : CoNondetDecidableInExpTime (KSAT (cfg.K_chk + 1)) encCNF CNF.numVars δ)
    (hrate : ∃ C₀ : ℕ, ∀ x : List Bool,
      δ * (((cfg.spec.layout x).τ + 3 * cfg.cutBudget x : ℕ) : ℝ) ≤
        (1 - 2 / (M : ℝ)) * (x.length : ℝ) + C₀)
    (hwit : ∀ x ∈ H,
      ∃ (W : Circuit (fullSignature 2 Bool)
            (packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length) 1)
          (Cut : Finset (Fin W.size)),
        W.size ≤ cfg.sizeBudget x ∧
        Cut.card ≤ cfg.cutBudget x ∧
        (∀ w : Wire (packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length) W.size,
          (residualWireDep W Cut w).card ≤ cfg.K_dep) ∧
        (∀ j : Fin W.size, j ∈ Cut → (gateCheckWireDep W Cut j).card ≤ cfg.K_chk) ∧
        (packedFormula (cfg.spec.layout x) cfg.spec.D (x[·]?)).eval
          (fun v => W.eval (fullInterpretation (k := 2))
            (natToBitString (packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length) v) 0) =
          true) :
    H ∈ NTIME encBits (fun n => 2 ^ (n - n / (2 * M))) := by
  classical
  obtain ⟨e_u, ℓ_u, V_u, Tℓ, Sℓ, Tv, Sv, c_u, hℓ_u, hV_u, ht_u, hspec_u⟩ := hKSAT
  obtain ⟨C₀, hrate_x⟩ := hrate
  obtain ⟨Ccap_v, dcap_v, c_ℓ_len, C_ver, E_max, P_ver, T_ver, S_ver,
    hE_poly, hE_mono, hP_ver_poly, hP_ver_mono, hcap_val, hhdr_cnfs_enc, hℓ_bd_hdr,
    hV_mainO, hT_ver_le⟩ :=
    computableInO_verifyHeaderAndStream cfg hK1 hK hδ hℓ_u hV_u ht_u
  let T_unsat (x : List Bool) : ℕ :=
    ⌈(c_u : ℝ) * ((2 : ℝ) ^ (δ * (((cfg.spec.layout x).τ + 3 * cfg.cutBudget x : ℕ) : ℝ)) *
      ((E_max x.length : ℝ) + 1) ^ e_u) + c_u⌉₊
  obtain ⟨Texp, Sexp, hTexp, _, hexpO⟩ := (computableInPolyTime_sub_div M).exists_computableInO
  obtain ⟨Cexp_t, dexp_t, hTexp_le⟩ := hTexp.exists_le
  have hℓ_bigO := ComputableInOWithOutput.unary_two_pow.comp hexpO
  let P_unsat (n : ℕ) : ℕ := (c_u * 2 ^ C₀ + c_u + 1) * (E_max n + 1) ^ e_u + 1
  let P_wit (n : ℕ) : ℕ :=
    2 * (Ccap_v * (n + 1) ^ dcap_v) + 1 + E_max n * (2 * c_ℓ_len * (P_unsat n + 1) + 1) + P_unsat n
  let P_run (n : ℕ) : ℕ :=
    4 * n + 4 + Cexp_t * (n + 1) ^ dexp_t + P_ver n + C_ver * (E_max n + 1) * (E_max n + 3) + 4
  have hP_unsat_mono {a b : ℕ} (hab : a ≤ b) : P_unsat a ≤ P_unsat b := by
    have := hE_mono hab
    dsimp only [P_unsat]
    gcongr
  have hP_wit_mono {a b : ℕ} (hab : a ≤ b) : P_wit a ≤ P_wit b := by
    have := hE_mono hab
    have := hP_unsat_mono hab
    dsimp only [P_wit]
    gcongr
  have hP_run_mono {a b : ℕ} (hab : a ≤ b) : P_run a ≤ P_run b := by
    have := hP_ver_mono hab
    have := hE_mono hab
    dsimp only [P_run]
    gcongr
  let Q_comb (q : ℕ) : ℕ := P_wit (2 * M * (q + 1)) + P_run (2 * M * (q + 1)) + 1
  have hQ_comb_poly : PolynomiallyBounded Q_comb := by
    have hlin : PolynomiallyBounded (fun q => 2 * M * (q + 1)) := by fun_prop
    have := hE_poly.comp hlin
    have := hP_ver_poly.comp hlin
    dsimp only [Q_comb, P_wit, P_unsat, P_run]
    fun_prop
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp hQ_comb_poly.eventually_lt_two_pow
  let M₀ : ℕ := 2 * M * Q₀
  obtain ⟨isSmall, Tsm, Ssm, Tlt, Slt, Clt, dlt, Csm, dsm, C_lt2, hisSmall_iff, hisSmallO, hltM0O,
    hTlt_le, hTsm_le, hC_lt2⟩ := mem_NTIME_small_cutoff_O H M₀
  let C_small : ℕ := M₀ + 3 * (Clt * (M₀ + 1) ^ dlt) + Csm * (M₀ + 1) ^ dsm + 10 * M₀ + 10
  let ℓ_tot (x : List Bool) : ℕ := if x.length < M₀ then 0 else 2 ^ (x.length - x.length / M)
  let V_tot (p : List Bool × List Bool) : Bool :=
    if p.1.length < M₀ then isSmall p.1 else cfg.verifyHeaderAndStream ℓ_u V_u p
  have hℓ_totO :=
    (hltM0O.ite (ComputableInOWithOutput.const (encMid := encUnary) 0) hℓ_bigO).of_enc_eq
    (g := ℓ_tot) fun x => congrArg encUnary
      (by simp only [ℓ_tot, decide_eq_true_eq, Function.comp_apply])
  have hV_totO := ((hltM0O.comp (ComputableInOWithOutput.fst encBits encBits)).ite
    (hisSmallO.comp (ComputableInOWithOutput.fst encBits encBits)) hV_mainO).of_enc_eq
    (g := V_tot) fun p => congrArg encBool
      (by simp only [V_tot, decide_eq_true_eq, Function.comp_apply])
  have hwit_2pow (x : List Bool) (hn : M₀ ≤ x.length) :=
    poly_mul_rpow_le_two_pow hM hP_wit_mono
      (fun q hq => lt_of_le_of_lt (Nat.le_succ_of_le (Nat.le_add_right _ _)) (hQ₀ q hq)) hn
  rw [← mem_NTIME_cutBounded_lang_eq cfg hH_iff M M₀ Ccap_v dcap_v c_ℓ_len hK1 hK hM hisSmall_iff
    hspec_u hcap_val hhdr_cnfs_enc hℓ_bd_hdr (fun y => T_unsat_rpow_le hM (hrate_x y)) hwit_2pow
    hwit]
  refine setOf_exists_mem_NTIME hℓ_totO hV_totO (C := C_small + C_lt2 + 4) fun x w hw => ?_
  simp only [encBits_apply]
  by_cases hlt : x.length < M₀
  · have hwnil : w = [] := List.length_eq_zero_iff.mp (by simpa [ℓ_tot, hlt] using hw)
    have hxw : (encProd encBits encBits (x, w)).length = 2 * x.length + 1 := by simp [hwnil]
    have hTlt_x : Tlt x ≤ Clt * (M₀ + 1) ^ dlt := (hTlt_le x).trans (by gcongr)
    have hTsm_x : Tsm x ≤ Csm * (M₀ + 1) ^ dsm := (hTsm_le x).trans (by gcongr)
    have h2pos : 1 ≤ 2 ^ (x.length - x.length / (2 * M)) := Nat.one_le_two_pow
    simp only [hlt, decide_true, ↓reduceIte, hxw, Function.comp_apply]
    have hCsm : x.length + Tlt x + 0 + (2 * x.length + 1) + Tlt x +
        ((2 * x.length + 1) + Tsm x) ≤ C_small := by
      dsimp only [C_small]
      omega
    nlinarith only [hCsm, h2pos]
  · have hn : M₀ ≤ x.length := Nat.le_of_not_lt hlt
    have hw_eq : w.length = 2 ^ (x.length - x.length / M) := by
      simpa only [ℓ_tot, hlt, ↓reduceIte] using hw
    have hxw : (encProd encBits encBits (x, w)).length =
        2 * x.length + 1 + 2 ^ (x.length - x.length / M) := by
      rw [length_encProd]
      simp only [encBits_apply, hw_eq]
    have hTunsat : T_unsat x ≤ 2 ^ (x.length - x.length / M) := by
      have h1 : (P_unsat x.length : ℝ) ≤ (P_wit x.length : ℝ) := by
        exact_mod_cast (Nat.le_add_left (P_unsat x.length) _ : P_unsat x.length ≤ P_wit x.length)
      dsimp only [T_unsat]
      exact_mod_cast (T_unsat_rpow_le hM (hrate_x x)).trans
        ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans (hwit_2pow x hn))
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hxw, Function.comp_apply]
    have hbd := mem_NTIME_large_time_bound (C_small := C_small) hM (fun _ => rfl) hC_lt2 hw_eq
      (hTlt_le x) (by simpa only [encBits_apply] using hTexp_le x) hTunsat (hT_ver_le (x, w))
      (poly_mul_two_pow_sub_le hM hP_run_mono
        (fun q hq => lt_of_le_of_lt (Nat.le_succ_of_le (Nat.le_add_left _ _)) (hQ₀ q hq)) hn)
    omega

/-! ### Asymptotic helpers and witness-circuit specialization -/

private theorem exists_natLog_le_div_add (A : ℕ) (hA : 1 ≤ A) :
    ∃ k₀ : ℕ, ∀ n : ℕ, Nat.log 2 (n + 2) ≤ n / A + k₀ := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    (PolynomiallyBounded.eventually_lt_two_pow (f := fun k => A * k + 2) (by fun_prop))
  refine ⟨k₀, fun n => ?_⟩
  by_cases h : k₀ ≤ Nat.log 2 (n + 2)
  · have hlt := hk₀ (Nat.log 2 (n + 2)) h
    have hpow : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
    exact ((Nat.le_div_iff_mul_le hA).mpr (by nlinarith)).trans (Nat.le_add_right _ _)
  · exact (Nat.lt_of_not_ge h).le.trans (Nat.le_add_left _ _)

private theorem eventually_two_pow_sub_div_le_div_pow (k K : ℕ) (hK : 0 < K) :
    ∀ᶠ n in atTop, 2 ^ (n - n / K) ≤ 2 ^ n / (n + 1) ^ k := by
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.mp
    (PolynomiallyBounded.eventually_lt_two_pow (f := fun q => (K * (q + 1) + 1) ^ k) (by fun_prop))
  refine eventually_atTop.mpr ⟨K * q₀, fun n hn => ?_⟩
  have hq : q₀ ≤ n / K := (Nat.le_div_iff_mul_le hK).mpr (by rw [Nat.mul_comm]; exact hn)
  have hn_lt := Nat.lt_mul_div_succ n hK
  have hpow_lt : (n + 1) ^ k ≤ 2 ^ (n / K) :=
    (Nat.pow_le_pow_left (by omega) k).trans (hq₀ (n / K) hq).le
  have hmul : 2 ^ (n - n / K) * (n + 1) ^ k ≤ 2 ^ n :=
    (Nat.mul_le_mul_left _ hpow_lt).trans_eq
      ((pow_add 2 _ _).symm.trans (by rw [Nat.sub_add_cancel (Nat.div_le_self n K)]))
  exact (Nat.le_div_iff_mul_le (Nat.pow_pos (Nat.succ_pos n))).mpr hmul

private theorem exists_witnessSizeBudget_linear (spec : PackedSpec) (c_spec c_W : ℕ)
    (hr_le : ∀ x, packedWidthR (spec.layout x) spec.D.pairs.length ≤
      x.length + c_spec * Nat.log 2 (x.length + 2) + c_spec) :
    ∃ C_s : ℕ, ∀ x, witnessSizeBudget spec c_W x ≤ 4 * c_W * x.length + C_s := by
  obtain ⟨k₀, hk₀⟩ := exists_natLog_le_div_add (c_spec + 1) (by omega)
  refine ⟨c_W * (c_spec * k₀ + c_spec + 2) + 2, fun x => ?_⟩
  have hlog : c_spec * Nat.log 2 (x.length + 2) ≤ x.length + c_spec * k₀ := by
    nlinarith [Nat.mul_le_mul_left c_spec (hk₀ x.length), Nat.mul_div_le x.length (c_spec + 1)]
  dsimp only [witnessSizeBudget]
  nlinarith [hr_le x]

private theorem eval_formula_of_prefix_witness_circuit {H : Set (List Bool)}
    (R_red : PolySuccinctReduction H) {x : List Bool} {r : ℕ}
    (hvb : R_red.variableBits x = r) (hsat : (R_red.formula x).Satisfiable)
    (C : Circuit (fullSignature 2 Bool) ((delimit x).length + r) 1)
    (hcomp : C.Computes (fullInterpretation (k := 2))
      (single (R_red.witnessLanguage.slice ((delimit x).length + r))))
    (W : Circuit (fullSignature 2 Bool) r 1)
    (heval_W : ∀ y : BitString r,
      W.eval (fullInterpretation (k := 2)) y 0 =
        C.eval (fullInterpretation (k := 2))
          (fun k => if hk : k.val < (delimit x).length then (delimit x)[k.val]
            else y ⟨k.val - (delimit x).length, by omega⟩) 0) :
    (R_red.formula x).eval
      (fun v => W.eval (fullInterpretation (k := 2)) (natToBitString r v) 0) = true := by
  subst hvb
  have hwit_sat := Cslib.Complexity.SAT.eval_witnessBit (mem_SAT.mpr hsat)
  rw [CNF.eval_congr (τ := fun v => Cslib.Complexity.SAT.witnessBit (R_red.formula x, v))]
  · exact hwit_sat
  · intro v hv
    obtain ⟨cl, hcl, b, hlit⟩ := CNF.mem_vars.mp hv
    simp only [PolySuccinctReduction.formula, List.mem_map, List.mem_range] at hcl
    obtain ⟨i, _, rfl⟩ := hcl
    have hv' : v < 2 ^ R_red.variableBits x := R_red.clause_lt x i (v, b) hlit
    rw [heval_W (natToBitString (R_red.variableBits x) v)]
    have hslice := congr_fun (hcomp fun k =>
      if hk : k.val < (delimit x).length then (delimit x)[k.val]
      else natToBitString (R_red.variableBits x) v ⟨k.val - (delimit x).length, by omega⟩) 0
    dsimp only [single, Language.slice] at hslice
    have hofFn : List.ofFn (fun k : Fin ((delimit x).length + R_red.variableBits x) =>
        if hk : k.val < (delimit x).length then (delimit x)[k.val]
        else natToBitString (R_red.variableBits x) v ⟨k.val - (delimit x).length, by omega⟩) =
        delimit x ++ List.ofFn (natToBitString (R_red.variableBits x) v) := by
      refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
      simp only [List.getElem_ofFn]
      by_cases hlt : j < (delimit x).length
      · simp only [hlt, ↓reduceDIte, List.getElem_append_left]
      · simp only [hlt, ↓reduceDIte, List.getElem_append_right (Nat.le_of_not_lt hlt),
          List.getElem_ofFn]
    rw [hslice, hofFn]
    have hiff :=
      R_red.delimit_append_mem_witnessLanguage_iff x (natToBitString (R_red.variableBits x) v)
    rw [binaryValue_ofFn_natToBitString hv'] at hiff
    cases hc : Cslib.Complexity.SAT.witnessBit (R_red.formula x, v)
    · simp only [decide_eq_false_iff_not]
      intro hm
      have := hiff.mp hm
      simp [hc] at this
    · simp only [decide_eq_true_eq]
      exact hiff.mpr hc

private theorem exists_hardwired_witness_circuit {H : Set (List Bool)} {spec : PackedSpec}
    (hH_iff : ∀ x, x ∈ H ↔ (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable)
    {x : List Bool} {c_W : ℕ}
    (hsat : (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable)
    (C : Circuit (fullSignature 2 Bool)
      ((delimit x).length + packedWidthR (spec.layout x) spec.D.pairs.length) 1)
    (hcomp : C.Computes (fullInterpretation (k := 2))
      (single ((spec.toReduction hH_iff).witnessLanguage.slice
        ((delimit x).length + packedWidthR (spec.layout x) spec.D.pairs.length))))
    (hsz : C.size ≤
      c_W * ((delimit x).length + packedWidthR (spec.layout x) spec.D.pairs.length + 1)) :
    let W := hardwirePrefixB2 (delimit x) C
    W.size ≤ witnessSizeBudget spec c_W x ∧
    (gateGraph W).treewidth ≤ (gateGraph C).treewidth + 2 ∧
    (packedFormula (spec.layout x) spec.D (x[·]?)).eval
      (fun v => W.eval (fullInterpretation (k := 2))
        (natToBitString (packedWidthR (spec.layout x) spec.D.pairs.length) v) 0) = true := by
  intro W
  have hvb := spec.toReduction_variableBits hH_iff x
  have hfm := spec.toReduction_formula hH_iff x
  refine ⟨?_, treewidth_gateGraph_hardwirePrefixB2_le (delimit x) C, ?_⟩
  · have hlen := length_delimit x
    rw [hardwirePrefixB2_size]
    dsimp only [witnessSizeBudget]
    nlinarith
  · rw [← hfm]
    exact eval_formula_of_prefix_witness_circuit (spec.toReduction hH_iff) hvb (hfm.symm ▸ hsat)
      C hcomp W (eval_hardwirePrefixB2 (delimit x) C)

private theorem exists_packedSpec_of_mem_NTIME_two_pow {H : Set (List Bool)}
    (hH : H ∈ NTIME encBits (fun n => 2 ^ n)) :
    ∃ (spec : PackedSpec) (c_spec : ℕ),
      (∀ x, packedWidthR (spec.layout x) spec.D.pairs.length ≤
        x.length + c_spec * Nat.log 2 (x.length + 2) + c_spec) ∧
      (∀ x, x ∈ H ↔ (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable) := by
  obtain ⟨c₁, c₂, hH⟩ := hH
  obtain ⟨k, State, hfin, ntm, hs, hdec⟩ := hH.exists_sweepsInput
  let _ : Fintype State := Fintype.ofFinite State
  set κ := c₁ + c₂ + 2 with hκ
  set D := machineData ntm
  let spec : PackedSpec := ⟨k, stWidth State, κ, D, fun n => machineData_fits ntm (n + κ)⟩
  obtain ⟨c', hc'⟩ := Layout.exists_variableBits_le k (stWidth State) κ D.pairs.length
  have htime : ∀ n, 2 * n + 2 + (c₁ * 2 ^ n + c₂) < (layoutOf k State (n + κ)).N :=
    fun _ => sweptTime_lt_layoutOf_N Nat.lt_two_pow_self le_rfl hκ.ge
  refine ⟨spec, max 5 (c' + 5), fun x => ?_, fun x => ?_⟩
  · have h1 := packedWidthR_le_variableBits_add (spec.layout x) D.pairs.length
    have h2 := hc' x.length
    have hmul := Nat.mul_le_mul_right (Nat.log 2 (x.length + 2)) (le_max_left 5 (c' + 5))
    have hc5 := le_max_right 5 (c' + 5)
    dsimp only [spec, PackedSpec.layout] at h1 ⊢
    omega
  · obtain ⟨hrun, hmem⟩ := hdec x
    rw [hmem, satisfiable_packedFormula_iff (spec.layout x) D (x[·]?) (spec.fits x.length)]
    change ntm.Accepts x ↔ (Layout.formula (layoutOf k State (x.length + κ)) D (x[·]?)).Satisfiable
    rw [Layout.satisfiable_formula_iff _ _ _ (machineData_fits ntm (x.length + κ))]
    exact (Layout.sat_iff_accepts hs hrun (htime x.length)).symm

private theorem mem_NTIME_of_witness_mem_linearSize
    {H : Set (List Bool)} (spec : PackedSpec) (c_spec : ℕ)
    (hr_le : ∀ x, packedWidthR (spec.layout x) spec.D.pairs.length ≤
      x.length + c_spec * Nat.log 2 (x.length + 2) + c_spec)
    (hH_iff : ∀ x, x ∈ H ↔ (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable)
    (hWitLin : ((spec.toReduction hH_iff).witnessLanguage : Set (List Bool)) ∈
      LinearSize (fullInterpretation (k := 2)))
    (h3SAT : CoNondetDecidableInSubexpTime ThreeSAT encCNF CNF.numVars) :
    H ∈ NTIME encBits (fun n => 2 ^ (n - n / 8)) := by
  obtain ⟨c_W, hLin⟩ := hWitLin
  obtain ⟨C_s, hCs⟩ := exists_witnessSizeBudget_linear spec c_spec c_W hr_le
  let cfg : CutBudgetCfg := ⟨spec, 1, 2, 1, 1, c_W⟩
  let A_lin : ℕ := 1 + 12 * c_W
  let δ : ℝ := (1 / 2 : ℝ) / (A_lin : ℝ)
  have hA_pos : (0 : ℝ) < (A_lin : ℝ) := Nat.cast_pos.mpr (Nat.add_pos_left one_pos _)
  have hδ_pos : 0 < δ := div_pos (by norm_num) hA_pos
  have hKSAT3 : CoNondetDecidableInExpTime (KSAT (2 + 1)) encCNF CNF.numVars δ := h3SAT δ hδ_pos
  have hrate : ∃ C₀ : ℕ, ∀ x : List Bool,
      δ * (((spec.layout x).τ + 3 * cfg.cutBudget x : ℕ) : ℝ) ≤
        (1 - 2 / (4 : ℝ)) * (x.length : ℝ) + C₀ := by
    refine ⟨spec.κ + 1 + 3 * C_s, fun x => ?_⟩
    have hm_eq : (spec.layout x).τ = x.length + (spec.κ + 1) := by
      simp only [PackedSpec.layout, Layout.τ]
      omega
    have hV_le : (spec.layout x).τ + 3 * cfg.cutBudget x ≤
        A_lin * x.length + (spec.κ + 1 + 3 * C_s) := by
      rw [hm_eq]
      simp only [CutBudgetCfg.cutBudget, CutBudgetCfg.sizeBudget, cfg, Nat.div_one, Nat.mul_one]
      dsimp only [A_lin]
      nlinarith [hCs x]
    have hδ_le1 : δ ≤ 1 := by
      have : (1 : ℝ) ≤ A_lin := by exact_mod_cast Nat.le_add_right 1 (12 * c_W)
      exact (div_le_one hA_pos).mpr (by linarith)
    calc δ * (((spec.layout x).τ + 3 * cfg.cutBudget x : ℕ) : ℝ)
        ≤ δ * ((A_lin * x.length + (spec.κ + 1 + 3 * C_s) : ℕ) : ℝ) := by gcongr
      _ = (δ * (A_lin : ℝ)) * (x.length : ℝ) + δ * ((spec.κ + 1 + 3 * C_s : ℕ) : ℝ) := by
          push_cast
          ring
      _ = (1 / 2 : ℝ) * (x.length : ℝ) + δ * ((spec.κ + 1 + 3 * C_s : ℕ) : ℝ) := by
          dsimp only [δ]
          rw [div_mul_cancel₀ _ hA_pos.ne']
      _ ≤ (1 - 2 / (4 : ℝ)) * (x.length : ℝ) + ((spec.κ + 1 + 3 * C_s : ℕ) : ℝ) := by
          have := mul_le_mul_of_nonneg_right hδ_le1 (Nat.cast_nonneg (spec.κ + 1 + 3 * C_s))
          linarith
  refine mem_NTIME_of_cutBounded_witness cfg hH_iff 4 le_rfl (Nat.le_succ 1) le_rfl
    hδ_pos.le hKSAT3 hrate fun x hxH => ?_
  obtain ⟨C, hcomp, hsz⟩ :=
    hLin ((delimit x).length + packedWidthR (spec.layout x) spec.D.pairs.length)
  obtain ⟨hW_sz, -, hsat⟩ :=
    exists_hardwired_witness_circuit hH_iff ((hH_iff x).mp hxH) C hcomp hsz
  let W := hardwirePrefixB2 (delimit x) C
  have hres (w : Wire (packedWidthR (spec.layout x) spec.D.pairs.length) W.size) :
      (residualWireDep W Finset.univ w).card ≤ 1 := by
    cases w with
    | input _ => rw [residualWireDep_input, Finset.card_singleton]
    | gate j =>
      rw [residualWireDep_gate_of_mem W Finset.univ (Finset.mem_univ j), Finset.card_singleton]
  refine ⟨W, Finset.univ, hW_sz,
    by simpa [CutBudgetCfg.cutBudget, CutBudgetCfg.sizeBudget, cfg] using hW_sz,
    hres, fun j _ => ?_, hsat⟩
  refine Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun a _ => hres _).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  cases (W.program.lines j).op <;> simp [fullSignature, cfg]

private theorem mem_NTIME_of_linear_cutBounded_witness
    {H : Set (List Bool)} (cfg : CutBudgetCfg) (c_spec : ℕ)
    (hr_le : ∀ x, packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length ≤
      x.length + c_spec * Nat.log 2 (x.length + 2) + c_spec)
    (hH_iff : ∀ x, x ∈ H ↔ (packedFormula (cfg.spec.layout x) cfg.spec.D (x[·]?)).Satisfiable)
    {ε : ℝ} (hε : 0 < ε)
    (hKSAT : ∀ k : ℕ, CoNondetDecidableInExpTime (KSAT k) encCNF CNF.numVars (1 - ε))
    (hD_pos : 1 ≤ cfg.D_cut)
    (hD_gt : (24 * (cfg.c_W : ℝ) * (cfg.C_cut : ℝ)) / min ε (1 / 2) < (cfg.D_cut : ℝ))
    (hKdep : 1 ≤ cfg.K_dep) (hKchk : cfg.K_dep ≤ cfg.K_chk)
    (hwit : ∀ x ∈ H,
      ∃ (W : Circuit (fullSignature 2 Bool)
          (packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length) 1)
        (Cut : Finset (Fin W.size)),
        W.size ≤ cfg.sizeBudget x ∧
        Cut.card ≤ cfg.cutBudget x ∧
        (∀ w : Wire (packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length) W.size,
          (residualWireDep W Cut w).card ≤ cfg.K_dep) ∧
        (∀ j : Fin W.size, j ∈ Cut → (gateCheckWireDep W Cut j).card ≤ cfg.K_chk) ∧
        (packedFormula (cfg.spec.layout x) cfg.spec.D (x[·]?)).eval
          (fun v => W.eval (fullInterpretation (k := 2))
            (natToBitString (packedWidthR (cfg.spec.layout x) cfg.spec.D.pairs.length) v) 0) =
          true) :
    let M := max 4 (Nat.ceil (4 / min ε (1 / 2)) + 1)
    H ∈ NTIME encBits (fun n => 2 ^ (n - n / (2 * M))) := by
  intro M
  obtain ⟨C_s, hCs⟩ := exists_witnessSizeBudget_linear cfg.spec c_spec cfg.c_W hr_le
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_half : ε' ≤ 1 / 2 := min_le_right ε (1 / 2)
  have hε'_le_ε : ε' ≤ ε := min_le_left ε (1 / 2)
  have hδ_nonneg : 0 ≤ 1 - ε' := by linarith
  have hM_gt : 4 / ε' < (M : ℝ) := by
    have h1 : 4 / ε' ≤ (Nat.ceil (4 / ε') : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (4 / ε') + 1 ≤ M := le_max_right _ _
    cast_linarith
  have h2divM : 2 / (M : ℝ) < ε' / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have := (div_lt_iff₀ hε'_pos).mp hM_gt
    linarith
  have hrate : ∃ C₀ : ℕ, ∀ x : List Bool,
      (1 - ε') * (((cfg.spec.layout x).τ + 3 * cfg.cutBudget x : ℕ) : ℝ) ≤
        (1 - 2 / (M : ℝ)) * (x.length : ℝ) + C₀ := by
    refine ⟨cfg.spec.κ + 1 + 3 * C_s * cfg.C_cut, fun x => ?_⟩
    have hm_eq : (cfg.spec.layout x).τ = x.length + (cfg.spec.κ + 1) := by
      simp only [PackedSpec.layout, Layout.τ]
      omega
    have hD_rpos : (0 : ℝ) < (cfg.D_cut : ℝ) := by positivity
    have hcut_r : ((cfg.cutBudget x : ℕ) : ℝ) ≤
        ((4 * cfg.c_W * x.length + C_s : ℕ) : ℝ) / (cfg.D_cut : ℝ) * (cfg.C_cut : ℝ) := by
      have hdiv_r : ((cfg.sizeBudget x / cfg.D_cut : ℕ) : ℝ) ≤
          ((4 * cfg.c_W * x.length + C_s : ℕ) : ℝ) / (cfg.D_cut : ℝ) :=
        Nat.cast_div_le.trans (div_le_div_of_nonneg_right (by exact_mod_cast hCs x) hD_rpos.le)
      dsimp only [CutBudgetCfg.cutBudget]
      push_cast at hdiv_r ⊢
      gcongr
    have hslope : 12 * (cfg.c_W : ℝ) * (cfg.C_cut : ℝ) / (cfg.D_cut : ℝ) ≤ ε' / 2 := by
      rw [div_le_div_iff₀ hD_rpos (by norm_num)]
      linarith [(div_lt_iff₀ hε'_pos).mp hD_gt]
    have h3cut_r : 3 * ((cfg.cutBudget x : ℕ) : ℝ) ≤
        (ε' / 2) * (x.length : ℝ) + ((3 * C_s * cfg.C_cut : ℕ) : ℝ) := by
      have h1 : 3 * (((4 * cfg.c_W * x.length + C_s : ℕ) : ℝ) / (cfg.D_cut : ℝ) *
          (cfg.C_cut : ℝ)) =
          (12 * (cfg.c_W : ℝ) * (cfg.C_cut : ℝ) / (cfg.D_cut : ℝ)) * (x.length : ℝ) +
          (3 * (C_s : ℝ) * (cfg.C_cut : ℝ)) / (cfg.D_cut : ℝ) := by
        push_cast
        ring
      have h2 := div_le_self (by positivity : (0 : ℝ) ≤ 3 * (C_s : ℝ) * (cfg.C_cut : ℝ))
        (by exact_mod_cast hD_pos : (1 : ℝ) ≤ (cfg.D_cut : ℝ))
      have h3 := mul_le_mul_of_nonneg_right hslope (Nat.cast_nonneg x.length)
      have h4 := mul_le_mul_of_nonneg_left hcut_r (by norm_num : (0 : ℝ) ≤ 3)
      cast_linarith
    have hV_r : (((cfg.spec.layout x).τ + 3 * cfg.cutBudget x : ℕ) : ℝ) ≤
        (1 + ε' / 2) * (x.length : ℝ) + ((cfg.spec.κ + 1 + 3 * C_s * cfg.C_cut : ℕ) : ℝ) := by
      rw [hm_eq]
      cast_linarith
    have hprod_slope : (1 - ε') * (1 + ε' / 2) ≤ 1 - 2 / (M : ℝ) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hV_r hδ_nonneg,
      Nat.cast_nonneg (α := ℝ) x.length,
      Nat.cast_nonneg (α := ℝ) (cfg.spec.κ + 1 + 3 * C_s * cfg.C_cut)]
  exact mem_NTIME_of_cutBounded_witness cfg hH_iff M hKdep hKchk
    (le_max_left _ _) hδ_nonneg ((hKSAT (cfg.K_chk + 1)).mono (by linarith)) hrate hwit

private theorem mem_NTIME_of_witness_mem_boundedTreewidthLinearSize
    {H : Set (List Bool)} (spec : PackedSpec) (c_spec tw : ℕ)
    (hr_le : ∀ x, packedWidthR (spec.layout x) spec.D.pairs.length ≤
      x.length + c_spec * Nat.log 2 (x.length + 2) + c_spec)
    (hH_iff : ∀ x, x ∈ H ↔ (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable)
    (hWitTW : ((spec.toReduction hH_iff).witnessLanguage : Set (List Bool)) ∈
      BoundedTreewidthLinearSize (fullInterpretation (k := 2)) tw)
    {ε : ℝ} (hε : 0 < ε)
    (hKSAT : ∀ k : ℕ, CoNondetDecidableInExpTime (KSAT k) encCNF CNF.numVars (1 - ε)) :
    let M := max 4 (Nat.ceil (4 / min ε (1 / 2)) + 1)
    H ∈ NTIME encBits (fun n => 2 ^ (n - n / (2 * M))) := by
  obtain ⟨c_W, hTW⟩ := hWitTW
  let B_tw : ℕ := tw + 3
  let L : ℕ := Nat.ceil ((24 * (c_W : ℝ) * (B_tw : ℝ)) / min ε (1 / 2)) + 1
  have hL_gt : (24 * (c_W : ℝ) * (B_tw : ℝ)) / min ε (1 / 2) < ((L + 1 : ℕ) : ℝ) := by
    have h1 : (24 * (c_W : ℝ) * (B_tw : ℝ)) / min ε (1 / 2) ≤
        (Nat.ceil ((24 * (c_W : ℝ) * (B_tw : ℝ)) / min ε (1 / 2)) : ℝ) := Nat.le_ceil _
    dsimp only [L]
    cast_linarith
  let cfg : CutBudgetCfg := ⟨spec, 4 * L + 1, 8 * L + 2, B_tw, L + 1, c_W⟩
  refine mem_NTIME_of_linear_cutBounded_witness cfg c_spec hr_le hH_iff hε hKSAT (Nat.succ_pos L)
    hL_gt (Nat.succ_pos (4 * L)) (show 4 * L + 1 ≤ 8 * L + 2 by omega) fun x hxH => ?_
  obtain ⟨C, hcomp, hsz, hC_tw⟩ :=
    hTW ((delimit x).length + packedWidthR (spec.layout x) spec.D.pairs.length)
  obtain ⟨hW_sz, hW_tw, hsat⟩ :=
    exists_hardwired_witness_circuit hH_iff ((hH_iff x).mp hxH) C hcomp hsz
  let W := hardwirePrefixB2 (delimit x) C
  have hW_tw' : HasTreewidthLe W (tw + 2) := hW_tw.trans (Nat.add_le_add_right hC_tw 2)
  have hW_fan : W.FanInAtMost 2 :=
    Program.fanInAtMost_iff.mpr fun j => by cases (W.program.lines j).op <;> simp [fullSignature]
  obtain ⟨Cut, hCut_card, -, hres_bd, hchk_bd⟩ :=
    exists_circuit_treewidth_separator W hW_fan hW_tw' L
  refine ⟨W, Cut, hW_sz, ?_, hres_bd, fun j _ => hchk_bd j, hsat⟩
  exact hCut_card.trans (Nat.mul_le_mul_right B_tw (Nat.div_le_div_right hW_sz))

private theorem mem_NTIME_of_witness_mem_valiantSPLinearSize
    {H : Set (List Bool)} (spec : PackedSpec) (c_spec : ℕ)
    (hr_le : ∀ x, packedWidthR (spec.layout x) spec.D.pairs.length ≤
      x.length + c_spec * Nat.log 2 (x.length + 2) + c_spec)
    (hH_iff : ∀ x, x ∈ H ↔ (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable)
    (hWitVSP : ((spec.toReduction hH_iff).witnessLanguage : Set (List Bool)) ∈
      ValiantSPLinearSize (fullInterpretation (k := 2)))
    {ε : ℝ} (hε : 0 < ε)
    (hKSAT : ∀ k : ℕ, CoNondetDecidableInExpTime (KSAT k) encCNF CNF.numVars (1 - ε)) :
    let M := max 4 (Nat.ceil (4 / min ε (1 / 2)) + 1)
    H ∈ NTIME encBits (fun n => 2 ^ (n - n / (2 * M))) := by
  obtain ⟨c_W, hVSP⟩ := hWitVSP
  let L : ℕ := Nat.ceil ((24 * (c_W : ℝ) * ((1 : ℕ) : ℝ)) / min ε (1 / 2)) + 1
  have hL_gt : (24 * (c_W : ℝ) * ((1 : ℕ) : ℝ)) / min ε (1 / 2) < (L : ℝ) := by
    have h1 : (24 * (c_W : ℝ) * ((1 : ℕ) : ℝ)) / min ε (1 / 2) ≤
        (Nat.ceil ((24 * (c_W : ℝ) * ((1 : ℕ) : ℝ)) / min ε (1 / 2)) : ℝ) := Nat.le_ceil _
    dsimp only [L]
    cast_linarith
  let cfg : CutBudgetCfg := ⟨spec, 2 ^ (2 ^ (2 * L) - 2), 2 ^ (2 ^ (2 * L) - 1), 1, L, c_W⟩
  refine mem_NTIME_of_linear_cutBounded_witness cfg c_spec hr_le hH_iff hε hKSAT (Nat.succ_pos _)
    hL_gt Nat.one_le_two_pow
    (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left (by omega) _)) fun x hxH => ?_
  obtain ⟨C, hcomp, hsz, hC_vsp⟩ :=
    hVSP ((delimit x).length + packedWidthR (spec.layout x) spec.D.pairs.length)
  obtain ⟨hW_sz, -, hsat⟩ :=
    exists_hardwired_witness_circuit hH_iff ((hH_iff x).mp hxH) C hcomp hsz
  have hC_fan : C.FanInAtMost 2 :=
    Program.fanInAtMost_iff.mpr fun j => by cases (C.program.lines j).op <;> simp [fullSignature]
  obtain ⟨CutC, hCutC_card, hresC, hchkC⟩ :=
    exists_circuit_valiantSP_separator C (r := 2) (by decide) hC_fan hC_vsp (k := 2 * L)
      (by
        dsimp only [L]
        omega)
  obtain ⟨CutW, hCutW_card, hresW, hchkW⟩ :=
    exists_cut_hardwirePrefixB2 (delimit x) C CutC hresC fun j _ => hchkC j
  refine ⟨hardwirePrefixB2 (delimit x) C, CutW, hW_sz, ?_, hresW, hchkW, hsat⟩
  have hsz_le : C.size ≤ cfg.sizeBudget x :=
    (Nat.le_add_left C.size 2).trans (hardwirePrefixB2_size (delimit x) C ▸ hW_sz)
  have hdiv : (2 * C.size) / (2 * L) = C.size / L :=
    Nat.mul_div_mul_left C.size L (by decide : 0 < 2)
  rw [hdiv] at hCutC_card
  simpa only [CutBudgetCfg.cutBudget, mul_one, cfg] using
    (hCutW_card.trans_le hCutC_card).trans (Nat.div_le_div_right hsz_le)

/-! ### Public conditional lower bounds -/

/-- Intermediate step after [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] (Theorem 1 part
(1)): if `NETH` fails, there exists a language `L ∈ ENP encBits` outside
`LinearSize (fullInterpretation (k := 2))` (infinitely-often non-membership on full-binary `B₂`
gate count, with `2 ^ O(n)`-length `NP` oracle queries).

**Premise status.** `¬NETH` follows from `Cslib.Complexity.CountingNativeEndpoint.not_ETH` and
`ETH_of_NETH` (via the non-peer-reviewed fast-counting `¬ETH` chain for [OpenAI2026ETH]); this
conditional implication itself does not depend on that root. -/
theorem exists_mem_ENP_notMem_linearSize_of_not_NETH (hnot : ¬NETH) :
    ∃ L ∈ ENP encBits, L ∉ LinearSize (fullInterpretation (k := 2)) := by
  have h3SAT : CoNondetDecidableInSubexpTime ThreeSAT encCNF CNF.numVars :=
    not_not.mp (mt NETH_iff_not_coNondetDecidableInSubexpTime.mpr hnot)
  obtain ⟨k_h, hss⟩ := exists_NTIME_two_pow_div_pow_ssubset
  obtain ⟨H, hH_mem, hH_not⟩ := Set.exists_of_ssubset hss
  obtain ⟨spec, c_spec, hr_le, hH_iff⟩ := exists_packedSpec_of_mem_NTIME_two_pow hH_mem
  refine ⟨(spec.toReduction hH_iff).witnessLanguage,
    (spec.toReduction hH_iff).witnessLanguage_mem_ENP, fun hLin => ?_⟩
  have hsim := mem_NTIME_of_witness_mem_linearSize spec c_spec hr_le hH_iff hLin h3SAT
  exact hH_not (NTIME_mono_of_eventually_le
    (eventually_two_pow_sub_div_le_div_pow k_h 8 (by decide)) hsim)

/-- Intermediate step after [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016] (Theorem 1 part
(1)) on De Morgan circuits (`Cslib.Circuits.Boolean.SIZE`): if `NETH` fails, there exists
`L ∈ ENP encBits` not in `SIZE (fun n => c * (n + 1))` for any constant `c`.

**Premise status.** `¬NETH` follows from `CountingNativeEndpoint.not_ETH` and `ETH_of_NETH` (via
the non-peer-reviewed fast-counting `¬ETH` chain for [OpenAI2026ETH]); this conditional implication
itself does not depend on that root. -/
theorem exists_mem_ENP_notMem_deMorgan_linearSize_of_not_NETH (hnot : ¬NETH) :
    ∃ L ∈ ENP encBits, ∀ c : ℕ, L ∉ Cslib.Circuits.Boolean.SIZE (fun n => c * (n + 1)) := by
  obtain ⟨L, hL_ENP, hL_not⟩ := exists_mem_ENP_notMem_linearSize_of_not_NETH hnot
  exact ⟨L, hL_ENP, fun c hmem =>
    hL_not (linearSize_deMorgan_subset_fullBinary (mem_linearSize_deMorgan_iff.mpr ⟨c, hmem⟩))⟩

private theorem exists_mem_ENP_of_not_NSETH_of_sim (P : Set (List Bool) → Prop) (hnot : ¬NSETH)
    (hsim : ∀ (H : Set (List Bool)) (spec : PackedSpec) (c_spec : ℕ),
      (∀ x, packedWidthR (spec.layout x) spec.D.pairs.length ≤
        x.length + c_spec * Nat.log 2 (x.length + 2) + c_spec) →
      ∀ (hH_iff : ∀ x, x ∈ H ↔ (packedFormula (spec.layout x) spec.D (x[·]?)).Satisfiable),
      ¬P (spec.toReduction hH_iff).witnessLanguage →
      ∀ (ε : ℝ), 0 < ε →
      (∀ k : ℕ, CoNondetDecidableInExpTime (KSAT k) encCNF CNF.numVars (1 - ε)) →
      H ∈ NTIME encBits
        (fun n => 2 ^ (n - n / (2 * max 4 (Nat.ceil (4 / min ε (1 / 2)) + 1))))) :
    ∃ L ∈ ENP encBits, P L := by
  have ⟨ε, hε, hKSAT⟩ : ∃ ε : ℝ, 0 < ε ∧
      ∀ k : ℕ, CoNondetDecidableInExpTime (KSAT k) encCNF CNF.numVars (1 - ε) := by
    simp only [NSETH, not_forall, not_exists, not_not, exists_prop] at hnot
    exact hnot
  obtain ⟨k_h, hss⟩ := exists_NTIME_two_pow_div_pow_ssubset
  obtain ⟨H, hH_mem, hH_not⟩ := Set.exists_of_ssubset hss
  obtain ⟨spec, c_spec, hr_le, hH_iff⟩ := exists_packedSpec_of_mem_NTIME_two_pow hH_mem
  refine ⟨(spec.toReduction hH_iff).witnessLanguage,
    (spec.toReduction hH_iff).witnessLanguage_mem_ENP, by_contra fun hnotP => ?_⟩
  exact hH_not (NTIME_mono_of_eventually_le
    (eventually_two_pow_sub_div_le_div_pow k_h
      (2 * max 4 (Nat.ceil (4 / min ε (1 / 2)) + 1)) (by omega))
    (hsim H spec c_spec hr_le hH_iff hnotP ε hε hKSAT))

/-- Bounded-treewidth analogue after [CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016]
(Theorem 1 part (2)): if `NSETH` fails, a single language `L ∈ ENP encBits` escapes linear-size
full-binary (`B₂`) circuits of every constant undirected gate-graph treewidth `tw` simultaneously
(infinitely-often non-membership).

**Model notes:**
1. `gateGraph` / `HasTreewidthLe` is built on gates only (`Fin C.size`, inputs excluded), which can
   only reduce undirected `SimpleGraph.treewidth` (enlarging the bounded-treewidth class).
2. Undirected bounded-treewidth circuits are incomparable with Valiant series-parallel (VSP)
   circuits (`IsValiantSPCircuit`); see `exists_mem_ENP_notMem_valiantSPLinearSize_of_not_NSETH`
   below for the VSP Theorem 1(2) lower bound.

**Premise status.** `¬NSETH` follows from `Cslib.Complexity.CountingNativeEndpoint.not_SETH` and
`SETH_of_NSETH` (via the non-peer-reviewed fast-counting chain for [OpenAI2026ETH]); this
conditional implication itself does not depend on that root. -/
theorem exists_mem_ENP_notMem_boundedTreewidthLinearSize_of_not_NSETH (hnot : ¬NSETH) :
    ∃ L ∈ ENP encBits, ∀ tw : ℕ,
      L ∉ BoundedTreewidthLinearSize (fullInterpretation (k := 2)) tw :=
  exists_mem_ENP_of_not_NSETH_of_sim
    (fun L => ∀ tw : ℕ, L ∉ BoundedTreewidthLinearSize (fullInterpretation (k := 2)) tw) hnot
    fun _H spec c_spec hr_le hH_iff hnotP _ε hε hKSAT => by
      obtain ⟨tw, htw⟩ := not_forall.mp hnotP
      exact mem_NTIME_of_witness_mem_boundedTreewidthLinearSize spec c_spec tw hr_le hH_iff
        (not_not.mp htw) hε hKSAT

/-- Specialization of `exists_mem_ENP_notMem_boundedTreewidthLinearSize_of_not_NSETH` at `tw = 2`
to Duffin two-terminal series-parallel (`IsSeriesParallel`) gate graphs: if `NSETH` fails, there
exists `L ∈ ENP encBits` outside `DuffinSeriesParallelLinearSize (fullInterpretation (k := 2))`.

**Model note:** `IsSeriesParallel` means injective homomorphism into a Duffin two-terminal
series-parallel graph (`treewidth ≤ 2`, gates only), which is incomparable with Valiant's
non-injective level-labeled VSP circuit class; see
`exists_mem_ENP_notMem_valiantSPLinearSize_of_not_NSETH` below for the VSP Theorem 1(2) lower
bound.

**Premise status.** `¬NSETH` follows from `CountingNativeEndpoint.not_SETH` and `SETH_of_NSETH`
(via the non-peer-reviewed fast-counting chain for [OpenAI2026ETH]); this conditional implication
itself does not depend on that root. -/
theorem exists_mem_ENP_notMem_duffinSeriesParallelLinearSize_of_not_NSETH (hnot : ¬NSETH) :
    ∃ L ∈ ENP encBits, L ∉ DuffinSeriesParallelLinearSize (fullInterpretation (k := 2)) := by
  obtain ⟨L, hL_ENP, hL_not⟩ :=
    exists_mem_ENP_notMem_boundedTreewidthLinearSize_of_not_NSETH hnot
  exact ⟨L, hL_ENP, fun hSP =>
    hL_not 2 (duffinSeriesParallelLinearSize_subset_boundedTreewidthLinearSize _ hSP)⟩

/-- **Conditional `E^NP` lower bound for linear-size Valiant series-parallel circuits**
([CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016], Theorem 1 part (2)): if `NSETH` fails,
there exists a language `L ∈ ENP encBits` outside
`ValiantSPLinearSize (fullInterpretation (k := 2))` (infinitely-often non-membership on
full-binary `B₂` gate count, with `2 ^ O(n)`-length `NP` oracle queries).

**Source-to-Lean mapping:**
* `NSETH` is formalized via `CoNondetDecidableInExpTime (KSAT k) encCNF CNF.numVars (1 - ε)` on
  native `MultiTapeTM` verifiers (`NondeterministicSETH.lean`).
* `ValiantSPLinearSize (fullInterpretation (k := 2))` captures linear-size (`≤ c * (n + 1)`)
  fan-in-`≤ 2` full-binary (`B₂`) circuits whose full wire DAG (inputs and gates, `wireEdges C`)
  admits a not-necessarily-injective non-crossing level labeling (`IsValiantSPCircuit`).

**Premise status.** `¬NSETH` follows from `Cslib.Complexity.CountingNativeEndpoint.not_SETH` and
`SETH_of_NSETH` (via the non-peer-reviewed fast-counting chain for [OpenAI2026ETH]); this
conditional implication itself does not depend on that root. -/
theorem exists_mem_ENP_notMem_valiantSPLinearSize_of_not_NSETH (hnot : ¬NSETH) :
    ∃ L ∈ ENP encBits, L ∉ ValiantSPLinearSize (fullInterpretation (k := 2)) :=
  exists_mem_ENP_of_not_NSETH_of_sim
    (fun L => L ∉ ValiantSPLinearSize (fullInterpretation (k := 2))) hnot
    fun _H spec c_spec hr_le hH_iff hnotP _ε hε hKSAT =>
      mem_NTIME_of_witness_mem_valiantSPLinearSize spec c_spec hr_le hH_iff
        (not_not.mp hnotP) hε hKSAT

end Cslib.Complexity
