/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.S2P.GSTSDefeaters.Pinning
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Order.Filter.AtTopBot.Defs

import CslibFrontier.Computability.Complexity.Classes.S2P.GSTSDefeaters.Internal.Primitives
import CslibFrontier.Computability.Complexity.CookLevin.Levin
import CslibFrontier.Computability.Complexity.Problems.SAT.Units
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Tactic.PolyTime

/-!
# GSTS Deterministic Polynomial-Time Triple `SAT` and `PSAT` Defeaters

Formalizes Theorem 3.1 of Gutfreund, Shaltiel, and Ta-Shma (CCC 2005; *Computational Complexity*
16(3), 2007): assuming `SAT ∉ P encCNF`, every deterministic polynomial-time candidate decider
for `SAT` or `PSAT` admits a deterministic polynomial-time triple generator whose outputs all lie
in `[m, s(m)]` and contain a counterexample at every length `m` where the candidate errs (and hence
at infinitely many lengths `m`).

## Main results

* `Cslib.Complexity.gsts_polyTime_triple_sat_and_psat_defeater`: deterministic polynomial-time
  triple `SAT` and `PSAT` defeaters (GSTS 2007, Theorem 3.1).
-/

public section

namespace Cslib.Complexity

open Filter Cslib.Logic.PL Turing.MultiTapeTM GSTSDefeaters.Internal
open scoped GSTSDefeaters.Internal

/-! ### Deterministic self-reduction walk and Levin driver -/

section DeterministicSAT

variable (D : CNF ℕ → Bool)

private theorem computableInPolyTime_detWalk (hD : ComputableInPolyTime D encCNF encBool)
    {γ : Type} {encIn : γ ↪ List Bool} {φ : γ → CNF ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => detWalk D (φ x)) encIn encBits := by
  have _ := SAT.computableInPolyTime_distinctVars
  exact computableInPolyTime_bitWalkPrefix (encP := encCNF)
    (len := fun x => (φ x).distinctVars.length)
    (stepBit := fun φ α _ => D (pinCNF φ (α ++ [true]))) hφ (by polytime) (by polytime)

open scoped Classical in
private theorem frequently_exists_err_of_SAT_notMem_P (hSAT : SAT ∉ P encCNF)
    (hD : ComputableInPolyTime D encCNF encBool) :
    ∃ᶠ m in atTop, ∃ ψ : CNF ℕ, (encCNF ψ).length = m ∧ D ψ ≠ decide (ψ ∈ SAT) := by
  by_contra hnot
  rw [Filter.not_frequently, Filter.eventually_atTop] at hnot
  obtain ⟨M, hM⟩ := hnot
  obtain ⟨T, hT_poly, hT_spec⟩ := exists_polyTime_sat_table_lt M
  let D' (ψ : CNF ℕ) : Bool := if decide ((encCNF ψ).length < M) then T ψ else D ψ
  refine hSAT ⟨D', by polytime [D'], fun ψ => ?_⟩
  by_cases hlt : (encCNF ψ).length < M
  · simpa [D', hlt] using (hT_spec ψ hlt).symm
  · have hlarge : D ψ = decide (ψ ∈ SAT) := by
      by_contra herr
      exact hM (encCNF ψ).length (Nat.le_of_not_lt hlt) ⟨ψ, rfl, herr⟩
    simp [D', hlt, hlarge]

private def findWalkBranch (φ : CNF ℕ) : Option ℕ :=
  let β := detWalk D φ
  (List.range φ.distinctVars.length).find? fun i =>
    let α := β.take i
    D (pinCNF φ α) && !D (pinCNF φ (α ++ [false])) && !D (pinCNF φ (α ++ [true]))

private def gstsDirectRefute (φ : CNF ℕ) : Option (CNF ℕ × (CNF ℕ × CNF ℕ)) :=
  directRefuteTriple φ (detWalk D φ) (D φ) (findWalkBranch D φ)

private theorem computableInPolyTime_gstsDirectRefute {γ : Type} {encIn : γ ↪ List Bool}
    (hD : ComputableInPolyTime D encCNF encBool) {φ : γ → CNF ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => gstsDirectRefute D (φ x)) encIn
      (encOption (encProd encCNF (encProd encCNF encCNF))) := by
  have _ := SAT.computableInPolyTime_distinctVars
  have hβ := computableInPolyTime_detWalk D hD hφ
  have _ := hφ.comp (ComputableInPolyTime.fst encIn encUnary)
  have _ := hβ.comp (ComputableInPolyTime.fst encIn encUnary)
  have _ : ComputableInPolyTime (fun x => findWalkBranch D (φ x)) encIn (encOption encUnary) :=
    ComputableInPolyTime.findWithInput (by polytime) (by polytime)
  polytime [gstsDirectRefute]

open scoped Classical in
private theorem gstsDirectRefute_defeats {D : CNF ℕ → Bool} {φ : CNF ℕ}
    {t : CNF ℕ × (CNF ℕ × CNF ℕ)} (hdir : gstsDirectRefute D φ = some t) (hsat : φ ∈ SAT) :
    TripleErr SAT D t := by
  dsimp only [gstsDirectRefute, directRefuteTriple] at hdir
  split at hdir
  · rename_i hD
    cases hdir
    exact .inl (by simp_all)
  · rename_i hD
    have hDT : D φ = true := Bool.eq_true_of_not_eq_false (by simpa using hD)
    cases hfind : findWalkBranch D φ with
    | some i =>
      rw [hfind] at hdir
      cases hdir
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpred
      exact pinCNF_branch_defeats hpred.1.1 hpred.1.2 hpred.2
    | none =>
      rw [hfind] at hdir
      dsimp only at hdir
      split at hdir
      · rename_i hev
        cases hdir
        have hleaf : D (pinCNF φ (detWalk D φ)) = true :=
          (detWalk_branch_or_leaf_true D φ hDT).resolve_left fun ⟨i, hi, h0, hf, ht⟩ => by
            have hnone := List.find?_eq_none.1 hfind i (List.mem_range.2 hi)
            simp [h0, hf, ht] at hnone
        have hnsat : pinCNF φ (detWalk D φ) ∉ SAT := by
          rw [pinCNF_mem_SAT_iff_pinEval (by simp)]
          simpa using hev
        exact .inl (by simp [hleaf, hnsat])
      · cases hdir

open scoped Classical in
private theorem gsts_levin_driver {β : Type} {encOut : β ↪ List Bool}
    (R : NPRelation encUnary) (hD : ComputableInPolyTime D encCNF encBool)
    (lift : CNF ℕ × (CNF ℕ × CNF ℕ) → β)
    (hlift : ComputableInPolyTime lift (encProd encCNF (encProd encCNF encCNF)) encOut)
    (leaf : ℕ → CNF ℕ → List Bool → β)
    (hleaf : ComputableInPolyTime (fun q : (ℕ × CNF ℕ) × List Bool => leaf q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encCNF) encBits) encOut) :
    ∃ (G : ℕ → β) (P : Polynomial ℕ),
      ComputableInPolyTime G encUnary encOut ∧
      (∀ m, (∃ t, TripleLenIn encCNF m (pinBound (P.eval m)) t ∧ G m = lift t) ∨
        (∃ fb w, m ≤ (encCNF fb).length ∧ (encCNF fb).length ≤ P.eval m ∧ G m = leaf m fb w)) ∧
      (∀ m, m ∈ R.language →
        (∃ t, G m = lift t ∧ TripleErr SAT D t) ∨
        (∃ fb w, R.IsWitness m w ∧ G m = leaf m fb w)) := by
  obtain ⟨red⟩ := CookLevin.SAT_levinHard encUnary R
  let F₀ (m : ℕ) : CNF ℕ := red.toFun m
  let F (m : ℕ) : CNF ℕ := padToLen m (F₀ m)
  let certOf (m : ℕ) : List Bool := pinPadCert (F₀ m) (F m) (detWalk D (F m))
  let G (m : ℕ) : β := match gstsDirectRefute D (F m) with
    | some t => lift t
    | none => leaf m (F m) (red.backwardWitness (m, certOf m))
  have hF₀ : ComputableInPolyTime F₀ encUnary encCNF := red.computableInPolyTime_toFun
  have hF : ComputableInPolyTime F encUnary encCNF := by polytime [F]
  have _ := computableInPolyTime_detWalk D hD hF
  have hcertOf : ComputableInPolyTime certOf encUnary encBits := by polytime [certOf]
  have hG_poly : ComputableInPolyTime G encUnary encOut := by
    have hbw := red.computableInPolyTime_backwardWitness.comp
      (ComputableInPolyTime.id'.prod hcertOf)
    refine ((computableInPolyTime_gstsDirectRefute D hD hF).optionElimWithInput
      (body := fun _ t => lift t)
      (hleaf.comp ((ComputableInPolyTime.id'.prod hF).prod hbw))
      (hlift.comp (ComputableInPolyTime.snd _ _))).of_enc_eq fun m => ?_
    dsimp only [G]
    cases gstsDirectRefute D (F m) <;> rfl
  obtain ⟨P, hP⟩ := hF.exists_polynomial_eval_length_le Polynomial.X
  have hF_le : ∀ m, (encCNF (F m)).length ≤ P.eval m := fun m => by
    simpa only [Polynomial.eval_X, encUnary_apply, List.length_replicate] using hP m
  refine ⟨G, P, hG_poly, fun m => ?_, fun m hm_R => ?_⟩
  · have hloF := le_length_encCNF_padToLen m (F₀ m)
    cases hdir : gstsDirectRefute D (F m) with
    | some t => exact .inl ⟨t, directRefuteTriple_lengths hdir hloF (hF_le m), by simp [G, hdir]⟩
    | none => exact .inr ⟨F m, red.backwardWitness (m, certOf m), hloF, hF_le m, by simp [G, hdir]⟩
  · have hF_sat : F m ∈ SAT := by
      simpa only [F, padToLen_mem_SAT_iff] using
        (SAT.language_npRelation ▸ (red.mem_language_iff m).1 hm_R)
    cases hdir : gstsDirectRefute D (F m) with
    | some t => exact .inl ⟨t, by simp [G, hdir], gstsDirectRefute_defeats hdir hF_sat⟩
    | none =>
      have hev : (F₀ m).eval (pinAssign (F m) (detWalk D (F m))) = true := by
        rw [← eval_padToLen _ m (F₀ m)]
        exact directRefuteTriple_none hdir
      exact .inr ⟨F m, red.backwardWitness (m, certOf m),
        red.isWitness_backwardWitness m (certOf m) (SAT.isWitness_padCertificate hev),
        by simp [G, hdir]⟩

open scoped Classical in
private theorem gsts_polyTime_triple_sat_defeater (hSAT : SAT ∉ P encCNF)
    (hD : ComputableInPolyTime D encCNF encBool) :
    ∃ (G : ℕ → CNF ℕ × (CNF ℕ × CNF ℕ)) (s : Polynomial ℕ),
      ComputableInPolyTime G encUnary (encProd encCNF (encProd encCNF encCNF)) ∧
      (∀ m, TripleLenIn encCNF m (s.eval m) (G m)) ∧
      (∀ m, (∃ ψ : CNF ℕ, (encCNF ψ).length = m ∧ D ψ ≠ decide (ψ ∈ SAT)) →
        TripleErr SAT D (G m)) ∧
      ∃ᶠ m in atTop, TripleErr SAT D (G m) := by
  let R : NPRelation encUnary :=
    { certLength := Polynomial.C 3 * Polynomial.X
      verifier := fun p => witCheck D p.1 (decodeWit p.1 p.2)
      computableInPolyTime_verifier := computableInPolyTime_witCheck
        (hD.comp (ComputableInPolyTime.snd _ _)) (by polytime) (by polytime) }
  have hleaf : ComputableInPolyTime
      (fun q : (ℕ × CNF ℕ) × List Bool => extractTriple D q.1.2 q.1.1 (decodeWit q.1.1 q.2))
      (encProd (encProd encUnary encCNF) encBits)
      (encProd encCNF (encProd encCNF encCNF)) :=
    computableInPolyTime_extractTriple (D := fun _ => D)
      (hD.comp (ComputableInPolyTime.snd _ _)) (by polytime) (by polytime) (by polytime)
  obtain ⟨G, P, hG_poly, hlen, htr⟩ := gsts_levin_driver D R hD id ComputableInPolyTime.id'
    (fun m fb w => extractTriple D fb m (decodeWit m w)) hleaf
  let s : Polynomial ℕ := pinBoundPoly.comp P
  have hG_transfer : ∀ m, (∃ ψ : CNF ℕ, (encCNF ψ).length = m ∧ D ψ ≠ decide (ψ ∈ SAT)) →
      TripleErr SAT D (G m) := by
    intro m ⟨ψ, hψlen, hψerr⟩
    obtain ⟨α, hαlen, hwit⟩ := exists_witCheck_of_err D hψlen hψerr
    have hdec := decodePairWit_encodePairWit_append cnfDecoder (pad := []) hψlen hαlen
    rw [List.append_nil] at hdec
    have hm_R : m ∈ R.language := ⟨encodeWit m ψ α, by
      simp only [R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        encUnary_apply, List.length_replicate, length_encodePairWit hαlen, hψlen]
      omega, by simpa only [R, decodeWit, hdec] using hwit⟩
    rcases htr m hm_R with ⟨t, hG, hdef⟩ | ⟨fb, w, hw, hG⟩
    · exact hG ▸ hdef
    · exact hG ▸ extractTriple_defeats D fb hw.2
  refine ⟨G, s, hG_poly, fun m => ?_, hG_transfer,
    (frequently_exists_err_of_SAT_notMem_P D hSAT hD).mono hG_transfer⟩
  rw [show s.eval m = pinBound (P.eval m) by simp [s, ← pinBound_eq_eval]]
  rcases hlen m with ⟨t, ht, hG⟩ | ⟨fb, w, hlo, hhi, hG⟩
  · exact hG ▸ ht
  · exact hG ▸ extractTriple_lengths D fb hlo hhi (decodeWit m w)

end DeterministicSAT

/-! ### `PSAT` reduction, padding, and deterministic `PSAT` triple defeater -/

private theorem mem_PSAT_nil_iff (ψ : CNF ℕ) : (ψ, []) ∈ PSAT ↔ ψ ∈ SAT := by
  simp [PSAT, SAT, CNF.Satisfiable]

private theorem length_encPSAT_nil (φ : CNF ℕ) :
    (encPSAT (φ, [])).length = 2 * (encCNF φ).length + 1 := by simp [encPSAT]

private def psatDecoder : Decoder encPSAT := cnfDecoder.pair .bits
private def psatUnits (α : List Bool) : CNF ℕ := SAT.units ((List.range α.length).zip α)
private def psatReduce (p : CNF ℕ × List Bool) : CNF ℕ := psatUnits p.2 ++ p.1
private def psatPad (m : ℕ) (p : CNF ℕ × List Bool) : CNF ℕ := padToLen m (psatReduce p)
private def psatPadBound (m : ℕ) : ℕ := m * (8 * m + 11) + 25 * m + 55

private noncomputable def psatPadBoundPoly : Polynomial ℕ :=
  Polynomial.C 8 * Polynomial.X ^ 2 + Polynomial.C 36 * Polynomial.X + Polynomial.C 55

private theorem psatPadBound_eq_eval (m : ℕ) : psatPadBound m = psatPadBoundPoly.eval m := by
  simp only [psatPadBound, psatPadBoundPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

private theorem mem_zip_range_iff {α : List Bool} {l : Literal ℕ} :
    l ∈ (List.range α.length).zip α ↔ ∃ (i : ℕ) (hi : i < α.length), l = (i, α[i]) := by
  rw [List.mem_iff_getElem]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨i, by simpa using hi, by simpa using h.symm⟩,
    fun ⟨i, hi, h⟩ => ⟨i, by simp [hi], by simpa using h.symm⟩⟩

private theorem psatPad_mem_SAT_iff (m : ℕ) (p : CNF ℕ × List Bool) :
    psatPad m p ∈ SAT ↔ p ∈ PSAT := by
  rw [psatPad, padToLen_mem_SAT_iff]
  simp only [SAT, PSAT, Set.mem_ofPred_eq, CNF.Satisfiable, psatReduce, psatUnits,
    SAT.eval_units_append]
  refine exists_congr fun σ => and_congr
    ⟨fun h i hi => h (i, p.2[i]) (mem_zip_range_iff.2 ⟨i, hi, rfl⟩), fun h l hl => ?_⟩ Iff.rfl
  obtain ⟨i, hi, rfl⟩ := mem_zip_range_iff.1 hl
  exact h i hi

private theorem length_encCNF_units_le_of_le (answers : List (Literal ℕ)) (B : ℕ)
    (h : ∀ l ∈ answers, l.1 ≤ B) :
    (encCNF (SAT.units answers)).length ≤ answers.length * (8 * B + 11) := by
  induction answers with
  | nil => simp [SAT.units, encCNF]
  | cons l answers ih =>
    have hv := Turing.MultiTapeTM.length_encNat_le_self l.1
    have hB := h l (List.mem_cons_self ..)
    have h₁ : (encCNF [[l]]).length ≤ 8 * B + 11 := by
      rw [SAT.length_encCNF_unit]
      omega
    have h₂ := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    rw [show SAT.units (l :: answers) = [[l]] ++ SAT.units answers from rfl,
      SAT.length_encCNF_append, List.length_cons, Nat.succ_mul]
    omega

private theorem length_encCNF_psatPad_bounds {m : ℕ} {p : CNF ℕ × List Bool}
    (hp : (encPSAT p).length = m) :
    m ≤ (encCNF (psatPad m p)).length ∧ (encCNF (psatPad m p)).length ≤ psatPadBound m := by
  refine ⟨le_length_encCNF_padToLen m (psatReduce p), ?_⟩
  have hprod : (encPSAT p).length = 2 * (encCNF p.1).length + 1 + p.2.length := by simp [encPSAT]
  have hunits : (encCNF (psatUnits p.2)).length ≤ m * (8 * m + 11) := by
    have h1 := length_encCNF_units_le_of_le ((List.range p.2.length).zip p.2) m fun l hl => by
      obtain ⟨i, hi, rfl⟩ := mem_zip_range_iff.1 hl
      omega
    have hlen : ((List.range p.2.length).zip p.2).length = p.2.length := by simp
    rw [hlen] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (by omega))
  rw [psatPad, length_encCNF_padToLen_eq, psatReduce, SAT.length_encCNF_append]
  dsimp only [psatPadBound]
  omega

@[local fun_prop]
private theorem computableInPolyTime_psatPad {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {p : γ → CNF ℕ × List Bool}
    (hm : ComputableInPolyTime m encIn encUnary) (hp : ComputableInPolyTime p encIn encPSAT) :
    ComputableInPolyTime (fun x => psatPad (m x) (p x)) encIn encCNF := by
  have _ : ComputableInPolyTime (fun x => (List.range (p x).2.length).zip (p x).2)
      encIn (encList (encProd encNat encBool)) :=
    (ComputableInPolyTime.zip encNat encBool).comp
      ((ComputableInPolyTime.range_binary.comp (by polytime)).prod
        (ComputableInPolyTime.bitsToList.comp (by polytime)))
  have _ : ComputableInPolyTime (fun x => psatUnits (p x).2) encIn encCNF := by
    polytime [psatUnits, SAT.units, encCNF]
  have _ : ComputableInPolyTime (fun x => psatReduce (p x)) encIn encCNF := by
    polytime [psatReduce, encCNF]
  polytime [psatPad]

private abbrev decodePSAT (m : ℕ) (w : List Bool) : (CNF ℕ × List Bool) × List Bool :=
  decodePairWit psatDecoder m (psatPadBound m) w

@[local fun_prop]
private theorem computableInPolyTime_decodePSAT {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {w : γ → List Bool} (hm : ComputableInPolyTime m encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => decodePSAT (m x) (w x)) encIn (encProd encPSAT encBits) := by
  have _ : ComputableInPolyTime psatPadBound encUnary encUnary := by polytime [psatPadBound]
  exact computableInPolyTime_decodePairWit psatDecoder.computableInPolyTime hm (by polytime) hw

private def psatWitCheck (D' : CNF ℕ × List Bool → Bool) (m : ℕ)
    (w : (CNF ℕ × List Bool) × List Bool) : Bool :=
  let φ := psatPad m w.1
  ((encPSAT w.1).length == m) &&
    ((D' w.1 != D' (φ, [])) || witCheckBody (fun χ => D' (χ, [])) (φ, w.2))

private def extractPSATTriple (D' : CNF ℕ × List Bool → Bool) (fallback : CNF ℕ) (m : ℕ)
    (w : (CNF ℕ × List Bool) × List Bool) :
    (CNF ℕ × List Bool) × ((CNF ℕ × List Bool) × (CNF ℕ × List Bool)) :=
  let φ := psatPad m w.1
  if (encPSAT w.1).length == m then
    if D' w.1 != D' (φ, []) then (w.1, ((φ, []), (φ, [])))
    else
      let (a, b, c) := extractTripleBody (fun χ => D' (χ, [])) (φ, w.2)
      ((a, []), ((b, []), (c, [])))
  else ((fallback, []), ((fallback, []), (fallback, [])))

open scoped Classical in
private theorem exists_psatWitCheck_of_err (D' : CNF ℕ × List Bool → Bool) {m : ℕ}
    {p : CNF ℕ × List Bool} (hp : (encPSAT p).length = m) (herr : D' p ≠ decide (p ∈ PSAT)) :
    ∃ α : List Bool, α.length ≤ psatPadBound m ∧ psatWitCheck D' m (p, α) = true := by
  have hlen : ((encPSAT p).length == m) = true := beq_iff_eq.2 hp
  by_cases hdiff : D' p ≠ D' (psatPad m p, [])
  · refine ⟨[], Nat.zero_le _, ?_⟩
    simp only [psatWitCheck, hlen, Bool.true_and, Bool.or_eq_true, bne_iff_ne, ne_eq]
    exact Or.inl hdiff
  · have herrφ : D' (psatPad m p, []) ≠ decide (psatPad m p ∈ SAT) := by
      simpa only [not_ne_iff.1 hdiff, psatPad_mem_SAT_iff m p] using herr
    obtain ⟨α, hαlen, hw⟩ := exists_witCheckBody_of_err (fun χ => D' (χ, [])) herrφ
    refine ⟨α, hαlen.trans ((length_distinctVars_le_encCNF _).trans
      (length_encCNF_psatPad_bounds hp).2), ?_⟩
    simp only [psatWitCheck, hlen, Bool.true_and, Bool.or_eq_true]
    exact Or.inr hw

private theorem tripleLenIn_psatNil {lo hi : ℕ} {t : CNF ℕ × (CNF ℕ × CNF ℕ)}
    (h : TripleLenIn encCNF lo hi t) :
    TripleLenIn encPSAT lo (2 * hi + 1) ((t.1, []), ((t.2.1, []), (t.2.2, []))) := by
  rcases t with ⟨a, b, c⟩
  simp only [TripleLenIn, length_encPSAT_nil] at h ⊢
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem extractPSATTriple_lengths (D' : CNF ℕ × List Bool → Bool) (fallback : CNF ℕ)
    {m B : ℕ} (hpadB : psatPadBound m ≤ B) (hfb_lo : m ≤ (encCNF fallback).length)
    (hfb_hi : (encCNF fallback).length ≤ B) (w : (CNF ℕ × List Bool) × List Bool) :
    TripleLenIn encPSAT m (2 * pinBound B + 1) (extractPSATTriple D' fallback m w) := by
  dsimp only [extractPSATTriple]
  split_ifs with hlen hdiff
  · obtain ⟨hloφ, hhiφ⟩ := length_encCNF_psatPad_bounds (beq_iff_eq.1 hlen)
    have hhiB := (hhiφ.trans hpadB).trans (le_pinBound B)
    simp only [TripleLenIn, length_encPSAT_nil, beq_iff_eq.1 hlen]
    exact ⟨le_rfl, by omega, by omega, by omega, by omega, by omega⟩
  · obtain ⟨hloφ, hhiφ⟩ := length_encCNF_psatPad_bounds (beq_iff_eq.1 hlen)
    exact tripleLenIn_psatNil ((extractTripleBody_lengths (fun χ => D' (χ, []))
      (psatPad m w.1, w.2)).mono hloφ (pinBound_mono (hhiφ.trans hpadB)))
  · exact tripleLenIn_psatNil (TripleLenIn.diag hfb_lo (hfb_hi.trans (le_pinBound B)))

open scoped Classical in
private theorem extractPSATTriple_defeats (D' : CNF ℕ × List Bool → Bool) (fallback : CNF ℕ)
    {m : ℕ} {w : (CNF ℕ × List Bool) × List Bool} (hw : psatWitCheck D' m w = true) :
    TripleErr PSAT D' (extractPSATTriple D' fallback m w) := by
  simp only [psatWitCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hw
  dsimp only [extractPSATTriple]
  split_ifs with hlen hdiff
  · simp only [bne_iff_ne, ne_eq] at hdiff
    by_cases hp : D' w.1 = decide (w.1 ∈ PSAT)
    · refine Or.inr (Or.inl fun heq => hdiff ?_)
      rw [hp, heq, decide_eq_decide]
      exact (psatPad_mem_SAT_iff m w.1).symm.trans (mem_PSAT_nil_iff _).symm
    · exact Or.inl hp
  · simpa only [TripleErr, mem_PSAT_nil_iff] using
      extractTripleBody_defeats (fun χ => D' (χ, [])) (hw.2.resolve_left hdiff)
  · exact absurd (beq_iff_eq.2 hw.1) hlen

open scoped Classical in
/-- Deterministic polynomial-time triple `SAT` and `PSAT` defeaters (Gutfreund, Shaltiel, and
Ta-Shma, CCC 2005 / *Comput. Complexity* 2007, Theorem 3.1): assuming `SAT ∉ P encCNF`, every
polynomial-time candidate decider `D` for `SAT` (and every `D'` for `PSAT`) admits a
polynomial-time triple generator `G` (respectively `G'`) whose outputs all have encoded lengths in
`[m, s(m)]` (with `encCNF` for `SAT` and `encPSAT` for `PSAT`), defeating the candidate at every
length `m` where it errs on some instance of encoded length `m` (and hence at infinitely many
lengths `m`). -/
theorem gsts_polyTime_triple_sat_and_psat_defeater (hSAT : SAT ∉ P encCNF) :
    (∀ D : CNF ℕ → Bool, ComputableInPolyTime D encCNF encBool →
      ∃ (G : ℕ → CNF ℕ × (CNF ℕ × CNF ℕ)) (s : Polynomial ℕ),
        ComputableInPolyTime G encUnary (encProd encCNF (encProd encCNF encCNF)) ∧
        (∀ m, let (φ₁, φ₂, φ₃) := G m
          m ≤ (encCNF φ₁).length ∧ (encCNF φ₁).length ≤ s.eval m ∧
          m ≤ (encCNF φ₂).length ∧ (encCNF φ₂).length ≤ s.eval m ∧
          m ≤ (encCNF φ₃).length ∧ (encCNF φ₃).length ≤ s.eval m) ∧
        (∀ m, (∃ ψ : CNF ℕ, (encCNF ψ).length = m ∧ D ψ ≠ decide (ψ ∈ SAT)) →
          let (φ₁, φ₂, φ₃) := G m
          D φ₁ ≠ decide (φ₁ ∈ SAT) ∨
          D φ₂ ≠ decide (φ₂ ∈ SAT) ∨
          D φ₃ ≠ decide (φ₃ ∈ SAT)) ∧
        ∃ᶠ m in atTop,
          let (φ₁, φ₂, φ₃) := G m
          D φ₁ ≠ decide (φ₁ ∈ SAT) ∨
          D φ₂ ≠ decide (φ₂ ∈ SAT) ∨
          D φ₃ ≠ decide (φ₃ ∈ SAT)) ∧
    ∀ D' : CNF ℕ × List Bool → Bool, ComputableInPolyTime D' encPSAT encBool →
      ∃ (G' : ℕ → (CNF ℕ × List Bool) × ((CNF ℕ × List Bool) × (CNF ℕ × List Bool)))
        (s : Polynomial ℕ),
        ComputableInPolyTime G' encUnary (encProd encPSAT (encProd encPSAT encPSAT)) ∧
        (∀ m, let (p₁, p₂, p₃) := G' m
          m ≤ (encPSAT p₁).length ∧ (encPSAT p₁).length ≤ s.eval m ∧
          m ≤ (encPSAT p₂).length ∧ (encPSAT p₂).length ≤ s.eval m ∧
          m ≤ (encPSAT p₃).length ∧ (encPSAT p₃).length ≤ s.eval m) ∧
        (∀ m, (∃ p : CNF ℕ × List Bool, (encPSAT p).length = m ∧ D' p ≠ decide (p ∈ PSAT)) →
          let (p₁, p₂, p₃) := G' m
          D' p₁ ≠ decide (p₁ ∈ PSAT) ∨
          D' p₂ ≠ decide (p₂ ∈ PSAT) ∨
          D' p₃ ≠ decide (p₃ ∈ PSAT)) ∧
        ∃ᶠ m in atTop,
          let (p₁, p₂, p₃) := G' m
          D' p₁ ≠ decide (p₁ ∈ PSAT) ∨
          D' p₂ ≠ decide (p₂ ∈ PSAT) ∨
          D' p₃ ≠ decide (p₃ ∈ PSAT) := by
  refine ⟨fun D hD => gsts_polyTime_triple_sat_defeater D hSAT hD, fun D' hD' => ?_⟩
  let D (ψ : CNF ℕ) : Bool := D' (ψ, [])
  have hD : ComputableInPolyTime D encCNF encBool :=
    hD'.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const []))
  let R : NPRelation encUnary :=
    { certLength := Polynomial.X + Polynomial.C 2 * psatPadBoundPoly
      verifier := fun q => psatWitCheck D' q.1 (decodePSAT q.1 q.2)
      computableInPolyTime_verifier := by
        have _ := computableInPolyTime_witCheckBody (encIn := encProd encUnary encBits)
          (D := fun _ => D) (hD.comp (ComputableInPolyTime.snd _ _))
          (p := fun q => (psatPad q.1 (decodePSAT q.1 q.2).1, (decodePSAT q.1 q.2).2))
          (by polytime)
        polytime [psatWitCheck] }
  have hleaf : ComputableInPolyTime (fun q : (ℕ × CNF ℕ) × List Bool =>
      extractPSATTriple D' q.1.2 q.1.1 (decodePSAT q.1.1 q.2))
      (encProd (encProd encUnary encCNF) encBits) (encProd encPSAT (encProd encPSAT encPSAT)) := by
    have _ := computableInPolyTime_extractTripleBody
      (encIn := encProd (encProd encUnary encCNF) encBits) (D := fun _ => D)
      (hD.comp (ComputableInPolyTime.snd _ _))
      (p := fun q => (psatPad q.1.1 (decodePSAT q.1.1 q.2).1, (decodePSAT q.1.1 q.2).2))
      (by polytime)
    exact ComputableInPolyTime.ite (by polytime)
      (ComputableInPolyTime.ite (by polytime) (by polytime) (by polytime)) (by polytime)
  obtain ⟨G', P, hG'_poly, hlen, htr⟩ := gsts_levin_driver D R hD
    (fun t => ((t.1, []), ((t.2.1, []), (t.2.2, [])))) (by polytime)
    (fun m fb w => extractPSATTriple D' fb m (decodePSAT m w)) hleaf
  let s : Polynomial ℕ :=
    Polynomial.C 2 * (pinBoundPoly.comp (P + psatPadBoundPoly)) + Polynomial.C 1
  have hG'_transfer :
      ∀ m, (∃ p : CNF ℕ × List Bool, (encPSAT p).length = m ∧ D' p ≠ decide (p ∈ PSAT)) →
        TripleErr PSAT D' (G' m) := by
    intro m ⟨p, hplen, hperr⟩
    obtain ⟨α, hαlen, hwit⟩ := exists_psatWitCheck_of_err D' hplen hperr
    have hdec := decodePairWit_encodePairWit_append psatDecoder (pad := []) hplen hαlen
    rw [List.append_nil] at hdec
    have hm_R : m ∈ R.language := ⟨encodePairWit encPSAT (psatPadBound m) p α, by
      simp only [R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, encUnary_apply, List.length_replicate, ← psatPadBound_eq_eval,
        length_encodePairWit hαlen, hplen],
      by simpa only [R, decodePSAT, hdec] using hwit⟩
    rcases htr m hm_R with ⟨t, hG, hdef⟩ | ⟨fb, w, hw, hG⟩
    · simpa only [TripleErr, hG, D, mem_PSAT_nil_iff] using hdef
    · exact hG ▸ extractPSATTriple_defeats D' fb hw.2
  refine ⟨G', s, hG'_poly, fun m => ?_, hG'_transfer, Filter.frequently_atTop.2 fun M => ?_⟩
  · rw [show s.eval m = 2 * pinBound (P.eval m + psatPadBound m) + 1 by
      simp only [s, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, ← pinBound_eq_eval, ← psatPadBound_eq_eval]]
    rcases hlen m with ⟨t, ht, hG⟩ | ⟨fb, w, hlo, hhi, hG⟩
    · exact hG ▸ tripleLenIn_psatNil (ht.mono le_rfl (pinBound_mono (Nat.le_add_right _ _)))
    · exact hG ▸ extractPSATTriple_lengths D' fb (Nat.le_add_left _ _)
        hlo (hhi.trans (Nat.le_add_right _ _)) _
  · obtain ⟨n, hnM, ψ, hψlen, hψerr⟩ :=
      Filter.frequently_atTop.1 (frequently_exists_err_of_SAT_notMem_P D hSAT hD) M
    exact ⟨2 * n + 1, by omega, hG'_transfer _ ⟨(ψ, []), by rw [length_encPSAT_nil, hψlen],
      by simpa only [D, mem_PSAT_nil_iff] using hψerr⟩⟩

end Cslib.Complexity

end
