/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.PH

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification
import CslibFrontier.Computability.Complexity.Classes.Oracle.CanonicalReplay
import CslibFrontier.Computability.Complexity.Classes.PH.OracleTranscript
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Foundations.Combinatorics.Lautemann
import CslibFrontier.Tactic.PolyTime

/-!
# The symmetric alternation class `S₂P`

A problem `A` lies in **symmetric alternation** `S₂P` (`Cslib.Complexity.S2P`) when a
polynomial-time verifier `V (a, y ++ z)` admits an irrefutable YES witness `y` (beating every `z`)
for `a ∈ A` and an irrefutable NO witness `z` (beating every `y`) for `a ∉ A`
[Canetti1996], [RussellSundaram1998], [Cai2007]. As in `Cslib.Complexity.PH`, the YES and NO
witnesses may have separate polynomial lengths `p` and `q`; padding the shorter block shows this
matches the equal-length definition.

Defined polymorphically over `enc : α ↪ List Bool`, `S2P` satisfies:
* **Closure (`compl_mem_S2P_iff`, `PolyTimeReducible.mem_S2P`):** swapping witness blocks and
  negating `V` gives `coS₂P = S₂P`; `S2P` is closed under polynomial-time many-one reductions.
* **Hierarchy bounds (`S2P_subset_SigmaP_two_inter_PiP_two`, `NP_subset_S2P`, `coNP_subset_S2P`,
  `P_subset_S2P`):** `P ⊆ NP ∪ coNP ⊆ S₂P ⊆ Σ₂P ∩ Π₂P`.
* **`P^NP ⊆ S₂P` (`PWithOracle_subset_S2P`, `iUnion_PWithOracle_NP_subset_S2P`):** each player
  gives an oracle reply transcript with `NP` witnesses for `true` replies, and the verifier checks
  the first disagreement [RussellSundaram1998], [Cai2007].
* **`BPP ⊆ MA ⊆ S₂P` (`MA_subset_S2P`, `BPP_subset_S2P`):** amplifying an `MA` verifier via
  `merlinArthurRepeat` yields a Lautemann shift cover (`s = m + 1`) on YES instances and
  `k = W + s m + 1` refuting challenges via union bound on NO instances [RussellSundaram1998],
  [Canetti1996].

## Main definitions

* `Cslib.Complexity.IsS2PVerifier`: symmetric-alternation verifier specification.
* `Cslib.Complexity.S2P`: the complexity class `S₂P`.

## Main results

* `Cslib.Complexity.compl_mem_S2P_iff`: `S₂P` is closed under complement.
* `Cslib.Complexity.PolyTimeReducible.mem_S2P`: `S₂P` is closed under polynomial-time reductions.
* `Cslib.Complexity.S2P_subset_SigmaP_two_inter_PiP_two`: `S₂P ⊆ Σ₂P ∩ Π₂P`.
* `Cslib.Complexity.NP_subset_S2P`, `Cslib.Complexity.coNP_subset_S2P`,
  `Cslib.Complexity.P_subset_S2P`.
* `Cslib.Complexity.PWithOracle_subset_S2P`, `Cslib.Complexity.iUnion_PWithOracle_NP_subset_S2P`:
  `P^NP ⊆ S₂P`.
* `Cslib.Complexity.MA_subset_S2P`, `Cslib.Complexity.BPP_subset_S2P`: `BPP ⊆ MA ⊆ S₂P`.

## References

* [R. Canetti, *More on BPP and the polynomial-time hierarchy*][Canetti1996]
* [A. Russell and R. Sundaram, *Symmetric alternation captures BPP*][RussellSundaram1998]
* [J.-Y. Cai, *S₂^p ⊆ ZPP^{NP}*][Cai2007]
-/

public section

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM

variable {α β : Type} {enc : α ↪ List Bool} {A : Set α}

/-! ### Definition and basic closure -/

/-- `V` is a symmetric-alternation (`S₂P`) verifier for `A` with YES-witness length `p(|enc a|)`
and NO-witness length `q(|enc a|)`: members admit an irrefutable `y` (`V (a, y ++ z) = true` for all
`z`) and non-members admit an irrefutable `z` (`V (a, y ++ z) = false` for all `y`). -/
@[expose] def IsS2PVerifier (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V : α × List Bool → Bool) (A : Set α) : Prop :=
  ∀ a,
    (a ∈ A → ∃ y : List Bool, y.length = p.eval (enc a).length ∧
      ∀ z : List Bool, z.length = q.eval (enc a).length → V (a, y ++ z) = true) ∧
    (a ∉ A → ∃ z : List Bool, z.length = q.eval (enc a).length ∧
      ∀ y : List Bool, y.length = p.eval (enc a).length → V (a, y ++ z) = false)

/-- The symmetric alternation class `S₂P` with respect to `enc`
([Canetti1996], [RussellSundaram1998]). -/
@[expose] def S2P (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (p q : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime V (encProd enc encBits) encBool ∧ IsS2PVerifier enc p q V A}

/-- `S₂P` is closed under complement: swap the YES and NO witness blocks and negate `V`. -/
theorem compl_mem_S2P (hA : A ∈ S2P enc) : Aᶜ ∈ S2P enc :=
  let ⟨p, q, V, hV, hS⟩ := hA
  ⟨q, p,
    fun x => !V (x.1, x.2.drop (q.eval (enc x.1).length) ++ x.2.take (q.eval (enc x.1).length)),
    by polytime, fun a =>
      ⟨fun ha => ((hS a).2 ha).imp fun _ ⟨hz, hVz⟩ => ⟨hz, fun y hy => by simp [← hz, hVz y hy]⟩,
       fun ha => ((hS a).1 (not_not.1 ha)).imp fun _ ⟨hy, hVy⟩ =>
         ⟨hy, fun z hz => by simp [← hz, hVy z hz]⟩⟩⟩

/-- `S₂P` equals its complement class `coS₂P`. -/
theorem compl_mem_S2P_iff : Aᶜ ∈ S2P enc ↔ A ∈ S2P enc :=
  ⟨fun h => by simpa only [compl_compl] using compl_mem_S2P h, compl_mem_S2P⟩

/-- `S₂P` is closed under polynomial-time many-one reductions. -/
theorem PolyTimeReducible.mem_S2P {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} (hred : PolyTimeReducible encA encB A B) (hB : B ∈ S2P encB) :
    A ∈ S2P encA := by
  obtain ⟨f, hf, hiff⟩ := hred
  obtain ⟨p, q, V, hV, hS⟩ := hB
  obtain ⟨P₁, T₁, hT₁, hP₁, hT₁e⟩ := exists_truncated_verifier hf p (.snd encB encBits)
  obtain ⟨P₂, T₂, hT₂, hP₂, hT₂e⟩ := exists_truncated_verifier hf q (.snd encB encBits)
  let V' x := V (f x.1, T₁ x ++ T₂ (x.1, x.2.drop (P₁.eval (encA x.1).length)))
  have hV'_append a {y z} (hy : y.length = P₁.eval (encA a).length) : V' (a, y ++ z) =
      V (f a, y.take (p.eval (encB (f a)).length) ++ z.take (q.eval (encB (f a)).length)) := by
    simp only [V', hT₁e, List.take_append_of_le_length (hy ▸ hP₁ a), ← hy, List.drop_left, hT₂e]
  refine ⟨P₁, P₂, V', by polytime [V'], fun a =>
    ⟨fun ha => ((hS (f a)).1 ((hiff a).1 ha)).elim fun y₀ ⟨hy₀, hVy₀⟩ =>
      have hy : (y₀ ++ List.replicate (P₁.eval (encA a).length - y₀.length) false).length =
          P₁.eval (encA a).length := by simp [hy₀, Nat.add_sub_of_le (hP₁ a)]
      ⟨_, hy, fun z hz => by
        simpa only [hV'_append a hy, List.take_left' hy₀] using
          hVy₀ _ (by simp [hz, Nat.min_eq_left (hP₂ a)])⟩,
     fun ha => ((hS (f a)).2 (mt (hiff a).2 ha)).elim fun z₀ ⟨hz₀, hVz₀⟩ =>
      ⟨z₀ ++ List.replicate (P₂.eval (encA a).length - z₀.length) false,
        by simp [hz₀, Nat.add_sub_of_le (hP₂ a)], fun y hy => by
          simpa only [hV'_append a hy, List.take_left' hz₀] using
            hVz₀ _ (by simp [hy, Nat.min_eq_left (hP₁ a)])⟩⟩⟩

/-! ### Inclusions between `P`, `NP`, `coNP`, `S₂P`, and `Σ₂P ∩ Π₂P` -/

/-- **`S₂P ⊆ Σ₂P`.** -/
theorem S2P_subset_SigmaP_two : S2P enc ⊆ SigmaP 2 enc := fun _ ⟨p, q, V, hV, hS⟩ =>
  ⟨[p, q], V, rfl, hV, fun a => by
    simp only [List.map_cons, List.map_nil, alternation_true_cons, alternation_false_cons,
      alternation_nil, List.append_nil]
    exact ⟨(hS a).1, fun ⟨y, hy, hVy⟩ => by_contra fun ha =>
      let ⟨z, hz, hVz⟩ := (hS a).2 ha
      Bool.noConfusion ((hVy z hz).symm.trans (hVz y hy))⟩⟩

/-- **`S₂P ⊆ Π₂P`.** -/
theorem S2P_subset_PiP_two : S2P enc ⊆ PiP 2 enc := fun _ hA => by
  simpa only [compl_compl] using compl_mem_PiP_iff.2 (S2P_subset_SigmaP_two (compl_mem_S2P hA))

/-- **`S₂P ⊆ Σ₂P ∩ Π₂P`.** -/
theorem S2P_subset_SigmaP_two_inter_PiP_two : S2P enc ⊆ SigmaP 2 enc ∩ PiP 2 enc :=
  fun _ hA => ⟨S2P_subset_SigmaP_two hA, S2P_subset_PiP_two hA⟩

/-- **`NP ⊆ S₂P`.** -/
theorem NP_subset_S2P : NP enc ⊆ S2P enc := fun _ hA =>
  let ⟨p, V, hV, hA⟩ := mem_NP.1 hA
  ⟨p, 0, V, hV, fun a =>
    ⟨fun ha => ((hA a).1 ha).imp fun _ ⟨hy, hVy⟩ => ⟨hy, fun _ hz => by simp_all⟩,
     fun ha => ⟨[], by simp, fun y hy =>
       Bool.eq_false_iff.2 fun hVy => ha ((hA a).2 ⟨y, hy, by simpa using hVy⟩)⟩⟩⟩

/-- **`coNP ⊆ S₂P`.** -/
theorem coNP_subset_S2P : coNP enc ⊆ S2P enc := fun _ hA =>
  compl_mem_S2P_iff.1 (NP_subset_S2P hA)

/-- **`P ⊆ S₂P`.** -/
theorem P_subset_S2P : P enc ⊆ S2P enc :=
  P_subset_NP.trans NP_subset_S2P

/-! ### `P^NP ⊆ S₂P` -/

/-- Side-check for `P^NP ⊆ S₂P`: checks that the `T(|enc a|)`-bit transcript prefix replays to
`encBool want` and every `true` reply bit is a pending query certified by its `W_A(|enc a|)`-bit
witness row under `V_A`. -/
private def oracleSideValid {t m : ℕ}
    (machine : _root_.Turing.MultiTapePTM t Bool (Fin m) Unit)
    (enc : α ↪ List Bool) (T q_A W_A : Polynomial ℕ) (V_A : List Bool × List Bool → Bool)
    (want : Bool) (a : α) (side : List Bool) : Bool :=
  let n := (enc a).length
  let tr := side.take (T.eval n)
  let wits := side.drop (T.eval n)
  decide (machine.replayOutput (enc a) tr = encBool want) &&
    (List.range (T.eval n)).all fun i =>
      !tr.getD i false ||
        ((machine.pendingQuery (machine.replayPrefix (enc a) tr i)).isSome &&
          V_A (machine.pendingRequest (machine.replayPrefix (enc a) tr i),
            (BitString.listRow (W_A.eval n) i wits).take
              (q_A.eval (machine.pendingRequest (machine.replayPrefix (enc a) tr i)).length)))

/-- The `S₂P` verifier simulating a deterministic polynomial-time oracle machine with an `NP`
oracle. -/
private def oracleS2PVerifier {t m : ℕ}
    (machine : _root_.Turing.MultiTapePTM t Bool (Fin m) Unit)
    (enc : α ↪ List Bool) (T q_A W_A P_side : Polynomial ℕ)
    (V_A : List Bool × List Bool → Bool) (x : α × List Bool) : Bool :=
  let n := (enc x.1).length
  let y := x.2.take (P_side.eval n)
  let z := x.2.drop (P_side.eval n)
  let trY := y.take (T.eval n)
  let trZ := z.take (T.eval n)
  oracleSideValid machine enc T q_A W_A V_A true x.1 y &&
    (!oracleSideValid machine enc T q_A W_A V_A false x.1 z ||
      (List.range (T.eval n)).any fun i =>
        (trY.getD i false && !trZ.getD i false) &&
          (List.range i).all fun j => trY.getD j false == trZ.getD j false)

open Classical in
private theorem oracleSideValid_canonical {t m : ℕ}
    (machine : _root_.Turing.MultiTapePTM t Bool (Fin m) Unit)
    {O : Set (List Bool)} {T q_A : Polynomial ℕ} {V_A : List Bool × List Bool → Bool}
    (hVer_A : ∀ a, a ∈ O ↔ ∃ w : List Bool, w.length = q_A.eval (encBits a).length ∧
      V_A (a, w) = true) (a : α) (want : Bool)
    (hout : machine.replayOutput (enc a)
      (machine.oracleReplies (fun q => decide (q ∈ O)) (T.eval (enc a).length) (enc a)) =
      encBool want) :
    let W_A : Polynomial ℕ := q_A.comp (Polynomial.X + T)
    let trStar := machine.oracleReplies (fun q => decide (q ∈ O)) (T.eval (enc a).length) (enc a)
    ∃ sideStar : List Bool,
      sideStar.length = (T + T * W_A).eval (enc a).length ∧
      sideStar.take (T.eval (enc a).length) = trStar ∧
      oracleSideValid machine enc T q_A W_A V_A want a sideStar = true := by
  intro W_A trStar
  have htrStar_len : trStar.length = T.eval (enc a).length := machine.length_oracleReplies _ _ _
  have hcanon := (mem_oracleTranscriptYes_inter_oracleTranscriptNo (machine := machine) (enc := enc)
    (A := O) (x := (a, trStar))).2 (by rw [htrStar_len])
  have htrStar_yes {i : ℕ} (hi : i < T.eval (enc a).length) (hbit : trStar.getD i false = true) :=
    mem_oracleTranscriptYes.1 hcanon.1 i (htrStar_len.symm ▸ hi) hbit
  let rowOf (i : Fin (T.eval (enc a).length)) : List Bool :=
    if h : trStar.getD i.val false = true then
      let w := Classical.choose ((hVer_A _).1 (htrStar_yes i.isLt h).2)
      w ++ List.replicate (W_A.eval (enc a).length - w.length) false
    else List.replicate (W_A.eval (enc a).length) false
  have hrow_len (i : Fin (T.eval (enc a).length)) : (rowOf i).length = W_A.eval (enc a).length := by
    dsimp only [rowOf]
    split_ifs with h
    · rw [List.length_append, List.length_replicate,
        (Classical.choose_spec ((hVer_A _).1 (htrStar_yes i.isLt h).2)).1]
      exact Nat.add_sub_of_le (by
        simp only [W_A, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        exact q_A.eval_mono
          ((machine.length_pendingRequest_replayPrefix_le (enc a) trStar i.val).trans (by omega)))
    · simp
  refine ⟨trStar ++ (List.ofFn rowOf).flatten,
    by simp [htrStar_len, List.length_flatten, List.map_ofFn, Function.comp_def, hrow_len],
    List.take_left' htrStar_len, ?_⟩
  simp only [oracleSideValid, List.take_left' htrStar_len, List.drop_left' htrStar_len,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true']
  refine ⟨hout, fun i hi => (Bool.eq_false_or_eq_true _).symm.imp_right fun hbit => ?_⟩
  have hspec := Classical.choose_spec ((hVer_A _).1 (htrStar_yes hi hbit).2)
  have hlen_w : _ =
      q_A.eval (machine.pendingRequest (machine.replayPrefix (enc a) trStar i)).length := hspec.1
  exact ⟨(htrStar_yes hi hbit).1, by
    simpa only [BitString.listRow_flatten_ofFn rowOf hrow_len ⟨i, hi⟩, rowOf, hbit,
      ↓reduceDIte, List.take_left' hlen_w] using hspec.2⟩

private theorem oracleSideValid_spec {t m : ℕ}
    (machine : _root_.Turing.MultiTapePTM t Bool (Fin m) Unit)
    {O : Set (List Bool)} {T q_A : Polynomial ℕ} {V_A : List Bool × List Bool → Bool}
    (hVer_A : ∀ a, a ∈ O ↔ ∃ w : List Bool, w.length = q_A.eval (encBits a).length ∧
      V_A (a, w) = true) (a : α) (want : Bool) (side : List Bool)
    (hval : oracleSideValid machine enc T q_A (q_A.comp (Polynomial.X + T)) V_A want a side =
      true) :
    machine.replayOutput (enc a) (side.take (T.eval (enc a).length)) = encBool want ∧
    ∀ i < T.eval (enc a).length, (side.take (T.eval (enc a).length)).getD i false = true →
      (machine.pendingQuery (machine.replayPrefix (enc a)
        (side.take (T.eval (enc a).length)) i)).isSome ∧
      machine.pendingRequest (machine.replayPrefix (enc a)
        (side.take (T.eval (enc a).length)) i) ∈ O := by
  simp only [oracleSideValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hval
  refine ⟨hval.1, fun i hi hbit => ?_⟩
  obtain ⟨hq, hV⟩ := (hval.2 i hi).resolve_left (hbit ▸ Bool.false_ne_true.symm)
  refine ⟨hq, (hVer_A _).2 ⟨_, ?_, hV⟩⟩
  rw [List.length_take, BitString.length_listRow]
  exact Nat.min_eq_left (by
    simpa only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] using
      q_A.eval_mono ((machine.length_pendingRequest_replayPrefix_le (enc a) _ i).trans (by omega)))

open Classical in
private theorem oracleTranscript_refute_first_diff {t m : ℕ}
    (machine : _root_.Turing.MultiTapePTM t Bool (Fin m) Unit)
    {O : Set (List Bool)} {T : Polynomial ℕ} (a : α)
    {tr : List Bool} (htr_len : tr.length = T.eval (enc a).length)
    {i : ℕ} (hiT : i < T.eval (enc a).length)
    (hagree : ∀ j < i, tr.getD j false =
      (machine.oracleReplies (fun q => decide (q ∈ O))
        (T.eval (enc a).length) (enc a)).getD j false)
    (hbStar : (machine.oracleReplies (fun q => decide (q ∈ O))
      (T.eval (enc a).length) (enc a)).getD i false = false)
    (hmem : (machine.pendingQuery (machine.replayPrefix (enc a) tr i)).isSome ∧
      machine.pendingRequest (machine.replayPrefix (enc a) tr i) ∈ O) : False := by
  set trStar := machine.oracleReplies (fun q => decide (q ∈ O)) (T.eval (enc a).length) (enc a)
  have htrStar_len : trStar.length = T.eval (enc a).length := machine.length_oracleReplies _ _ _
  have hpref : machine.replayPrefix (enc a) tr i = machine.replayPrefix (enc a) trStar i :=
    congrArg (machine.replayConfig (enc a)) <|
      List.ext_getElem (by simp [htr_len, htrStar_len, hiT.le]) fun j hj _ => by
        have hji : j < i := by simpa [htr_len, hiT.le] using hj
        simpa only [List.getElem_take, List.getD_eq_getElem _ _ (htr_len ▸ hji.trans hiT),
          List.getD_eq_getElem _ _ (htrStar_len ▸ hji.trans hiT)] using hagree j hji
  exact mem_oracleTranscriptNo.1 ((mem_oracleTranscriptYes_inter_oracleTranscriptNo
    (machine := machine) (enc := enc) (A := O) (x := (a, trStar))).2 (by rw [htrStar_len])).2
    i (htrStar_len.symm ▸ hiT) hbStar (hpref ▸ hmem.1) (hpref ▸ hmem.2)

/-- **`P^O ⊆ S₂P` for every `O ∈ NP`** ([RussellSundaram1998], [Cai2007]). -/
theorem PWithOracle_subset_S2P {O : Set (List Bool)} (hO : O ∈ NP encBits) :
    PWithOracle O enc ⊆ S2P enc := by
  classical
  obtain ⟨q_A, V_A, hV_A, hVer_A⟩ := mem_NP.1 hO
  rintro L ⟨f, hf, hL⟩
  obtain ⟨t, m, machine, T, hout⟩ := hf.exists_replayOutput
  let W_A : Polynomial ℕ := q_A.comp (Polynomial.X + T)
  let P_side : Polynomial ℕ := T + T * W_A
  have hvalid (want : Bool) : ComputableInPolyTime
      (fun x : α × List Bool => oracleSideValid machine enc T q_A W_A V_A want x.1 x.2)
      (encProd enc encBits) encBool := by
    have harg : ComputableInPolyTime
        (fun p : (α × List Bool) × ℕ => ((enc p.1.1, p.1.2.take (T.eval (enc p.1.1).length)), p.2))
        (encProd (encProd enc encBits) encUnary) (encProd (encProd encBits encBits) encUnary) := by
      polytime
    have hq := machine.replayPrefix_isQuery_pt.comp harg
    have hreq := machine.replayPrefix_pendingRequest_pt.comp harg
    polytime [oracleSideValid]
  refine ⟨P_side, P_side, oracleS2PVerifier machine enc T q_A W_A P_side V_A,
    by polytime [oracleS2PVerifier], fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · let trStar := machine.oracleReplies (fun q => decide (q ∈ O)) (T.eval (enc a).length) (enc a)
    have htrStar_len : trStar.length = T.eval (enc a).length := machine.length_oracleReplies _ _ _
    have houtT : machine.replayOutput (enc a) trStar = encBool true := (hL a).1 ha ▸ hout a
    obtain ⟨sideStar, hlen, htake, hvalS⟩ := oracleSideValid_canonical machine hVer_A a true houtT
    refine ⟨sideStar, hlen, fun z hz => ?_⟩
    simp only [oracleS2PVerifier, P_side, W_A, ← hlen, List.take_left, List.drop_left, htake, hvalS,
      Bool.true_and, Bool.or_eq_true, Bool.not_eq_true']
    rcases Bool.eq_false_or_eq_true (oracleSideValid machine enc T q_A W_A V_A false a z) with
      hvalZ | hvalZ
    · right
      obtain ⟨houtZ, hmemZ⟩ := oracleSideValid_spec machine hVer_A a false z hvalZ
      set trZ := z.take (T.eval (enc a).length)
      have htrZ_len : trZ.length = T.eval (enc a).length := by simp [trZ, hz, P_side]
      have hex : ∃ i, i < T.eval (enc a).length ∧ trStar.getD i false ≠ trZ.getD i false :=
        by_contra fun h => Bool.noConfusion <| encBool.injective <| houtT.symm.trans <|
          (List.ext_getElem (htrStar_len.trans htrZ_len.symm) fun i hi _ => by
            simpa only [List.getD_eq_getElem _ _ hi,
              List.getD_eq_getElem _ _ ((htrStar_len.trans htrZ_len.symm) ▸ hi)] using
              of_not_not fun hne => h ⟨i, htrStar_len ▸ hi, hne⟩).symm ▸ houtZ
      obtain ⟨hiT, hdiff⟩ := Nat.find_spec hex
      have hagree : ∀ j < Nat.find hex, trStar.getD j false = trZ.getD j false :=
        fun j hj => by_contra fun hne => Nat.find_min hex hj ⟨hj.trans hiT, hne⟩
      have htrZ_false : trZ.getD (Nat.find hex) false = false := Bool.eq_false_iff.2 fun hbZ =>
        oracleTranscript_refute_first_diff machine a htrZ_len hiT
          (fun j hj => (hagree j hj).symm) (by grind) (hmemZ _ hiT hbZ)
      exact List.any_eq_true.2 ⟨Nat.find hex, List.mem_range.2 hiT, by
        simpa only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range,
          beq_iff_eq] using ⟨⟨by grind, htrZ_false⟩, hagree⟩⟩
    · exact Or.inl hvalZ
  · obtain ⟨sideStar, hlen, htake, hvalS⟩ := oracleSideValid_canonical machine hVer_A a false
      ((Bool.eq_false_iff.2 fun h => ha ((hL a).2 h)) ▸ hout a)
    refine ⟨sideStar, hlen, fun y hy => Bool.eq_false_iff.2 fun h => ?_⟩
    simp only [oracleS2PVerifier, P_side, W_A, ← hy, List.take_left, List.drop_left, htake, hvalS,
      Bool.not_true, Bool.false_or, Bool.and_eq_true, List.any_eq_true, List.mem_range,
      Bool.not_eq_true', List.all_eq_true, beq_iff_eq] at h
    obtain ⟨hvalY, i, hiT, ⟨hbY, hbStar⟩, hagree⟩ := h
    exact oracleTranscript_refute_first_diff machine a (by simp [hy, P_side]) hiT hagree
      hbStar ((oracleSideValid_spec machine hVer_A a true y hvalY).2 i hiT hbY)

/-- **`P^NP ⊆ S₂P`** ([RussellSundaram1998], [Cai2007]). -/
theorem iUnion_PWithOracle_NP_subset_S2P (enc : α ↪ List Bool) :
    (⋃ O ∈ NP encBits, PWithOracle O enc) ⊆ S2P enc :=
  Set.iUnion₂_subset fun _ hO => PWithOracle_subset_S2P hO

/-! ### Russell–Sundaram: `MA ⊆ S₂P` and `BPP ⊆ S₂P` -/

/-- The Russell–Sundaram `S₂P` verifier for an amplified `MA` verifier `V` with proof length `q`,
random-string length `m`, `s` YES shifts, and `k` NO challenge strings. -/
private def maS2PVerifier (enc : α ↪ List Bool) (q pAmp sPoly kPoly : Polynomial ℕ)
    (V : α × List Bool → Bool) (x : α × List Bool) : Bool :=
  let n := (enc x.1).length
  let W := q.eval n
  let m := pAmp.eval n
  let s := sPoly.eval n
  let k := kPoly.eval n
  let y₀ := x.2.take W
  let rest := x.2.drop W
  (List.range k).all fun j =>
    (List.range s).any fun i =>
      V (x.1, y₀ ++ List.zipWith Bool.xor (BitString.listRow m (s + j) rest)
        (BitString.listRow m i rest))

private theorem listRow_append_blocks {m s k : ℕ} {u z : List Bool}
    (hu : u.length = s * m) (i : Fin s) (j : Fin k) :
    List.zipWith Bool.xor (BitString.listRow m (s + j.val) (u ++ z))
        (BitString.listRow m i.val (u ++ z)) =
      List.ofFn (BitString.block (BitString.ofList (k * m) z) j +
        BitString.block (BitString.ofList (s * m) u) i) := by
  rw [BitString.ofFn_add, ← BitString.listRow_eq_ofFn m j z,
    BitString.listRow_eq_ofFn (count := s) m i (u ++ z), BitString.ofList_append_of_le hu.symm.le]
  simp only [BitString.listRow, Nat.add_mul, ← hu, ← List.drop_drop, List.drop_left]

/-- **Russell–Sundaram (`MA ⊆ S₂P`)** ([RussellSundaram1998], [Cai2007]): amplifying an `MA`
verifier via `merlinArthurRepeat` yields a Lautemann shift cover on YES instances and refuting
challenge strings on NO instances. -/
theorem MA_subset_S2P : MA enc ⊆ S2P enc := by
  rintro A ⟨q, p₀, V₀, hV₀, hMA⟩
  set e : Polynomial ℕ := p₀ + Polynomial.C 12
  set pAmp : Polynomial ℕ := 12 * e * p₀
  set sPoly : Polynomial ℕ := pAmp + 1
  set kPoly : Polynomial ℕ := q + sPoly * pAmp + 1
  let V := merlinArthurRepeat enc q (6 * e) p₀ V₀
  have hV := computableInPolyTime_merlinArthurRepeat hV₀ q (6 * e) p₀
  have hAmp : IsMerlinArthurVerifierWithErrorExponent enc e q pAmp V A := hMA.repeatMajority e
  refine ⟨q + sPoly * pAmp, kPoly * pAmp, maS2PVerifier enc q pAmp sPoly kPoly V,
    by polytime [maS2PVerifier], fun a => ?_⟩
  let W := q.eval (enc a).length
  let m := pAmp.eval (enc a).length
  let s := sPoly.eval (enc a).length
  let k := kPoly.eval (enc a).length
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · obtain ⟨y₀, hy₀⟩ := (hAmp a).1 ha
    obtain ⟨u, hu⟩ := BitString.exists_forall_exists_add_mem_of_two_pow_mul_card_compl_le (k := s)
      (univ.filter fun r : BitString m => V (a, List.ofFn y₀ ++ List.ofFn r) = true)
      (by simpa [ErrorExponentAt, compl_filter] using hy₀)
      (by simp [s, sPoly, m, e]; nlinarith)
    refine ⟨List.ofFn y₀ ++ List.ofFn (BitString.blocksEquiv.symm u), by simp [s, m], fun z _ => ?_⟩
    simp only [maS2PVerifier, List.append_assoc, List.take_left' List.length_ofFn,
      List.drop_left' List.length_ofFn, List.all_eq_true, List.mem_range, List.any_eq_true]
    exact fun j hj => (hu (BitString.block (BitString.ofList _ z) ⟨j, hj⟩)).elim fun i hi =>
      ⟨i.val, i.isLt, by
        rw [listRow_append_blocks List.length_ofFn i ⟨j, hj⟩]
        simpa only [BitString.ofList_ofFn, ← BitString.blocksEquiv_apply,
          Equiv.apply_symm_apply] using (mem_filter.1 hi).2⟩
  · have h2s : 2 * s ≤ 2 ^ e.eval (enc a).length := by
      have hsq (t : ℕ) : 24 * (t + 12) * (t + 12) ≤ 2 ^ (t + 12) := Nat.rec (by decide) (fun t ih =>
        (by simp [Nat.succ_eq_add_one]; nlinarith : _ ≤ 2 * (24 * (t + 12) * (t + 12))).trans <|
          (Nat.mul_le_mul_left 2 ih).trans_eq (Nat.add_right_comm t 1 12 ▸ (pow_succ' 2 _).symm)) t
      simp [s, sPoly, pAmp, e]; nlinarith [hsq (p₀.eval (enc a).length)]
    let B (yu : BitString W × (Fin s → BitString m)) := Fintype.piFinset fun _ : Fin k =>
      univ.filter fun r => ∃ i, V (a, List.ofFn yu.1 ++ List.ofFn (r + yu.2 i)) = true
    obtain ⟨zv, -, hzv⟩ := exists_mem_notMem_of_card_lt_card (s := univ.biUnion B) (t := univ) <|
      Nat.lt_of_mul_lt_mul_left (a := 2 ^ k) <|
        ((Nat.mul_le_mul_left (2 ^ k) card_biUnion_le).trans_eq (Finset.mul_sum ..)).trans_lt <|
          (sum_le_sum (f := fun yu => 2 ^ k * #(B yu)) (g := fun _ => (2 ^ m) ^ k) fun yu _ => by
            rw [Fintype.card_piFinset_const, ← mul_pow]
            exact Nat.pow_le_pow_left (by
              simpa using BitString.two_mul_card_filter_exists_add_mem_le
                (univ.filter fun r => V (a, List.ofFn yu.1 ++ List.ofFn r) = true)
                (by simpa [ErrorExponentAt] using (hAmp a).2 ha yu.1) h2s yu.2) k).trans_lt (by
            simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_bool, smul_eq_mul, ← pow_mul, mul_comm m s, ← pow_add]
            exact Nat.pow_lt_pow_right one_lt_two (by simp [k, kPoly, W, s, m]))
    refine ⟨List.ofFn (BitString.blocksEquiv.symm zv), by simp [k, m],
      fun y hy => Bool.eq_false_iff.2 fun htrue => ?_⟩
    have hyW : q.eval (enc a).length ≤ y.length := by simp [hy]
    simp only [maS2PVerifier, List.take_append_of_le_length hyW, List.drop_append_of_le_length hyW,
      List.all_eq_true, List.mem_range, List.any_eq_true] at htrue
    exact hzv (mem_biUnion.2 ⟨(BitString.ofList W (y.take W),
      BitString.block (BitString.ofList (s * m) (y.drop W))), mem_univ _,
      Fintype.mem_piFinset.2 fun j => mem_filter.2 ⟨mem_univ _,
        (htrue j.val j.isLt).elim fun i ⟨hi, hv⟩ => ⟨⟨i, hi⟩, by
          rw [listRow_append_blocks (by simp [hy]) ⟨i, hi⟩ j] at hv
          simpa only [W, BitString.ofList_ofFn, ← BitString.blocksEquiv_apply,
            Equiv.apply_symm_apply, BitString.ofFn_ofList (List.length_take_of_le hyW)] using hv⟩⟩⟩)

/-- **`BPP ⊆ S₂P`** ([Canetti1996], [RussellSundaram1998]; sharpens Sipser–Lautemann
`BPP ⊆ Σ₂P ∩ Π₂P`). -/
theorem BPP_subset_S2P : BPP enc ⊆ S2P enc :=
  BPP_subset_MA.trans MA_subset_S2P

end Cslib.Complexity
