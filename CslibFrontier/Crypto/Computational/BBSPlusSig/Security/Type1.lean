/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BBSPlusSig.Security.Fiber
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.UniformRelabel

/-!
# Internal Type-1 (`b = false`) Reduction-Side Bound for Word-Level BBS+ EUF-CMA Security

Proves `Cslib.Crypto.BBSPlusSig.Internal.bbsRed_false_avg_type1_le`: the Type-1 adaptive forgery
probability (`bbsUniformWordGameType` at `isType1 = true`) is bounded by the `b = false` branch of
`bbsQsdhIdealVecBranch` plus `(2 * qMax + 1) * q⁻¹`.

## Main results

* `Cslib.Crypto.BBSPlusSig.Internal.bbsRed_false_avg_type1_le`: Type-1 reduction-side probability
  bound against any `qMax`-query-bounded BBS+ word forger.
-/

public section

namespace Cslib.Crypto.BBSPlusSig.Internal

open Cslib.Crypto.BBSPlusSig Cslib.Probability Turing.MultiTapeTM
open scoped Cslib.Crypto.BBSPlusSig.Internal ENNReal NNReal Cslib.Probability.PMF BonehBoyenSig

private structure BBSMaskB (q r : ℕ) where
  b₀ : ZMod q
  bs : Fin r → ZMod q

private instance (q r : ℕ) [NeZero q] : Fintype (BBSMaskB q r) :=
  Fintype.ofEquiv (ZMod q × (Fin r → ZMod q))
    ⟨fun ⟨b₀, bs⟩ => ⟨b₀, bs⟩, fun m => (m.b₀, m.bs), fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩

private instance (q r : ℕ) : Nonempty (BBSMaskB q r) := ⟨⟨0, fun _ => 0⟩⟩

private def bbsRedSplit6Equiv (q r : ℕ) :
    (BBSKeyTuple q r × BBSMaskB q r × ZMod q) ≃ BBSMask6 q r where
  toFun := fun ⟨w, bm, bg⟩ => ⟨bg, w.w₀, bm.b₀, w.w₁, bm.bs, w.wi⟩
  invFun m := (⟨m.gg, m.g₀Exp, m.gs⟩, ⟨m.b₀, m.bs⟩, m.bg)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem bbsRedEnv_false_fRoots (P : BiDecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (jStar : ℕ)
    (bg b₀ : ZMod (P.G₀.order d)) (bs : Fin r → ZMod (P.G₀.order d))
    (w : BBSKeyTuple (P.G₀.order d) r) (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ j : Fin qMax, x + es j ≠ 0) :
    let hf : (∏ j : Fin qMax, (x + es j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
    rootsProd x (bbsRedFiberEnv P r n d x false jStar hf bg b₀ bs w es).pre.fRoots =
      ∏ j : Fin qMax, (x + es j) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro hf
  rw [rootsProd, (bbsRedFiberEnv_fields P r n d x false jStar hf bg b₀ bs w es).2.2.2.2.1]
  simp [List.map_ofFn, List.prod_ofFn]

private theorem bbsRedEnv_false_roots {q qMax : ℕ} [Fact q.Prime] (x : ZMod q)
    (es : Fin qMax → ZMod q) (hGood : ∀ j : Fin qMax, x + es j ≠ 0)
    (j : ℕ) (hlen : j < qMax) :
    let roots := (List.ofFn fun i : Fin qMax => (es i).val).eraseIdx j
    roots.length ≤ qMax ∧
      rootsProd x roots = (x + es ⟨j, hlen⟩)⁻¹ * (∏ k : Fin qMax, (x + es k)) := by
  intro roots
  refine ⟨(List.length_eraseIdx_le _ _).trans (by simp), ?_⟩
  have hprod := eraseIdx_prod_roots x j (List.ofFn fun i : Fin qMax => (es i).val) (by simp [hlen])
  have hget : (List.ofFn fun i : Fin qMax => (es i).val).getD j 0 = (es ⟨j, hlen⟩).val := by
    simp [List.getD_eq_getElem?_getD, hlen]
  have hall : rootsProd x (List.ofFn fun i : Fin qMax => (es i).val) =
      ∏ k : Fin qMax, (x + es k) := by
    simp [rootsProd, List.map_ofFn, List.prod_ofFn]
  rw [hget, ZMod.natCast_zmod_val, hall] at hprod
  exact (eq_inv_mul_iff_mul_eq₀ (hGood ⟨j, hlen⟩)).mpr hprod

private theorem bbsRedEnv_false_badBg_notMem {q qMax : ℕ} [Fact q.Prime]
    {msgWord sigWord aWord : List Bool} {eStar : ZMod q} {sNat : ℕ}
    (hsigDec : sigPayloadDecoder.decode sigWord = some ⟨aWord, eStar.val, sNat⟩)
    {es : Fin qMax → ZMod q} {queried : List (ZMod q × List Bool)}
    (hinvQ : (queried.map Prod.fst).reverse =
      (List.ofFn fun i : Fin qMax => es i).take queried.length)
    (hnotMem : eStar ∉ queried.map Prod.fst)
    (hused : ¬(bbsUnusedE q es ((msgWord, sigWord), queried) = true)) :
    rootsProd (-eStar) (List.ofFn fun i : Fin qMax => (es i).val) ≠ 0 := by
  intro hp0
  rw [rootsProd, List.prod_eq_zero_iff] at hp0
  simp only [List.mem_map, List.mem_ofFn] at hp0
  rcases hp0 with ⟨_, ⟨k₀, rfl⟩, htEq⟩
  have hesK : es k₀ = eStar :=
    (neg_add_eq_zero.mp (by simpa [ZMod.natCast_zmod_val] using htEq)).symm
  have hleK : queried.length ≤ k₀.val := by
    by_contra hltK
    exact hnotMem ((bbsTapeWord_queriedEs_iff es queried hinvQ eStar).mpr ⟨k₀, by omega, hesK⟩)
  apply hused
  simp only [bbsUnusedE, hsigDec, Option.elim_some, ZMod.natCast_zmod_val, decide_eq_true_eq]
  exact ⟨k₀, hleK, hesK.symm⟩

private theorem bbsRedEnv_false_badBg_exists (P : BiDecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (jStar : ℕ)
    (bm : BBSMaskB (P.G₀.order d) r) (w : BBSKeyTuple (P.G₀.order d) r)
    (es : Fin qMax → ZMod (P.G₀.order d)) (hGood : ∀ j : Fin qMax, x + es j ≠ 0)
    {msgWord sigWord : List Bool} {queried : List (ZMod (P.G₀.order d) × List Bool)}
    (hinvQ : (queried.map Prod.fst).reverse =
      (List.ofFn fun i : Fin qMax => es i).take queried.length)
    (htype1 : bbsWinType P d r (bbsRedKeyPK P d x w) x true ((msgWord, sigWord), queried) = true)
    (hused : ¬(bbsUnusedE (P.G₀.order d) es ((msgWord, sigWord), queried) = true)) :
    let q := P.G₀.order d
    let hf : (∏ j : Fin qMax, (x + es j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
    ∃ bg₀ : ZMod q, ∀ bg : ZMod q, bg ≠ bg₀ →
      bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
        (bbsRedFiberEnv P r n d x false jStar hf bg bm.b₀ bm.bs w es) (msgWord, sigWord)) =
        true := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q hf
  dsimp only [bbsWinType, bbsWinBase] at htype1
  simp only [Bool.and_eq_true, beq_iff_eq] at htype1
  obtain ⟨mStar, aStar, eStar, sStar, rfl, rfl, hpkNe, hverP⟩ :=
    bbsVectorVerify_unpack P d r (w.w₀ • P.G₀.generator d) (w.w₁ • P.G₀.generator d)
      (fun i => w.wi i • P.G₀.generator d) (x • P.G₁.generator d) msgWord sigWord htype1.1.2
  have hx : x ≠ 0 := fun h => hpkNe (by simp only [h, zero_smul])
  have hsigDec : sigPayloadDecoder.decode
      (encSigPayloadWord ⟨P.G₀.encode d aStar, eStar.val, sStar.val⟩) =
      some ⟨P.G₀.encode d aStar, eStar.val, sStar.val⟩ := sigPayloadDecoder.decode_enc _
  let c₀ := (∏ j : Fin qMax, (x + es j))⁻¹ * (w.w₀ + sStar * w.w₁ + ∑ i : Fin r, mStar i * w.wi i) -
    (sStar * bm.b₀ + ∑ i : Fin r, mStar i * bm.bs i) * (x + eStar)
  refine ⟨if x + eStar = 0 then 0 else (x + eStar)⁻¹ * c₀, fun bg hbgNe => ?_⟩
  refine bbsRedFiberEnv_post_win P r n d x false jStar hf bg bm.b₀ bm.bs w es hx
    (bbsRedEnv_false_fRoots P r n d x jStar bg bm.b₀ bm.bs w es hGood) hverP ?_
  by_cases hxe : x + eStar = 0
  · exact Or.inl hxe
  · right
    have hnotMem : eStar ∉ queried.map Prod.fst := by
      simp only [bbsIsType1E, hsigDec, ZMod.natCast_zmod_val, decide_eq_true_eq] at htype1
      exact htype1.2.resolve_left hxe
    have hprodNZ : rootsProd (-eStar)
        (bbsRedFiberEnv P r n d x false jStar hf bg bm.b₀ bm.bs w es).pre.fRoots ≠ 0 := by
      rw [(bbsRedFiberEnv_fields P r n d x false jStar hf bg bm.b₀ bm.bs w es).2.2.2.2.1]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact bbsRedEnv_false_badBg_notMem hsigDec hinvQ hnotMem hused
    refine mul_ne_zero (fun hlin => hbgNe ?_) hprodNZ
    have hmul : bg * (x + eStar) = c₀ := by
      dsimp only [c₀, bbsLinComb] at hlin ⊢
      linear_combination -hlin
    rw [ite_eq_right hxe, ← mul_one bg, ← mul_inv_cancel₀ hxe, ← mul_assoc, hmul, mul_comm]

section Type1Bound

variable (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
  (hQ : BBSKeyQB P d r n qMax adversary)
include hQ

private theorem bbsRed_false_type1_fiber_le (jStar : ℕ) (x : ZMod (P.G₀.order d))
    (bm : BBSMaskB (P.G₀.order d) r) (w : BBSKeyTuple (P.G₀.order d) r)
    (es : Fin qMax → ZMod (P.G₀.order d)) (hGood : ∀ j : Fin qMax, x + es j ≠ 0) :
    let q := P.G₀.order d
    let hf : (∏ j : Fin qMax, (x + es j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
    let p := bbsTapeRun P n d x w es (bbsAdvAt P d n adversary x w) []
    (p.map (bbsWinType P d r (bbsRedKeyPK P d x w) x true)) true ≤
      uAvg (ZMod q) (fun bg =>
        (p.map fun ((mW, sW), _) => bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
          (bbsRedFiberEnv P r n d x false jStar hf bg bm.b₀ bm.bs w es) (mW, sW))) true) +
      (p.map (bbsUnusedE q es)) true + (q : ℝ≥0∞)⁻¹ := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q hf p
  simp only [Probability.PMF.map_apply_true, mul_ite, mul_one, mul_zero]
  have hptSum : ∀ a : (List Bool × List Bool) × List (ZMod q × List Bool),
      (if bbsWinType P d r (bbsRedKeyPK P d x w) x true a = true then p a else 0) ≤
      uAvg (ZMod q) (fun bg =>
          if bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
              (bbsRedFiberEnv P r n d x false jStar hf bg bm.b₀ bm.bs w es) a.1) = true then
            p a else 0) +
        (if bbsUnusedE q es a = true then p a else 0) + (q : ℝ≥0∞)⁻¹ * p a := by
    rintro ⟨⟨mW, sW⟩, st⟩
    by_cases hp0 : p ((mW, sW), st) = 0
    · simp [hp0]
    · by_cases hT1 : bbsWinType P d r (bbsRedKeyPK P d x w) x true ((mW, sW), st) = true
      · by_cases hused : bbsUnusedE q es ((mW, sW), st) = true
        · simp only [hT1, hused, ↓reduceIte]
          exact le_add_self.trans le_self_add
        · have hinv := runWith_bbsTapeWord_tapeInv P n d r _ x es
            (hQ x w) [] (by simp) rfl ((PMF.mem_support_iff p _).mpr hp0)
          obtain ⟨bg₀, hbg₀⟩ := bbsRedEnv_false_badBg_exists P r n d x jStar bm w es hGood
            hinv.2 hT1 hused
          rw [ite_eq_left hT1, ite_eq_right hused, add_zero]
          exact uAvg_zmod_le_of_one_bad (p ((mW, sW), st)) _ bg₀ hbg₀
      · rw [ite_eq_right hT1]
        exact zero_le
  refine (tsum_le_tsum hptSum).trans_eq ?_
  rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  congr 2
  simpa only [one_mul] using uAvg_tsum_comm
    (fun _ : (List Bool × List Bool) × List (ZMod q × List Bool) => (1 : ℝ≥0∞))
    (fun a bg => if bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
      (bbsRedFiberEnv P r n d x false jStar hf bg bm.b₀ bm.bs w es) a.1) = true then p a else 0)

private theorem bbsRed_false_branch_fiber_eq (x : ZMod (P.G₀.order d))
    (jStar : Fin (dyadicSize qMax)) (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ j : Fin qMax, x + es j ≠ 0) :
    let q := P.G₀.order d
    let hf : (∏ j : Fin qMax, (x + es j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
    ((PMF.uniformOfFintype (BBSMask6 q r)).bind fun m =>
      bbsRedRunGame P d r adversary x (bbsRedEnvOfVecs P r n d qMax x false jStar.val m es)) =
    (PMF.uniformOfFintype (BBSKeyTuple q r)).bind fun w =>
      (PMF.uniformOfFintype (BBSMaskB q r)).bind fun bm =>
        (PMF.uniformOfFintype (ZMod q)).bind fun bg =>
          (bbsTapeRun P n d x w es (bbsAdvAt P d n adversary x w) []).map fun ((mW, sW), _) =>
            bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
              (bbsRedFiberEnv P r n d x false jStar.val hf bg bm.b₀ bm.bs w es) (mW, sW)) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q hf
  let eAll := (bbsRedSplit6Equiv q r).trans (bbsRedFalseFiberEquiv q r _ x hf)
  relabel_uniform ← eAll with p
  rcases p with ⟨w, bm, bg⟩
  have hrw := bbsRedEnv_runWith_of_step P r n d x
    (bbsRedFiberEnv P r n d x false jStar.val hf bg bm.b₀ bm.bs w es) (bbsRedKeyParams P d w) es 0
    (fun req st _ hlt => bbsRedEnv_step_nonSpecial P r n d x false jStar.val hf bg bm.b₀ bm.bs w
      es req st hlt (hGood ⟨st.length, hlt⟩) (by simp)
      (by simpa using bbsRedEnv_false_roots x es hGood st.length hlt))
    (hQ x w) [] (Nat.zero_le _) (by simp)
  dsimp only [eAll, Equiv.trans_apply, bbsRedSplit6Equiv, bbsRedFalseFiberEquiv, Equiv.coe_fn_mk]
  change bbsRedRunGame P d r adversary x
    (bbsRedFiberEnv P r n d x false jStar.val hf bg bm.b₀ bm.bs w es) = _
  rw [bbsRedRunGame_fiberEnv_eq P r n d x adversary false jStar.val hf bg bm.b₀ bm.bs w es
    (bbsRedEnv_false_fRoots P r n d x jStar.val bg bm.b₀ bm.bs w es hGood)]
  simp only [bbsStateProj, List.map_nil] at hrw
  dsimp only [bbsTapeRun]
  rw [← hrw, PMF.map_comp]
  rfl

private theorem bbsRed_false_avg_inner_le (x : ZMod (P.G₀.order d))
    (jStar : Fin (dyadicSize qMax)) (es : Fin qMax → ZMod (P.G₀.order d)) :
    let q := P.G₀.order d
    uAvg (BBSKeyTuple q r) (fun w =>
      ((bbsTapeRun P n d x w es (bbsAdvAt P d n adversary x w) []).map
        (bbsWinType P d r (bbsRedKeyPK P d x w) x true)) true) ≤
      ((PMF.uniformOfFintype (BBSMask6 q r)).bind fun m =>
        bbsRedRunGame P d r adversary x
          (bbsRedEnvOfVecs P r n d qMax x false jStar.val m es)) true +
      uAvg (BBSKeyTuple q r) (fun w =>
        ((bbsTapeRun P n d x w es (bbsAdvAt P d n adversary x w) []).map
          (bbsUnusedE q es)) true) +
      (q : ℝ≥0∞)⁻¹ + (if ∀ j : Fin qMax, x + es j ≠ 0 then 0 else (1 : ℝ≥0∞)) := by
  intro q
  by_cases hGood : ∀ j : Fin qMax, x + es j ≠ 0
  · rw [ite_eq_left hGood, add_zero,
      bbsRed_false_branch_fiber_eq P d r n qMax adversary hQ x jStar es hGood]
    simp_rw [uAvg_bind_apply]
    refine (uAvg_mono fun w => (uAvg_const (α := BBSMaskB q r) _).symm.trans_le
      (uAvg_mono fun bm =>
        bbsRed_false_type1_fiber_le P d r n qMax adversary hQ jStar.val x bm w es hGood)).trans_eq
      ?_
    simp only [uAvg_add, uAvg_const]
    rfl
  · rw [ite_eq_right hGood]
    exact (uAvg_le_const fun _ => PMF.coe_le_one _ true).trans le_add_self

/-- Type-1 (`b = false`) reduction-side bound: the Type-1 forgery mass is bounded by the `false`
branch of `bbsQsdhIdealVecBranch` plus `(2 * qMax + 1) * q⁻¹`. -/
theorem bbsRed_false_avg_type1_le :
    let q := P.G₀.order d
    (bbsUniformWordGameType P d r adversary n true) true ≤
      (bbsQsdhIdealVecBranch P r n d qMax adversary false) true +
        ((2 * qMax + 1 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  have hunBound :
      uAvg (ZMod q) (fun x => uAvg (Fin qMax → ZMod q) fun es => uAvg (BBSKeyTuple q r) fun w =>
        ((bbsTapeRun P n d x w es (bbsAdvAt P d n adversary x w) []).map
          (bbsUnusedE q es)) true) ≤ (qMax : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
    refine uAvg_le_const fun x => ?_
    rw [uAvg_comm]
    refine uAvg_le_const fun w => ?_
    rw [← uAvg_bind_apply]
    exact succProbability_type1_unused_le P n d r _ x qMax (bbsAdvAt P d n adversary x w)
  have hbgBound :
      uAvg (ZMod q) (fun x => uAvg (Fin qMax → ZMod q) fun es =>
        if ∀ j : Fin qMax, x + es j ≠ 0 then (0 : ℝ≥0∞) else 1) ≤
      (qMax : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ :=
    uAvg_le_const fun x => uAvg_badGood_es_le qMax x
  rw [bbsRed_evalType_pmf_eq P d r n qMax adversary hQ true, bbsQsdhIdealVecBranch_eq_es_bind]
  simp_rw [uAvg_bind_apply]
  refine (uAvg_mono fun x => (uAvg_const (α := Fin (dyadicSize qMax)) _).symm.trans_le
    (uAvg_mono fun jStar => uAvg_mono fun es =>
      bbsRed_false_avg_inner_le P d r n qMax adversary hQ x jStar es)).trans ?_
  simp only [uAvg_add, uAvg_const]
  refine (add_le_add (add_le_add (add_le_add le_rfl hunBound) le_rfl) hbgBound).trans_eq ?_
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, uAvg_bind_apply, q]
  ring

end Type1Bound

end Cslib.Crypto.BBSPlusSig.Internal
