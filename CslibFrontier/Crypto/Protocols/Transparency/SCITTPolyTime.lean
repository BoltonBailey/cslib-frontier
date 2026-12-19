/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Transparency.SCITTPolyTimeCore
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Certificates for RFC 9942 SCITT MMR Collision Extractors

Stacking on `CslibFrontier.Crypto.Protocols.Transparency.SCITTPolyTimeCore`, this module certifies
uniform polynomial-time computability (`Turing.MultiTapeTM.ComputableInPolyTime`) for the full
SCITT MMR ascent, inclusion, and consistency collision extractors of
`CslibFrontier.Crypto.Protocols.Transparency.SCITT`:

* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_extractMMRAscentCollision`
* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_extractMMRInclusionCollision`
* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_extractMMRConsistencyCollision`

## Main results

* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_extractMMRAscentCollision`
* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_extractMMRInclusionCollision`
* `Cslib.Crypto.Protocols.Transparency.computableInPolyTime_extractMMRConsistencyCollision`
-/

public section

namespace Cslib.Crypto.Protocols.Transparency

open Cslib.Crypto Cslib.Crypto.Protocols.TLog Turing.MultiTapeTM

/-! ### Polynomial-time certificate for `extractMMRAscentCollision` -/

private enc_structure encAscColState (D : Type) (encD : D ↪ List Bool) :
    MMRAscentColState D where
  height : encUnary, idx : encUnary, d₁ : encD, d₂ : encD, found : encByteCollisionOption

private structure AscColIn (Param D : Type) where
  param : Param
  startH : ℕ
  idx : ℕ
  d₁ : D
  d₂ : D
  path₁ : List D
  path₂ : List D

private enc_structure encAscColIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : AscColIn Param D where
  param : encParam, startH : encUnary, idx : encUnary, d₁ : encD, d₂ : encD,
  path₁ : (encList encD), path₂ : (encList encD)

private theorem computableInPolyTime_ascColStep {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun q : (Param × MMRAscentColState D) × (D × D) =>
        mmrAscentColStep (byteHash H q.1.1) toBytes q.1.2 q.2)
      (encProd (encProd encParam (encAscColState D encD)) (encProd encD encD))
      (encAscColState D encD) := by
  let encS := encProd (encProd encParam (encAscColState D encD)) (encProd encD encD)
  have hcond : ∀ {a b : ((Param × MMRAscentColState D) × (D × D)) → D},
      ComputableInPolyTime a encS encD → ComputableInPolyTime b encS encD →
      ComputableInPolyTime
        (fun q => if q.1.2.idx % 2 = 0 then mmrNodeInput toBytes (q.1.2.height + 1) (a q) (b q)
                  else mmrNodeInput toBytes (q.1.2.height + 1) (b q) (a q)) encS encUInt8List := by
    intro a b ha hb
    have _ := computableInPolyTime_mmrNodeInput htoBytes (encIn := encS)
      (h := fun q => q.1.2.height + 1) (l := a) (r := b) (by realize_ppt) ha hb
    have _ := computableInPolyTime_mmrNodeInput htoBytes (encIn := encS)
      (h := fun q => q.1.2.height + 1) (l := b) (r := a) (by realize_ppt) hb ha
    realize_ppt
  have hu1 := hcond (a := fun q => q.1.2.d₁) (b := fun q => q.2.1) (by realize_ppt) (by realize_ppt)
  have hu2 := hcond (a := fun q => q.1.2.d₂) (b := fun q => q.2.2) (by realize_ppt) (by realize_ppt)
  have _ := computableInPolyTime_byteHash hH (encIn := encS) (d := fun q => q.1.1)
    (by realize_ppt) hu1
  have _ := computableInPolyTime_byteHash hH (encIn := encS) (d := fun q => q.1.1)
    (by realize_ppt) hu2
  realize_ppt [mmrAscentColStep]

private theorem ascColStep_inv {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {poly qBytes : Polynomial ℕ}
    (hpoly : ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (hqBytes : ∀ a, (encUInt8List (toBytes a)).length ≤ qBytes.eval (encD a).length)
    (x : AscColIn Param D) (i : ℕ) (st : ℕ × MMRAscentColState D)
    (hi : i < (x.path₁.zip x.path₂).length)
    (hinv :
      let B := max (poly.eval (encParam x.param).length)
        ((encD x.d₁).length + (encD x.d₂).length +
          (encList encD x.path₁).length + (encList encD x.path₂).length)
      let U := 8 * (x.startH + x.path₁.length + 2) + 2 * qBytes.eval B + 16
      st.1 = i ∧ st.2.height ≤ x.startH + i ∧ st.2.idx ≤ x.idx ∧
      (encD st.2.d₁).length ≤ B ∧ (encD st.2.d₂).length ≤ B ∧
      match st.2.found with
      | none => True
      | some (u, v) => (encUInt8List u).length ≤ U ∧ (encUInt8List v).length ≤ U) :
    let B := max (poly.eval (encParam x.param).length)
      ((encD x.d₁).length + (encD x.d₂).length +
        (encList encD x.path₁).length + (encList encD x.path₂).length)
    let U := 8 * (x.startH + x.path₁.length + 2) + 2 * qBytes.eval B + 16
    let st' := (st.1 + 1, mmrAscentColStep (byteHash H x.param) toBytes st.2
      ((x.path₁.zip x.path₂).getD st.1 (st.2.d₁, st.2.d₂)))
    st'.1 = i + 1 ∧ st'.2.height ≤ x.startH + (i + 1) ∧ st'.2.idx ≤ x.idx ∧
    (encD st'.2.d₁).length ≤ B ∧ (encD st'.2.d₂).length ≤ B ∧
    match st'.2.found with
    | none => True
    | some (u, v) => (encUInt8List u).length ≤ U ∧ (encUInt8List v).length ≤ U := by
  dsimp only at hinv ⊢
  obtain ⟨h1, hH, hIdx, hd1, hd2, hfd⟩ := hinv
  have hmem : (x.path₁.zip x.path₂).getD st.1 (st.2.d₁, st.2.d₂) ∈ x.path₁.zip x.path₂ := by
    rw [List.getD_eq_getElem _ _ (by omega : st.1 < (x.path₁.zip x.path₂).length)]
    exact List.getElem_mem _
  set B := max (poly.eval (encParam x.param).length)
    ((encD x.d₁).length + (encD x.d₂).length +
      (encList encD x.path₁).length + (encList encD x.path₂).length)
  have hs1 : (encD ((x.path₁.zip x.path₂).getD st.1 (st.2.d₁, st.2.d₂)).1).length ≤ B :=
    (SizedListEncoding.length_elem_le (encA := encD) (encL := encList encD) x.path₁ _
      (List.of_mem_zip hmem).1).trans ((by omega : _ ≤ _).trans (le_max_right _ _))
  have hs2 : (encD ((x.path₁.zip x.path₂).getD st.1 (st.2.d₁, st.2.d₂)).2).length ≤ B :=
    (SizedListEncoding.length_elem_le (encA := encD) (encL := encList encD) x.path₂ _
      (List.of_mem_zip hmem).2).trans ((by omega : _ ≤ _).trans (le_max_right _ _))
  unfold mmrAscentColStep
  by_cases hsome : st.2.found.isSome = true
  · rw [ite_eq_left hsome]; exact ⟨by omega, by omega, hIdx, hd1, hd2, hfd⟩
  · rw [ite_eq_right hsome]
    dsimp only
    refine ⟨by omega, by omega, (Nat.div_le_self _ _).trans hIdx,
      (hpoly x.param _).trans (le_max_left _ _), (hpoly x.param _).trans (le_max_left _ _), ?_⟩
    have hlenZ : (x.path₁.zip x.path₂).length ≤ x.path₁.length := by
      rw [List.length_zip]; exact Nat.min_le_left _ _
    have hnd : ∀ a b, (encD a).length ≤ B → (encD b).length ≤ B →
        (encUInt8List (mmrNodeInput toBytes (st.2.height + 1) a b)).length ≤
          8 * (x.startH + x.path₁.length + 2) + 2 * qBytes.eval B + 16 := fun a b ha hb => by
      have := length_encUInt8List_encNatBytes_le (st.2.height + 1)
      have := (hqBytes a).trans (Polynomial.eval_mono qBytes ha)
      have := (hqBytes b).trans (Polynomial.eval_mono qBytes hb)
      simp only [mmrNodeInput, encUInt8List_cons, encUInt8List_append, List.length_append,
        length_encUInt8]; omega
    by_cases hev : st.2.idx % 2 = 0 <;> simp only [hev, ↓reduceIte] <;> split_ifs
    · exact ⟨hnd _ _ hd1 hs1, hnd _ _ hd2 hs2⟩
    · trivial
    · exact ⟨hnd _ _ hs1 hd1, hnd _ _ hs2 hd2⟩
    · trivial

private theorem ascColIter_eq_foldl {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (startH idx : ℕ) (d₁ d₂ : D) (ps : List (D × D)) :
    ∀ k ≤ ps.length,
      ((fun st : ℕ × MMRAscentColState D =>
        (st.1 + 1, mmrAscentColStep H toBytes st.2 (ps.getD st.1 (st.2.d₁, st.2.d₂))))^[k]
        (0, ⟨startH, idx, d₁, d₂, none⟩)).2 =
      (ps.take k).foldl (mmrAscentColStep H toBytes) ⟨startH, idx, d₁, d₂, none⟩
  | 0, _ => rfl
  | k + 1, hk => by
    rw [Function.iterate_succ_apply']
    have hfst : ((fun st : ℕ × MMRAscentColState D =>
        (st.1 + 1, mmrAscentColStep H toBytes st.2 (ps.getD st.1 (st.2.d₁, st.2.d₂))))^[k]
        (0, ⟨startH, idx, d₁, d₂, none⟩)).1 = k := by
      clear hk
      induction k with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        dsimp only
        omega
    dsimp only
    rw [hfst, ascColIter_eq_foldl H toBytes startH idx d₁ d₂ ps k (by omega),
      List.take_succ_eq_append_getElem (by omega), List.getD_eq_getElem _ _ (by omega),
      List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `extractMMRAscentCollision` is computable in polynomial time whenever `H` and `toBytes` are
computable in polynomial time and `H`'s encoded digests are polynomially bounded in `encParam d`. -/
@[program_certificate]
theorem computableInPolyTime_extractMMRAscentCollision {γ Param D : Type} [DecidableEq D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {startH idx : γ → ℕ} {d₁ d₂ : γ → D} {path₁ path₂ : γ → List D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hstartH : ComputableInPolyTime startH encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hd₁ : ComputableInPolyTime d₁ encIn encD)
    (hd₂ : ComputableInPolyTime d₂ encIn encD)
    (hp₁ : ComputableInPolyTime path₁ encIn (encList encD))
    (hp₂ : ComputableInPolyTime path₂ encIn (encList encD)) :
    ComputableInPolyTime
      (fun x => extractMMRAscentCollision (byteHash H (d x)) toBytes
        (startH x) (idx x) (d₁ x) (d₂ x) (path₁ x) (path₂ x))
      encIn encByteCollisionOption := by
  obtain ⟨poly, hpoly⟩ := hDlen
  obtain ⟨qBytes, hqBytes⟩ := htoBytes.polyBounded_length.exists_polynomial
  let encI := encAscColIn Param encParam D encD
  let encP := encProd encParam (encList (encProd encD encD))
  let encSt := encProd encUnary (encAscColState D encD)
  let B := fun x : AscColIn Param D =>
    max (poly.eval (encParam x.param).length)
      ((encD x.d₁).length + (encD x.d₂).length +
        (encList encD x.path₁).length + (encList encD x.path₂).length)
  let U := fun x : AscColIn Param D =>
    8 * (x.startH + x.path₁.length + 2) + 2 * qBytes.eval (B x) + 16
  have hstepIter : ComputableInPolyTime
      (fun q : (Param × List (D × D)) × (ℕ × MMRAscentColState D) =>
        (q.2.1 + 1, mmrAscentColStep (byteHash H q.1.1) toBytes q.2.2
          (q.1.2.getD q.2.1 (q.2.2.d₁, q.2.2.d₂)))) (encProd encP encSt) encSt := by
    have _ := ComputableInPolyTime.listGetD_dyn (encIn := encProd encP encSt)
      (list := fun q => q.1.2) (index := fun q => q.2.1) (by realize_ppt) (by realize_ppt)
      (by realize_ppt : ComputableInPolyTime (fun q => (q.2.2.d₁, q.2.2.d₂))
        (encProd encP encSt) (encProd encD encD))
    have _ := (computableInPolyTime_ascColStep hH htoBytes).comp (encIn := encProd encP encSt)
      (g := fun q : (Param × List (D × D)) × (ℕ × MMRAscentColState D) =>
        ((q.1.1, q.2.2), q.1.2.getD q.2.1 (q.2.2.d₁, q.2.2.d₂))) (by realize_ppt)
    realize_ppt
  have hiter := (ComputableInPolyTime.iterateWith_spec
    (encIn := encI) (encPar := encP) (encState := encSt)
    (par := fun x => (x.param, x.path₁.zip x.path₂))
    (count := fun x => (x.path₁.zip x.path₂).length)
    (init := fun x => (0, ⟨x.startH, x.idx, x.d₁, x.d₂, none⟩))
    (step := fun p st => (st.1 + 1, mmrAscentColStep (byteHash H p.1) toBytes st.2
      (p.2.getD st.1 (st.2.d₁, st.2.d₂))))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) hstepIter
    (fun x i st =>
      st.1 = i ∧ st.2.height ≤ x.startH + i ∧ st.2.idx ≤ x.idx ∧
      (encD st.2.d₁).length ≤ B x ∧ (encD st.2.d₂).length ≤ B x ∧
      match st.2.found with
      | none => True
      | some (u, v) => (encUInt8List u).length ≤ U x ∧ (encUInt8List v).length ≤ U x)
    (fun x => ⟨rfl, le_rfl, le_rfl,
      (by omega : (encD x.d₁).length ≤ _).trans (le_max_right _ _),
      (by omega : (encD x.d₂).length ≤ _).trans (le_max_right _ _), trivial⟩)
    (fun x i st hi hinv => ascColStep_inv hpoly hqBytes x i st hi hinv)
    (size := fun x => 4 * x.path₁.length + 2 * x.startH + 2 * x.idx + 4 * B x + 3 * U x + 20)
    (by
      have hpolyB := PolyBounded.of_polynomiallyBounded_comp
        (Cslib.PolynomiallyBounded.polynomial_eval poly)
        (encAscColIn_param_polyTime Param encParam D encD .id').polyBounded_length
      have hsB : PolyBounded (fun x => (encI x).length) (fun x => x.startH) := by
        simpa only [encI, encUnary_apply, List.length_replicate] using
          (encAscColIn_startH_polyTime Param encParam D encD .id').polyBounded_length
      have hiB : PolyBounded (fun x => (encI x).length) (fun x => x.idx) := by
        simpa only [encI, encUnary_apply, List.length_replicate] using
          (encAscColIn_idx_polyTime Param encParam D encD .id').polyBounded_length
      have hp1L : PolyBounded (fun x => (encI x).length) (fun x => x.path₁.length) := by
        simpa only [encI, encUnary_apply, List.length_replicate] using
          (by realize_ppt : ComputableInPolyTime (fun x : AscColIn Param D => x.path₁.length)
            encI encUnary).polyBounded_length
      have hB : PolyBounded (fun x => (encI x).length) B := by
        dsimp only [B]
        growth_poly [hpolyB,
          (encAscColIn_d₁_polyTime Param encParam D encD .id').polyBounded_length,
          (encAscColIn_d₂_polyTime Param encParam D encD .id').polyBounded_length,
          (encAscColIn_path₁_polyTime Param encParam D encD .id').polyBounded_length,
          (encAscColIn_path₂_polyTime Param encParam D encD .id').polyBounded_length]
      have hU : PolyBounded (fun x => (encI x).length) U := by
        dsimp only [U]
        growth_poly [hsB, hp1L, PolyBounded.of_polynomiallyBounded_comp
          (Cslib.PolynomiallyBounded.polynomial_eval qBytes) hB]
      growth_poly [hp1L, hsB, hiB, hB, hU])
    (fun x _ st hi ⟨_, _, _, _, _, hfd⟩ => by
      have hlenZ : (x.path₁.zip x.path₂).length ≤ x.path₁.length := by
        rw [List.length_zip]; exact Nat.min_le_left _ _
      have := length_encByteCollisionOption_le (U := U x) hfd
      enc_len [encSt, encAscColState_apply])).1
  have hmain : ComputableInPolyTime
      (fun x : AscColIn Param D =>
        extractMMRAscentCollision (byteHash H x.param) toBytes
          x.startH x.idx x.d₁ x.d₂ x.path₁ x.path₂) encI encByteCollisionOption :=
    ((encAscColState_found_polyTime D encD .id').comp
      ((ComputableInPolyTime.snd encUnary (encAscColState D encD)).comp hiter)).of_enc_eq fun x =>
      congrArg encByteCollisionOption (by
        dsimp only [Function.comp_apply]
        rw [ascColIter_eq_foldl (byteHash H x.param) toBytes _ _ _ _ _ _ le_rfl, List.take_length]
        rfl)
  exact hmain.comp (encAscColIn_mk_polyTime Param encParam D encD hd hstartH hidx hd₁ hd₂ hp₁ hp₂)

/-! ### Polynomial-time certificate for `extractMMRPerfectLeafCollision` on power-of-two slices -/

private def mmrPerfLeafStep {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8)
    (st : Option (List UInt8 × List UInt8) ⊕ (ℕ × List (List UInt8) × List (List UInt8))) :
    Option (List UInt8 × List UInt8) ⊕ (ℕ × List (List UInt8) × List (List UInt8)) :=
  st.elim Sum.inl fun s =>
    if s.1 = 0 then
      let u := leafHashInput (s.2.1.getD 0 [])
      let v := leafHashInput (s.2.2.getD 0 [])
      Sum.inl (if u ≠ v ∧ H u = H v then some (u, v) else none)
    else
      let half := cappedTwoPow (s.1 - 1) s.2.1.length
      let xl := s.2.1.take half
      let xr := s.2.1.drop half
      let yl := s.2.2.take half
      let yr := s.2.2.drop half
      let u := mmrNodeInput toBytes s.1
        (mmrPerfectRootFast H toBytes (s.1 - 1) xl) (mmrPerfectRootFast H toBytes (s.1 - 1) xr)
      let v := mmrNodeInput toBytes s.1
        (mmrPerfectRootFast H toBytes (s.1 - 1) yl) (mmrPerfectRootFast H toBytes (s.1 - 1) yr)
      if u ≠ v then
        Sum.inl (if H u = H v then some (u, v) else none)
      else if xl ≠ yl then Sum.inr (s.1 - 1, xl, yl)
      else Sum.inr (s.1 - 1, xr, yr)

private theorem mmrPerfLeafStep_iter_inl {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (k : ℕ) (opt : Option (List UInt8 × List UInt8)) :
    (mmrPerfLeafStep H toBytes)^[k] (Sum.inl opt) = Sum.inl opt := by
  induction k with
  | zero => rfl
  | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm

private theorem mmrPerfLeafStep_iter_eq {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) :
    ∀ (h : ℕ) (xs ys : List (List UInt8)),
      xs.length = 2 ^ h → ys.length = 2 ^ h →
      (mmrPerfLeafStep H toBytes)^[h + 1] (Sum.inr (h, xs, ys)) =
        Sum.inl (extractMMRPerfectLeafCollision H toBytes h xs ys)
  | 0, xs, ys, _, _ => by
    simp [mmrPerfLeafStep, extractMMRPerfectLeafCollision]
  | h + 1, xs, ys, hx, hy => by
    have hpow_le : 2 ^ h ≤ xs.length := by
      rw [hx]; exact Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ h)
    have hhalf : cappedTwoPow h xs.length = 2 ^ h := cappedTwoPow_eq hpow_le
    have hxl : (xs.take (2 ^ h)).length = 2 ^ h := by
      rw [List.length_take, Nat.min_eq_left hpow_le]
    have hxr : (xs.drop (2 ^ h)).length = 2 ^ h := by
      rw [List.length_drop, hx, Nat.pow_succ']; omega
    have hyl : (ys.take (2 ^ h)).length = 2 ^ h := by
      rw [List.length_take, hy, Nat.min_eq_left (Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ h))]
    have hyr : (ys.drop (2 ^ h)).length = 2 ^ h := by
      rw [List.length_drop, hy, Nat.pow_succ']; omega
    rw [Function.iterate_succ_apply, mmrPerfLeafStep]
    simp only [Sum.elim_inr, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, hhalf,
      mmrPerfectRootFast_eq H toBytes hxl, mmrPerfectRootFast_eq H toBytes hxr,
      mmrPerfectRootFast_eq H toBytes hyl, mmrPerfectRootFast_eq H toBytes hyr]
    unfold extractMMRPerfectLeafCollision
    dsimp only
    by_cases huv :
        mmrNodeInput toBytes (h + 1) (mmrPerfectRoot H toBytes h (xs.take (2 ^ h)))
            (mmrPerfectRoot H toBytes h (xs.drop (2 ^ h))) ≠
          mmrNodeInput toBytes (h + 1) (mmrPerfectRoot H toBytes h (ys.take (2 ^ h)))
            (mmrPerfectRoot H toBytes h (ys.drop (2 ^ h)))
    · rw [ite_eq_left huv, ite_eq_left huv, mmrPerfLeafStep_iter_inl]
    · rw [ite_eq_right huv, ite_eq_right huv]
      by_cases hneL : xs.take (2 ^ h) ≠ ys.take (2 ^ h)
      · rw [ite_eq_left hneL, ite_eq_left hneL]
        exact mmrPerfLeafStep_iter_eq H toBytes h _ _ hxl hyl
      · rw [ite_eq_right hneL, ite_eq_right hneL]
        exact mmrPerfLeafStep_iter_eq H toBytes h _ _ hxr hyr

private def extractMMRPerfectLeafCollisionFast {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (h : ℕ) (xs ys : List (List UInt8)) :
    Option (List UInt8 × List UInt8) :=
  ((mmrPerfLeafStep H toBytes)^[h + 1] (Sum.inr (h, xs, ys))).elim id (fun _ => none)

private theorem computableInPolyTime_mmrPerfLeafStep {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun q : Param × (Option (List UInt8 × List UInt8) ⊕
          (ℕ × List (List UInt8) × List (List UInt8))) =>
        mmrPerfLeafStep (byteHash H q.1) toBytes q.2)
      (encProd encParam (encSum encByteCollisionOption
        (encProd encUnary (encProd (encList encUInt8List) (encList encUInt8List)))))
      (encSum encByteCollisionOption
        (encProd encUnary (encProd (encList encUInt8List) (encList encUInt8List)))) := by
  let S := ℕ × List (List UInt8) × List (List UInt8)
  let encS := encProd encUnary (encProd (encList encUInt8List) (encList encUInt8List))
  let encQ := encProd encParam encS
  let encOut := encSum encByteCollisionOption encS
  have hbranch : ComputableInPolyTime
      (fun q : Param × S =>
        if q.2.1 = 0 then
          let u := leafHashInput (q.2.2.1.getD 0 [])
          let v := leafHashInput (q.2.2.2.getD 0 [])
          (Sum.inl (if u ≠ v ∧ byteHash H q.1 u = byteHash H q.1 v then some (u, v) else none) :
            Option (List UInt8 × List UInt8) ⊕ S)
        else
          let half := cappedTwoPow (q.2.1 - 1) q.2.2.1.length
          let xl := q.2.2.1.take half
          let xr := q.2.2.1.drop half
          let yl := q.2.2.2.take half
          let yr := q.2.2.2.drop half
          let u := mmrNodeInput toBytes q.2.1
            (mmrPerfectRootFast (byteHash H q.1) toBytes (q.2.1 - 1) xl)
            (mmrPerfectRootFast (byteHash H q.1) toBytes (q.2.1 - 1) xr)
          let v := mmrNodeInput toBytes q.2.1
            (mmrPerfectRootFast (byteHash H q.1) toBytes (q.2.1 - 1) yl)
            (mmrPerfectRootFast (byteHash H q.1) toBytes (q.2.1 - 1) yr)
          if u ≠ v then
            Sum.inl (if byteHash H q.1 u = byteHash H q.1 v then some (u, v) else none)
          else if xl ≠ yl then Sum.inr (q.2.1 - 1, xl, yl)
          else Sum.inr (q.2.1 - 1, xr, yr)) encQ encOut := by
    let half : Param × S → ℕ := fun q => cappedTwoPow (q.2.1 - 1) q.2.2.1.length
    have hhalf : ComputableInPolyTime half encQ encUnary := computableInPolyTime_cappedTwoPow.comp
      (encIn := encQ) (g := fun q : Param × S => (q.2.1 - 1, q.2.2.1.length)) (by realize_ppt)
    have hrf := fun {xs} (hxs : ComputableInPolyTime xs encQ (encList encUInt8List)) =>
      computableInPolyTime_mmrPerfectRootFast hH hDlen htoBytes (encIn := encQ)
        (d := fun q => q.1) (peakH := fun q => q.2.1 - 1) (xs := xs)
        (by realize_ppt) (by realize_ppt) hxs
    have hl0 := computableInPolyTime_leafHashInput (encIn := encQ)
      (f := fun q => q.2.2.1.getD 0 []) (by realize_ppt)
    have hr0 := computableInPolyTime_leafHashInput (encIn := encQ)
      (f := fun q => q.2.2.2.getD 0 []) (by realize_ppt)
    have _ := computableInPolyTime_byteHash hH (d := fun q : Param × S => q.1) (by realize_ppt) hl0
    have _ := computableInPolyTime_byteHash hH (d := fun q : Param × S => q.1) (by realize_ppt) hr0
    have hu := computableInPolyTime_mmrNodeInput htoBytes (h := fun q : Param × S => q.2.1)
      (by realize_ppt) (hrf (xs := fun q => q.2.2.1.take (half q)) (by realize_ppt))
      (hrf (xs := fun q => q.2.2.1.drop (half q)) (by realize_ppt))
    have hv := computableInPolyTime_mmrNodeInput htoBytes (h := fun q : Param × S => q.2.1)
      (by realize_ppt) (hrf (xs := fun q => q.2.2.2.take (half q)) (by realize_ppt))
      (hrf (xs := fun q => q.2.2.2.drop (half q)) (by realize_ppt))
    have hHu := computableInPolyTime_byteHash hH (d := fun q : Param × S => q.1) (by realize_ppt) hu
    have hHv := computableInPolyTime_byteHash hH (d := fun q : Param × S => q.1) (by realize_ppt) hv
    dsimp only [half] at hhalf hu hv hHu hHv ⊢
    realize_ppt
  realize_ppt [mmrPerfLeafStep]

private theorem mmrPerfLeafStep_inv {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {poly qBytes : Polynomial ℕ}
    (hpoly : ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (hqBytes : ∀ a, (encUInt8List (toBytes a)).length ≤ qBytes.eval (encD a).length)
    (x : Param × (ℕ × List (List UInt8) × List (List UInt8)))
    (st : Option (List UInt8 × List UInt8) ⊕ (ℕ × List (List UInt8) × List (List UInt8)))
    (hinv :
      let U := 8 * (x.2.1 + 2) + 2 * qBytes.eval (poly.eval (encParam x.1).length) +
        (encList encUInt8List x.2.2.1).length + (encList encUInt8List x.2.2.2).length + 16
      match st with
      | Sum.inl none => True
      | Sum.inl (some (u, v)) => (encUInt8List u).length ≤ U ∧ (encUInt8List v).length ≤ U
      | Sum.inr (k, xs, ys) =>
        k ≤ x.2.1 ∧
        (encList encUInt8List xs).length ≤ (encList encUInt8List x.2.2.1).length ∧
        (encList encUInt8List ys).length ≤ (encList encUInt8List x.2.2.2).length) :
    let U := 8 * (x.2.1 + 2) + 2 * qBytes.eval (poly.eval (encParam x.1).length) +
      (encList encUInt8List x.2.2.1).length + (encList encUInt8List x.2.2.2).length + 16
    match mmrPerfLeafStep (byteHash H x.1) toBytes st with
    | Sum.inl none => True
    | Sum.inl (some (u, v)) => (encUInt8List u).length ≤ U ∧ (encUInt8List v).length ≤ U
    | Sum.inr (k, xs, ys) =>
      k ≤ x.2.1 ∧
      (encList encUInt8List xs).length ≤ (encList encUInt8List x.2.2.1).length ∧
      (encList encUInt8List ys).length ≤ (encList encUInt8List x.2.2.2).length := by
  dsimp only at hinv ⊢
  cases st with
  | inl opt => exact hinv
  | inr s =>
    rcases s with ⟨k, xs, ys⟩
    dsimp only at hinv
    unfold mmrPerfLeafStep; simp only [Sum.elim_inr]
    by_cases hk0 : k = 0
    · rw [ite_eq_left hk0]
      split_ifs
      · have hget0 : ∀ (zs : List (List UInt8)) (m : ℕ),
            (encList encUInt8List zs).length ≤ m → (encUInt8List (zs.getD 0 [])).length ≤ m := by
          rintro (_ | ⟨a, _⟩) m hzm
          · simp [encUInt8List_nil]
          · exact (SizedListEncoding.length_elem_le (encA := encUInt8List)
              (encL := encList encUInt8List) _ a (by simp)).trans hzm
        have := hget0 xs _ hinv.2.1; have := hget0 ys _ hinv.2.2
        simp only [leafHashInput, encUInt8List_cons, List.length_append, length_encUInt8]; omega
      · trivial
    · rw [ite_eq_right hk0]
      split_ifs
      · have hroot : ∀ l, (encUInt8List (toBytes
            (mmrPerfectRootFast (byteHash H x.1) toBytes (k - 1) l))).length ≤
            qBytes.eval (poly.eval (encParam x.1).length) := fun l =>
          (hqBytes _).trans
            (Polynomial.eval_mono qBytes (mmrPerfectRootFast_encLen_le hpoly x.1 _ l))
        have := length_encUInt8List_encNatBytes_le k
        have := hroot (xs.take (cappedTwoPow (k - 1) xs.length))
        have := hroot (xs.drop (cappedTwoPow (k - 1) xs.length))
        have := hroot (ys.take (cappedTwoPow (k - 1) xs.length))
        have := hroot (ys.drop (cappedTwoPow (k - 1) xs.length))
        simp only [mmrNodeInput, encUInt8List_cons, encUInt8List_append, List.length_append,
          length_encUInt8]; omega
      · trivial
      · exact ⟨by omega, (length_encList_sublist _ (List.take_sublist _ _)).trans hinv.2.1,
          (length_encList_sublist _ (List.take_sublist _ _)).trans hinv.2.2⟩
      · exact ⟨by omega, (length_encList_sublist _ (List.drop_sublist _ _)).trans hinv.2.1,
          (length_encList_sublist _ (List.drop_sublist _ _)).trans hinv.2.2⟩

private theorem computableInPolyTime_extractMMRPerfectLeafCollisionFast {Param D : Type}
    [DecidableEq D] {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun x : Param × (ℕ × List (List UInt8) × List (List UInt8)) =>
        extractMMRPerfectLeafCollisionFast (byteHash H x.1) toBytes x.2.1 x.2.2.1 x.2.2.2)
      (encProd encParam (encProd encUnary (encProd (encList encUInt8List) (encList encUInt8List))))
      encByteCollisionOption := by
  obtain ⟨poly, hpoly⟩ := hDlen
  obtain ⟨qBytes, hqBytes⟩ := htoBytes.polyBounded_length.exists_polynomial
  let encS := encProd encUnary (encProd (encList encUInt8List) (encList encUInt8List))
  let encI := encProd encParam encS
  let U := fun x : Param × (ℕ × List (List UInt8) × List (List UInt8)) =>
    8 * (x.2.1 + 2) + 2 * qBytes.eval (poly.eval (encParam x.1).length) +
      (encList encUInt8List x.2.2.1).length + (encList encUInt8List x.2.2.2).length + 16
  have _ := (ComputableInPolyTime.iterateWith_spec
    (encIn := encI) (encPar := encParam) (encState := encSum encByteCollisionOption encS)
    (par := fun x => x.1) (count := fun x => x.2.1 + 1) (init := fun x => Sum.inr x.2)
    (step := fun d st => mmrPerfLeafStep (byteHash H d) toBytes st)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (computableInPolyTime_mmrPerfLeafStep hH ⟨poly, hpoly⟩ htoBytes)
    (fun x _ st => match st with
      | Sum.inl none => True
      | Sum.inl (some (u, v)) => (encUInt8List u).length ≤ U x ∧ (encUInt8List v).length ≤ U x
      | Sum.inr (k, xs, ys) =>
        k ≤ x.2.1 ∧
        (encList encUInt8List xs).length ≤ (encList encUInt8List x.2.2.1).length ∧
        (encList encUInt8List ys).length ≤ (encList encUInt8List x.2.2.2).length)
    (fun _ => ⟨le_rfl, le_rfl, le_rfl⟩)
    (fun x _ st _ hinv => mmrPerfLeafStep_inv hpoly hqBytes x st hinv)
    (size := fun x => 3 * U x + 2 * x.2.1 + 3 * (encList encUInt8List x.2.2.1).length +
      3 * (encList encUInt8List x.2.2.2).length + 12)
    (by
      have hqB := PolyBounded.of_polynomiallyBounded_comp
        (Cslib.PolynomiallyBounded.polynomial_eval qBytes)
        (PolyBounded.of_polynomiallyBounded_comp (Cslib.PolynomiallyBounded.polynomial_eval poly)
          (by growth_poly :
            PolyBounded (fun x => (encI x).length) (fun x => (encParam x.1).length)))
      have hU : PolyBounded (fun x => (encI x).length) U := by dsimp only [U]; growth_poly [hqB]
      growth_poly [hU])
    (fun x _ st _ hinv => by
      cases st with
      | inl opt =>
        exact (length_encSum_opt_le _ (U := U x) (by cases opt <;> exact hinv)).trans (by omega)
      | inr s => rcases s with ⟨k, xs, ys⟩; dsimp only at hinv; enc_len [encS])).1
  realize_ppt [extractMMRPerfectLeafCollisionFast]

/-! ### Main SCITT MMR collision-extractor polynomial-time certificates -/

private theorem mmrPeaks_pow_le {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (leaves : List (List UInt8)) {pk : MMRPeak D} (hpk : pk ∈ mmrPeaks H toBytes leaves) :
    2 ^ pk.height ≤ leaves.length := by
  rw [← mmrPeakSize_mmrPeaks H toBytes leaves]
  have hmem : ∀ (l : List (MMRPeak D)), pk ∈ l → 2 ^ pk.height ≤ mmrPeakSize l := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons a rest ih =>
      intro h
      simp only [mmrPeakSize_cons]
      have ha := Nat.two_pow_pos a.height
      rcases List.mem_cons.mp h with rfl | h'
      · omega
      · have := ih h'; omega
  exact hmem _ hpk

private structure MMRIncColIn (Param D : Type) where
  param : Param
  leaves : List (List UInt8)
  index : ℕ
  forgedLeaf : List UInt8
  receipt : MMRInclusionReceipt D

private enc_structure encMMRIncColIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : MMRIncColIn Param D where
  param : encParam, leaves : (encList encUInt8List), index : encUnary,
  forgedLeaf : encUInt8List, receipt : (encMMRInclusionReceipt D encD)

private def extractMMRInclusionCollisionFast {D : Type} [DecidableEq D] [Inhabited D]
    (H : List UInt8 → D) (toBytes : D → List UInt8) (leaves : List (List UInt8)) (index : ℕ)
    (forgedLeaf : List UInt8) (receipt : MMRInclusionReceipt D) :
    Option (List UInt8 × List UInt8) :=
  let honestPeaks := mmrPeaks H toBytes leaves
  if receipt.peaks ≠ honestPeaks then
    extractMMRBagCollision H toBytes receipt.peaks honestPeaks
  else if receipt.peakIndex < honestPeaks.length then
    let pk := honestPeaks.getD receipt.peakIndex default
    let off := cappedPeakOffset honestPeaks receipt.peakIndex leaves.length
    let sz := cappedTwoPow pk.height leaves.length
    if off ≤ index ∧ index < off + sz then
      let u₁ := leafHashInput forgedLeaf
      let u₂ := leafHashInput (leaves.getD index [])
      let d₁ := H u₁
      let d₂ := H u₂
      if u₁ ≠ u₂ ∧ d₁ = d₂ then some (u₁, u₂)
      else
        let slice := (leaves.drop off).take sz
        let honestPath := mmrSubtreePathFast H toBytes pk.height 0 (index - off) slice
        extractMMRAscentCollision H toBytes 0 (index - off) d₁ d₂ receipt.mountainPath honestPath
    else none
  else none

private theorem mmrPeakOffset_add_pow_le_leaves {D : Type} [Inhabited D]
    (H : List UInt8 → D) (toBytes : D → List UInt8) (leaves : List (List UInt8))
    {idx : ℕ} (hlt : idx < (mmrPeaks H toBytes leaves).length) :
    mmrPeakOffset (mmrPeaks H toBytes leaves) idx +
      2 ^ ((mmrPeaks H toBytes leaves).getD idx default).height ≤ leaves.length := by
  set p := mmrPeaks H toBytes leaves
  rw [List.getD_eq_getElem p default hlt]
  have hsp : p = p.take idx ++ p[idx] :: p.drop (idx + 1) := by
    rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  have hsz : mmrPeakSize p = leaves.length := mmrPeakSize_mmrPeaks H toBytes leaves
  rw [← hsz]
  conv_rhs => rw [hsp, mmrPeakSize_append, mmrPeakSize_cons]
  simp only [mmrPeakOffset]; omega

private theorem cappedPeak_eq {D : Type} [Inhabited D] {p : List (MMRPeak D)} {j cap : ℕ}
    (hpow : ∀ pk ∈ p, 2 ^ pk.height ≤ cap) (hj : j < p.length) :
    cappedPeakOffset p j cap = mmrPeakOffset p j ∧
      cappedTwoPow (p.getD j default).height cap = 2 ^ (p.getD j default).height :=
  ⟨cappedPeakOffset_eq_mmrPeakOffset hpow,
    cappedTwoPow_eq (hpow _ (List.getD_eq_getElem p default hj ▸ List.getElem_mem hj))⟩

private theorem mmrPeakSlice_length_eq {D : Type} [Inhabited D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (leaves : List (List UInt8)) {j : ℕ}
    (hj : j < (mmrPeaks H toBytes leaves).length) :
    let p := mmrPeaks H toBytes leaves
    ((leaves.drop (mmrPeakOffset p j)).take (2 ^ (p.getD j default).height)).length =
      2 ^ (p.getD j default).height := by
  dsimp only
  have hbound := mmrPeakOffset_add_pow_le_leaves H toBytes leaves hj
  rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]

private theorem extractMMRInclusionCollisionFast_eq {D : Type} [DecidableEq D] [Inhabited D]
    (H : List UInt8 → D) (toBytes : D → List UInt8) (leaves : List (List UInt8)) (index : ℕ)
    (forgedLeaf : List UInt8) (receipt : MMRInclusionReceipt D) :
    extractMMRInclusionCollisionFast H toBytes leaves index forgedLeaf receipt =
      extractMMRInclusionCollision H toBytes leaves index forgedLeaf receipt := by
  unfold extractMMRInclusionCollisionFast extractMMRInclusionCollision
  dsimp only
  set p := mmrPeaks H toBytes leaves
  by_cases hne : receipt.peaks ≠ p
  · rw [ite_eq_left hne, ite_eq_left hne]
  · rw [ite_eq_right hne, ite_eq_right hne]
    by_cases hlt : receipt.peakIndex < p.length
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      obtain ⟨hoff_eq, hsz_eq⟩ :=
        cappedPeak_eq (fun pk hpk => mmrPeaks_pow_le H toBytes leaves hpk) hlt
      rw [hoff_eq, hsz_eq]
      by_cases hrng : mmrPeakOffset p receipt.peakIndex ≤ index ∧
          index < mmrPeakOffset p receipt.peakIndex +
            2 ^ (p.getD receipt.peakIndex default).height
      · rw [ite_eq_left hrng, ite_eq_left hrng]
        by_cases hleafc : leafHashInput forgedLeaf ≠ leafHashInput (leaves.getD index []) ∧
            H (leafHashInput forgedLeaf) = H (leafHashInput (leaves.getD index []))
        · rw [ite_eq_left hleafc, ite_eq_left hleafc]
        · rw [ite_eq_right hleafc, ite_eq_right hleafc]
          have hbound := mmrPeakOffset_add_pow_le_leaves H toBytes leaves hlt
          rw [mmrSubtreePathFast_eq H toBytes (Nat.zero_le _)
            (by simpa using (by omega : index - mmrPeakOffset p receipt.peakIndex <
              2 ^ (p.getD receipt.peakIndex default).height))
            (mmrPeakSlice_length_eq H toBytes leaves hlt)]
      · rw [ite_eq_right hrng, ite_eq_right hrng]
    · rw [ite_eq_right hlt, ite_eq_right hlt]

/-- `extractMMRInclusionCollision` is computable in polynomial time whenever `H` and `toBytes` are
computable in polynomial time and `H`'s encoded digests are polynomially bounded in `encParam d`. -/
@[program_certificate]
theorem computableInPolyTime_extractMMRInclusionCollision {γ Param D : Type}
    [DecidableEq D] [Inhabited D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {leaves : γ → List (List UInt8)} {index : γ → ℕ}
    {forgedLeaf : γ → List UInt8} {receipt : γ → MMRInclusionReceipt D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hleaves : ComputableInPolyTime leaves encIn (encList encUInt8List))
    (hindex : ComputableInPolyTime index encIn encUnary)
    (hforged : ComputableInPolyTime forgedLeaf encIn encUInt8List)
    (hreceipt : ComputableInPolyTime receipt encIn (encMMRInclusionReceipt D encD)) :
    ComputableInPolyTime
      (fun x => extractMMRInclusionCollision (byteHash H (d x)) toBytes
        (leaves x) (index x) (forgedLeaf x) (receipt x))
      encIn encByteCollisionOption := by
  let encI := encMMRIncColIn Param encParam D encD
  let pFn := fun x : MMRIncColIn Param D => mmrPeaks (byteHash H x.param) toBytes x.leaves
  let pkFn := fun x : MMRIncColIn Param D => (pFn x).getD x.receipt.peakIndex default
  let offFn := fun x : MMRIncColIn Param D =>
    cappedPeakOffset (pFn x) x.receipt.peakIndex x.leaves.length
  let szFn := fun x : MMRIncColIn Param D => cappedTwoPow (pkFn x).height x.leaves.length
  let slFn := fun x : MMRIncColIn Param D => (x.leaves.drop (offFn x)).take (szFn x)
  have hpeaks : ComputableInPolyTime pFn encI (encList (encMMRPeak D encD)) :=
    computableInPolyTime_mmrPeaks hH hDlen htoBytes
      (encIn := encI) (d := fun x => x.param) (leaves := fun x => x.leaves)
      (by realize_ppt) (by realize_ppt)
  have hbag := computableInPolyTime_extractMMRBagCollision hH hDlen htoBytes
    (encIn := encI) (d := fun x => x.param) (p₁ := fun x => x.receipt.peaks) (p₂ := pFn)
    (by realize_ppt) (by realize_ppt) hpeaks
  have hpk : ComputableInPolyTime pkFn encI (encMMRPeak D encD) := by
    have _ := hpeaks
    realize_ppt
  have hoff : ComputableInPolyTime offFn encI encUnary :=
    computableInPolyTime_cappedPeakOffset hpeaks (by realize_ppt) (by realize_ppt)
  have hsz : ComputableInPolyTime szFn encI encUnary :=
    computableInPolyTime_cappedTwoPow.comp
      (g := fun x : MMRIncColIn Param D => ((pkFn x).height, x.leaves.length))
      (by
        have _ := hpk
        realize_ppt)
  have hu1 := computableInPolyTime_leafHashInput (encIn := encI)
    (f := fun x : MMRIncColIn Param D => x.forgedLeaf) (by realize_ppt)
  have hu2 := computableInPolyTime_leafHashInput (encIn := encI)
    (f := fun x : MMRIncColIn Param D => x.leaves.getD x.index []) (by realize_ppt)
  have hd1 := computableInPolyTime_byteHash hH (encIn := encI) (d := fun x => x.param)
    (by realize_ppt) hu1
  have hd2 := computableInPolyTime_byteHash hH (encIn := encI) (d := fun x => x.param)
    (by realize_ppt) hu2
  have hslice : ComputableInPolyTime slFn encI (encList encUInt8List) := by
    have _ := hoff
    have _ := hsz
    realize_ppt
  have hsubIdx : ComputableInPolyTime (fun x : MMRIncColIn Param D => x.index - offFn x)
      encI encUnary := by
    have _ := hoff
    realize_ppt
  have hpath := (computableInPolyTime_mmrSubtreePathFast hH hDlen htoBytes).comp
    (encMMRLevelIn_mk_polyTime Param encParam (encIn := encI)
      (x0 := fun x => x.param) (x1 := fun x => (pkFn x).height) (x2 := fun _ => 0)
      (x3 := fun x => x.index - offFn x) (x4 := slFn)
      (by realize_ppt) ((encMMRPeak_height_polyTime D encD .id').comp hpk) (.const 0)
      hsubIdx hslice)
  have hasc := computableInPolyTime_extractMMRAscentCollision hH hDlen htoBytes
    (encIn := encI) (d := fun x => x.param) (startH := fun _ => 0)
    (idx := fun x => x.index - offFn x)
    (d₁ := fun x => byteHash H x.param (leafHashInput x.forgedLeaf))
    (d₂ := fun x => byteHash H x.param (leafHashInput (x.leaves.getD x.index [])))
    (path₁ := fun x => x.receipt.mountainPath)
    (path₂ := fun x => mmrSubtreePathFast (byteHash H x.param) toBytes
      (pkFn x).height 0 (x.index - offFn x) (slFn x))
    (by realize_ppt) (.const 0) hsubIdx hd1 hd2 (by realize_ppt) hpath
  have hfast : ComputableInPolyTime
      (fun x : MMRIncColIn Param D =>
        extractMMRInclusionCollisionFast (byteHash H x.param) toBytes
          x.leaves x.index x.forgedLeaf x.receipt) encI encByteCollisionOption := by
    dsimp only [encI, pFn, pkFn, offFn, szFn, slFn] at hpeaks hbag hoff hsz hu1 hu2 hd1 hd2 hasc ⊢
    realize_ppt [extractMMRInclusionCollisionFast]
  exact (hfast.of_enc_eq fun x =>
    congrArg encByteCollisionOption (extractMMRInclusionCollisionFast_eq _ toBytes ..).symm).comp
    (encMMRIncColIn_mk_polyTime Param encParam D encD hd hleaves hindex hforged hreceipt)

private structure MMRConsCheckIn (Param D : Type) where
  param : Param
  L₁ : List (List UInt8)
  L₂ : List (List UInt8)
  p₁ : List (MMRPeak D)
  p₂ : List (MMRPeak D)
  receipt : MMRConsistencyReceipt D
  j : ℕ

private enc_structure encMMRConsCheckIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : MMRConsCheckIn Param D where
  param : encParam, L₁ : (encList encUInt8List), L₂ : (encList encUInt8List),
  p₁ : (encList (encMMRPeak D encD)), p₂ : (encList (encMMRPeak D encD)),
  receipt : (encMMRConsistencyReceipt D encD), j : encUnary

private def mmrConsPeakCheckFast {D : Type} [DecidableEq D] [Inhabited D]
    (H : List UInt8 → D) (toBytes : D → List UInt8)
    (L₁ L₂ : List (List UInt8)) (p₁ p₂ : List (MMRPeak D))
    (receipt : MMRConsistencyReceipt D) (j : ℕ) : Option (List UInt8 × List UInt8) :=
  let oldPk := p₁.getD j default
  let oldOff := cappedPeakOffset p₁ j L₁.length
  let oldSz := cappedTwoPow oldPk.height L₁.length
  let s₁ := (L₁.drop oldOff).take oldSz
  let s₂ := (L₂.drop oldOff).take oldSz
  if s₁ = s₂ then none
  else if oldPk.digest = mmrPerfectRootFast H toBytes oldPk.height s₂ then
    extractMMRPerfectLeafCollisionFast H toBytes oldPk.height s₁ s₂
  else
    let asc := receipt.ascentPaths.getD j default
    if asc.targetPeakIndex < p₂.length then
      let newPk := p₂.getD asc.targetPeakIndex default
      let newOff := cappedPeakOffset p₂ asc.targetPeakIndex L₂.length
      let newSz := cappedTwoPow newPk.height L₂.length
      if oldPk.height ≤ newPk.height ∧ newOff ≤ oldOff ∧ oldOff + oldSz ≤ newOff + newSz then
        let newSlice := (L₂.drop newOff).take newSz
        let subIdx := (oldOff - newOff) / oldSz
        let honestPath :=
          mmrSubtreePathFast H toBytes newPk.height oldPk.height subIdx newSlice
        extractMMRAscentCollision H toBytes oldPk.height subIdx
          oldPk.digest (mmrPerfectRootFast H toBytes oldPk.height s₂) asc.path honestPath
      else none
    else none

private theorem computableInPolyTime_mmrConsPeakCheckFast {Param D : Type}
    [DecidableEq D] [Inhabited D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun x : MMRConsCheckIn Param D =>
        mmrConsPeakCheckFast (byteHash H x.param) toBytes x.L₁ x.L₂ x.p₁ x.p₂ x.receipt x.j)
      (encMMRConsCheckIn Param encParam D encD) encByteCollisionOption := by
  let encI := encMMRConsCheckIn Param encParam D encD
  let oldPk := fun x : MMRConsCheckIn Param D => x.p₁.getD x.j default
  let oldOff := fun x : MMRConsCheckIn Param D => cappedPeakOffset x.p₁ x.j x.L₁.length
  let oldSz := fun x : MMRConsCheckIn Param D => cappedTwoPow (oldPk x).height x.L₁.length
  let s₁ := fun x : MMRConsCheckIn Param D => (x.L₁.drop (oldOff x)).take (oldSz x)
  let s₂ := fun x : MMRConsCheckIn Param D => (x.L₂.drop (oldOff x)).take (oldSz x)
  let asc := fun x : MMRConsCheckIn Param D => x.receipt.ascentPaths.getD x.j default
  let newPk := fun x : MMRConsCheckIn Param D => x.p₂.getD (asc x).targetPeakIndex default
  let newOff := fun x : MMRConsCheckIn Param D =>
    cappedPeakOffset x.p₂ (asc x).targetPeakIndex x.L₂.length
  let newSz := fun x : MMRConsCheckIn Param D => cappedTwoPow (newPk x).height x.L₂.length
  let newSlice := fun x : MMRConsCheckIn Param D => (x.L₂.drop (newOff x)).take (newSz x)
  let subIdx := fun x : MMRConsCheckIn Param D => (oldOff x - newOff x) / oldSz x
  have holdOff : ComputableInPolyTime oldOff encI encUnary :=
    computableInPolyTime_cappedPeakOffset (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hnewOff : ComputableInPolyTime newOff encI encUnary :=
    computableInPolyTime_cappedPeakOffset (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have holdSz : ComputableInPolyTime oldSz encI encUnary := computableInPolyTime_cappedTwoPow.comp
    (encIn := encI) (g := fun x => ((oldPk x).height, x.L₁.length)) (by realize_ppt)
  have hnewSz : ComputableInPolyTime newSz encI encUnary := computableInPolyTime_cappedTwoPow.comp
    (encIn := encI) (g := fun x => ((newPk x).height, x.L₂.length)) (by realize_ppt)
  have hs1 : ComputableInPolyTime s₁ encI (encList encUInt8List) := by realize_ppt
  have hs2 : ComputableInPolyTime s₂ encI (encList encUInt8List) := by realize_ppt
  have hr2 := computableInPolyTime_mmrPerfectRootFast hH hDlen htoBytes (encIn := encI)
    (d := fun x => x.param) (peakH := fun x => (oldPk x).height) (xs := s₂)
    (by realize_ppt) (by realize_ppt) hs2
  have hleafCol := (computableInPolyTime_extractMMRPerfectLeafCollisionFast hH hDlen htoBytes).comp
    (encIn := encI) (g := fun x : MMRConsCheckIn Param D =>
      (x.param, (oldPk x).height, s₁ x, s₂ x)) (by realize_ppt)
  have hnewSlice : ComputableInPolyTime newSlice encI (encList encUInt8List) := by realize_ppt
  have hsubIdx : ComputableInPolyTime subIdx encI encUnary := by realize_ppt
  have hpath := (computableInPolyTime_mmrSubtreePathFast hH hDlen htoBytes).comp
    (encMMRLevelIn_mk_polyTime Param encParam (encIn := encI)
      (x0 := fun x => x.param) (x1 := fun x => (newPk x).height) (x2 := fun x => (oldPk x).height)
      (x3 := subIdx) (x4 := newSlice)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) hsubIdx hnewSlice)
  have hasc := computableInPolyTime_extractMMRAscentCollision hH hDlen htoBytes (encIn := encI)
    (d := fun x => x.param) (startH := fun x => (oldPk x).height) (idx := subIdx)
    (d₁ := fun x => (oldPk x).digest)
    (d₂ := fun x => mmrPerfectRootFast (byteHash H x.param) toBytes (oldPk x).height (s₂ x))
    (path₁ := fun x => (asc x).path)
    (path₂ := fun x => mmrSubtreePathFast (byteHash H x.param) toBytes
      (newPk x).height (oldPk x).height (subIdx x) (newSlice x))
    (by realize_ppt) (by realize_ppt) hsubIdx (by realize_ppt) hr2 (by realize_ppt) hpath
  have hb4 := ComputableInPolyTime.ite'
    (by realize_ppt : ComputableInPolyTime (fun x => decide ((oldPk x).height ≤ (newPk x).height ∧
      newOff x ≤ oldOff x ∧ oldOff x + oldSz x ≤ newOff x + newSz x)) encI encBool)
    hasc (.const none)
  have hb3 := ComputableInPolyTime.ite'
    (by realize_ppt : ComputableInPolyTime (fun x => decide ((asc x).targetPeakIndex < x.p₂.length))
      encI encBool) hb4 (.const none)
  have hb2 := ComputableInPolyTime.ite'
    (by realize_ppt : ComputableInPolyTime (fun x => decide ((oldPk x).digest =
      mmrPerfectRootFast (byteHash H x.param) toBytes (oldPk x).height (s₂ x))) encI encBool)
    hleafCol hb3
  have hb1 := ComputableInPolyTime.ite'
    (by realize_ppt : ComputableInPolyTime (fun x => decide (s₁ x = s₂ x)) encI encBool)
    (.const none) hb2
  exact hb1.of_enc_eq fun x => by
    unfold mmrConsPeakCheckFast
    dsimp only [Function.comp_apply, oldPk, oldOff, oldSz, s₁, s₂, asc, newPk, newOff, newSz,
      newSlice, subIdx]
    simp only [decide_eq_true_eq]

private theorem mmrConsPeakCheckFast_eq {D : Type} [DecidableEq D] [Inhabited D]
    (H : List UInt8 → D) (toBytes : D → List UInt8)
    {L₁ L₂ : List (List UInt8)} (hle : L₁.length ≤ L₂.length)
    (receipt : MMRConsistencyReceipt D) {j : ℕ}
    (hj : j < (mmrPeaks H toBytes L₁).length) :
    mmrConsPeakCheckFast H toBytes L₁ L₂ (mmrPeaks H toBytes L₁) (mmrPeaks H toBytes L₂) receipt j =
      mmrConsistencyPeakCheck H toBytes L₁ L₂ (mmrPeaks H toBytes L₁) (mmrPeaks H toBytes L₂)
        receipt j := by
  set p₁ := mmrPeaks H toBytes L₁
  set p₂ := mmrPeaks H toBytes L₂
  obtain ⟨holdOff, holdSz⟩ := cappedPeak_eq (fun _ hpk => mmrPeaks_pow_le H toBytes L₁ hpk) hj
  have hs1_len := mmrPeakSlice_length_eq H toBytes L₁ hj
  have hold_end : mmrPeakOffset p₁ j + 2 ^ (p₁.getD j default).height ≤ L₁.length :=
    mmrPeakOffset_add_pow_le_leaves H toBytes L₁ hj
  have hs2_len : ((L₂.drop (mmrPeakOffset p₁ j)).take (2 ^ (p₁.getD j default).height)).length =
      2 ^ (p₁.getD j default).height := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  unfold mmrConsPeakCheckFast mmrConsistencyPeakCheck
  dsimp only
  rw [holdOff, holdSz, mmrPerfectRootFast_eq H toBytes hs2_len]
  by_cases hsame : (L₁.drop (mmrPeakOffset p₁ j)).take (2 ^ (p₁.getD j default).height) =
      (L₂.drop (mmrPeakOffset p₁ j)).take (2 ^ (p₁.getD j default).height)
  · rw [ite_eq_left hsame, ite_eq_left hsame]
  · rw [ite_eq_right hsame, ite_eq_right hsame]
    by_cases hrt : (p₁.getD j default).digest = mmrPerfectRoot H toBytes (p₁.getD j default).height
        ((L₂.drop (mmrPeakOffset p₁ j)).take (2 ^ (p₁.getD j default).height))
    · rw [ite_eq_left hrt, ite_eq_left hrt, extractMMRPerfectLeafCollisionFast,
        mmrPerfLeafStep_iter_eq H toBytes _ _ _ hs1_len hs2_len]; rfl
    · rw [ite_eq_right hrt, ite_eq_right hrt]
      set asc := receipt.ascentPaths.getD j default
      by_cases hq : asc.targetPeakIndex < p₂.length
      · rw [ite_eq_left hq, ite_eq_left hq]
        obtain ⟨hnewOff, hnewSz⟩ := cappedPeak_eq (fun _ hpk => mmrPeaks_pow_le H toBytes L₂ hpk) hq
        rw [hnewOff, hnewSz]
        by_cases hcond : (p₁.getD j default).height ≤ (p₂.getD asc.targetPeakIndex default).height ∧
            mmrPeakOffset p₂ asc.targetPeakIndex ≤ mmrPeakOffset p₁ j ∧
            mmrPeakOffset p₁ j + 2 ^ (p₁.getD j default).height ≤
              mmrPeakOffset p₂ asc.targetPeakIndex +
                2 ^ (p₂.getD asc.targetPeakIndex default).height
        · rw [ite_eq_left hcond, ite_eq_left hcond]
          have hsub_lt : (mmrPeakOffset p₁ j - mmrPeakOffset p₂ asc.targetPeakIndex) /
              2 ^ (p₁.getD j default).height <
              2 ^ ((p₂.getD asc.targetPeakIndex default).height - (p₁.getD j default).height) := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
              Nat.sub_add_cancel hcond.1]
            have := Nat.two_pow_pos (p₁.getD j default).height; omega
          rw [mmrSubtreePathFast_eq H toBytes hcond.1 hsub_lt
            (mmrPeakSlice_length_eq H toBytes L₂ hq)]
        · rw [ite_eq_right hcond, ite_eq_right hcond]
      · rw [ite_eq_right hq, ite_eq_right hq]

private theorem findSome_range_iter_eq {α : Type} (f : ℕ → Option α) :
    ∀ n : ℕ,
      ((fun st : ℕ × Option α => if st.2.isSome then (st.1 + 1, st.2) else (st.1 + 1, f st.1))^[n]
        (0, none)).2 = (List.range n).findSome? f
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', List.range_succ, List.findSome?_append]
    have hfst : ((fun st : ℕ × Option α =>
        if st.2.isSome then (st.1 + 1, st.2) else (st.1 + 1, f st.1))^[n] (0, none)).1 = n := by
      induction n with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply']; split_ifs <;> dsimp only <;> omega
    have hsnd := findSome_range_iter_eq f n
    rw [hfst]
    cases hcur : ((fun st : ℕ × Option α =>
        if st.2.isSome then (st.1 + 1, st.2) else (st.1 + 1, f st.1))^[n] (0, none)).2 with
    | some a => rw [hcur] at hsnd; simp [← hsnd]
    | none => rw [hcur] at hsnd; simp [← hsnd]

private structure MMRConsColIn (Param D : Type) where
  param : Param
  L₁ : List (List UInt8)
  L₂ : List (List UInt8)
  receipt : MMRConsistencyReceipt D

private enc_structure encMMRConsColIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : MMRConsColIn Param D where
  param : encParam, L₁ : (encList encUInt8List), L₂ : (encList encUInt8List),
  receipt : (encMMRConsistencyReceipt D encD)

private def extractMMRConsistencyCollisionFast {D : Type} [DecidableEq D] [Inhabited D]
    (H : List UInt8 → D) (toBytes : D → List UInt8)
    (L₁ L₂ : List (List UInt8)) (receipt : MMRConsistencyReceipt D) :
    Option (List UInt8 × List UInt8) :=
  if L₂.length < L₁.length then none
  else
    let p₁ := mmrPeaks H toBytes L₁
    let p₂ := mmrPeaks H toBytes L₂
    if receipt.oldPeaks ≠ p₁ then extractMMRBagCollision H toBytes receipt.oldPeaks p₁
    else if receipt.newPeaks ≠ p₂ then extractMMRBagCollision H toBytes receipt.newPeaks p₂
    else
      ((fun st : ℕ × Option (List UInt8 × List UInt8) =>
        if st.2.isSome then (st.1 + 1, st.2)
        else (st.1 + 1, mmrConsPeakCheckFast H toBytes L₁ L₂ p₁ p₂ receipt st.1))^[p₁.length]
        (0, none)).2

private theorem extractMMRConsistencyCollisionFast_eq {D : Type} [DecidableEq D] [Inhabited D]
    (H : List UInt8 → D) (toBytes : D → List UInt8)
    (L₁ L₂ : List (List UInt8)) (receipt : MMRConsistencyReceipt D) :
    extractMMRConsistencyCollisionFast H toBytes L₁ L₂ receipt =
      extractMMRConsistencyCollision H toBytes L₁ L₂ receipt := by
  unfold extractMMRConsistencyCollisionFast extractMMRConsistencyCollision
  split_ifs with hlt
  · rfl
  · dsimp only
    split_ifs with h1 h2
    · rfl
    · rfl
    · rw [findSome_range_iter_eq]
      have hcongr : ∀ (l : List ℕ) (f g : ℕ → Option (List UInt8 × List UInt8)),
          (∀ j ∈ l, f j = g j) → l.findSome? f = l.findSome? g := fun l f g h => by
        induction l with
        | nil => rfl
        | cons a rest ih =>
          simp only [List.findSome?_cons, h a (by simp)]
          cases g a <;> simp [ih fun b hb => h b (by simp [hb])]
      exact hcongr _ _ _ fun j hj =>
        mmrConsPeakCheckFast_eq H toBytes (by omega) receipt (List.mem_range.mp hj)

/-- `extractMMRConsistencyCollision` is computable in polynomial time whenever `H` and `toBytes`
are computable in polynomial time and `H`'s encoded digests are polynomially bounded in
`encParam d`. -/
@[program_certificate]
theorem computableInPolyTime_extractMMRConsistencyCollision {γ Param D : Type}
    [DecidableEq D] [Inhabited D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {L₁ L₂ : γ → List (List UInt8)} {receipt : γ → MMRConsistencyReceipt D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hL₁ : ComputableInPolyTime L₁ encIn (encList encUInt8List))
    (hL₂ : ComputableInPolyTime L₂ encIn (encList encUInt8List))
    (hreceipt : ComputableInPolyTime receipt encIn (encMMRConsistencyReceipt D encD)) :
    ComputableInPolyTime
      (fun x => extractMMRConsistencyCollision (byteHash H (d x)) toBytes
        (L₁ x) (L₂ x) (receipt x))
      encIn encByteCollisionOption := by
  let encI := encMMRConsColIn Param encParam D encD
  let encP := encProd encI (encProd (encList (encMMRPeak D encD)) (encList (encMMRPeak D encD)))
  let encSt := encProd encUnary encByteCollisionOption
  have hp1 := computableInPolyTime_mmrPeaks hH hDlen htoBytes (encIn := encI)
    (d := fun x => x.param) (leaves := fun x => x.L₁) (by realize_ppt) (by realize_ppt)
  have hp2 := computableInPolyTime_mmrPeaks hH hDlen htoBytes (encIn := encI)
    (d := fun x => x.param) (leaves := fun x => x.L₂) (by realize_ppt) (by realize_ppt)
  have _ := computableInPolyTime_extractMMRBagCollision hH hDlen htoBytes (encIn := encI)
    (d := fun x => x.param) (p₁ := fun x => x.receipt.oldPeaks)
    (p₂ := fun x => mmrPeaks (byteHash H x.param) toBytes x.L₁)
    (by realize_ppt) (by realize_ppt) hp1
  have _ := computableInPolyTime_extractMMRBagCollision hH hDlen htoBytes (encIn := encI)
    (d := fun x => x.param) (p₁ := fun x => x.receipt.newPeaks)
    (p₂ := fun x => mmrPeaks (byteHash H x.param) toBytes x.L₂)
    (by realize_ppt) (by realize_ppt) hp2
  have hcheck := computableInPolyTime_mmrConsPeakCheckFast hH hDlen htoBytes
  obtain ⟨qCheck, hqCheck⟩ := hcheck.polyBounded_length.exists_polynomial
  have hstep : ComputableInPolyTime
      (fun q : (MMRConsColIn Param D × (List (MMRPeak D) × List (MMRPeak D))) ×
          (ℕ × Option (List UInt8 × List UInt8)) =>
        if q.2.2.isSome then (q.2.1 + 1, q.2.2)
        else (q.2.1 + 1, mmrConsPeakCheckFast (byteHash H q.1.1.param) toBytes
          q.1.1.L₁ q.1.1.L₂ q.1.2.1 q.1.2.2 q.1.1.receipt q.2.1))
      (encProd encP encSt) encSt := by
    have _ := hcheck.comp
      (encMMRConsCheckIn_mk_polyTime Param encParam D encD (encIn := encProd encP encSt)
        (x0 := fun q => q.1.1.param) (x1 := fun q => q.1.1.L₁) (x2 := fun q => q.1.1.L₂)
        (x3 := fun q => q.1.2.1) (x4 := fun q => q.1.2.2) (x5 := fun q => q.1.1.receipt)
        (x6 := fun q => q.2.1) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
        (by realize_ppt) (by realize_ppt) (by realize_ppt))
    realize_ppt
  let M := fun x : MMRConsColIn Param D =>
    (encMMRConsCheckIn Param encParam D encD
      ⟨x.param, x.L₁, x.L₂, mmrPeaks (byteHash H x.param) toBytes x.L₁,
        mmrPeaks (byteHash H x.param) toBytes x.L₂, x.receipt,
        (mmrPeaks (byteHash H x.param) toBytes x.L₁).length⟩).length
  have hfind := (ComputableInPolyTime.iterateWith_spec
    (encIn := encI) (encPar := encP) (encState := encSt)
    (par := fun x => (x, mmrPeaks (byteHash H x.param) toBytes x.L₁,
      mmrPeaks (byteHash H x.param) toBytes x.L₂))
    (count := fun x => (mmrPeaks (byteHash H x.param) toBytes x.L₁).length)
    (init := fun _ => (0, none))
    (step := fun p st =>
      if st.2.isSome then (st.1 + 1, st.2)
      else (st.1 + 1, mmrConsPeakCheckFast (byteHash H p.1.param) toBytes
        p.1.L₁ p.1.L₂ p.2.1 p.2.2 p.1.receipt st.1))
    (by realize_ppt) (by realize_ppt) (.const (0, none)) hstep
    (fun x i st => st.1 = i ∧ (encByteCollisionOption st.2).length ≤ qCheck.eval (M x))
    (fun _ => ⟨rfl, by simp [encByteCollisionOption, encSilentOption_none]⟩)
    (fun x _ st hi ⟨h1, h2⟩ => by
      split_ifs
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, (hqCheck ⟨x.param, x.L₁, x.L₂, mmrPeaks (byteHash H x.param) toBytes x.L₁,
            mmrPeaks (byteHash H x.param) toBytes x.L₂, x.receipt, st.1⟩).trans
          (Polynomial.eval_mono qCheck (by enc_len [M, encMMRConsCheckIn_apply]))⟩)
    (size := fun x =>
      2 * (mmrPeaks (byteHash H x.param) toBytes x.L₁).length + 1 + qCheck.eval (M x))
    (by
      have hmkM := encMMRConsCheckIn_mk_polyTime Param encParam D encD (encIn := encI)
        (x0 := fun x => x.param) (x1 := fun x => x.L₁) (x2 := fun x => x.L₂)
        (x3 := fun x => mmrPeaks (byteHash H x.param) toBytes x.L₁)
        (x4 := fun x => mmrPeaks (byteHash H x.param) toBytes x.L₂)
        (x5 := fun x => x.receipt)
        (x6 := fun x => (mmrPeaks (byteHash H x.param) toBytes x.L₁).length)
        (by realize_ppt) (by realize_ppt) (by realize_ppt) hp1 hp2 (by realize_ppt) (by realize_ppt)
      have hcnt : PolyBounded (fun x => (encMMRConsColIn Param encParam D encD x).length)
          (fun x => (mmrPeaks (byteHash H x.param) toBytes x.L₁).length) := by
        simpa only [encI, encUnary_apply, List.length_replicate] using
          (by realize_ppt : ComputableInPolyTime
            (fun x : MMRConsColIn Param D => (mmrPeaks (byteHash H x.param) toBytes x.L₁).length)
            encI encUnary).polyBounded_length
      growth_poly [hcnt, PolyBounded.of_polynomiallyBounded_comp
        (Cslib.PolynomiallyBounded.polynomial_eval qCheck) hmkM.polyBounded_length])
    (fun _ _ _ hi ⟨h1, h2⟩ => by enc_len [encSt])).1
  have hfast : ComputableInPolyTime
      (fun x : MMRConsColIn Param D =>
        extractMMRConsistencyCollisionFast (byteHash H x.param) toBytes x.L₁ x.L₂ x.receipt)
      encI encByteCollisionOption := by
    have _ := (ComputableInPolyTime.snd encUnary encByteCollisionOption).comp hfind
    realize_ppt [extractMMRConsistencyCollisionFast]
  exact (hfast.of_enc_eq fun x => congrArg encByteCollisionOption
    (extractMMRConsistencyCollisionFast_eq _ toBytes ..).symm).comp
    (encMMRConsColIn_mk_polyTime Param encParam D encD hd hL₁ hL₂ hreceipt)

end Cslib.Crypto.Protocols.Transparency
