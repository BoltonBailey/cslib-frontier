/-
Copyright (c) 2026 Matthew Doty, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Kolmogorov.ChaitinOmega.HaltingProbability
import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
import CslibFrontier.Foundations.Data.List.FoldMax

/-!
# Chaitin's bit-incompleteness theorem for `Ω`

Proves Chaitin's bit-incompleteness theorem [Chaitin1974], [LiVitanyi2019]: every computably
enumerable set `S ⊆ ℕ × Bool` that correctly predicts bits of
`Ω = chaitinOmega universalPrefix` is finite (`finite_of_rePred_of_sound_realBit_chaitinOmega`).

## Main results

* `Cslib.Kolmogorov.finite_of_rePred_of_sound_realBit_chaitinOmega`: no computably enumerable set
  soundly predicts infinitely many binary digits of `Ω`.

## References

* [G. J. Chaitin, *Information-Theoretic Limitations of Formal Systems*][Chaitin1974]
* [M. Li, P. Vitányi, *An Introduction to Kolmogorov Complexity and Its
  Applications*][LiVitanyi2019]
-/

public section

namespace Cslib.Kolmogorov

open Encodable Denumerable Nat.Partrec

private theorem primrec_maxFst :
    Primrec fun L : List (ℕ × Bool) => (L.map Prod.fst).foldr max 0 :=
  ((Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun _ => rfl).comp (Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂)

private def bitCandS (e : Code) (j : ℕ) : Option (ℕ × Bool) :=
  (decode (α := (ℕ × Bool) × ℕ) j).bind fun pf =>
    (Code.evaln pf.2 e (encode pf.1)).map fun _ => pf.1

private theorem primrec_bitCandS (e : Code) : Primrec (bitCandS e) := by
  have hev : Primrec fun pf : (ℕ × Bool) × ℕ => Code.evaln pf.2 e (encode pf.1) :=
    Code.primrec_evaln.comp <| Primrec.pair (Primrec.pair Primrec.snd (Primrec.const e))
      (Primrec.encode.comp Primrec.fst)
  have hmap : Primrec fun pf : (ℕ × Bool) × ℕ =>
      (Code.evaln pf.2 e (encode pf.1)).map fun _ => pf.1 :=
    Primrec.option_map hev (Primrec.fst.comp Primrec.fst).to₂
  exact (Primrec.option_bind Primrec.decode (hmap.comp Primrec.snd).to₂).of_eq fun _ => rfl

private def bitTableS (e : Code) : ℕ → List (ℕ × Bool) :=
  Nat.distinctValues (bitCandS e)

private theorem primrec_bitTableS (e : Code) : Primrec (bitTableS e) := by
  have h : Primrec₂ fun (_ : Unit) (j : ℕ) => bitCandS e j :=
    Primrec₂.mk <| (primrec_bitCandS e).comp Primrec.snd
  exact ((Primrec.distinctValues h).comp (Primrec.const ()) Primrec.id).of_eq fun _ => rfl

private theorem bitTableS_eq_of_length (e : Code) {m n : ℕ}
    (h : (bitTableS e m).length = (bitTableS e n).length) :
    bitTableS e m = bitTableS e n := by
  rcases le_total m n with hmn | hnm
  · exact (Nat.distinctValues_prefix (bitCandS e) hmn).eq_of_length h
  · exact ((Nat.distinctValues_prefix (bitCandS e) hnm).eq_of_length h.symm).symm

private def bitMissingIdx (L : List (ℕ × Bool)) : List ℕ :=
  let M := (L.map Prod.fst).foldr max 0 + 1
  (List.range M).filter (fun idx => decide (idx ∉ L.map Prod.fst))

private theorem primrec_bitMissingIdx : Primrec bitMissingIdx := by
  have hM : Primrec fun L : List (ℕ × Bool) => (L.map Prod.fst).foldr max 0 + 1 :=
    Primrec.succ.comp primrec_maxFst
  have hknown : PrimrecRel fun (L : List (ℕ × Bool)) idx => idx ∈ L.map Prod.fst :=
    (PrimrecRel.exists_mem_list (R := fun (ib : ℕ × Bool) idx => ib.1 = idx)
      (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).of_eq
      fun _ _ => List.mem_map.symm
  exact hknown.not.swap.listFilter.comp (Primrec.list_range.comp hM) Primrec.id

private def bitReconstruct (L : List (ℕ × Bool)) (rest : List Bool) : List Bool :=
  let M := (L.map Prod.fst).foldr max 0 + 1
  let missing := bitMissingIdx L
  (List.range M).map fun idx =>
    match L.lookup idx with
    | some b => b
    | Option.none => rest.getD (missing.idxOf idx) false

private theorem primrec₂_bitReconstruct : Primrec₂ bitReconstruct := by
  have hlookup : Primrec₂ fun (L : List (ℕ × Bool)) (idx : ℕ) => L.lookup idx :=
    Primrec.listLookup.comp₂ Primrec₂.right Primrec₂.left
  have hM : Primrec fun L : List (ℕ × Bool) => (L.map Prod.fst).foldr max 0 + 1 :=
    Primrec.succ.comp primrec_maxFst
  have hnone : Primrec fun arg : List (ℕ × Bool) × List Bool × ℕ =>
      arg.2.1.getD ((bitMissingIdx arg.1).idxOf arg.2.2) false :=
    (Primrec.list_getD false).comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_idxOf.comp (Primrec.snd.comp Primrec.snd)
        (primrec_bitMissingIdx.comp Primrec.fst))
  have hel : Primrec₂ fun (Lr : List (ℕ × Bool) × List Bool) (idx : ℕ) =>
      match Lr.1.lookup idx with
      | some b => b
      | Option.none => Lr.2.getD ((bitMissingIdx Lr.1).idxOf idx) false :=
    Primrec₂.mk <| (Primrec.option_casesOn
      (hlookup.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (hnone.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))
      Primrec₂.right).of_eq fun ⟨⟨L, _⟩, idx⟩ => by cases L.lookup idx <;> rfl
  exact Primrec₂.mk <| (Primrec.list_map (Primrec.list_range.comp (hM.comp Primrec.fst))
    hel).of_eq fun _ => rfl

private def bitIncompStep (e : Code) (q : List Bool) (n : ℕ) : Option (List Bool) :=
  (decodeSelfDelimiting? q).bind fun ⟨b, rest⟩ =>
    if b.length = (b.foldr Nat.bit 0).size then
      let L := bitTableS e n
      if L.length = b.foldr Nat.bit 0 ∧ rest.length = (bitMissingIdx L).length then
        some (bitReconstruct L rest)
      else Option.none
    else Option.none

private theorem primrec₂_bitIncompStep (e : Code) : Primrec₂ (bitIncompStep e) := by
  have hval : Primrec fun bp : List Bool × List Bool => bp.1.foldr Nat.bit 0 :=
    Primrec.list_foldr_nat_bit.comp Primrec.fst
  have htableS := primrec_bitTableS e
  have hcond : PrimrecPred fun arg : (List Bool × List Bool) × ℕ =>
      (bitTableS e arg.2).length = arg.1.1.foldr Nat.bit 0 ∧
        arg.1.2.length = (bitMissingIdx (bitTableS e arg.2)).length :=
    (Primrec.eq.comp (Primrec.list_length.comp (htableS.comp Primrec.snd))
      (hval.comp Primrec.fst)).and
      (Primrec.eq.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_length.comp (primrec_bitMissingIdx.comp (htableS.comp Primrec.snd))))
  have hb2 : Primrec fun arg : (List Bool × ℕ) × (List Bool × List Bool) =>
      if (bitTableS e arg.1.2).length = arg.2.1.foldr Nat.bit 0 ∧
          arg.2.2.length = (bitMissingIdx (bitTableS e arg.1.2)).length then
        some (bitReconstruct (bitTableS e arg.1.2) arg.2.2)
      else Option.none :=
    Primrec.ite
      (hcond.comp (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)))
      (Primrec.option_some.comp
        (primrec₂_bitReconstruct.comp (htableS.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd)))
      (Primrec.const Option.none)
  have hinner : Primrec₂ fun (qn : List Bool × ℕ) (bp : List Bool × List Bool) =>
      if bp.1.length = (bp.1.foldr Nat.bit 0).size then
        if (bitTableS e qn.2).length = bp.1.foldr Nat.bit 0 ∧
            bp.2.length = (bitMissingIdx (bitTableS e qn.2)).length then
          some (bitReconstruct (bitTableS e qn.2) bp.2)
        else Option.none
      else Option.none :=
    Primrec₂.mk <| Primrec.ite
      (primrecPred_length_eq_size_foldr_bit.comp (Primrec.fst.comp Primrec.snd))
      hb2 (Primrec.const Option.none)
  exact Primrec₂.mk <| (Primrec.option_bind
    (primrec_decodeSelfDelimiting?.comp Primrec.fst) hinner).of_eq fun _ => rfl

-- Equal headers specify equal table lengths, so their residual words have the same length.
private theorem isPrefixFree_dom_bitIncomp (e : Code) :
    InformationTheory.IsPrefixFree {q | (Nat.rfindOpt (bitIncompStep e q)).Dom} := by
  rintro q₁ h₁ q₂ h₂ hpref
  obtain ⟨_, _, hx₁⟩ := Nat.rfindOpt_dom.mp h₁
  obtain ⟨_, _, hx₂⟩ := Nat.rfindOpt_dom.mp h₂
  simp only [bitIncompStep, Option.mem_def, Option.bind_eq_some_iff] at hx₁ hx₂
  obtain ⟨⟨b₁, rest₁⟩, hd₁, hrest₁⟩ := hx₁
  obtain ⟨⟨b₂, rest₂⟩, hd₂, hrest₂⟩ := hx₂
  split_ifs at hrest₁ with _ hk₁
  split_ifs at hrest₂ with _ hk₂
  have hq₁ := decodeSelfDelimiting?_eq_some_iff.mp hd₁
  have hq₂ := decodeSelfDelimiting?_eq_some_iff.mp hd₂
  rw [← hq₁, ← hq₂] at hpref
  obtain ⟨hb_eq, hrest_pref⟩ := Cslib.BitString.prefix_append_of_isPrefixFree
    isPrefixFree_range_selfDelimitingCode ⟨b₁, rfl⟩ ⟨b₂, rfl⟩ hpref
  obtain rfl := selfDelimitingCode_injective hb_eq
  have htable_eq := bitTableS_eq_of_length e (hk₁.1.trans hk₂.1.symm)
  have hrest_eq : rest₁ = rest₂ :=
    hrest_pref.eq_of_length (by rw [hk₁.2, hk₂.2, htable_eq])
  rw [← hq₁, ← hq₂, hrest_eq]

-- An infinite r.e. enumeration reaches every table size, adding at most one new pair per stage.
private theorem exists_length_bitTableS_eq {S : Set (ℕ × Bool)} {e : Code}
    (he : ∀ p, p ∈ S ↔ (e.eval (encode p)).Dom) (hinf : ¬ S.Finite) (k : ℕ) :
    ∃ n : ℕ, (bitTableS e n).length = k := by
  cases k with
  | zero => exact ⟨0, rfl⟩
  | succ k =>
    obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (k + 1)
    have hex_j : ∀ p ∈ F, ∃ j, bitCandS e j = some p := fun p hp => by
      obtain ⟨_, hy⟩ := Part.dom_iff_mem.mp ((he p).mp (hFS hp))
      obtain ⟨f, hf⟩ := Code.evaln_complete.mp hy
      exact ⟨encode (p, f), by simp [bitCandS, Option.mem_def.mp hf]⟩
    choose g hg using hex_j
    let N := F.attach.sup (fun p => g p.val p.property) + 1
    have hex_ge : ∃ m : ℕ, k + 1 ≤ (bitTableS e m).length := by
      refine ⟨N, ?_⟩
      have hsub : F ⊆ (bitTableS e N).toFinset := fun p hp =>
        List.mem_toFinset.mpr <| Nat.mem_distinctValues.mpr
          ⟨g p hp, Nat.lt_succ_of_le (Finset.le_sup (f := fun x : F => g x.val x.property)
            (Finset.mem_attach F ⟨p, hp⟩)), hg p hp⟩
      exact hFcard.symm.trans_le <| (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
    let m₀ := Nat.find hex_ge
    have hspec_m0 : k + 1 ≤ (bitTableS e m₀).length := Nat.find_spec hex_ge
    cases hm₀ : m₀ with
    | zero => simp [hm₀, bitTableS] at hspec_m0
    | succ m =>
      have hlt_pred : (bitTableS e m).length < k + 1 :=
        lt_of_not_ge (Nat.find_min hex_ge (by omega))
      have hstep_le : (bitTableS e (m + 1)).length ≤ (bitTableS e m).length + 1 := by
        dsimp only [bitTableS, Nat.distinctValues]
        cases bitCandS e m with
        | none => simp
        | some _ =>
          dsimp only
          split_ifs <;> simp
      rw [hm₀] at hspec_m0
      exact ⟨m + 1, by omega⟩

-- A nodup table sound for `realBit Ω` determines `realPrefix Ω M` once supplemented with the
-- missing indices' bits.
private theorem bitReconstruct_spec {Ω : ℝ} {L : List (ℕ × Bool)} (hnd : L.Nodup)
    (hsound : ∀ ib ∈ L, realBit Ω ib.1 = ib.2) :
    let M := (L.map Prod.fst).foldr max 0 + 1
    (bitMissingIdx L).length + L.length = M ∧
      bitReconstruct L ((bitMissingIdx L).map (realBit Ω)) = realPrefix Ω M := by
  set M := (L.map Prod.fst).foldr max 0 + 1
  have hL_fst_inj : (L.map Prod.fst).Nodup :=
    hnd.map_on fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ hi => by
      dsimp only at hi
      subst hi
      exact congrArg _ ((hsound _ h₁).symm.trans (hsound _ h₂))
  have hmissing_mem (idx : ℕ) : idx ∈ bitMissingIdx L ↔ idx < M ∧ idx ∉ L.map Prod.fst := by
    simp [bitMissingIdx, M]
  have hlen : (bitMissingIdx L).length + L.length = M := by
    have hsubset : (L.map Prod.fst).toFinset ⊆ Finset.range M := by
      intro idx hidx
      obtain ⟨ib, hib, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hidx)
      exact Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((List.foldr_map_max_le_iff Prod.fst).mp le_rfl ib hib))
    have hcompl : (bitMissingIdx L).toFinset = Finset.range M \ (L.map Prod.fst).toFinset := by
      ext idx
      simp [hmissing_mem]
    have hnd_miss : (bitMissingIdx L).Nodup := List.nodup_range.filter _
    have hcard := Finset.card_sdiff_add_card_eq_card hsubset
    rw [← hcompl, List.toFinset_card_of_nodup hnd_miss,
      List.toFinset_card_of_nodup hL_fst_inj, Finset.card_range, List.length_map] at hcard
    exact hcard
  refine ⟨hlen, List.ext_getElem (by simp [bitReconstruct, M]) fun idx _ hidx2 => ?_⟩
  have hidxM : idx < M := by simpa using hidx2
  simp only [bitReconstruct, List.getElem_map, List.getElem_range]
  rw [getElem_realPrefix hidx2]
  cases hlook : L.lookup idx with
  | some b =>
    obtain ⟨_, _, hl, -⟩ := List.lookup_eq_some_iff.mp hlook
    exact (hsound (idx, b) (by simp [hl])).symm
  | none =>
    have hmiss : idx ∈ bitMissingIdx L := (hmissing_mem idx).2 ⟨hidxM, fun h => by
      obtain ⟨ib, hib, heq⟩ := List.mem_map.mp h
      simpa [heq] using List.lookup_eq_none_iff.mp hlook ib hib⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_idxOf hmiss]

/-- **Chaitin's bit-incompleteness theorem for `Ω`** [Chaitin1974], [LiVitanyi2019]: every
computably enumerable set `S ⊆ ℕ × Bool` that correctly predicts bits of
`Ω = chaitinOmega universalPrefix` is finite. -/
theorem finite_of_rePred_of_sound_realBit_chaitinOmega {S : Set (ℕ × Bool)}
    (hS : REPred fun p => p ∈ S)
    (hsound : ∀ i b, (i, b) ∈ S →
      realBit (DescriptionMethod.chaitinOmega DescriptionMethod.universalPrefix) i = b) :
    S.Finite := by
  obtain ⟨e, he⟩ := rePred_iff_exists_code.mp hS
  let decS : List Bool →. List Bool := fun q => Nat.rfindOpt (bitIncompStep e q)
  obtain ⟨c₁, hc₁⟩ := DescriptionMethod.minorizesPrefixPartrec_universalPrefixBits decS
    (Partrec.rfindOpt (primrec₂_bitIncompStep e).to_comp) (isPrefixFree_dom_bitIncomp e)
  obtain ⟨c₀, hc₀⟩ := DescriptionMethod.exists_le_complexity_realPrefix_chaitinOmega
  by_contra hinf
  let m : ℕ := c₀ + c₁ + 10
  let k : ℕ := 2 ^ m
  obtain ⟨n, hn⟩ := exists_length_bitTableS_eq he hinf k
  let L := bitTableS e n
  let Ω := DescriptionMethod.chaitinOmega DescriptionMethod.universalPrefix
  have hL_sound : ∀ ib ∈ L, realBit Ω ib.1 = ib.2 := fun ib hib => by
    obtain ⟨_, -, hj⟩ := Nat.mem_distinctValues.mp hib
    simp only [bitCandS, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hj
    obtain ⟨⟨_, _⟩, -, ⟨_, hf, rfl⟩⟩ := hj
    exact hsound _ _ ((he _).mpr (Part.dom_iff_mem.mpr ⟨_, Code.evaln_sound hf⟩))
  let M := (L.map Prod.fst).foldr max 0 + 1
  let rest : List Bool := (bitMissingIdx L).map (realBit Ω)
  have hspecL := bitReconstruct_spec (L := L) (Nat.nodup_distinctValues (bitCandS e) n) hL_sound
  have hmissing_len : (bitMissingIdx L).length + k = M := by
    simpa [L, hn, M] using hspecL.1
  have hreconstruct_eq : bitReconstruct L rest = realPrefix Ω M := hspecL.2
  have hrest_len : rest.length = (bitMissingIdx L).length := by simp [rest]
  let q : List Bool := selfDelimitingCode k.bits ++ rest
  have decode_step (j : ℕ) : bitIncompStep e q j =
      if (bitTableS e j).length = k ∧ rest.length = (bitMissingIdx (bitTableS e j)).length then
        some (bitReconstruct (bitTableS e j) rest)
      else none := by
    simp [bitIncompStep, q, Nat.foldr_bit_bits, Nat.size_eq_bits_len]
  have hq_step : bitIncompStep e q n = some (bitReconstruct L rest) := by
    simp [decode_step, hn, hrest_len, L]
  obtain ⟨out, hout⟩ :=
    Part.dom_iff_mem.mp (Nat.rfindOpt_dom.mpr ⟨n, bitReconstruct L rest, hq_step⟩)
  obtain ⟨n', hn'⟩ := Nat.rfindOpt_spec hout
  rw [decode_step] at hn'
  split_ifs at hn' with hcond
  · have hnq := bitTableS_eq_of_length e (hcond.1.trans hn.symm)
    have hout_eq : out = realPrefix Ω M := by
      rw [Option.mem_def, Option.some.injEq] at hn'
      rw [← hn', hnq, ← hreconstruct_eq]
    subst hout_eq
    have hK_ub :
        DescriptionMethod.universalPrefixBits.complexity (realPrefix Ω M) ≤ q.length + c₁ :=
      DescriptionMethod.complexity_le_of_ecomplexity_le (mod_cast hc₁ q (realPrefix Ω M) hout)
    have hK_lb : M ≤ DescriptionMethod.universalPrefixBits.complexity (realPrefix Ω M) + c₀ := hc₀ M
    have hk_bits : k.bits.length = m + 1 := by rw [Nat.size_eq_bits_len, Nat.size_pow]
    have hsz_size : (m + 1).size ≤ m + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
    have hq_len : q.length = k.bits.length + (2 * k.bits.length.size + 1) + rest.length := by
      simp only [q, List.length_append, length_selfDelimitingCode]
    have hlin : k ≤ 3 * m + 4 + c₀ + c₁ := by
      rw [hk_bits] at hq_len
      omega
    have := @Nat.lt_two_pow_self (c₀ + c₁)
    dsimp only [k, m] at hlin
    rw [pow_add] at hlin
    norm_num at hlin
    omega
  · simp at hn'

end Cslib.Kolmogorov
