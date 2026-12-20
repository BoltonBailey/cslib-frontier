/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinearHomomorphicSig.Security.Simulation
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Algebraic Type-1 and Type-2 co-CDH witness extraction for BFKW09 signatures

Proves that whenever the simulator's hidden linear combination scalar (`A₁` for Type-1 forgeries
on unsigned identifiers, `A₂` for Type-2 forgeries on signed identifiers) is nonzero modulo `q`,
the deterministic word-level postprocessor `lhsExtractFromSim` recovers the exact co-CDH target
`(α * β) • g₀` from any winning forgery.

## Main definitions

* `Cslib.Crypto.LinearHomomorphicSig.lhsExactCaller`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsReindexedCaller`: exact-exponent simulator caller and its
  reindexed form `bVec = ys - aVec * β`.
* `Cslib.Crypto.LinearHomomorphicSig.lhsReindexedResolved`: resolved simulator tags for
  `(fid, 0..m-1)` under reindexed fallback exponents `(cs, yMiss - cs * β)`.
* `Cslib.Crypto.LinearHomomorphicSig.lhsFillTagsMap`: tag-oracle function completed on `js` by
  `yVec`.

## Main results

* `Cslib.Crypto.LinearHomomorphicSig.lhsReindexedCaller_gensEnc`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsReindexedCaller_spec`: generator consistency for
  `lhsReindexedCaller`.
* `Cslib.Crypto.LinearHomomorphicSig.lhsRealHTToSim_isolate`: isolates a single `Hash`-allocated
  entry's uniform `v₀`-exponent `cv` inside `lhsRealHTToSim`.
* `Cslib.Crypto.LinearHomomorphicSig.decode₀_lhsExtractFromSim_type1`: algebraic Type-1 extraction
  correctness.
* `Cslib.Crypto.LinearHomomorphicSig.decode₀_lhsExtractFromSim_type2`: algebraic Type-2 extraction
  correctness.

## Implementation notes

Factoring `lhsReindexedCaller` and `lhsReindexedResolved` eliminates repeated `let`-bindings from
extraction statements and replaces ad-hoc inline rewrites with tiny normal-form
accessor lemmas. Both Type-1 and Type-2 extraction finish through the shared modular-inversion
tail lemma `decode₀_lhsExtractTail_eq`.

## References

* D. Boneh, D. Freeman, J. Katz, and B. Waters, *Signing a Linear Subspace: Signature Schemes for
  Network Coding*, PKC 2009, Section 4.1 (`NCS_1`, Theorem 1).
-/

public section

namespace Cslib.Crypto.LinearHomomorphicSig

open Probability OracleComp Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Modular arithmetic helpers for word-level extraction -/

private theorem dotMod_foldl_cast {q : ℕ} (hq : q ≠ 0) (pairs : List (ℕ × ℕ)) (acc : ℕ) :
    ((pairs.foldl (fun a p => modOrder q (a + p.1 * p.2)) acc : ℕ) : ZMod q) =
      (acc : ZMod q) + (pairs.map fun p => (p.1 : ZMod q) * (p.2 : ZMod q)).sum := by
  induction pairs generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    simp only [modOrder, hq, ↓reduceIte, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    ring

private theorem dotMod_cast_eq_sum {q k : ℕ} (hq : q ≠ 0) (xs ys : List ℕ)
    (hx : xs.length = k) (hy : ys.length = k) :
    ((dotMod q xs ys : ℕ) : ZMod q) =
      ∑ i : Fin k, (xs.getD i.val 0 : ZMod q) * (ys.getD i.val 0 : ZMod q) := by
  rw [dotMod, dotMod_foldl_cast hq, Nat.cast_zero, zero_add]
  have hlen : (xs.zip ys).length = k := by simp [hx, hy]
  have hlist : (xs.zip ys).map (fun p => (p.1 : ZMod q) * (p.2 : ZMod q)) =
      List.ofFn fun i : Fin k => (xs.getD i.val 0 : ZMod q) * (ys.getD i.val 0 : ZMod q) := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi _
    have hi1 : i < xs.length := hx ▸ (by simpa [hlen] using hi)
    have hi2 : i < ys.length := hy ▸ (by simpa [hlen] using hi)
    simp [List.getD_eq_getElem?_getD, hi1, hi2]
  rw [hlist, List.sum_ofFn]

private theorem vecSubMod_getD_cast {q i : ℕ} (hq : q ≠ 0) {ws sub : List ℕ}
    (hw : i < ws.length) (hs : i < sub.length) :
    ((vecSubMod q ws sub).getD i 0 : ZMod q) =
      (ws.getD i 0 : ZMod q) - (sub.getD i 0 : ZMod q) := by
  have : NeZero q := ⟨hq⟩
  have hlen : i < (vecSubMod q ws sub).length := by simp [vecSubMod, hw, hs]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hw, List.getElem?_eq_getElem hs]
  simp only [Option.getD_some, vecSubMod, List.getElem_map, List.getElem_zip, hq, ↓reduceIte]
  exact ZMod.natCast_add_sub_mod_eq_sub q ws[i] sub[i]

private theorem modInv_smul_cancel {q : ℕ} [Fact q.Prime] {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] {A : ℕ} (hA : (A : ZMod q) ≠ 0) (x : G) :
    (BinaryGcd.modInv A q : ZMod q) • ((A : ZMod q) • x) = x := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have hndvd : ¬ q ∣ A := fun hd => hA ((ZMod.natCast_eq_zero_iff A q).mpr hd)
  have hcop : Nat.Coprime A q := ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr hndvd).symm
  rw [BinaryGcd.natCast_modInv_eq_inv hq hcop, smul_smul, inv_mul_cancel₀ hA, one_smul]

/-! ### Exact and reindexed callers, tag-completion maps, and hash isolation -/

/-- Exact-exponent simulator caller built from `(α, β, aVec, bVec)`. -/
@[expose] noncomputable def lhsExactCaller (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d : ℕ)
    (α β : ZMod (P.G₀.order desc)) (aVec bVec : Fin d → ZMod (P.G₀.order desc)) :
    LHSSimCaller P :=
  let aList := List.ofFn fun i : Fin d => (aVec i).val
  let bList := List.ofFn fun i : Fin d => (bVec i).val
  let v₀ := β • P.G₀.generator desc
  let gensEnc := List.ofFn fun i : Fin d =>
    P.G₀.encode desc (aVec i • v₀ + bVec i • P.G₀.generator desc)
  ⟨n, desc, P.G₀.encode desc (α • P.G₀.generator desc),
    P.G₁.encode desc (α • P.G₁.generator desc),
    P.G₀.encode desc v₀, aList, bList, gensEnc⟩

/-- Reindexed simulator caller configured with `bVec i = ys i - aVec i * β`, so that
`gensEnc[i] = encode (ys i • g₀)` independently of `aVec`. -/
@[expose] noncomputable def lhsReindexedCaller (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc)) :
    LHSSimCaller P :=
  lhsExactCaller P n desc d α β aVec fun i => ys i - aVec i * β

/-- Resolved simulator tags for `(fid, 0..m-1)` under reindexed fallback exponents
`(cs, yMiss - cs * β)`. -/
@[expose] noncomputable def lhsReindexedResolved (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (simHT : List LHSHashWordEntry) (fid : List Bool)
    (cs yMiss : Fin m → ZMod (P.G₀.order desc)) : List LHSResolvedTag :=
  (List.range m).map fun j =>
    lhsResolveTag P (lhsReindexedCaller P n desc d α β ys aVec) simHT fid j
      (List.ofFn fun k => (cs k).val) (List.ofFn fun k => (yMiss k - cs k * β).val)

/-- Under the reindexed exponents `bVec = ys - aVec * β`, `gensEnc` encodes `ys i • g₀`. -/
theorem lhsReindexedCaller_gensEnc (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) {d : ℕ} (α β : ZMod (P.G₀.order desc))
    (aVec ys : Fin d → ZMod (P.G₀.order desc)) :
    (lhsReindexedCaller P n desc d α β ys aVec).gensEnc =
      List.ofFn fun i : Fin d => P.G₀.encode desc (ys i • P.G₀.generator desc) := by
  dsimp only [lhsReindexedCaller, lhsExactCaller]
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_ofFn, smul_smul, ← add_smul, add_sub_cancel]

/-- The reindexed caller satisfies `LHSCallerSpec` with generators `ys i • g₀`. -/
theorem lhsReindexedCaller_spec (P : DecodablePairingGroupFamily) (n : ℕ)
    (desc : P.G₀.Desc) {d m : ℕ} (tagDim : ℕ → ℕ) (hm : tagDim n = m)
    (α β : ZMod (P.G₀.order desc)) (aVec ys : Fin d → ZMod (P.G₀.order desc)) :
    LHSCallerSpec P d m tagDim
      (lhsReindexedCaller P n desc d α β ys aVec)
      α β (fun i => ys i • P.G₀.generator desc) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  have hge := lhsReindexedCaller_gensEnc P n desc α β aVec ys
  refine ⟨hm, rfl, rfl, rfl, by simp [lhsReindexedCaller, lhsExactCaller],
    by simp [lhsReindexedCaller, lhsExactCaller], by simp [hge], fun i => ?_, fun i => ?_⟩
  · rw [hge, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
      List.getElem_ofFn]
    rfl
  · change ys i • P.G₀.generator desc =
      (((lhsReindexedCaller P n desc d α β ys aVec).aList.getD i.val 0 : ℕ) :
          ZMod (P.G₀.order desc)) • (β • P.G₀.generator desc) +
        (((lhsReindexedCaller P n desc d α β ys aVec).bList.getD i.val 0 : ℕ) :
          ZMod (P.G₀.order desc)) • P.G₀.generator desc
    simp only [lhsReindexedCaller, lhsExactCaller, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some, Fin.eta, ZMod.natCast_zmod_val,
      smul_smul, ← add_smul, add_sub_cancel]

/-- Tag-oracle map backed by `ht` and completed at missing indices `(fid, j)` for `j ∈ js` using
`yVec j • g₀`. -/
@[expose] noncomputable def lhsFillTagsMap (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (m : ℕ) (ht : List (LHSRealHashEntry P desc)) (fid : List Bool) (js : List ℕ)
    (yVec : Fin m → ZMod (P.G₀.order desc)) : List Bool → Fin m → P.G₀.Carrier desc :=
  fun fid' j' =>
    match lhsLookupRealHash ht fid' j'.val with
    | some e => e.elem
    | none => if fid' = fid ∧ j'.val ∈ js then yVec j' • P.G₀.generator desc else 0

private theorem lhsRealHTToSim_isolate_head (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (β : ZMod (P.G₀.order desc)) (fid : List Bool) (j : ℕ) (hd : LHSRealHashEntry P desc)
    (tl : List (LHSRealHashEntry P desc)) (_hfid : hd.fid = fid) (_hidx : hd.idx = j)
    (hnot : (fid, j) ∉ tl.map fun x => (x.fid, x.idx))
    {rest : List LHSHashWordEntry} (hrest : rest ∈ (lhsRealHTToSim P desc β tl).support)
    (cv : ZMod (P.G₀.order desc)) :
    lhsLookupSimHash (⟨fid, j, cv.val, (lhsDlog P desc hd.elem - cv * β).val,
        P.G₀.encode desc hd.elem⟩ :: rest) fid j =
      [⟨fid, j, cv.val, (lhsDlog P desc hd.elem - cv * β).val, P.G₀.encode desc hd.elem⟩] ∧
    ∀ fid' j', ¬(fid' = fid ∧ j' = j) →
      lhsLookupSimHash (⟨fid, j, cv.val, (lhsDlog P desc hd.elem - cv * β).val,
          P.G₀.encode desc hd.elem⟩ :: rest) fid' j' =
        lhsLookupSimHash (⟨fid, j, (0 : ℕ), (lhsDlog P desc hd.elem - 0 * β).val,
          P.G₀.encode desc hd.elem⟩ :: rest) fid' j' := by
  have htlNone : lhsLookupSimHash rest fid j = [] := by
    have hspec := lhsRealHTToSim_spec hrest
    rw [lhsLookupSimHash, List.filter_eq_nil_iff]
    intro w hw hmatch
    have hw' : (w.fid, w.idx, w.elemWord) ∈
        tl.map (fun x => (x.fid, x.idx, P.G₀.encode desc x.elem)) :=
      hspec ▸ List.mem_map_of_mem hw
    rcases List.mem_map.mp hw' with ⟨x, hx, heqx⟩
    simp only [Prod.mk.injEq] at heqx
    rcases heqx with ⟨heqFid, heqIdx, _⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
    exact hnot (List.mem_map.mpr ⟨x, hx, by simp [heqFid, heqIdx, hmatch.1, hmatch.2]⟩)
  refine ⟨?_, ?_⟩
  · dsimp only [lhsLookupSimHash] at htlNone ⊢
    rw [List.filter_cons]
    simp [htlNone]
  · intro fid' j' hne
    dsimp only [lhsLookupSimHash]
    rw [List.filter_cons, List.filter_cons]
    have hb : (decide (fid = fid') && decide (j = j')) = false :=
      Bool.eq_false_iff.mpr fun h => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact hne ⟨h.1.symm, h.2.symm⟩
    simp [hb]

/-- Isolate the uniform `v₀`-exponent `cv` sampled for a single `Hash`-allocated entry
`e ∈ ht` inside `lhsRealHTToSim`. -/
theorem lhsRealHTToSim_isolate (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (β : ZMod (P.G₀.order desc)) {fid : List Bool} {j : ℕ} :
    ∀ {ht : List (LHSRealHashEntry P desc)} {e : LHSRealHashEntry P desc},
      e ∈ ht → e.fid = fid → e.idx = j → e.fromHash = true →
      (ht.map fun x => (x.fid, x.idx)).Nodup →
      ∃ restPMF : PMF (ZMod (P.G₀.order desc) → List LHSHashWordEntry),
        (lhsRealHTToSim P desc β ht =
          restPMF.bind fun mk => (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).map mk)
        ∧ ∀ mk ∈ restPMF.support, ∀ cv : ZMod (P.G₀.order desc),
            lhsLookupSimHash (mk cv) fid j =
              [⟨fid, j, cv.val, (lhsDlog P desc e.elem - cv * β).val,
                P.G₀.encode desc e.elem⟩]
            ∧ ∀ fid' j', ¬(fid' = fid ∧ j' = j) →
                lhsLookupSimHash (mk cv) fid' j' = lhsLookupSimHash (mk 0) fid' j'
  | [], e, he, _, _, _, _ => absurd he List.not_mem_nil
  | hd :: tl, e, he, hfid, hidx, hfh, hnd => by
    have hnd' := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp he with rfl | hmem
    · -- Head entry matches `(fid, j)`: pull its uniform `cv` draw to the inside.
      refine ⟨(lhsRealHTToSim P desc β tl).map (fun rest cv =>
            ⟨fid, j, cv.val, (lhsDlog P desc e.elem - cv * β).val,
              P.G₀.encode desc e.elem⟩ :: rest), ?_, ?_⟩
      · simp only [lhsRealHTToSim, hfh, ↓reduceIte, hfid, hidx]
        pmf_swap
      · intro mk hmk cv
        supp_cases hmk with ⟨rest, hrest, rfl⟩
        simpa only [ZMod.val_zero] using lhsRealHTToSim_isolate_head P desc β fid j e tl hfid hidx
          (hfid ▸ hidx ▸ hnd'.1) hrest cv
    · -- Entry lies in the tail: push the head entry through the recursive isolation.
      obtain ⟨restPMF, hpmf, hspec⟩ :=
        lhsRealHTToSim_isolate P desc β hmem hfid hidx hfh hnd'.2
      have hhdNe : ¬(hd.fid = fid ∧ hd.idx = j) := fun ⟨h1, h2⟩ =>
        hnd'.1 (List.mem_map.mpr ⟨e, hmem, by simp [h1, h2, hfid, hidx]⟩)
      have hbNe : (decide (hd.fid = fid) && decide (hd.idx = j)) = false :=
        Bool.eq_false_iff.mpr fun h => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact hhdNe h
      have hcons : ∀ (w : LHSHashWordEntry), w.fid = hd.fid → w.idx = hd.idx →
          ∀ mk0 ∈ restPMF.support, ∀ cv : ZMod (P.G₀.order desc),
            lhsLookupSimHash (w :: mk0 cv) fid j =
              [⟨fid, j, cv.val, (lhsDlog P desc e.elem - cv * β).val,
                P.G₀.encode desc e.elem⟩] ∧
            ∀ fid' j', ¬(fid' = fid ∧ j' = j) →
              lhsLookupSimHash (w :: mk0 cv) fid' j' = lhsLookupSimHash (w :: mk0 0) fid' j' := by
        intro w hwf hwi mk0 hmk0 cv
        obtain ⟨h1, h2⟩ := hspec mk0 hmk0 cv
        refine ⟨?_, fun fid' j' hne => ?_⟩
        · dsimp only [lhsLookupSimHash] at h1 ⊢
          rw [List.filter_cons, hwf, hwi, hbNe]
          exact h1
        · dsimp only [lhsLookupSimHash] at h2 ⊢
          rw [List.filter_cons, List.filter_cons, h2 fid' j' hne]
      by_cases hhdFH : hd.fromHash = true
      · refine ⟨(PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun cvHd =>
            restPMF.map fun mk cv =>
              ⟨hd.fid, hd.idx, cvHd.val, (lhsDlog P desc hd.elem - cvHd * β).val,
                P.G₀.encode desc hd.elem⟩ :: mk cv,
          by simp only [lhsRealHTToSim, hhdFH, ↓reduceIte, hpmf, pmf_norm], fun mk hmk cv => ?_⟩
        supp_cases hmk with ⟨cvHd, mk0, hmk0, rfl⟩
        exact hcons _ rfl rfl mk0 hmk0 cv
      · refine ⟨restPMF.map fun mk cv =>
            ⟨hd.fid, hd.idx, 0, 0, P.G₀.encode desc hd.elem⟩ :: mk cv,
          by simp only [lhsRealHTToSim, hhdFH, Bool.false_eq_true, ↓reduceIte, hpmf, pmf_norm],
          fun mk hmk cv => ?_⟩
        supp_cases hmk with ⟨mk0, hmk0, rfl⟩
        exact hcons _ rfl rfl mk0 hmk0 cv

/-! ### Resolved tag specifications and algebraic Type-1 / Type-2 extraction -/

private theorem lhsRealSignedEntryOf_sigs (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m : ℕ) (gs : Fin d → P.G₀.Carrier desc)
    (α : ZMod (P.G₀.order desc)) (ht : List (LHSRealHashEntry P desc))
    (p : List Bool × List (List ℕ)) (hp : ∀ j < m, ∃ e ∈ ht, e.fid = p.1 ∧ e.idx = j)
    (H : List Bool → Fin m → P.G₀.Carrier desc)
    (hH : ∀ j : Fin m, ∀ e, lhsLookupRealHash ht p.1 j.val = some e → e.elem = H p.1 j)
    (j : Fin m) :
    ((lhsRealSignedEntryOf P desc d m gs α ht p).sigs.getD j.val []) =
      P.G₀.encode desc
        (α • (∑ i : Fin d, toBasis (q := P.G₀.order desc) d m p.2 j i • gs i + H p.1 j)) := by
  dsimp only [lhsRealSignedEntryOf]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
    List.getElem_ofFn]
  cases hlu : lhsLookupRealHash ht p.1 j.val with
  | some e =>
    dsimp only
    rw [hH j e hlu]
  | none =>
    exfalso
    obtain ⟨e, he, h1, h2⟩ := hp j.val j.isLt
    have hf := List.find?_eq_none.mp hlu e he
    simp [h1, h2] at hf

private theorem lhsRealHTToSim_entry_spec (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (β : ZMod (P.G₀.order desc)) :
    ∀ (ht : List (LHSRealHashEntry P desc)) {simHT : List LHSHashWordEntry},
      simHT ∈ (lhsRealHTToSim P desc β ht).support →
      ∀ eS ∈ simHT, eS.coeffV < P.G₀.order desc ∧ eS.coeffG < P.G₀.order desc ∧
        ∃ eR ∈ ht, eR.fid = eS.fid ∧ eR.idx = eS.idx ∧
          eS.elemWord = P.G₀.encode desc eR.elem ∧
          (eR.fromHash = true →
            ((eS.coeffV : ZMod (P.G₀.order desc)) * β +
              (eS.coeffG : ZMod (P.G₀.order desc))) • P.G₀.generator desc = eR.elem)
  | [], _, h => by
    supp_cases h [lhsRealHTToSim]
    intro _ he
    exact absurd he List.not_mem_nil
  | hd :: tl, simHT, h => by
    have hq : 0 < P.G₀.order desc := (P.G₀.prime_order desc).pos
    dsimp only [lhsRealHTToSim] at h
    split_ifs at h with hfh
    · supp_cases h with ⟨cv, rest, hr, rfl⟩
      intro eS heS
      rcases List.mem_cons.mp heS with rfl | heS'
      · refine ⟨ZMod.val_lt _, ZMod.val_lt _, hd, List.mem_cons_self, rfl, rfl, rfl, fun _ => ?_⟩
        simp only [ZMod.natCast_zmod_val]
        rw [add_sub_cancel, lhsDlog_spec]
      · obtain ⟨hc1, hc2, eR, hm, hf, hi, hw, hsm⟩ :=
          lhsRealHTToSim_entry_spec P desc β tl hr eS heS'
        exact ⟨hc1, hc2, eR, List.mem_cons_of_mem _ hm, hf, hi, hw, hsm⟩
    · supp_cases h with ⟨rest, hr, rfl⟩
      intro eS heS
      rcases List.mem_cons.mp heS with rfl | heS'
      · refine ⟨hq, hq, hd, List.mem_cons_self, rfl, rfl, rfl, fun ht => by simp [ht] at hfh⟩
      · obtain ⟨hc1, hc2, eR, hm, hf, hi, hw, hsm⟩ :=
          lhsRealHTToSim_entry_spec P desc β tl hr eS heS'
        exact ⟨hc1, hc2, eR, List.mem_cons_of_mem _ hm, hf, hi, hw, hsm⟩

private theorem lhsExtract_resolved_getD_eq (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (simHT : List LHSHashWordEntry) (fid : List Bool)
    (cs yMiss : Fin m → ZMod (P.G₀.order desc)) (j : Fin m) :
    (lhsReindexedResolved P n desc d m α β ys aVec simHT fid cs yMiss).getD j.val ⟨0, 0, []⟩ =
      lhsResolveTag P (lhsReindexedCaller P n desc d α β ys aVec) simHT fid j.val
        (List.ofFn fun r => (cs r).val) (List.ofFn fun r => (yMiss r - cs r * β).val) := by
  have hjm : j.val < (lhsReindexedResolved P n desc d m α β ys aVec simHT fid cs yMiss).length := by
    simp [lhsReindexedResolved]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjm, Option.getD_some]
  simp [lhsReindexedResolved]

private theorem lhsExtract_resolved_miss_eq (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (stR : LHSRealState P desc) {simHT : List LHSHashWordEntry}
    (hsim : simHT ∈ (lhsRealHTToSim P desc β stR.hashTable).support)
    (fid : List Bool) (cs yMiss : Fin m → ZMod (P.G₀.order desc)) (j : Fin m)
    (hluR : lhsLookupRealHash stR.hashTable fid j.val = none) :
    lhsResolveTag P (lhsReindexedCaller P n desc d α β ys aVec) simHT fid j.val
        (List.ofFn fun r => (cs r).val) (List.ofFn fun r => (yMiss r - cs r * β).val) =
      ⟨(cs j).val, (yMiss j - cs j * β).val,
        lhsHashWordOfExps P desc (lhsReindexedCaller P n desc d α β ys aVec).v₀Word
          (cs j).val (yMiss j - cs j * β).val⟩ := by
  have hq : 0 < P.G₀.order desc := (P.G₀.prime_order desc).pos
  have hspec := lhsRealHTToSim_spec hsim
  have his : (lhsLookupSimHash simHT fid j.val).isEmpty = true := by
    rw [(lhsLookupSimHash_htToSim fid j.val hspec).1, hluR]
    rfl
  have hcsGet : (List.ofFn fun r : Fin m => (cs r).val).getD j.val 0 = (cs j).val := by
    simp [List.getD_eq_getElem?_getD]
  have hesGet : (List.ofFn fun r : Fin m => (yMiss r - cs r * β).val).getD j.val 0 =
      (yMiss j - cs j * β).val := by
    simp [List.getD_eq_getElem?_getD]
  have hdesc : (lhsReindexedCaller P n desc d α β ys aVec).desc = desc := rfl
  dsimp only [lhsResolveTag]
  rw [his]
  simp only [↓reduceIte, hcsGet, hesGet, hdesc, modOrder, hq.ne',
    Nat.mod_eq_of_lt (ZMod.val_lt _)]

private theorem lhsExtract_resolved_hWords (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (stR : LHSRealState P desc) {simHT : List LHSHashWordEntry}
    (hsim : simHT ∈ (lhsRealHTToSim P desc β stR.hashTable).support)
    (fid : List Bool) (cs yMiss : Fin m → ZMod (P.G₀.order desc)) (j : Fin m) :
    ((lhsReindexedResolved P n desc d m α β ys aVec simHT fid cs yMiss).getD
        j.val ⟨0, 0, []⟩).elemWord =
      P.G₀.encode desc (lhsFillTagsMap P desc m stR.hashTable fid (List.range m) yMiss fid j) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  rw [lhsExtract_resolved_getD_eq]
  obtain ⟨h1, h2⟩ :=
    lhsLookupSimHash_htToSim fid j.val (lhsRealHTToSim_spec hsim)
  cases hluR : lhsLookupRealHash stR.hashTable fid j.val with
  | none =>
    rw [lhsExtract_resolved_miss_eq P n desc d m α β ys aVec stR hsim fid cs yMiss j hluR]
    dsimp only
    have hv₀ : (lhsReindexedCaller P n desc d α β ys aVec).v₀Word =
        P.G₀.encode desc (β • P.G₀.generator desc) := rfl
    rw [lhsHashWordOfExps_of_eq_encode P hv₀]
    simp [lhsFillTagsMap, hluR]
  | some eR =>
    have hne : (lhsLookupSimHash simHT fid j.val).isEmpty = false := by
      simpa [hluR] using h1
    simp only [lhsResolveTag, hne, Bool.false_eq_true, ↓reduceIte, lhsFillTagsMap, hluR, h2 eR hluR]

private theorem lhsExtract_resolved_exps (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (stR : LHSRealState P desc) {simHT : List LHSHashWordEntry}
    (hsim : simHT ∈ (lhsRealHTToSim P desc β stR.hashTable).support)
    (fid : List Bool) (cs yMiss : Fin m → ZMod (P.G₀.order desc))
    (hFH : ∀ e ∈ stR.hashTable, e.fid = fid → e.fromHash = true) (j : Fin m) :
    (((lhsReindexedResolved P n desc d m α β ys aVec simHT fid cs yMiss).getD
          j.val ⟨0, 0, []⟩).coeffV : ZMod (P.G₀.order desc)) * β +
        (((lhsReindexedResolved P n desc d m α β ys aVec simHT fid cs yMiss).getD
          j.val ⟨0, 0, []⟩).coeffG : ZMod (P.G₀.order desc)) |>
      fun exp => exp • P.G₀.generator desc =
        lhsFillTagsMap P desc m stR.hashTable fid (List.range m) yMiss fid j ∧
      ((lhsReindexedResolved P n desc d m α β ys aVec simHT fid cs yMiss).getD
        j.val ⟨0, 0, []⟩).coeffV < P.G₀.order desc := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  dsimp only
  rw [lhsExtract_resolved_getD_eq]
  obtain ⟨h1, h2⟩ :=
    lhsLookupSimHash_htToSim fid j.val (lhsRealHTToSim_spec hsim)
  cases hluR : lhsLookupRealHash stR.hashTable fid j.val with
  | none =>
    rw [lhsExtract_resolved_miss_eq P n desc d m α β ys aVec stR hsim fid cs yMiss j hluR]
    simp only [ZMod.natCast_zmod_val, add_sub_cancel]
    exact ⟨by simp [lhsFillTagsMap, hluR], ZMod.val_lt _⟩
  | some eR =>
    have hne : (lhsLookupSimHash simHT fid j.val).isEmpty = false := by simpa [hluR] using h1
    let eS := (lhsLookupSimHash simHT fid j.val).headD ⟨[], 0, 0, 0, []⟩
    have heS_in : eS ∈ lhsLookupSimHash simHT fid j.val := by
      cases hlt : lhsLookupSimHash simHT fid j.val with
      | nil => simp [hlt] at hne
      | cons hd tl => simp [eS, hlt]
    obtain ⟨hcv, _, eR₀, heR₀, hfid₀, _, hw₀, hsm⟩ :=
      lhsRealHTToSim_entry_spec P desc β stR.hashTable hsim eS (List.mem_filter.mp heS_in).1
    have hsfid : eS.fid = fid := by
      have hfilt := (List.mem_filter.mp heS_in).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfilt
      exact hfilt.1
    have helem : eR₀.elem = eR.elem := P.G₀.encode_injective desc (hw₀.symm.trans (h2 eR hluR))
    simp only [lhsResolveTag, hne, Bool.false_eq_true, ↓reduceIte, lhsFillTagsMap, hluR]
    exact ⟨helem ▸ hsm (hFH eR₀ heR₀ (hfid₀.trans hsfid)), hcv⟩

private theorem lhsVerifySim_of_lhsVerifyPred (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ) (α β : ZMod (P.G₀.order desc))
    (ys aVec : Fin d → ZMod (P.G₀.order desc)) (H : List Bool → Fin m → P.G₀.Carrier desc)
    (fid : List Bool) (hWords : List (List Bool)) (hhLen : hWords.length = m)
    (hh : ∀ j : Fin m, hWords.getD j.val [] = P.G₀.encode desc (H fid j))
    (fg : LHSWordForgery) (hfid : fg.id = fid) :
    lhsVerifySim P (lhsReindexedCaller P n desc d α β ys aVec) hWords fg =
      lhsVerifyPred P desc d m
        (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α) H fg := by
  let gs := fun i : Fin d => ys i • P.G₀.generator desc
  let c := lhsReindexedCaller P n desc d α β ys aVec
  have hge : c.gensEnc = List.ofFn fun i : Fin d => P.G₀.encode desc (gs i) :=
    lhsReindexedCaller_gensEnc P n desc α β aVec ys
  have hglen : c.gensEnc.length = d := by simp [hge]
  have hdecG : decode₀Fin P desc c.gensEnc d = gs := by
    ext i
    simp [decode₀Fin, hge, List.getD_eq_getElem?_getD, P.decode₀_encode]
  have hcDesc : c.desc = desc := rfl
  have hcU₁ : c.u₁Word = P.G₁.encode desc (α • P.G₁.generator desc) := rfl
  change lhsVerifySim P c hWords fg = lhsVerifyPred P desc d m (lhsUniformPK P desc d gs α) H fg
  dsimp only [lhsVerifySim, lhsVerifyPred, lhsUniformPK]
  rw [hcDesc, hcU₁, ← hge, hglen, beq_self_eq_true, Bool.true_and, hhLen]
  -- Split on the common well-formedness prefix before comparing pairing equations.
  by_cases hval : ((c.gensEnc.all fun w => P.isElem₀ (desc, w)) &&
      fg.vec.isValid d m && P.isElem₀ (desc, fg.signature)) = true
  · have hval' : fg.vec.data.length = d ∧ fg.vec.coeff.length = m := by
      have hv := hval
      simp only [Bool.and_eq_true, LHSTaggedWord.isValid, beq_iff_eq] at hv
      exact hv.1.2
    have hD : wordLinearComb₀ P desc fg.vec.data c.gensEnc =
        P.G₀.encode desc
          (∑ i : Fin d, (fg.vec.data.getD i.val 0 : ZMod (P.G₀.order desc)) • gs i) :=
      wordLinearComb₀_row_eq c gs hglen
        (fun i => by
          rw [hge, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
            List.getElem_ofFn]
          rfl) hval'.1
    have hC : wordLinearComb₀ P desc fg.vec.coeff hWords =
        P.G₀.encode desc (∑ j : Fin m, (fg.vec.coeff.getD j.val 0 : ZMod (P.G₀.order desc)) •
          H fg.id j) := by
      rw [wordLinearComb₀_eq P desc hval'.2 hhLen]
      exact congrArg (P.G₀.encode desc) (Finset.sum_congr rfl fun j _ => by
        rw [hh j, hfid, P.decode₀_encode, Option.getD_some])
    have hH : P.G₀.add (desc, wordLinearComb₀ P desc fg.vec.data c.gensEnc,
        wordLinearComb₀ P desc fg.vec.coeff hWords) =
        P.G₀.encode desc (hashVec (lhsParams P desc gs H) fg.id
          (fg.vec.toTaggedVec (P.G₀.order desc) d m)) := by
      rw [hD, hC, P.G₀.add_encode]
      rfl
    simp only [hval, Bool.true_and, hH, hdecG]
  · simp only [Bool.eq_false_iff.mpr hval, Bool.false_and]

private theorem lhsExtractType1_dot_cast (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (hval : fg.vec.isValid d m = true)
    (resolved : List LHSResolvedTag) (hrLen : resolved.length = m) :
    ((modOrder (P.G₀.order desc)
        (dotMod (P.G₀.order desc) fg.vec.data (lhsReindexedCaller P n desc d α β ys aVec).aList +
         dotMod (P.G₀.order desc) fg.vec.coeff (resolved.map LHSResolvedTag.coeffV)) : ℕ) :
        ZMod (P.G₀.order desc)) =
      ∑ i : Fin d, (fg.vec.toTaggedVec (P.G₀.order desc) d m).data i * aVec i +
        ∑ j : Fin m, (fg.vec.toTaggedVec (P.G₀.order desc) d m).coeff j *
          ((resolved.getD j.val ⟨0, 0, []⟩).coeffV : ZMod (P.G₀.order desc)) ∧
    ((modOrder (P.G₀.order desc)
        (dotMod (P.G₀.order desc) fg.vec.data (lhsReindexedCaller P n desc d α β ys aVec).bList +
         dotMod (P.G₀.order desc) fg.vec.coeff (resolved.map LHSResolvedTag.coeffG)) : ℕ) :
        ZMod (P.G₀.order desc)) =
      ∑ i : Fin d, (fg.vec.toTaggedVec (P.G₀.order desc) d m).data i * (ys i - aVec i * β) +
        ∑ j : Fin m, (fg.vec.toTaggedVec (P.G₀.order desc) d m).coeff j *
          ((resolved.getD j.val ⟨0, 0, []⟩).coeffG : ZMod (P.G₀.order desc)) := by
  have hq : 0 < P.G₀.order desc := (P.G₀.prime_order desc).pos
  let q := P.G₀.order desc
  have hval' : fg.vec.data.length = d ∧ fg.vec.coeff.length = m := by
    simpa [LHSTaggedWord.isValid, Bool.and_eq_true, beq_iff_eq] using hval
  let c := lhsReindexedCaller P n desc d α β ys aVec
  have hrCoeff (proj : LHSResolvedTag → ℕ) :
      ((dotMod q fg.vec.coeff (resolved.map proj) : ℕ) : ZMod q) =
        ∑ j : Fin m, (fg.vec.toTaggedVec q d m).coeff j *
          (proj (resolved.getD j.val ⟨0, 0, []⟩) : ZMod q) := by
    rw [dotMod_cast_eq_sum (k := m) hq.ne' _ _ hval'.2 (by simp [hrLen])]
    exact Finset.sum_congr rfl fun j _ => by
      have hjm : j.val < resolved.length := hrLen.symm ▸ j.isLt
      simp [LHSTaggedWord.toTaggedVec, List.getD_eq_getElem?_getD, hjm]
  have hcA : ((dotMod q fg.vec.data c.aList : ℕ) : ZMod q) =
      ∑ i : Fin d, (fg.vec.toTaggedVec q d m).data i * aVec i := by
    rw [dotMod_cast_eq_sum (k := d) hq.ne' _ _ hval'.1
      (by simp [c, lhsReindexedCaller, lhsExactCaller])]
    exact Finset.sum_congr rfl fun i _ => by
      simp [LHSTaggedWord.toTaggedVec, c, lhsReindexedCaller, lhsExactCaller,
        List.getD_eq_getElem?_getD, i.isLt]
  have hcB : ((dotMod q fg.vec.data c.bList : ℕ) : ZMod q) =
      ∑ i : Fin d, (fg.vec.toTaggedVec q d m).data i * (ys i - aVec i * β) := by
    rw [dotMod_cast_eq_sum (k := d) hq.ne' _ _ hval'.1
      (by simp [c, lhsReindexedCaller, lhsExactCaller])]
    exact Finset.sum_congr rfl fun i _ => by
      simp [LHSTaggedWord.toTaggedVec, c, lhsReindexedCaller, lhsExactCaller,
        List.getD_eq_getElem?_getD, i.isLt]
  constructor
  · change ((modOrder q (dotMod q fg.vec.data c.aList +
        dotMod q fg.vec.coeff (resolved.map LHSResolvedTag.coeffV)) : ℕ) : ZMod q) = _
    dsimp only [modOrder]
    rw [ite_eq_right hq.ne', ZMod.natCast_mod, Nat.cast_add, hcA, hrCoeff LHSResolvedTag.coeffV]
  · change ((modOrder q (dotMod q fg.vec.data c.bList +
        dotMod q fg.vec.coeff (resolved.map LHSResolvedTag.coeffG)) : ℕ) : ZMod q) = _
    dsimp only [modOrder]
    rw [ite_eq_right hq.ne', ZMod.natCast_mod, Nat.cast_add, hcB, hrCoeff LHSResolvedTag.coeffG]

private theorem lhsExtract_sim_verify (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc) {simHT : List LHSHashWordEntry}
    (hsim : simHT ∈ (lhsRealHTToSim P desc β stR.hashTable).support)
    (yMiss cs : Fin m → ZMod (P.G₀.order desc))
    (hforg : lhsIsForgery P desc d m
      (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)
      (lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss) stR.signedTable fg =
      true) :
    lhsVerifySim P (lhsReindexedCaller P n desc d α β ys aVec)
        ((lhsReindexedResolved P n desc d m α β ys aVec simHT fg.id cs yMiss).map
          LHSResolvedTag.elemWord) fg = true ∧
      ∃ σ, fg.vec.isValid d m = true ∧ P.decode₀ desc fg.signature = some σ ∧
        Verify (lhsParams P desc (fun i => ys i • P.G₀.generator desc)
            (lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss))
          (α • P.G₁.generator desc) fg.id (fg.vec.toTaggedVec (P.G₀.order desc) d m) σ := by
  let gs := fun i : Fin d => ys i • P.G₀.generator desc
  let H := lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss
  let resolved := lhsReindexedResolved P n desc d m α β ys aVec simHT fg.id cs yMiss
  have hrLen : resolved.length = m := by simp [resolved, lhsReindexedResolved]
  have hWords' : ∀ j : Fin m,
      ((resolved.map LHSResolvedTag.elemWord).getD j.val []) = P.G₀.encode desc (H fg.id j) :=
    fun j => by
      have hjm : j.val < resolved.length := hrLen.symm ▸ j.isLt
      simpa [resolved, List.getD_eq_getElem?_getD, hjm] using
        lhsExtract_resolved_hWords P n desc d m α β ys aVec stR hsim fg.id cs yMiss j
  have hvpTrue : lhsVerifyPred P desc d m (lhsUniformPK P desc d gs α) H fg = true := by
    have hforg' := hforg
    simp only [lhsIsForgery, Bool.and_eq_true] at hforg'
    exact hforg'.1.1
  have hvis : lhsVerifySim P (lhsReindexedCaller P n desc d α β ys aVec)
      (resolved.map LHSResolvedTag.elemWord) fg = true :=
    (lhsVerifySim_of_lhsVerifyPred P n desc d m α β ys aVec H fg.id
      (resolved.map LHSResolvedTag.elemWord) (by rw [List.length_map, hrLen]) hWords' fg rfl).trans
      hvpTrue
  obtain ⟨hval, σ, hdecσ, hVer⟩ :=
    (lhsVerifyPred_eq_true_iff P desc gs (α • P.G₁.generator desc) H fg).mp hvpTrue
  exact ⟨hvis, σ, hval, hdecσ, hVer⟩

private theorem lhsExtractType1_hashVec_eq (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc) {simHT : List LHSHashWordEntry}
    (fid : List Bool) (yMiss cs : Fin m → ZMod (P.G₀.order desc))
    (hExps : ∀ j : Fin m,
      ((((lhsReindexedResolved P n desc d m α β ys aVec simHT fid cs yMiss).getD
            j.val ⟨0, 0, []⟩).coeffV : ZMod (P.G₀.order desc)) * β +
        (((lhsReindexedResolved P n desc d m α β ys aVec simHT fid cs yMiss).getD
            j.val ⟨0, 0, []⟩).coeffG : ZMod (P.G₀.order desc))) • P.G₀.generator desc =
        lhsFillTagsMap P desc m stR.hashTable fid (List.range m) yMiss fid j) :
    hashVec (lhsParams P desc (fun i => ys i • P.G₀.generator desc)
        (lhsFillTagsMap P desc m stR.hashTable fid (List.range m) yMiss)) fid
        (fg.vec.toTaggedVec (P.G₀.order desc) d m) =
      ((∑ i : Fin d, (fg.vec.toTaggedVec (P.G₀.order desc) d m).data i * aVec i +
          ∑ j : Fin m, (fg.vec.toTaggedVec (P.G₀.order desc) d m).coeff j *
            (((lhsReindexedResolved P n desc d m α β ys aVec simHT fid cs yMiss).getD
              j.val ⟨0, 0, []⟩).coeffV : ZMod (P.G₀.order desc))) * β +
        (∑ i : Fin d, (fg.vec.toTaggedVec (P.G₀.order desc) d m).data i * (ys i - aVec i * β) +
          ∑ j : Fin m, (fg.vec.toTaggedVec (P.G₀.order desc) d m).coeff j *
            (((lhsReindexedResolved P n desc d m α β ys aVec simHT fid cs yMiss).getD
              j.val ⟨0, 0, []⟩).coeffG : ZMod (P.G₀.order desc)))) • P.G₀.generator desc := by
  let q := P.G₀.order desc
  let resolved := lhsReindexedResolved P n desc d m α β ys aVec simHT fid cs yMiss
  let tv := fg.vec.toTaggedVec q d m
  have h1 : ∀ i : Fin d, tv.data i • (ys i • P.G₀.generator desc) =
      (tv.data i * aVec i * β + tv.data i * (ys i - aVec i * β)) • P.G₀.generator desc :=
    fun i => by
      rw [smul_smul]
      congr 1
      ring
  have h2 : ∀ j : Fin m,
      tv.coeff j • lhsFillTagsMap P desc m stR.hashTable fid (List.range m) yMiss fid j =
      (tv.coeff j * ((resolved.getD j.val ⟨0, 0, []⟩).coeffV : ZMod q) * β +
        tv.coeff j * ((resolved.getD j.val ⟨0, 0, []⟩).coeffG : ZMod q)) •
        P.G₀.generator desc := fun j => by
    rw [← hExps j, smul_smul]
    congr 1
    ring
  dsimp only [lhsParams, hashVec]
  change ∑ i : Fin d, tv.data i • (ys i • P.G₀.generator desc) +
    ∑ j : Fin m, tv.coeff j •
      lhsFillTagsMap P desc m stR.hashTable fid (List.range m) yMiss fid j = _
  simp_rw [h1, h2, ← Finset.sum_smul, ← add_smul]
  congr 1
  simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  ring

private theorem decode₀_lhsExtractTail_eq (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    {α β : ZMod (P.G₀.order desc)} {A B : ℕ} {σDiff : P.G₀.Carrier desc}
    (hA : (A : ZMod (P.G₀.order desc)) ≠ 0)
    (hdiff : σDiff - (B : ZMod (P.G₀.order desc)) • (α • P.G₀.generator desc) =
      (A : ZMod (P.G₀.order desc)) • ((α * β) • P.G₀.generator desc)) :
    (P.decode₀ desc (P.elem₀OrZero desc (P.G₀.smul (desc, BinaryGcd.modInv A (P.G₀.order desc),
      P.G₀.add (desc, P.G₀.encode desc σDiff,
        lhsNegWord₀ P desc (P.G₀.smul (desc, B, P.elem₀OrZero desc
          (P.G₀.encode desc (α • P.G₀.generator desc))))))))).getD 0 =
      (α * β) • P.G₀.generator desc := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  rw [DecodablePairingGroupFamily.elem₀OrZero_encode, P.G₀.smul_encode, lhsNegWord₀_encode,
    P.G₀.add_encode, P.G₀.smul_encode, DecodablePairingGroupFamily.elem₀OrZero_encode,
    P.decode₀_encode, Option.getD_some, ← sub_eq_add_neg, hdiff]
  exact modInv_smul_cancel hA _

private theorem lhsExtractFromSim_reindexed (P : DecodablePairingGroupFamily) (tagDim : ℕ → ℕ)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ) (hm : tagDim n = m)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (stR : LHSRealState P desc) (simHT : List LHSHashWordEntry)
    (yMiss cs : Fin m → ZMod (P.G₀.order desc)) (hc : stR.collided = false)
    (hvis : lhsVerifySim P (lhsReindexedCaller P n desc d α β ys aVec)
      ((lhsReindexedResolved P n desc d m α β ys aVec simHT fg.id cs yMiss).map
        LHSResolvedTag.elemWord) fg = true) :
    lhsExtractFromSim P tagDim (lhsReindexedCaller P n desc d α β ys aVec)
        (fg, lhsSimStateOfReal P desc d m (fun i => ys i • P.G₀.generator desc) α stR simHT)
        (List.ofFn fun k => (cs k).val) (List.ofFn fun k => (yMiss k - cs k * β).val) =
      let c := lhsReindexedCaller P n desc d α β ys aVec
      let resolved := lhsReindexedResolved P n desc d m α β ys aVec simHT fg.id cs yMiss
      let hits := (stR.signedTable.map (lhsRealSignedEntryOf P desc d m
        (fun i => ys i • P.G₀.generator desc) α stR.hashTable)).filter
        fun e => decide (e.fid = fg.id)
      P.elem₀OrZero desc
        (if hits.isEmpty then lhsExtractType1 P c resolved fg
         else lhsExtractType2 P c (hits.headD ⟨[], [], []⟩) fg) := by
  let c := lhsReindexedCaller P n desc d α β ys aVec
  have hsec : c.secParam = n := rfl
  have hdesc : c.desc = desc := rfl
  have hres : ((List.range m).map fun j => lhsResolveTag P c simHT fg.id j
        (List.ofFn fun k => (cs k).val) (List.ofFn fun k => (yMiss k - cs k * β).val)) =
      lhsReindexedResolved P n desc d m α β ys aVec simHT fg.id cs yMiss := rfl
  change lhsExtractFromSim P tagDim c _ _ _ = _
  dsimp only [lhsExtractFromSim, lhsSimStateOfReal]
  rw [hsec, hm, hdesc, hres]
  simp only [c, hvis, hc, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]

/-- **Algebraic Type-1 extraction correctness:** when `fg.id` was never signed and the hidden
`v₀`-exponent combination `A₁` is nonzero modulo `q`, `lhsExtractFromSim` decodes to
`(α * β) • g₀`. -/
theorem decode₀_lhsExtractFromSim_type1 {P : DecodablePairingGroupFamily} (tagDim : ℕ → ℕ)
    {n : ℕ} {desc : P.G₀.Desc} {d m : ℕ} (hm : tagDim n = m)
    {α β : ZMod (P.G₀.order desc)} {ys aVec : Fin d → ZMod (P.G₀.order desc)}
    {fg : LHSWordForgery} {stR : LHSRealState P desc} {simHT : List LHSHashWordEntry}
    (hsim : simHT ∈ (lhsRealHTToSim P desc β stR.hashTable).support)
    (hc : stR.collided = false) (hinv : LHSRealInv P desc d m stR)
    {yMiss cs : Fin m → ZMod (P.G₀.order desc)}
    (hforg : lhsIsForgery P desc d m
      (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)
      (lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss) stR.signedTable fg =
      true)
    (hnone : (stR.signedTable.filter fun p => decide (p.1 = fg.id)).isEmpty = true)
    (hA₁ : (∑ i : Fin d, (fg.vec.toTaggedVec (P.G₀.order desc) d m).data i * aVec i +
        ∑ j : Fin m, (fg.vec.toTaggedVec (P.G₀.order desc) d m).coeff j *
          (((lhsReindexedResolved P n desc d m α β ys aVec simHT fg.id cs yMiss).getD
            j.val ⟨0, 0, []⟩).coeffV : ZMod (P.G₀.order desc))) ≠ 0) :
    (P.decode₀ desc (lhsExtractFromSim P tagDim (lhsReindexedCaller P n desc d α β ys aVec)
        (fg, lhsSimStateOfReal P desc d m (fun i => ys i • P.G₀.generator desc) α stR simHT)
        (List.ofFn fun k => (cs k).val)
        (List.ofFn fun k => (yMiss k - cs k * β).val))).getD 0 =
      (α * β) • P.G₀.generator desc := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  let q := P.G₀.order desc
  let c := lhsReindexedCaller P n desc d α β ys aVec
  let resolved := lhsReindexedResolved P n desc d m α β ys aVec simHT fg.id cs yMiss
  let tv := fg.vec.toTaggedVec q d m
  let gs := fun i : Fin d => ys i • P.G₀.generator desc
  let H := lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss
  -- Since `fg.id` is unsigned, all existing hash entries for `fg.id` came from `Hash` queries.
  have hExps := lhsExtract_resolved_exps P n desc d m α β ys aVec stR hsim fg.id cs yMiss
    (hinv.fromHash_of_not_signed hnone)
  obtain ⟨hvis, σ, hval, hdecσ, hVer⟩ :=
    lhsExtract_sim_verify P n desc d m α β ys aVec fg stR hsim yMiss cs hforg
  have hσEq : σ = α • hashVec (lhsParams P desc gs H) fg.id tv :=
    (eq_sign_of_verify (leftNondegenerate_lhsParams P desc)).mp hVer
  obtain ⟨hACast, hBCast⟩ := lhsExtractType1_dot_cast P n desc d m α β ys aVec fg hval
    resolved (by simp [resolved, lhsReindexedResolved])
  let A := modOrder q (dotMod q fg.vec.data c.aList +
    dotMod q fg.vec.coeff (resolved.map LHSResolvedTag.coeffV))
  let B := modOrder q (dotMod q fg.vec.data c.bList +
    dotMod q fg.vec.coeff (resolved.map LHSResolvedTag.coeffG))
  have hAne : A ≠ 0 := fun h0 => by
    dsimp only [A] at h0
    exact hA₁ (by rw [← hACast, h0, Nat.cast_zero])
  have hhv := lhsExtractType1_hashVec_eq P n desc d m α β ys aVec fg stR fg.id yMiss cs
    (fun j => (hExps j).1)
  have hencσ : P.G₀.encode desc σ = fg.signature := (P.encode_eq_of_decode₀_eq_some hdecσ).symm
  have hshEmpty : ((stR.signedTable.map (lhsRealSignedEntryOf P desc d m
      (fun i => ys i • P.G₀.generator desc) α stR.hashTable)).filter
        fun e => decide (e.fid = fg.id)).isEmpty = true := by
    rw [List.isEmpty_iff, List.filter_eq_nil_iff]
    rintro e he hd
    rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
    exact List.not_mem_nil (List.isEmpty_iff.mp hnone ▸ List.mem_filter.mpr ⟨hp, hd⟩)
  rw [lhsExtractFromSim_reindexed P tagDim n desc d m hm α β ys aVec fg stR simHT yMiss cs hc
    hvis]
  simp only [hshEmpty, ↓reduceIte]
  dsimp only [lhsExtractType1]
  have hcDesc : c.desc = desc := rfl
  have hcU₀ : c.u₀Word = P.G₀.encode desc (α • P.G₀.generator desc) := rfl
  rw [hcDesc, hcU₀, ite_eq_right hAne, ← hencσ, DecodablePairingGroupFamily.elem₀OrZero_encode]
  refine decode₀_lhsExtractTail_eq P desc (hACast ▸ hA₁) ?_
  rw [hσEq, hhv, smul_smul, hACast, hBCast, smul_smul, ← sub_smul, smul_smul]
  congr 1
  ring

private theorem lhsExtractType2_sigs_diff (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m : ℕ) (α : ZMod (P.G₀.order desc))
    (gs : Fin d → P.G₀.Carrier desc) (H : List Bool → Fin m → P.G₀.Carrier desc)
    (stR : LHSRealState P desc) (fg : LHSWordForgery) (hval : fg.vec.isValid d m = true)
    {σ : P.G₀.Carrier desc}
    (hVer : Verify (lhsParams P desc gs H) (α • P.G₁.generator desc) fg.id
      (fg.vec.toTaggedVec (P.G₀.order desc) d m) σ)
    (p : List Bool × List (List ℕ))
    (hhasTag : ∀ j < m, ∃ e ∈ stR.hashTable, e.fid = p.1 ∧ e.idx = j)
    (hpfid : p.1 = fg.id)
    (hH : ∀ j : Fin m, ∀ e, lhsLookupRealHash stR.hashTable p.1 j.val = some e → e.elem = H p.1 j) :
    wordLinearComb₀ P desc fg.vec.coeff
        (lhsRealSignedEntryOf P desc d m gs α stR.hashTable p).sigs =
      P.G₀.encode desc
        ((P.decode₀ desc (wordLinearComb₀ P desc fg.vec.coeff
          (lhsRealSignedEntryOf P desc d m gs α stR.hashTable p).sigs)).getD 0) ∧
    σ - (P.decode₀ desc (wordLinearComb₀ P desc fg.vec.coeff
        (lhsRealSignedEntryOf P desc d m gs α stR.hashTable p).sigs)).getD 0 =
      α • ∑ i : Fin d,
        ((fg.vec.toTaggedVec (P.G₀.order desc) d m).data i -
          ∑ j : Fin m, (fg.vec.toTaggedVec (P.G₀.order desc) d m).coeff j *
            toBasis (q := P.G₀.order desc) d m p.2 j i) • gs i := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  have hval' : fg.vec.data.length = d ∧ fg.vec.coeff.length = m := by
    simpa [LHSTaggedWord.isValid, Bool.and_eq_true, beq_iff_eq] using hval
  let q := P.G₀.order desc
  let tv := fg.vec.toTaggedVec q d m
  let se := lhsRealSignedEntryOf P desc d m gs α stR.hashTable p
  let σComb := (P.decode₀ desc (wordLinearComb₀ P desc fg.vec.coeff se.sigs)).getD 0
  have hseLen : se.sigs.length = m := by simp [se, lhsRealSignedEntryOf]
  have hencσC : wordLinearComb₀ P desc fg.vec.coeff se.sigs = P.G₀.encode desc σComb := by
    rw [wordLinearComb₀_eq P desc hval'.2 hseLen]
    congr 1
    simp [σComb, wordLinearComb₀_eq P desc hval'.2 hseLen, P.decode₀_encode]
  -- Each recorded basis signature verifies against `lhsParams P desc gs H`.
  have hsigs : ∀ j : Fin m,
      Verify (lhsParams P desc gs H) (α • P.G₁.generator desc) fg.id
        ⟨toBasis (q := q) d m p.2 j, Pi.single j 1⟩
        (α • (∑ i : Fin d, toBasis (q := q) d m p.2 j i • gs i + H fg.id j)) := fun j => by
    have hsigEq : α • (∑ i : Fin d, toBasis (q := q) d m p.2 j i • gs i + H fg.id j) =
        sign (lhsParams P desc gs H) α fg.id ⟨toBasis (q := q) d m p.2 j, Pi.single j 1⟩ := by
      simp only [sign, lhsParams, hashVec]
      congr 2
      rw [Finset.sum_eq_single j (fun j' _ hj' => by simp [hj'])
        (fun hj => absurd (Finset.mem_univ j) hj)]
      simp
    exact hsigEq ▸ verify_sign (lhsParams P desc gs H) α fg.id _
  have hσComb : σComb = combine tv.coeff
      (fun j => α • (∑ i : Fin d, toBasis (q := q) d m p.2 j i • gs i + H fg.id j)) := by
    simp only [σComb]
    rw [wordLinearComb₀_eq P desc hval'.2 hseLen, P.decode₀_encode,
      Option.getD_some]
    exact Finset.sum_congr rfl fun j _ => by
      rw [lhsRealSignedEntryOf_sigs P desc d m gs α stR.hashTable p hhasTag H hH j,
        hpfid, P.decode₀_encode, Option.getD_some]
      rfl
  refine ⟨hencσC, ?_⟩
  change σ - σComb = _
  rw [hσComb]
  exact extract_tag_diff_of_forgery (leftNondegenerate_lhsParams P desc) hVer hsigs

private theorem lhsExtractType2_hits_head (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (d m : ℕ) (α : ZMod (P.G₀.order desc))
    (gs : Fin d → P.G₀.Carrier desc) (fg : LHSWordForgery) (stR : LHSRealState P desc)
    (hnd : (stR.signedTable.map Prod.fst).Nodup)
    (p : List Bool × List (List ℕ)) (hp : p ∈ stR.signedTable) (hpfid : p.1 = fg.id) :
    ((stR.signedTable.map (lhsRealSignedEntryOf P desc d m gs α stR.hashTable)).filter
        fun e => decide (e.fid = fg.id)).isEmpty = false ∧
      ((stR.signedTable.map (lhsRealSignedEntryOf P desc d m gs α stR.hashTable)).filter
        fun e => decide (e.fid = fg.id)).headD ⟨[], [], []⟩ =
        lhsRealSignedEntryOf P desc d m gs α stR.hashTable p := by
  let hits := (stR.signedTable.map (lhsRealSignedEntryOf P desc d m gs α stR.hashTable)).filter
    fun e => decide (e.fid = fg.id)
  have hseMem : lhsRealSignedEntryOf P desc d m gs α stR.hashTable p ∈ hits :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p, hp, rfl⟩, by simp [lhsRealSignedEntryOf, hpfid]⟩
  change hits.isEmpty = false ∧ hits.headD ⟨[], [], []⟩ = _
  cases hh : hits with
  | nil => exact absurd (hh ▸ hseMem) List.not_mem_nil
  | cons a as =>
    refine ⟨rfl, ?_⟩
    rcases List.mem_filter.mp (hh ▸ List.mem_cons_self : a ∈ hits) with ⟨hm1, hf1⟩
    rcases List.mem_map.mp hm1 with ⟨p', hp', heq⟩
    have hpf1 : p'.1 = p.1 :=
      (congrArg LHSSignedWordEntry.fid heq).trans ((decide_eq_true_eq.mp hf1).trans hpfid.symm)
    rw [List.nodup_iff_injective_getElem] at hnd
    rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
    rcases List.mem_iff_getElem.mp hp' with ⟨k', hk', rfl⟩
    have hkval : k' = k := congrArg Fin.val
      (hnd (a₁ := ⟨k', by simpa using hk'⟩) (a₂ := ⟨k, by simpa using hk⟩) (by simp [hpf1]))
    subst hkval
    exact heq.symm

private theorem lhsExtractType2_dot_cast (P : DecodablePairingGroupFamily)
    (n : ℕ) (desc : P.G₀.Desc) (d m : ℕ)
    (α β : ZMod (P.G₀.order desc)) (ys aVec : Fin d → ZMod (P.G₀.order desc))
    (fg : LHSWordForgery) (hval : fg.vec.isValid d m = true)
    (p : List Bool × List (List ℕ)) (hbas : isValidBasis d m p.2 = true) :
    ((dotMod (P.G₀.order desc)
        (vecSubMod (P.G₀.order desc) fg.vec.data
          (wordVecLinComb (P.G₀.order desc) d fg.vec.coeff p.2))
        (lhsReindexedCaller P n desc d α β ys aVec).aList : ℕ) : ZMod (P.G₀.order desc)) =
      ∑ i : Fin d,
        ((fg.vec.toTaggedVec (P.G₀.order desc) d m).data i -
          ∑ j : Fin m, (fg.vec.toTaggedVec (P.G₀.order desc) d m).coeff j *
            toBasis (q := P.G₀.order desc) d m p.2 j i) * aVec i ∧
    ((dotMod (P.G₀.order desc)
        (vecSubMod (P.G₀.order desc) fg.vec.data
          (wordVecLinComb (P.G₀.order desc) d fg.vec.coeff p.2))
        (lhsReindexedCaller P n desc d α β ys aVec).bList : ℕ) : ZMod (P.G₀.order desc)) =
      ∑ i : Fin d,
        ((fg.vec.toTaggedVec (P.G₀.order desc) d m).data i -
          ∑ j : Fin m, (fg.vec.toTaggedVec (P.G₀.order desc) d m).coeff j *
            toBasis (q := P.G₀.order desc) d m p.2 j i) * (ys i - aVec i * β) := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  have hq : 0 < P.G₀.order desc := (P.G₀.prime_order desc).pos
  have hval' : fg.vec.data.length = d ∧ fg.vec.coeff.length = m := by
    simpa [LHSTaggedWord.isValid, Bool.and_eq_true, beq_iff_eq] using hval
  have hbasValid : p.2.length = m ∧ ∀ row ∈ p.2, row.length = d := by
    simpa [isValidBasis, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] using hbas
  let q := P.G₀.order desc
  let Δs := vecSubMod q fg.vec.data (wordVecLinComb q d fg.vec.coeff p.2)
  have hcombLen : (wordVecLinComb q d fg.vec.coeff p.2).length = d :=
    length_wordVecLinComb q fg.vec.coeff hbasValid.2
  have hΔCast : ∀ i : Fin d, ((Δs.getD i.val 0 : ℕ) : ZMod q) =
      (fg.vec.toTaggedVec q d m).data i -
        ∑ j : Fin m, (fg.vec.toTaggedVec q d m).coeff j * toBasis (q := q) d m p.2 j i :=
    fun i => by
      rw [vecSubMod_getD_cast hq.ne' (hval'.1.symm ▸ i.isLt) (hcombLen.symm ▸ i.isLt),
        natCast_getD_wordVecLinComb hq.ne' p.2 hval'.2 hbasValid.1 hbasValid.2 i.isLt]
      rfl
  constructor <;>
  · rw [dotMod_cast_eq_sum (k := d) hq.ne' Δs _ (by simp [Δs, vecSubMod, hval'.1, hcombLen])
      (by simp [lhsReindexedCaller, lhsExactCaller])]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hΔCast i]
      simp [q, lhsReindexedCaller, lhsExactCaller, List.getD_eq_getElem?_getD, i.isLt]

/-- **Algebraic Type-2 extraction correctness:** when `fg.id` matches a signed record `p` and the
hidden `v₀`-exponent combination `A₂` is nonzero modulo `q`, `lhsExtractFromSim` decodes to
`(α * β) • g₀`. -/
theorem decode₀_lhsExtractFromSim_type2 (P : DecodablePairingGroupFamily) (tagDim : ℕ → ℕ)
    (n : ℕ) (desc : P.G₀.Desc) {d m : ℕ} (hm : tagDim n = m)
    {α β : ZMod (P.G₀.order desc)} (ys : Fin d → ZMod (P.G₀.order desc))
    {aVec : Fin d → ZMod (P.G₀.order desc)}
    {fg : LHSWordForgery} {stR : LHSRealState P desc} {simHT : List LHSHashWordEntry}
    (hsim : simHT ∈ (lhsRealHTToSim P desc β stR.hashTable).support)
    (hc : stR.collided = false) (hinv : LHSRealInv P desc d m stR)
    {yMiss : Fin m → ZMod (P.G₀.order desc)} (cs : Fin m → ZMod (P.G₀.order desc))
    {p : List Bool × List (List ℕ)} (hp : p ∈ stR.signedTable) (hpfid : p.1 = fg.id)
    (hforg : lhsIsForgery P desc d m
      (lhsUniformPK P desc d (fun i => ys i • P.G₀.generator desc) α)
      (lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss) stR.signedTable fg =
      true)
    (hA₂ : (∑ i : Fin d,
        ((fg.vec.toTaggedVec (P.G₀.order desc) d m).data i -
          ∑ j : Fin m, (fg.vec.toTaggedVec (P.G₀.order desc) d m).coeff j *
            toBasis (q := P.G₀.order desc) d m p.2 j i) * aVec i) ≠ 0) :
    (P.decode₀ desc (lhsExtractFromSim P tagDim (lhsReindexedCaller P n desc d α β ys aVec)
        (fg, lhsSimStateOfReal P desc d m (fun i => ys i • P.G₀.generator desc) α stR simHT)
        (List.ofFn fun k => (cs k).val)
        (List.ofFn fun k => (yMiss k - cs k * β).val))).getD 0 =
      (α * β) • P.G₀.generator desc := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  let q := P.G₀.order desc
  let c := lhsReindexedCaller P n desc d α β ys aVec
  let gs := fun i : Fin d => ys i • P.G₀.generator desc
  let H := lhsFillTagsMap P desc m stR.hashTable fg.id (List.range m) yMiss
  obtain ⟨hvis, σ, hval, hdecσ, hVer⟩ :=
    lhsExtract_sim_verify P n desc d m α β ys aVec fg stR hsim yMiss cs hforg
  have hglen : c.gensEnc.length = d := by simp [c, lhsReindexedCaller_gensEnc]
  obtain ⟨hne, huniq⟩ := lhsExtractType2_hits_head P desc d m α gs fg stR hinv.signedNodup
    p hp hpfid
  have hseInv := hinv.signedSpec p hp
  -- Subtract the combined honest basis signatures to cancel `H(fg.id, ·)` and isolate `Δs`.
  let Δs := vecSubMod q fg.vec.data (wordVecLinComb q d fg.vec.coeff p.2)
  obtain ⟨hencσC, hdiff⟩ := lhsExtractType2_sigs_diff P desc d m α gs H stR fg hval hVer p
    (fun j hj => match hseInv.hasTag j hj with | ⟨e, he, h1, h2, _⟩ => ⟨e, he, h1, h2⟩)
    hpfid fun j e hlu => by simp [H, lhsFillTagsMap, ← hpfid, hlu]
  obtain ⟨hACast, hBCast⟩ := lhsExtractType2_dot_cast P n desc d m α β ys aVec fg hval p
    hseInv.validBasis
  have hAne : dotMod q Δs c.aList ≠ 0 := fun h0 =>
    hA₂ (by rw [← hACast, h0, Nat.cast_zero])
  have hencσ : P.G₀.encode desc σ = fg.signature := (P.encode_eq_of_decode₀_eq_some hdecσ).symm
  rw [lhsExtractFromSim_reindexed P tagDim n desc d m hm α β ys aVec fg stR simHT yMiss cs hc
    hvis]
  dsimp only [gs] at hne huniq
  simp only [hne, Bool.false_eq_true, ↓reduceIte, huniq]
  dsimp only [lhsExtractType2]
  have hseBasis : (lhsRealSignedEntryOf P desc d m gs α stR.hashTable p).basis = p.2 := rfl
  have hcDesc : c.desc = desc := rfl
  have hcU₀ : c.u₀Word = P.G₀.encode desc (α • P.G₀.generator desc) := rfl
  rw [hseBasis, hcDesc, hcU₀, hglen, ite_eq_right hAne, ← hencσ,
    DecodablePairingGroupFamily.elem₀OrZero_encode, hencσC, lhsNegWord₀_encode, P.G₀.add_encode,
    ← sub_eq_add_neg]
  refine decode₀_lhsExtractTail_eq P desc (hACast ▸ hA₂) ?_
  rw [hdiff, hACast, hBCast]
  have hgs : ∀ (w : ZMod q) (i : Fin d), w • gs i =
      (w * aVec i * β + w * (ys i - aVec i * β)) • P.G₀.generator desc := fun w i => by
    simp only [gs, smul_smul]
    congr 1
    ring
  simp_rw [hgs, ← Finset.sum_smul]
  rw [smul_smul, smul_smul, smul_smul, ← sub_smul]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end Cslib.Crypto.LinearHomomorphicSig
