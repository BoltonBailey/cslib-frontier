/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimInv

/-!
# Share-Parity and Sacrificing-Error Identities for `authGMWProtocol`

Derives the global share-parity and sacrificing-check soundness identities from `Inv` as an
intermediate layer of the `authGMWProtocol` statistical UC simulation (without asserting per-step
couplings or UC realization): non-pivot and ready-wire share agreement (`Inv.np_mhShare`,
`Inv.np_pairShare`, `Inv.ready_pairShare_eq`), the real wire-share vector `realReadyVec` and
`parityOn_realReadyVec`, the multiplicative-error identity `Inv.sacDeltaZ_eq_parity`, and the
pivot's simulated sacrifice-check share identity `Inv.pivotSacVVal_eq_real`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.realReadyVec`: real-world wire-share vector on a ready wire.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.parityOn_realReadyVec`: parity of `realReadyVec` equals
  `(sF.wires w).getD false`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.Inv.sacDeltaZ_eq_parity`: `sacDeltaZ` equals the global
  multiplicative error of the real shares on an un-finalized AND wire.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.Inv.pivotSacVVal_eq_real`: the pivot's real sacrificing
  check share equals `pivotSacVVal`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSim

section Sound

variable {n κ c : ℕ} {C : Finset (Fin n)} {hH : (Finset.univ \ C).Nonempty}
  {s : AuthGMWSimState n} {sF : AuthGMWState n}

/-- `realMulShare0` plus peer's `pairMulShare` equals the product of the real input bits on any
computed `ab`/`ba`/`sacAY`/`sacYA` session of `{h₀, k}`. -/
private theorem realMulShare0_xor_peer (s : AuthGMWSimState n) (sF : AuthGMWState n)
    (ω : Coins n κ c)
    {k : Fin n} (hne : pivot C hH ≠ k) {w : ℕ} {mid : AuthGMWMulId} (hm : mid.inBounds κ)
    (hni : mid ≠ .input) (hnp : ∀ r, mid ≠ .pad r) {sp : MulSpec}
    (hreq : ((s.hm (findPair (pivot C hH) k hne)).mulSlots (mpGMWMulId κ w mid)).req
      (pairRoleOf (pivot C hH) k) = some sp)
    (hsh : ((s.hm (findPair (pivot C hH) k hne)).mulSlots (mpGMWMulId κ w mid)).shares.isSome =
      true) :
    let h₀ := pivot C hH
    let r0 := pairRoleOf h₀ k
    let id0 := if r0 = 0 then sp.idA else sp.idB
    let idk := if r0 = 0 then sp.idB else sp.idA
    (realMulShare0 κ c C h₀ s sF ω hne (mpGMWMulId κ w mid) ^^
        pairMulShare s.hm k h₀ hne.symm (mpGMWMulId κ w mid)) =
      (realMulInputBit0 κ c h₀ s sF ω id0 &&
        (pairBit s.hm k h₀ hne.symm idk).getD false) := by
  let h₀ := pivot C hH
  obtain ⟨uv, huv⟩ := Option.isSome_iff_exists.mp hsh
  have hpk : pairMulShare s.hm k h₀ hne.symm (mpGMWMulId κ w mid) =
      roleShare (1 - pairRoleOf h₀ k) uv := by
    rw [pairMulShare_eq_of_shares hne.symm (by rwa [findPair_comm hne]),
      pairRoleOf_comm hne]
  have hpb : ∀ id,
      ((s.hm (findPair (pivot C hH) k hne)).hcomAnd.hcom.bank
        (1 - pairRoleOf (pivot C hH) k)).bits id =
      pairBit s.hm k (pivot C hH) hne.symm id := fun id => by
    simp only [pairBit, pairBank, findPair_comm hne, pairRoleOf_comm hne]
  have hp0 : realMulShare0 κ c C h₀ s sF ω hne (mpGMWMulId κ w mid) =
      (roleShare (1 - pairRoleOf h₀ k) uv ^^
        (realMulInputBit0 κ c h₀ s sF ω
            (if pairRoleOf h₀ k = 0 then sp.idA else sp.idB) &&
          (pairBit s.hm k h₀ hne.symm
            (if pairRoleOf h₀ k = 0 then sp.idB else sp.idA)).getD false)) := by
    dsimp only [realMulShare0, realEdgeMulShare0, h₀]
    rw [huv]
    dsimp only [realMulShares]
    rw [decodeMulId_encode hm, hreq, edgeParty_findPair_other hne]
    simp only [hpb]
    by_cases hkC : k ∈ C
    · simp [hkC]
    · simp only [hkC, not_false_eq_true, ↓reduceIte]
      cases mid with
      | input => exact absurd rfl hni
      | pad r => exact absurd rfl (hnp r)
      | ab | ba | sacAY _ | sacYA _ => simp
  dsimp only
  rw [hp0, hpk]
  cases roleShare (1 - pairRoleOf h₀ k) uv <;>
    cases (realMulInputBit0 κ c h₀ s sF ω _ && (pairBit s.hm k h₀ hne.symm _).getD false) <;> rfl

/-- Single-session cross-term product identity on an edge `{i, j}` with honest `i`. -/
private theorem single_mul_pair_eq (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {w : ℕ} {mid : AuthGMWMulId} {sp : MulSpec} {uv : Bool × Bool}
    {idA idB : ℕ} {fA fB : Fin n → Bool} {i j : Fin n}
    (hi : i ∉ C) (hne : i ≠ j)
    (hm : mid.inBounds κ) (hni : mid ≠ .input) (hnp : ∀ r, mid ≠ .pad r)
    (hr : ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w mid)).req
      (pairRoleOf i j) = some sp)
    (huv : ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w mid)).shares = some uv)
    (hA : sp.idA = idA) (hB : sp.idB = idB)
    (hfA0 : realMulInputBit0 κ c (pivot C hH) s sF ω idA = fA (pivot C hH))
    (hfB0 : realMulInputBit0 κ c (pivot C hH) s sF ω idB = fB (pivot C hH))
    (hfAP : ∀ k h (hkh : k ≠ h), k ≠ pivot C hH → (k ∉ C ∨ h ∉ C) →
      pairBit s.hm k h hkh idA = some (fA k))
    (hfBP : ∀ k h (hkh : k ≠ h), k ≠ pivot C hH → (k ∉ C ∨ h ∉ C) →
      pairBit s.hm k h hkh idB = some (fB k)) :
    let h₀ := pivot C hH
    ((if ha : i = h₀ then realMulShare0 κ c C h₀ s sF ω (ha ▸ hne) (mpGMWMulId κ w mid)
        else pairMulShare s.hm i j hne (mpGMWMulId κ w mid)) ^^
      (if hb : j = h₀ then realMulShare0 κ c C h₀ s sF ω (hb ▸ hne.symm) (mpGMWMulId κ w mid)
        else pairMulShare s.hm j i hne.symm (mpGMWMulId κ w mid))) =
      (if pairRoleOf i j = 0 then fA i && fB j else fB i && fA j) := by
  dsimp only
  obtain ⟨sp', a, b, hq0, hq1, ha, hb, hxor⟩ := hI.hm.sharesSound _ _ uv huv
  have hqr : ∀ r, ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w mid)).req r = some sp' := by
    intro r
    fin_cases r
    exacts [hq0, hq1]
  have hspeq : sp' = sp := Option.some.inj ((hqr _).symm.trans hr)
  subst hspeq
  by_cases hi0 : i = pivot C hH
  · subst hi0
    rw [dite_eq_left rfl, dite_eq_right hne.symm,
      realMulShare0_xor_peer s sF ω hne hm hni hnp hr (Option.isSome_iff_exists.mpr ⟨uv, huv⟩)]
    by_cases hr0 : pairRoleOf (pivot C hH) j = 0
    · simp [hr0, hA, hB, hfA0, hfBP j _ hne.symm hne.symm (.inr hi)]
    · simp [hr0, hA, hB, hfB0, hfAP j _ hne.symm hne.symm (.inr hi)]
  · by_cases hj0 : j = pivot C hH
    · subst hj0
      rw [dite_eq_right hi0, dite_eq_left rfl, Bool.xor_comm]
      have hrj : ((s.hm (findPair (pivot C hH) i hne.symm)).mulSlots (mpGMWMulId κ w mid)).req
          (pairRoleOf (pivot C hH) i) = some sp' := by
        rw [findPair_comm hne]
        exact hqr _
      rw [realMulShare0_xor_peer s sF ω hne.symm hm hni hnp hrj
        (Option.isSome_iff_exists.mpr ⟨uv, by rwa [findPair_comm hne]⟩)]
      have hrc : pairRoleOf (pivot C hH) i = 1 - pairRoleOf i (pivot C hH) := pairRoleOf_comm hne
      by_cases hri : pairRoleOf i (pivot C hH) = 0
      · simp [hrc, hri, hA, hB, hfB0, hfAP i _ hne hi0 (.inl hi), Bool.and_comm]
      · have hri1 : pairRoleOf i (pivot C hH) = 1 := by omega
        simp [hrc, hri1, hA, hB, hfA0, hfBP i _ hne hi0 (.inl hi), Bool.and_comm]
    · rw [dite_eq_right hi0, dite_eq_right hj0,
        pairMulShare_eq_of_shares hne huv,
        pairMulShare_eq_of_shares hne.symm (by rwa [findPair_comm hne]),
        pairRoleOf_comm hne]
      have hx := hxor <| by
        simp only [edgeParty_zero, edgeParty_one, pair0, pair1, pairAt_findPair hne, orderedPair]
        split_ifs <;> exact ⟨by assumption, by assumption⟩
      rw [hA] at ha
      rw [hB] at hb
      have hpj : ∀ id, ((s.hm (findPair i j hne)).hcomAnd.hcom.bank
          (1 - pairRoleOf i j)).bits id = pairBit s.hm j i hne.symm id := fun id => by
        simp only [pairBit, pairBank, findPair_comm hne, pairRoleOf_comm hne]
      by_cases hri : pairRoleOf i j = 0
      · have hai : a = fA i := Option.some.inj (ha.symm.trans
          ((show _ = pairBit s.hm i j hne idA by simp [pairBit, pairBank, hri]).trans
            (hfAP i j hne hi0 (.inl hi))))
        have hbj : b = fB j := Option.some.inj (hb.symm.trans
          ((show _ = pairBit s.hm j i hne.symm idB by simpa [hri] using hpj idB).trans
            (hfBP j i hne.symm hj0 (.inr hi))))
        simpa [hri, roleShare, hai, hbj] using hx
      · have hri1 : pairRoleOf i j = 1 := by omega
        have haj : a = fA j := Option.some.inj (ha.symm.trans
          ((show _ = pairBit s.hm j i hne.symm idA by simpa [hri1] using hpj idA).trans
            (hfAP j i hne.symm hj0 (.inr hi))))
        have hbi : b = fB i := Option.some.inj (hb.symm.trans
          ((show _ = pairBit s.hm i j hne idB by simp [pairBit, pairBank, hri1]).trans
            (hfBP i j hne hi0 (.inl hi))))
        simp only [hri1, roleShare, one_ne_zero, ↓reduceIte, sub_self]
        rw [Bool.xor_comm, hx, haj, hbi, Bool.and_comm]

/-- Shared cross-term product identity for `(ab, ba)` and `(sacAY t, sacYA t)` on any edge `{i, j}`
with honest `i`. -/
private theorem cross_pair_eq (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {w : ℕ} {mid1 mid2 : AuthGMWMulId} (hm1 : mid1.inBounds κ) (hm2 : mid2.inBounds κ)
    (hni1 : mid1 ≠ .input) (hnp1 : ∀ r, mid1 ≠ .pad r)
    (hni2 : mid2 ≠ .input) (hnp2 : ∀ r, mid2 ≠ .pad r)
    {idX idY : ℕ} {x y : Fin n → Bool}
    (hx0 : realMulInputBit0 κ c (pivot C hH) s sF ω idX = x (pivot C hH))
    (hy0 : realMulInputBit0 κ c (pivot C hH) s sF ω idY = y (pivot C hH))
    (hxP : ∀ k h (hne : k ≠ h), k ≠ pivot C hH → (k ∉ C ∨ h ∉ C) →
      pairBit s.hm k h hne idX = some (x k))
    (hyP : ∀ k h (hne : k ≠ h), k ≠ pivot C hH → (k ∉ C ∨ h ∉ C) →
      pairBit s.hm k h hne idY = some (y k))
    {i j : Fin n} (hi : i ∉ C) (hne : i ≠ j)
    (hdel1 : ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w mid1)).delivered
      (pairRoleOf i j) = true)
    (hdel2 : ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w mid2)).delivered
      (pairRoleOf i j) = true)
    (hsp1 : ∃ sp, ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w mid1)).req
      (pairRoleOf i j) = some sp ∧ sp.idA = idX ∧ sp.idB = idY)
    (hsp2 : ∃ sp, ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w mid2)).req
      (pairRoleOf i j) = some sp ∧ sp.idA = idY ∧ sp.idB = idX) :
    let h₀ := pivot C hH
    let shOf := fun (a b : Fin n) (hab : a ≠ b) (m : ℕ) =>
      if ha : a = h₀ then realMulShare0 κ c C h₀ s sF ω (ha ▸ hab) m
      else pairMulShare s.hm a b hab m
    ((shOf i j hne (mpGMWMulId κ w mid1) ^^ shOf i j hne (mpGMWMulId κ w mid2)) ^^
      (shOf j i hne.symm (mpGMWMulId κ w mid1) ^^ shOf j i hne.symm (mpGMWMulId κ w mid2))) =
      ((x i && y j) ^^ (y i && x j)) := by
  obtain ⟨sp1, hr1, h1A, h1B⟩ := hsp1
  obtain ⟨sp2, hr2, h2A, h2B⟩ := hsp2
  obtain ⟨_, uv1, _, huv1, _⟩ := hI.hm.delivSound _ _ _ hdel1
  obtain ⟨_, uv2, _, huv2, _⟩ := hI.hm.delivSound _ _ _ hdel2
  have e1 := single_mul_pair_eq hI ω hi hne hm1 hni1 hnp1 hr1 huv1 h1A h1B hx0 hy0 hxP hyP
  have e2 := single_mul_pair_eq hI ω hi hne hm2 hni2 hnp2 hr2 huv2 h2A h2B hy0 hx0 hyP hxP
  dsimp only at e1 e2 ⊢
  have hre : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := fun a b c d => by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  rw [hre, e1, e2]
  by_cases hr0 : pairRoleOf i j = 0 <;> simp [hr0, Bool.xor_comm]

/-- Non-pivot honest party's `fMultiHCom` bit at `sl` equals `honMHVal` once `honMHOcc` holds. -/
private theorem Inv.np_mhSlot (hI : Inv κ c C hH s sF) {k : Fin n} (hk : k ∉ C)
    (hk0 : k ≠ pivot C hH) (w : ℕ) (sl : AuthGMWMultiSlot n) (hb : sl.inBounds κ)
    (hocc : honMHOcc k (s.st.party k) w sl = true) :
    (s.mh.bank k).bits (mpGMWMultiSlot n κ w sl) = some (honMHVal k (s.st.party k) w sl) :=
  hI.np.mhVal k hk hk0 w sl hb (by rwa [hI.occ.mhOcc k hk w sl hb])

/-- Non-pivot honest party's `fMultiHCom` `.share` bit equals `p.share w` when `shareCommitted`. -/
theorem Inv.np_mhShare (hI : Inv κ c C hH s sF) {k : Fin n} (hk : k ∉ C) (hk0 : k ≠ pivot C hH)
    {w : ℕ} (hsc : (s.st.party k).shareCommitted w = true) :
    (s.mh.bank k).bits (mpGMWMultiSlot n κ w .share) = some ((s.st.party k).share w) :=
  hI.np_mhSlot hk hk0 w .share trivial hsc

/-- Non-pivot honest party's pairwise `.share` bit equals `p.share w` when `shareCommitted`. -/
theorem Inv.np_pairShare (hI : Inv κ c C hH s sF) {k j : Fin n} (hk : k ∉ C) (hk0 : k ≠ pivot C hH)
    (hne : k ≠ j) {w : ℕ} (hsc : (s.st.party k).shareCommitted w = true) :
    pairBit s.hm k j hne (mpGMWPairSlot κ w .share) = some ((s.st.party k).share w) := by
  have he : edgeParty (findPair k j hne) (pairRoleOf k j) = k := edgeParty_findPair_self hne
  refine hI.np.pairVal _ _ (he.symm ▸ hk) (he.symm ▸ hk0) w .share trivial _ (by simp [he,
    honPairDirectVal]) ?_
  rw [hI.occ.pairOcc _ _ (he.symm ▸ hk) w .share trivial, he]
  exact hsc

/-- On a ready wire, any non-pivot `k`'s pairwise `.share` bit facing `h` (when `k ∉ C ∨ h ∉ C`)
equals `mhBit s.mh k (share u)`. -/
theorem Inv.ready_pairShare_eq (hI : Inv κ c C hH s sF) {u : ℕ}
    (hru : (s.st.party (pivot C hH)).ready u = true)
    {k h : Fin n} (hne : k ≠ h) (hk0 : k ≠ pivot C hH) (hkh : k ∉ C ∨ h ∉ C) :
    pairBit s.hm k h hne (mpGMWPairSlot κ u .share) =
      some (mhBit s.mh k (mpGMWMultiSlot n κ u .share)) := by
  by_cases hk : k ∈ C
  · have hh : h ∉ C := hkh.resolve_left (not_not.mpr hk)
    obtain ⟨b, hm, hp⟩ := hI.ss.readySync u hru k hk h hh hne
    simp [mhBit, hm, hp]
  · have hsc := (hI.pwf k hk).readyShareCom u ((hI.ready_iff_pivot hk u).trans hru)
    simp [mhBit, hI.np_mhShare hk hk0 hsc, hI.np_pairShare hk hk0 hne hsc]

/-- Real-world wire-share vector (using `realReadyShare0` on `h₀` and `mhBit` on `k ≠ h₀`). -/
@[expose] def realReadyVec (κ : ℕ) (h₀ : Fin n) (s : AuthGMWSimState n) (sF : AuthGMWState n)
    (w : ℕ) (k : Fin n) : Bool :=
  if k = h₀ then realReadyShare0 κ h₀ s sF w
  else mhBit s.mh k (mpGMWMultiSlot n κ w .share)

/-- Parity of `realReadyVec` equals `(sF.wires w).getD false`. -/
theorem parityOn_realReadyVec (κ : ℕ) (h₀ : Fin n) (s : AuthGMWSimState n) (sF : AuthGMWState n)
    (w : ℕ) : parityOn Finset.univ (realReadyVec κ h₀ s sF w) = (sF.wires w).getD false := by
  rw [parityOn_eq_xor_erase (Finset.mem_univ h₀)]
  have hp : parityOn (Finset.univ.erase h₀) (realReadyVec κ h₀ s sF w) =
      xorPeers h₀ fun k => mhBit s.mh k (mpGMWMultiSlot n κ w .share) := by
    rw [xorPeers_eq_parityOn]
    exact parityOn_congr fun k hk => by simp [realReadyVec, (Finset.mem_erase.mp hk).1]
  rw [hp]
  simp only [realReadyVec, ↓reduceIte, realReadyShare0]
  cases (sF.wires w).getD false <;>
    cases xorPeers h₀ (fun k => mhBit s.mh k (mpGMWMultiSlot n κ w .share)) <;> rfl

/-- Simulated share of `a` facing `b`: `realMulShare0` at the pivot `h₀`, else `pairMulShare`. -/
private def simShare (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n) (s : AuthGMWSimState n)
    (sF : AuthGMWState n) (ω : Coins n κ c) (a b : Fin n) (hab : a ≠ b) (m : ℕ) : Bool :=
  if ha : a = h₀ then realMulShare0 κ c C h₀ s sF ω (ha ▸ hab) m else pairMulShare s.hm a b hab m

/-- Simulated cross share of `a` facing `b` over the multiplication-session pair `(m1, m2)`. -/
private def simCross (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n) (s : AuthGMWSimState n)
    (sF : AuthGMWState n) (ω : Coins n κ c) (m1 m2 : ℕ) (a b : Fin n) : Bool :=
  if hab : a ≠ b then simShare κ c C h₀ s sF ω a b hab m1 ^^ simShare κ c C h₀ s sF ω a b hab m2
  else false

/-- `corruptMulDelta_eq_parity` instantiated with the simulated cross shares `simCross`. -/
private theorem corruptMulDelta_eq_parity_sim (ω : Coins n κ c) {m1 m2 : ℕ}
    {xS yS zS x y z : Fin n → Bool}
    (hxC : ∀ k ∈ C, k ≠ pivot C hH → xS k = x k) (hyC : ∀ k ∈ C, k ≠ pivot C hH → yS k = y k)
    (hzC : ∀ k ∈ C, k ≠ pivot C hH → zS k = z k)
    (hpair : ∀ i j, i ∉ C → i ≠ j →
      (simCross κ c C (pivot C hH) s sF ω m1 m2 i j ^^
        simCross κ c C (pivot C hH) s sF ω m1 m2 j i) = ((x i && y j) ^^ (y i && x j)))
    (hHon : ∀ h ∉ C,
      z h = ((x h && y h) ^^ xorPeers h (simCross κ c C (pivot C hH) s sF ω m1 m2 h))) :
    corruptMulDelta C xS yS zS s.hm m1 m2 =
      (parityOn Finset.univ z ^^ (parityOn Finset.univ x && parityOn Finset.univ y)) := by
  have hk0 : ∀ k ∈ C, k ≠ pivot C hH := fun k hk he => pivot_notMem hH (he ▸ hk)
  refine corruptMulDelta_eq_parity C _ _ _ _ _ _ s.hm _ _ _ (fun k hk => hxC k hk (hk0 k hk))
    (fun k hk => hyC k hk (hk0 k hk)) (fun k hk => hzC k hk (hk0 k hk)) hHon
    (fun i j hi _ hij => hpair i j hi (ne_of_lt hij)) (fun h k hh hk hne => ?_)
  simpa only [simCross, simShare, dite_eq_left hne.symm, dite_eq_left hne,
    dite_eq_right (hk0 k hk)] using hpair h k hh hne.symm

/-- Honest `i`'s request on its `{i, j}` multiplication session `mid` is `honMulReq`. -/
private theorem Inv.req_findPair (hI : Inv κ c C hH s sF) {i j : Fin n} (hi : i ∉ C)
    (hne : i ≠ j) (w : ℕ) (mid : AuthGMWMulId) (hm : mid.inBounds κ) :
    ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w mid)).req (pairRoleOf i j) =
      honMulReq κ i j (pairRoleOf i j) (s.st.party i) w mid := by
  have hei : edgeParty (findPair i j hne) (pairRoleOf i j) = i := edgeParty_findPair_self hne
  rw [hI.occ.mulReq _ _ (hei.symm ▸ hi) w mid hm, hei, edgeParty_findPair_other hne]

/-- On a round `(w, t)` where every honest party committed its sacrifice coin, any non-pivot `k`'s
pairwise `.sacMask t` bit facing `h` (when `k ∉ C ∨ h ∉ C`) equals `mhBit s.mh k (sacMask t)`. -/
private theorem Inv.sacMask_pairBit_eq (hI : Inv κ c C hH s sF) {w t : ℕ} (ht : t < κ + 1)
    (hallCC : ∀ h ∉ C, (s.st.party h).sacCoinCommitted (w, t) = true)
    {k h : Fin n} (hkh : k ≠ h) (hk0 : k ≠ pivot C hH) (hor : k ∉ C ∨ h ∉ C) :
    pairBit s.hm k h hkh (mpGMWPairSlot κ w (.sacMask t)) =
      some (mhBit s.mh k (mpGMWMultiSlot n κ w (.sacMask t))) := by
  by_cases hk : k ∈ C
  · have hh : h ∉ C := hor.resolve_left (not_not.mpr hk)
    obtain ⟨b, hm, hp⟩ := (hI.ss.sacCoinComInv h hh w t (hallCC h hh) k hk).2.2.2 hkh
    simp [mhBit, hm, hp]
  · have hss := (hI.pwf k hk).sacProdWF w t ((hI.pwf k hk).sacCoinComWF w t (hallCC k hk)).2
    have he : edgeParty (findPair k h hkh) (pairRoleOf k h) = k := edgeParty_findPair_self hkh
    have hp : pairBit s.hm k h hkh (mpGMWPairSlot κ w (.sacMask t)) =
        some ((s.st.party k).sacMask (w, t)) := by
      refine hI.np.pairVal _ _ (he.symm ▸ hk) (he.symm ▸ hk0) w (.sacMask t) ht _
        (by simp [he, honPairDirectVal]) ?_
      rw [hI.occ.pairOcc _ _ (he.symm ▸ hk) w (.sacMask t) ht, he]
      exact hss
    simp [mhBit, hp, honMHVal, hI.np_mhSlot hk hk0 w (.sacMask t) ht hss]

/-- `sacDeltaZ` equals the global multiplicative error of the real shares on an un-finalized AND
wire `w` once every honest party has `shareCommitted w = true`. -/
theorem Inv.sacDeltaZ_eq_parity (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {w w₁ w₂ : ℕ} (hnr : (s.st.party (pivot C hH)).ready w = false)
    (hwc0 : (s.st.party (pivot C hH)).wireCmd w = some (.gate (.and w₁ w₂)))
    (hallSC : ∀ h ∉ C, (s.st.party h).shareCommitted w = true) :
    let h₀ := pivot C hH
    let z : Fin n → Bool := fun k =>
      if k = h₀ then realShare0 κ c C h₀ s sF ω w
      else mhBit s.mh k (mpGMWMultiSlot n κ w .share)
    sacDeltaZ κ C s.mh s.hm w w₁ w₂ =
      (parityOn Finset.univ z ^^
        (parityOn Finset.univ (realReadyVec κ h₀ s sF w₁) &&
          parityOn Finset.univ (realReadyVec κ h₀ s sF w₂))) := by
  let h₀ := pivot C hH
  have hh0 : h₀ ∉ C := pivot_notMem hH
  have hst0 := hI.pwf0.shareComStarted w (hallSC h₀ hh0)
  have hr1 := hI.pwf0.startedDeps w _ hst0 hwc0 w₁ (by simp [AuthGMWWireOp.deps])
  have hr2 := hI.pwf0.startedDeps w _ hst0 hwc0 w₂ (by simp [AuthGMWWireOp.deps])
  let hCr := simCross κ c C h₀ s sF ω (mpGMWMulId κ w .ab) (mpGMWMulId κ w .ba)
  have hpair : ∀ i j (hi : i ∉ C) (hne : i ≠ j),
      (hCr i j ^^ hCr j i) =
        ((realReadyVec κ h₀ s sF w₁ i && realReadyVec κ h₀ s sF w₂ j) ^^
          (realReadyVec κ h₀ s sF w₂ i && realReadyVec κ h₀ s sF w₁ j)) := by
    intro i j hi hne
    obtain ⟨hsti, hwci⟩ := hI.and_cmd_agree hh0 hi (hallSC h₀ hh0) hwc0
    obtain ⟨hd1, hd2⟩ := hI.occ.andDeliv i hi w w₁ w₂ (hallSC i hi) hwci j hne
    simp only [hCr, simCross, dite_eq_left hne, dite_eq_left hne.symm]
    refine cross_pair_eq hI ω (mid1 := .ab) (mid2 := .ba)
      (idX := mpGMWPairSlot κ w₁ .share) (idY := mpGMWPairSlot κ w₂ .share)
      (x := realReadyVec κ (pivot C hH) s sF w₁) (y := realReadyVec κ (pivot C hH) s sF w₂)
      trivial trivial (by simp) (fun _ => by simp) (by simp) (fun _ => by simp)
      (by simp [realMulInputBit0, decodePairSlot_encode (sl := .share) trivial, realReadyVec])
      (by simp [realMulInputBit0, decodePairSlot_encode (sl := .share) trivial, realReadyVec])
      (fun k h hkh hk0 hor => by simp [realReadyVec, hk0, hI.ready_pairShare_eq hr1 hkh hk0 hor])
      (fun k h hkh hk0 hor => by simp [realReadyVec, hk0, hI.ready_pairShare_eq hr2 hkh hk0 hor])
      hi hne hd1 hd2 ⟨mpGMWSpecAB κ w w₁ w₂, ?_, rfl, rfl⟩ ⟨mpGMWSpecBA κ w w₁ w₂, ?_, rfl, rfl⟩
    · simp [hI.req_findPair hi hne w .ab trivial, honMulReq, hsti, hwci]
    · simp [hI.req_findPair hi hne w .ba trivial, honMulReq, hsti, hwci]
  dsimp only
  refine corruptMulDelta_eq_parity_sim ω (fun k _ hk0 => by simp [realReadyVec, hk0])
    (fun k _ hk0 => by simp [realReadyVec, hk0]) (fun k _ hk0 => by simp [hk0]) hpair
    (fun h hh => ?_)
  by_cases h0 : h = pivot C hH
  · subst h0
    simp only [↓reduceIte, realShare0, hnr, Bool.false_eq_true, hallSC _ (pivot_notMem hH), hwc0,
      realLocAnd0, hst0, realReadyVec]
    congr 1
    refine xorPeers_congr fun j hj => ?_
    simp [realCross0, hallSC _ (pivot_notMem hH), hwc0, hj.symm, simCross, simShare]
  · have hwc := (hI.and_cmd_agree hh0 hh (hallSC h₀ hh0) hwc0).2
    have hsc1 := (hI.pwf h hh).readyShareCom w₁ ((hI.ready_iff_pivot hh w₁).trans hr1)
    have hsc2 := (hI.pwf h hh).readyShareCom w₂ ((hI.ready_iff_pivot hh w₂).trans hr2)
    simp only [h0, ↓reduceIte, realReadyVec, mhBit, hI.np_mhShare hh h0 (hallSC h hh),
      hI.np_mhShare hh h0 hsc1, hI.np_mhShare hh h0 hsc2, Option.getD_some]
    rw [hI.np.andShare h hh h0 w w₁ w₂ (hallSC h hh) hwc]
    exact congrArg _ (xorPeers_congr fun j hj => by simp [simCross, simShare, hj.symm, h0])

/-- `sacDeltaC` equals the global multiplicative error of the real sacrifice-product shares on a
pivot-opened round `(w, t)`. -/
private theorem Inv.sacDeltaC_eq_parity (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {w w₁ w₂ t : ℕ} (ho : (s.st.party (pivot C hH)).sacCoinOpened (w, t) = true)
    (hwc0 : (s.st.party (pivot C hH)).wireCmd w = some (.gate (.and w₁ w₂))) :
    let h₀ := pivot C hH
    let a : Fin n → Bool := fun k =>
      if k = h₀ then realSacMask0 κ c h₀ s sF ω w t
      else mhBit s.mh k (mpGMWMultiSlot n κ w (.sacMask t))
    let cp : Fin n → Bool := fun k =>
      if k = h₀ then realSacProd0 κ c C h₀ s sF ω w t
      else mhBit s.mh k (mpGMWMultiSlot n κ w (.sacProd t))
    sacDeltaC κ C s.mh s.hm w w₂ t =
      (parityOn Finset.univ cp ^^
        (parityOn Finset.univ a && parityOn Finset.univ (realReadyVec κ h₀ s sF w₂))) := by
  intro h₀ a cp
  have hh0 : h₀ ∉ C := pivot_notMem hH
  obtain ⟨_, hallCC⟩ := hI.sacRoundLocked_of_opened ho
  obtain ⟨hsc0, hsp0⟩ := hI.pwf0.sacCoinComWF w t (hallCC h₀ hh0)
  obtain ⟨hst0, ht, _⟩ := hI.pwf0.sacStartedWF w t (hI.pwf0.sacProdWF w t hsp0)
  have hr2 := hI.pwf0.startedDeps w _ hst0 hwc0 w₂ (by simp [AuthGMWWireOp.deps])
  refine corruptMulDelta_eq_parity_sim (hH := hH) (sF := sF) ω (fun _ _ hk0 => by simp [a, h₀, hk0])
    (fun _ _ hk0 => by simp [realReadyVec, h₀, hk0]) (fun _ _ hk0 => by simp [cp, h₀, hk0])
    (fun i j hi hne => ?_) (fun h hh => ?_)
  · have hspi := ((hI.pwf i hi).sacCoinComWF w t (hallCC i hi)).2
    have hssi := (hI.pwf i hi).sacProdWF w t hspi
    have hwci := (hI.and_cmd_agree hh0 hi hsc0 hwc0).2
    obtain ⟨hd1, hd2⟩ := hI.occ.sacProdDeliv i hi w t hspi j hne
    simp only [simCross, dite_eq_left hne, dite_eq_left hne.symm]
    refine cross_pair_eq hI ω (mid1 := .sacAY t) (mid2 := .sacYA t)
      (idX := mpGMWPairSlot κ w (.sacMask t)) (idY := mpGMWPairSlot κ w₂ .share)
      (x := a) (y := realReadyVec κ (pivot C hH) s sF w₂)
      ht ht (by simp) (fun _ => by simp) (by simp) (fun _ => by simp)
      (by simp [a, h₀, realMulInputBit0, decodePairSlot_encode (sl := .sacMask t) ht])
      (by simp [realMulInputBit0, decodePairSlot_encode (sl := .share) trivial, realReadyVec])
      (fun k h hkh hk0 hor => by simp [a, h₀, hk0, hI.sacMask_pairBit_eq ht hallCC hkh hk0 hor])
      (fun k h hkh hk0 hor => by simp [realReadyVec, hk0, hI.ready_pairShare_eq hr2 hkh hk0 hor])
      hi hne hd1 hd2 ⟨mpGMWSpecSacAY κ w w₂ t, ?_, rfl, rfl⟩ ⟨mpGMWSpecSacYA κ w w₂ t, ?_, rfl, rfl⟩
    · simp [hI.req_findPair hi hne w (.sacAY t) ht, honMulReq, hssi, hwci]
    · simp [hI.req_findPair hi hne w (.sacYA t) ht, honMulReq, hssi, hwci]
  · by_cases h0 : h = pivot C hH
    · subst h0
      simp only [a, cp, h₀, ↓reduceIte, realSacProd0, hsp0, hwc0, realReadyVec]
      exact congrArg _ (xorPeers_congr fun j hj => by simp [simCross, simShare, hj.symm])
    · have hsph := ((hI.pwf h hh).sacCoinComWF w t (hallCC h hh)).2
      have hwc := (hI.and_cmd_agree hh0 hh hsc0 hwc0).2
      have hsc2 := (hI.pwf h hh).readyShareCom w₂ ((hI.ready_iff_pivot hh w₂).trans hr2)
      simp only [a, cp, h₀, h0, ↓reduceIte, realReadyVec, mhBit, hI.np_mhShare hh h0 hsc2,
        honMHVal, hI.np_mhSlot hh h0 w (.sacMask t) ht ((hI.pwf h hh).sacProdWF w t hsph),
        hI.np_mhSlot hh h0 w (.sacProd t) ht hsph, Option.getD_some]
      rw [hI.np.sacProdEq h hh h0 w w₁ w₂ t hsph hwc]
      exact congrArg _ (xorPeers_congr fun j hj => by simp [simCross, simShare, hj.symm, h0])

/-- Once the pivot has opened `d` on an un-finalized AND wire's sacrifice round `(w, t)`, its real
`v_{t, h₀}` check share equals `pivotSacVVal`. -/
theorem Inv.pivotSacVVal_eq_real (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {w w₁ w₂ t : ℕ} (hnr : (s.st.party (pivot C hH)).ready w = false)
    (hdO : (s.st.party (pivot C hH)).sacDOpened (w, t) = true)
    (hwc0 : (s.st.party (pivot C hH)).wireCmd w = some (.gate (.and w₁ w₂))) :
    let h₀ := pivot C hH
    let e := (s.st.party h₀).sacCoinVal (w, t)
    let d := s.pivotSacD (w, t) ^^
      xorPeers h₀ fun k => xorBits (s.mh.bank k).bits (mpGMWSacDIds n κ w w₁ t e)
    (realSacProd0 κ c C h₀ s sF ω w t ^^ (e && realShare0 κ c C h₀ s sF ω w) ^^
        (d && realReadyShare0 κ h₀ s sF w₂)) =
      pivotSacVVal κ C h₀ s.mh s.hm w w₁ w₂ t e d := by
  intro h₀ e d
  have ho := hI.pwf0.sacDOpenWF w t hdO
  obtain ⟨_, hallCC⟩ := hI.sacRoundLocked_of_opened ho
  have hallSC : ∀ h ∉ C, (s.st.party h).shareCommitted w = true := fun h hh =>
    ((hI.pwf h hh).sacCoinComWF w t (hallCC h hh)).1
  let x := realReadyVec κ h₀ s sF w₁
  let y := realReadyVec κ h₀ s sF w₂
  let z : Fin n → Bool := fun k =>
    if k = h₀ then realShare0 κ c C h₀ s sF ω w else mhBit s.mh k (mpGMWMultiSlot n κ w .share)
  let a : Fin n → Bool := fun k =>
    if k = h₀ then realSacMask0 κ c h₀ s sF ω w t
    else mhBit s.mh k (mpGMWMultiSlot n κ w (.sacMask t))
  let cp : Fin n → Bool := fun k =>
    if k = h₀ then realSacProd0 κ c C h₀ s sF ω w t
    else mhBit s.mh k (mpGMWMultiSlot n κ w (.sacProd t))
  have hdEq : d = parityOn Finset.univ (fun k => a k ^^ (e && x k)) := by
    rw [parityOn_eq_xor_erase (Finset.mem_univ h₀)]
    have h0 : (a h₀ ^^ (e && x h₀)) = s.pivotSacD (w, t) := by
      simp only [a, x, e, h₀, realReadyVec, ↓reduceIte, realSacMask0, hdO, hwc0]
      cases s.pivotSacD (w, t) <;>
        cases ((s.st.party (pivot C hH)).sacCoinVal (w, t) &&
          realReadyShare0 κ (pivot C hH) s sF w₁) <;> rfl
    have hp : parityOn (Finset.univ.erase h₀) (fun k => a k ^^ (e && x k)) =
        xorPeers h₀ fun k => xorBits (s.mh.bank k).bits (mpGMWSacDIds n κ w w₁ t e) := by
      rw [xorPeers_eq_parityOn]
      refine parityOn_congr fun k hk => by
        cases e <;> simp [a, x, realReadyVec, (Finset.mem_erase.mp hk).1, mpGMWSacDIds, xorBits,
          mhBit]
    rw [h0, hp]
  have hsac := parityOn_sacrifice_eq x y z a cp e
  dsimp only at hsac
  rw [← hdEq, ← hI.sacDeltaZ_eq_parity ω hnr hwc0 hallSC,
    ← hI.sacDeltaC_eq_parity ω ho hwc0,
    parityOn_eq_xor_erase (Finset.mem_univ h₀)] at hsac
  have hvp : parityOn (Finset.univ.erase h₀) (fun k => cp k ^^ (e && z k) ^^ (d && y k)) =
      xorPeers h₀ fun k => xorBits (s.mh.bank k).bits (mpGMWSacVIds n κ w w₂ t e d) := by
    rw [xorPeers_eq_parityOn]
    exact parityOn_congr fun k hk => by
      cases e <;> cases d <;>
        simp [cp, z, y, realReadyVec, (Finset.mem_erase.mp hk).1, mpGMWSacVIds, xorBits, mhBit]
  rw [hvp] at hsac
  simp only [cp, z, y, realReadyVec, ↓reduceIte] at hsac
  set v0 := realSacProd0 κ c C h₀ s sF ω w t ^^ (e && realShare0 κ c C h₀ s sF ω w) ^^
    (d && realReadyShare0 κ h₀ s sF w₂)
  set pv := xorPeers h₀ fun k => xorBits (s.mh.bank k).bits (mpGMWSacVIds n κ w w₂ t e d)
  change v0 = (pv ^^ sacDeltaC κ C s.mh s.hm w w₂ t ^^ (e && sacDeltaZ κ C s.mh s.hm w w₁ w₂))
  rw [Bool.xor_assoc pv, ← hsac]
  cases v0 <;> cases pv <;> rfl

/-- On a delivered multiplication session with an honest endpoint `r`, both banks hold the
corresponding component of `shares` at `mpGMWPairSlot κ w (mulIdOutSlot mid)`. -/
theorem Inv.deliv_outBit (hI : Inv κ c C hH s sF) {e : Fin (pairCount n)} {r : Fin 2}
    (hr : edgeParty e r ∉ C) {w : ℕ} {mid : AuthGMWMulId} (hm : mid.inBounds κ)
    (hd : ((s.hm e).mulSlots (mpGMWMulId κ w mid)).delivered r = true) :
    ∃ sp uv, ((s.hm e).mulSlots (mpGMWMulId κ w mid)).req r = some sp ∧
      ((s.hm e).mulSlots (mpGMWMulId κ w mid)).shares = some uv ∧
      ∀ r' : Fin 2, ((s.hm e).hcomAnd.hcom.bank r').bits (mpGMWPairSlot κ w (mulIdOutSlot mid)) =
        some (roleShare r' uv) := by
  obtain ⟨sp0, uv, hq0, huv, hb0, hb1⟩ := hI.hm.delivSound e _ r hd
  obtain ⟨sp1, _, _, hq0', hq1', _, _, _⟩ := hI.hm.sharesSound e _ uv huv
  have hsp : sp1 = sp0 := Option.some.inj (hq0'.symm.trans hq0)
  subst hsp
  have hqr : ((s.hm e).mulSlots (mpGMWMulId κ w mid)).req r = some sp1 := by
    fin_cases r
    · exact hq0'
    · exact hq1'
  have hhon := hqr
  rw [hI.occ.mulReq e r hr w mid hm] at hhon
  obtain ⟨hU, hV⟩ := honMulReq_outSlot hhon
  refine ⟨sp1, uv, hqr, huv, fun r' => ?_⟩
  fin_cases r'
  · exact hU ▸ hb0
  · simpa only [hV, roleShare, Fin.mk_one, one_ne_zero, ↓reduceIte] using hb1

/-- On a `0 × 0` multiplication session between an honest non-pivot `i` and any non-pivot `j`,
both parties' simulated shares are equal. -/
theorem Inv.zero_mul_eq_of_ne_pivot (hI : Inv κ c C hH s sF) {i j : Fin n}
    (hi : i ∉ C) (hi0 : i ≠ pivot C hH) (hj0 : j ≠ pivot C hH) (hne : i ≠ j)
    {mId : ℕ} {sp : MulSpec} {uv : Bool × Bool}
    (hA : sp.idA = mpGMWPairZero) (hB : sp.idB = mpGMWPairZero)
    (hreq : ((s.hm (findPair i j hne)).mulSlots mId).req (pairRoleOf i j) = some sp)
    (huv : ((s.hm (findPair i j hne)).mulSlots mId).shares = some uv) :
    pairMulShare s.hm i j hne mId = pairMulShare s.hm j i hne.symm mId := by
  obtain ⟨sp', a, b, hq0, hq1, ha, hb, hxor⟩ := hI.hm.sharesSound _ _ uv huv
  have hqr : ((s.hm (findPair i j hne)).mulSlots mId).req (pairRoleOf i j) = some sp' := by
    cases pairRoleOf i j using Fin.cases with
    | zero => exact hq0
    | succ r =>
      fin_cases r
      exact hq1
  have hsp : sp' = sp := Option.some.inj (hqr.symm.trans hreq)
  subst hsp
  rw [hA] at ha
  rw [hB] at hb
  have he0 : edgeParty (findPair i j hne) 0 ≠ pivot C hH ∧
      edgeParty (findPair i j hne) 1 ≠ pivot C hH := by
    have hat := pairAt_findPair hne
    simp only [edgeParty_zero, edgeParty_one, pair0, pair1, hat, orderedPair]
    split_ifs <;> exact ⟨by assumption, by assumption⟩
  have hriC : edgeParty (findPair i j hne) (pairRoleOf i j) ∉ C := by
    rwa [edgeParty_findPair_self hne]
  have hzero : ∀ (r : Fin 2) (v : Bool),
      edgeParty (findPair i j hne) r ∉ C →
      ((s.hm (findPair i j hne)).hcomAnd.hcom.bank r).bits mpGMWPairZero = some v →
      v = false := fun r v hrC hv => by
    have hzc : (s.st.party (edgeParty (findPair i j hne) r)).zeroCommitted = true := by
      rw [← hI.occ.pairZeroOcc _ r hrC, hv]
      rfl
    exact Option.some.inj (hv.symm.trans (hI.np.pairZeroVal _ r hrC hzc))
  have hab : (a && b) = false := by
    by_cases hr0 : pairRoleOf i j = 0
    · rw [hr0] at hriC
      simp [hzero 0 a hriC ha]
    · have hr1 : pairRoleOf i j = 1 := by omega
      rw [hr1] at hriC
      simp [hzero 1 b hriC hb]
  have hx := hxor he0
  rw [hab] at hx
  have huvEq : uv.1 = uv.2 := by simpa using hx
  rw [pairMulShare_eq_of_shares hne huv,
    pairMulShare_eq_of_shares hne.symm (by rwa [findPair_comm hne])]
  simp [roleShare, huvEq]

/-- On a `0 × 0` multiplication session incident to `h₀` outside the shifted both-honest `.input`
and `.pad 1` cases, `realMulShare0` equals the peer's simulated `pairMulShare`. -/
theorem realMulShare0_zero_eq (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c)
    {k : Fin n} (hne : h₀ ≠ k) {w : ℕ} {mid : AuthGMWMulId} (hm : mid.inBounds κ)
    {sp : MulSpec} {uv : Bool × Bool}
    (hA : sp.idA = mpGMWPairZero) (hB : sp.idB = mpGMWPairZero)
    (hreq : ((s.hm (findPair h₀ k hne)).mulSlots (mpGMWMulId κ w mid)).req
      (pairRoleOf h₀ k) = some sp)
    (huv : ((s.hm (findPair h₀ k hne)).mulSlots (mpGMWMulId κ w mid)).shares = some uv)
    (hok : k ∈ C ∨ (mid ≠ .input ∧ mid ≠ .pad 1)) :
    realMulShare0 κ c C h₀ s sF ω hne (mpGMWMulId κ w mid) =
      pairMulShare s.hm k h₀ hne.symm (mpGMWMulId κ w mid) := by
  have hpk : pairMulShare s.hm k h₀ hne.symm (mpGMWMulId κ w mid) =
      roleShare (1 - pairRoleOf h₀ k) uv := by
    rw [pairMulShare_eq_of_shares hne.symm (by rwa [findPair_comm hne]), pairRoleOf_comm hne]
  have hz : realMulInputBit0 κ c h₀ s sF ω mpGMWPairZero = false := rfl
  dsimp only [realMulShare0, realEdgeMulShare0]
  rw [huv]
  dsimp only [realMulShares]
  rw [decodeMulId_encode hm, hreq, edgeParty_findPair_other hne, hpk]
  have hid0 : (if pairRoleOf h₀ k = 0 then sp.idA else sp.idB) = mpGMWPairZero := by
    split_ifs <;> assumption
  rcases hok with hkC | ⟨hni, hnp⟩
  · simp [hkC, hid0, hz]
  · by_cases hkC : k ∈ C
    · simp [hkC, hid0, hz]
    · simp only [hkC, not_false_eq_true, ↓reduceIte]
      cases mid with
      | input => exact absurd rfl hni
      | pad r =>
        have hr1 : r ≠ 1 := fun h => hnp (by rw [h])
        simp [hr1, hid0, hz]
      | ab | ba | sacAY _ | sacYA _ => simp [hid0, hz]

/-- Read a committed bit of an honest endpoint `r` inside `mkRealHMEdge`. -/
theorem mkRealHM_hon_bit (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) (ω : Coins n κ c)
    {e : Fin (pairCount n)} {r : Fin 2} (hr : edgeParty e r ∉ C) {id : ℕ} {b : Bool}
    (hb : ((s.hm e).hcomAnd.hcom.bank r).bits id = some b) :
    ((mkRealHMEdge κ c C h₀ s sF ω e).hcomAnd.hcom.bank r).bits id =
      some (if edgeParty e r = h₀ then realPairBit0 κ c C h₀ s sF ω e r id
        else if edgeParty e (1 - r) = h₀ then realPeerPairBit κ c h₀ s sF ω (edgeParty e r) id b
        else b) := by
  dsimp only [mkRealHMEdge, liftEdge]
  cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) h₀ with
  | none =>
    have h1 : edgeParty e r ≠ h₀ := fun h => by
      have := pairIndex_edgeParty e r
      rw [h, hpi] at this
      cases this
    have h2 : edgeParty e (1 - r) ≠ h₀ := fun h => by
      have := pairIndex_edgeParty e (1 - r)
      rw [h, hpi] at this
      cases this
    simp [hb, h1, h2]
  | some r0 =>
    have hr0 : edgeParty e r0 = h₀ := pairEmb_of_pairIndex_eq_some hpi
    by_cases hrr : r = r0
    · subst hrr
      simp [hb, hr0]
    · have hro : 1 - r0 = r := by fin_cases r <;> fin_cases r0 <;> simp_all
      have hro' : 1 - r = r0 := by fin_cases r <;> fin_cases r0 <;> simp_all
      have h1 : edgeParty e r ≠ h₀ := fun h => hrr (edgeParty_inj e (h.trans hr0.symm))
      simp [hrr, hro, hro', hr0, hr, h1, hb]

/-- Committed pairwise `.share` bit of an honest party `i` inside `mkRealHMEdge`. -/
theorem Inv.mkRealHM_share_bit (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    {i : Fin n} (hi : i ∉ C) {e : Fin (pairCount n)} {r : Fin 2} (hri : edgeParty e r = i)
    {w : ℕ} (hsc : (s.st.party i).shareCommitted w = true) :
    ((mkRealHMEdge κ c C (pivot C hH) s sF ω e).hcomAnd.hcom.bank r).bits
        (mpGMWPairSlot κ w .share) =
      some (if i = pivot C hH then realShare0 κ c C (pivot C hH) s sF ω w
        else (s.st.party i).share w) := by
  have hsome : (((s.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w .share)).isSome = true := by
    rw [hI.occ.pairOcc e r (hri.symm ▸ hi) w .share trivial, hri]
    exact hsc
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hsome
  rw [mkRealHM_hon_bit κ c C (pivot C hH) s sF ω (hri.symm ▸ hi) hb, hri]
  by_cases hi0 : i = pivot C hH
  · simp [hi0, realPairBit0, decodePairSlot_encode (sl := .share) trivial]
  · have hbv : b = (s.st.party i).share w :=
      Option.some.inj (hb.symm.trans (hI.np.pairVal e r (hri.symm ▸ hi) (hri.symm ▸ hi0)
        w .share trivial _ (by simp [hri, honPairDirectVal]) hsome))
    simp [hi0, hbv, realPeerPairBit, decodePairSlot_encode (sl := .share) trivial]

end Sound

end Cslib.Crypto.Protocols.UC.AuthGMWSim

end
