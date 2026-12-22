/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWHonestSteps

/-!
# Frame Lemmas, Peer-Update Helpers, and Cross-Multiplication Runner for `authGMW3HonestEnv`

Provides the shared symmetry, parity, slot-distinctness, subroutine-update, six-multiplication,
and invariant-frame lemmas used by the honest three-party completeness proof of
`authGMWProtocol 3 cap` (`AuthGMWHonestInput.lean`, `AuthGMWHonestSac.lean`,
`AuthGMWHonest.lean`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.xor3`, `crossOf`: three-party XOR and cross-term share accessors.
* `Cslib.Crypto.Protocols.UC.updPeers`, `updAll3`, `hmMulDone`: compact pairwise-session updaters.
* `Cslib.Crypto.Protocols.UC.CrossMulPost`, `SyncFresh`, `WireFrame`, `AndChecks`, `SacInv`,
  `PartyOnlyWire`, `PartyOnlySac`: reusable phase invariants and frame predicates.

## Main results

* `Cslib.Crypto.Protocols.UC.xor3_sacrifice_zero`: three-party specialization
  of `parityOn_sacrifice_eq`.
* `Cslib.Crypto.Protocols.UC.AuthGMWRunsUnit.foldlM_range_lt`: bounded range-induction rule.
* `Cslib.Crypto.Protocols.UC.runs_crossMul6_bind`: CPS runner for the six pairwise cross-term
  multiplications shared by the AND gate and each sacrifice round.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

/-! ### Three-party edge/role symmetry and parity algebra -/

/-- `edge3` is symmetric. -/
theorem edge3_comm (i j : Fin 3) : edge3 i j = edge3 j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The two peers of any `i : Fin 3` are distinct. -/
theorem peerA3_ne_peerB3 (i : Fin 3) : peerA3 i ≠ peerB3 i := by
  fin_cases i <;> decide

/-- Every party distinct from `i : Fin 3` is `peerA3 i` or `peerB3 i`. -/
theorem eq_peerA3_or_peerB3 {i j : Fin 3} (h : i ≠ j) : j = peerA3 i ∨ j = peerB3 i := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide

/-- The two edges incident to `i : Fin 3` are distinct. -/
theorem edge3_peerA3_ne_peerB3 (i : Fin 3) : edge3 i (peerA3 i) ≠ edge3 i (peerB3 i) := by
  fin_cases i <;> decide

/-- Swapping two distinct parties yields a distinct pairwise role. -/
theorem pairRoleOf_ne_swap {i j : Fin 3} (h : i ≠ j) : pairRoleOf j i ≠ pairRoleOf i j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | decide

private theorem edge3_cases (e : Fin (pairCount 3)) :
    e = authGMWE01 ∨ e = authGMWE02 ∨ e = authGMWE12 := by
  fin_cases e <;> decide

private theorem edge3_pair0_pair1 (e : Fin (pairCount 3)) : edge3 (pair0 e) (pair1 e) = e := by
  fin_cases e <;> decide

private theorem pairRoleOf_pair0_pair1 (e : Fin (pairCount 3)) :
    pairRoleOf (pair0 e) (pair1 e) = 0 := by
  fin_cases e <;> decide

private theorem pairRoleOf_pair1_pair0 (e : Fin (pairCount 3)) :
    pairRoleOf (pair1 e) (pair0 e) = 1 := by
  fin_cases e <;> decide

private theorem pair0_edge3_of_lt {i j : Fin 3} (h : i < j) : pair0 (edge3 i j) = i := by
  fin_cases i <;> fin_cases j <;> first | decide | exact absurd h (by decide)

private theorem pair1_edge3_of_lt {i j : Fin 3} (h : i < j) : pair1 (edge3 i j) = j := by
  fin_cases i <;> fin_cases j <;> first | decide | exact absurd h (by decide)

private theorem pairRoleOf_of_lt {i j : Fin 3} (h : i < j) : pairRoleOf i j = 0 := by
  simp [pairRoleOf, h]

private theorem pairRoleOf_of_gt {i j : Fin 3} (h : j < i) : pairRoleOf i j = 1 := by
  have hnl : ¬ i < j := not_lt.mpr (le_of_lt h)
  simp [pairRoleOf, hnl]

/-- Prove a property of all `(edge, role)` pairs by proving it for all distinct `(i, j)`. -/
theorem forall_edge_role_of_peers {P : Fin (pairCount 3) → Fin 2 → Prop}
    (h : ∀ i j : Fin 3, i ≠ j → P (edge3 i j) (pairRoleOf i j))
    (e : Fin (pairCount 3)) (r : Fin 2) : P e r := by
  fin_cases r
  · have h0 := h (pair0 e) (pair1 e) (pair0_ne_pair1 e)
    rwa [edge3_pair0_pair1, pairRoleOf_pair0_pair1] at h0
  · have h1 := h (pair1 e) (pair0 e) (pair0_ne_pair1 e).symm
    rwa [edge3_comm, edge3_pair0_pair1, pairRoleOf_pair1_pair0] at h1

/-- Every `i : Fin 3` lies in `{2, 1, 0}`. -/
theorem fin3_mem_210 (i : Fin 3) : i ∈ ({2, 1, 0} : Finset (Fin 3)) := by
  fin_cases i <;> decide

/-- XOR of a three-party Boolean vector. -/
@[expose] def xor3 (f : Fin 3 → Bool) : Bool := f 0 ^^ f 1 ^^ f 2

private theorem parityOn_fin3 (f : Fin 3 → Bool) : parityOn Finset.univ f = xor3 f := by
  rw [parityOn_eq_sum, Fin.sum_univ_three]
  rfl

/-- XORing party `i`'s bit with both peers' bits equals `xor3 f` for every `i : Fin 3`. -/
theorem xor_self_peers3 (i : Fin 3) (f : Fin 3 → Bool) :
    (f i ^^ (f (peerA3 i) ^^ f (peerB3 i))) = xor3 f := by
  unfold xor3
  match i with
  | 0 => exact (Bool.xor_assoc (f 0) (f 1) (f 2)).symm
  | 1 =>
    dsimp only [peerA3, peerB3]
    rw [← Bool.xor_assoc, Bool.xor_comm (f 1) (f 0)]
  | 2 =>
    dsimp only [peerA3, peerB3]
    exact Bool.xor_comm (f 2) (f 0 ^^ f 1)

private theorem xor3_and_of_cross (x y : Fin 3 → Bool) (c : Fin 3 → Fin 3 → Bool)
    (hc : ∀ i j : Fin 3, i < j → (c i j ^^ c j i) = ((x i && y j) ^^ (y i && x j))) :
    xor3 (fun i => (x i && y i) ^^ (c i (peerA3 i) ^^ c i (peerB3 i))) = (xor3 x && xor3 y) := by
  have h := parityOn_and_eq_diag_xor_cross x y c hc
  simp only [parityOn_fin3, xorPeers_fin3] at h
  exact h

/-- Three-party honest sacrificing-check identity, specializing `parityOn_sacrifice_eq`. -/
theorem xor3_sacrifice_zero (x y z am cp : Fin 3 → Bool) (e : Bool)
    (hz : xor3 z = (xor3 x && xor3 y)) (hc : xor3 cp = (xor3 am && xor3 y)) :
    let d := xor3 fun i => am i ^^ (e && x i)
    xor3 (fun i => cp i ^^ (e && z i) ^^ (d && y i)) = false := by
  have h := parityOn_sacrifice_eq x y z am cp e
  dsimp only at h ⊢
  simp only [parityOn_fin3] at h
  rw [h, hz, hc, Bool.xor_self, Bool.xor_self, Bool.and_false, Bool.xor_false]

/-- Combined cross-term share held by party `i` toward peer `j` from two edge share tables. -/
@[expose] def crossOf (u1 v1 u2 v2 : Fin (pairCount 3) → Bool) (i j : Fin 3) : Bool :=
  (if pairRoleOf i j = 0 then u1 (edge3 i j) else v1 (edge3 i j)) ^^
    (if pairRoleOf i j = 0 then u2 (edge3 i j) else v2 (edge3 i j))

private theorem crossOf_xor_of_lt {u1 v1 u2 v2 : Fin (pairCount 3) → Bool} {x y : Fin 3 → Bool}
    (h1 : ∀ e, (u1 e ^^ v1 e) = (x (pair0 e) && y (pair1 e)))
    (h2 : ∀ e, (u2 e ^^ v2 e) = (y (pair0 e) && x (pair1 e)))
    {i j : Fin 3} (hij : i < j) :
    (crossOf u1 v1 u2 v2 i j ^^ crossOf u1 v1 u2 v2 j i) = ((x i && y j) ^^ (y i && x j)) := by
  unfold crossOf
  rw [pairRoleOf_of_lt hij, pairRoleOf_of_gt hij, edge3_comm j i]
  have e1 := h1 (edge3 i j)
  have e2 := h2 (edge3 i j)
  rw [pair0_edge3_of_lt hij, pair1_edge3_of_lt hij] at e1 e2
  rw [← e1, ← e2]
  simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
  cases u1 (edge3 i j) <;> cases v1 (edge3 i j) <;>
    cases u2 (edge3 i j) <;> cases v2 (edge3 i j) <;> rfl

/-! ### Slot and opening-list distinctness -/

/-- `mpGMWPairLinIn` differs from every in-bounds pairwise sync-check list (distinct heads). -/
theorem mpGMWPairLinIn_ne_pairCheck {κ w r : ℕ} {k : AuthGMWSyncKind}
    (hk : k.inBounds κ) (hr : r < κ + 1) (ch : Bool) :
    mpGMWPairLinIn κ w ≠ mpGMWPairCheckIds κ w k r ch := fun h => by
  have hh := congrArg List.head? h
  cases ch <;> simp only [mpGMWPairLinIn, mpGMWPairCheckIds, ↓reduceIte, Bool.false_eq_true,
    List.head?_cons, Option.some.injEq] at hh <;>
    exact mpGMWPairSlot_ne_of (s₁ := .share) (s₂ := .mask k r) trivial ⟨hk, hr⟩
      (.inr (by rintro ⟨⟩)) hh

/-- `mpGMWSacCoinIds` differs from `mpGMWSacDIds` (distinct heads). -/
theorem mpGMWSacCoinIds_ne_sacDIds {κ w w₁ t : ℕ} (ht : t < κ + 1) (e : Bool) :
    mpGMWSacCoinIds 3 κ w t ≠ mpGMWSacDIds 3 κ w w₁ t e := fun h => by
  have hh := congrArg List.head? h
  cases e <;> simp only [mpGMWSacCoinIds, mpGMWSacDIds, ↓reduceIte, Bool.false_eq_true,
    List.head?_cons, Option.some.injEq] at hh <;>
    exact mpGMWMultiSlot_ne_of (s₁ := .sacCoin t) (s₂ := .sacMask t) ht ht
      (.inr (by rintro ⟨⟩)) hh

/-- `mpGMWSacDIds` differs from `mpGMWSacVIds` (distinct heads). -/
theorem mpGMWSacDIds_ne_sacVIds {κ w w₁ w₂ t : ℕ} (ht : t < κ + 1) (e d : Bool) :
    mpGMWSacDIds 3 κ w w₁ t e ≠ mpGMWSacVIds 3 κ w w₂ t e d := fun h => by
  have hh := congrArg List.head? h
  cases e <;> cases d <;> simp only [mpGMWSacDIds, mpGMWSacVIds, ↓reduceIte, Bool.false_eq_true,
    List.append_nil, List.cons_append, List.head?_cons,
    Option.some.injEq] at hh <;>
    exact mpGMWMultiSlot_ne_of (s₁ := .sacMask t) (s₂ := .sacProd t) ht ht
      (.inr (by rintro ⟨⟩)) hh

/-! ### Bounded range induction and subroutine-update helpers -/

/-- Bounded range-induction rule for `AuthGMWRunsUnit` over `List.range m` with `m ≤ N`. -/
theorem AuthGMWRunsUnit.foldlM_range_lt {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (N : ℕ) (f : ℕ → ProbOracleComp AuthGMWExecSpec3 Unit)
    (I : ℕ → AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop)
    (hstep : ∀ t, t < N → ∀ st sub, I t st sub → AuthGMWRunsUnit cap κ C st sub (f t) (I (t + 1))) :
    ∀ m, m ≤ N → ∀ st sub, I 0 st sub →
      AuthGMWRunsUnit cap κ C st sub ((List.range m).foldlM (fun _ r => f r) ()) (I m) := by
  intro m
  induction m with
  | zero =>
    intro _ st sub hs
    exact AuthGMWRunsUnit.pure hs
  | succ m ih =>
    intro hm st sub hs
    rw [List.range_succ, List.foldlM_append]
    refine AuthGMWRunsUnit.bind (ih (by omega) st sub hs) fun st' sub' hs' => ?_
    simp only [List.foldlM_cons, List.foldlM_nil]
    exact AuthGMWRunsUnit.bind (hstep m (by omega) st' sub' hs') fun _ _ hs'' =>
      AuthGMWRunsUnit.pure hs''

/-- Updating both roles of an empty `MulSlot` to `some sp` yields `{ req := fun _ => some sp }`. -/
theorem mulSlot_eq_req_both {sl : MulSlot} {sp : MulSpec}
    (h0 : sl.req 0 = some sp) (h1 : sl.req 1 = some sp)
    (hsh : sl.shares = none) (hoc : sl.outCommitted = fun _ => false)
    (hd : sl.delivered = fun _ => false) (ha : sl.aborted = fun _ => false) :
    sl = { req := fun _ => some sp } := by
  cases sl with
  | mk req shares outCommitted delivered aborted =>
    dsimp only at h0 h1 hsh hoc hd ha
    subst hsh hoc hd ha
    congr 1
    funext r
    fin_cases r
    · exact h0
    · exact h1

section Updaters

variable {cap : ℕ → ℕ} {κ : ℕ}

/-- Reading the updated bank of `mhUpdBank`. -/
theorem mhUpdBank_self (mh : MultiHComState 3) (i : Fin 3)
    (f : MultiHComBank 3 → MultiHComBank 3) : (mhUpdBank mh i f).bank i = f (mh.bank i) := by
  simp [mhUpdBank]

/-- Reading another bank of `mhUpdBank`. -/
theorem mhUpdBank_ne (mh : MultiHComState 3) {i j : Fin 3} (h : j ≠ i)
    (f : MultiHComBank 3 → MultiHComBank 3) : (mhUpdBank mh i f).bank j = mh.bank j := by
  simp [mhUpdBank, h]

/-- Reading the updated bank of `hmUpdBank`. -/
theorem hmUpdBank_self (hm : HComMulState) (r : Fin 2) (f : HComState → HComState) :
    (hmUpdBank hm r f).hcomAnd.hcom.bank r = f (hm.hcomAnd.hcom.bank r) := by
  simp [hmUpdBank]

/-- Reading the other bank of `hmUpdBank`. -/
theorem hmUpdBank_ne (hm : HComMulState) {r r' : Fin 2} (h : r' ≠ r)
    (f : HComState → HComState) :
    (hmUpdBank hm r f).hcomAnd.hcom.bank r' = hm.hcomAnd.hcom.bank r' := by
  simp [hmUpdBank, h]

/-- `hmUpdBank` preserves bank `cap` when `f` does. -/
theorem hmUpdBank_cap (hm : HComMulState) (r r' : Fin 2) (f : HComState → HComState)
    (hc : ∀ bk, (f bk).cap = bk.cap) :
    ((hmUpdBank hm r f).hcomAnd.hcom.bank r').cap = (hm.hcomAnd.hcom.bank r').cap := by
  by_cases h : r' = r
  · subst h
    rw [hmUpdBank_self, hc]
  · rw [hmUpdBank_ne _ h]

/-- `hmUpdBank` preserves bank `aborted` when `f` does. -/
theorem hmUpdBank_aborted (hm : HComMulState) (r r' : Fin 2) (f : HComState → HComState)
    (ha : ∀ bk, (f bk).aborted = bk.aborted) :
    ((hmUpdBank hm r f).hcomAnd.hcom.bank r').aborted = (hm.hcomAnd.hcom.bank r').aborted := by
  by_cases h : r' = r
  · subst h
    rw [hmUpdBank_self, ha]
  · rw [hmUpdBank_ne _ h]

/-- `AuthGMWSubWF` after updating one pairwise `mulSlots` entry. -/
theorem AuthGMWSubWF.setMul {sub : AuthGMWSubState 3 cap κ ∅} (hwf : AuthGMWSubWF cap κ ∅ sub)
    (e : Fin (pairCount 3)) (mId : ℕ) (sl : MulSlot) :
    AuthGMWSubWF cap κ ∅ (Function.update sub e.succ ((sub e.succ).setMul mId sl)) :=
  hwf.pairUpd e _ (fun _ => rfl) (fun _ => rfl) rfl

/-- `AuthGMWSubWF` after `mhDelivComAll`. -/
theorem AuthGMWSubWF.mhDelivComAll {sub : AuthGMWSubState 3 cap κ ∅}
    (hwf : AuthGMWSubWF cap κ ∅ sub) (slot : ℕ) :
    AuthGMWSubWF cap κ ∅ (Function.update sub 0 (mhDelivComAll slot (mhSt sub))) :=
  hwf.mhSet _ (fun _ => rfl) (fun _ => rfl)

/-- `AuthGMWSubWF` after `mhDelivOpenAll`. -/
theorem AuthGMWSubWF.mhDelivOpenAll {sub : AuthGMWSubState 3 cap κ ∅}
    (hwf : AuthGMWSubWF cap κ ∅ sub) (ids : Fin 3 → List ℕ) :
    AuthGMWSubWF cap κ ∅ (Function.update sub 0 (mhDelivOpenAll ids (mhSt sub))) :=
  hwf.mhSet _ (fun _ => rfl) (fun _ => rfl)

/-- Update both pairwise sessions incident to `i : Fin 3` via `f peer hm role`. -/
@[expose] def updPeers (sub : AuthGMWSubState 3 cap κ ∅) (i : Fin 3)
    (f : Fin 3 → HComMulState → Fin 2 → HComMulState) : AuthGMWSubState 3 cap κ ∅ :=
  let eA := findPair i (peerA3 i) (ne_peerA3 i)
  let eB := findPair i (peerB3 i) (ne_peerB3 i)
  Function.update
    (Function.update sub eA.succ (f (peerA3 i) (sub eA.succ) (pairRoleOf i (peerA3 i))))
    eB.succ (f (peerB3 i) (sub eB.succ) (pairRoleOf i (peerB3 i)))

/-- Rewrite a session-`0` update followed by both peer-edge updates into `updPeers`. -/
theorem updPeers_upd0 (sub : AuthGMWSubState 3 cap κ ∅) (mh : MultiHComState 3) (i : Fin 3)
    (f : Fin 3 → HComMulState → Fin 2 → HComMulState) :
    Function.update
      (Function.update (Function.update sub 0 mh)
        (findPair i (peerA3 i) (ne_peerA3 i)).succ
        (f (peerA3 i) (sub (findPair i (peerA3 i) (ne_peerA3 i)).succ) (pairRoleOf i (peerA3 i))))
      (findPair i (peerB3 i) (ne_peerB3 i)).succ
      (f (peerB3 i) (sub (findPair i (peerB3 i) (ne_peerB3 i)).succ) (pairRoleOf i (peerB3 i))) =
      updPeers (Function.update sub 0 mh) i f := by
  simp only [updPeers, authGMWUpdSub0_succ]

/-- `updPeers` preserves session `0`. -/
theorem mhSt_updPeers (sub : AuthGMWSubState 3 cap κ ∅) (i : Fin 3)
    (f : Fin 3 → HComMulState → Fin 2 → HComMulState) :
    mhSt (updPeers sub i f) = mhSt sub := by
  simp only [updPeers, mhSt_update_succ]

/-- `pairSt` of `updPeers sub i f` at an edge incident to `i`. -/
theorem pairSt_updPeers_self (sub : AuthGMWSubState 3 cap κ ∅) {i j : Fin 3} (h : i ≠ j)
    (f : Fin 3 → HComMulState → Fin 2 → HComMulState) :
    pairSt (updPeers sub i f) (edge3 i j) = f j (pairSt sub (edge3 i j)) (pairRoleOf i j) := by
  have hA : (sub (findPair i (peerA3 i) (ne_peerA3 i)).succ : HComMulState) =
      pairSt sub (edge3 i (peerA3 i)) := by
    change pairSt sub (findPair i (peerA3 i) (ne_peerA3 i)) = _
    rw [findPair_eq_edge3]
  have hB : (sub (findPair i (peerB3 i) (ne_peerB3 i)).succ : HComMulState) =
      pairSt sub (edge3 i (peerB3 i)) := by
    change pairSt sub (findPair i (peerB3 i) (ne_peerB3 i)) = _
    rw [findPair_eq_edge3]
  rcases eq_peerA3_or_peerB3 h with rfl | rfl
  · simp only [updPeers, pairSt_update_succ, findPair_eq_edge3,
      Function.update_of_ne (edge3_peerA3_ne_peerB3 i), Function.update_self]
    rw [hA]
  · simp only [updPeers, pairSt_update_succ, findPair_eq_edge3, Function.update_self]
    rw [hB]

/-- Case split on `pairSt (updPeers sub i f) e` for any edge `e`. -/
theorem pairSt_updPeers_cases (sub : AuthGMWSubState 3 cap κ ∅) (i : Fin 3)
    (f : Fin 3 → HComMulState → Fin 2 → HComMulState) (e : Fin (pairCount 3)) :
    (∃ j : Fin 3, i ≠ j ∧ e = edge3 i j ∧
      pairSt (updPeers sub i f) e = f j (pairSt sub e) (pairRoleOf i j)) ∨
    pairSt (updPeers sub i f) e = pairSt sub e := by
  by_cases hA : e = edge3 i (peerA3 i)
  · subst hA
    exact .inl ⟨peerA3 i, ne_peerA3 i, rfl, pairSt_updPeers_self sub (ne_peerA3 i) f⟩
  · by_cases hB : e = edge3 i (peerB3 i)
    · subst hB
      exact .inl ⟨peerB3 i, ne_peerB3 i, rfl, pairSt_updPeers_self sub (ne_peerB3 i) f⟩
    · right
      simp only [updPeers, pairSt_update_succ, findPair_eq_edge3, Function.update_of_ne hB,
        Function.update_of_ne hA]

/-- Any role-indexed projection preserved on `r' ≠ r` by `f` is unchanged at `(i', j')` when
`i' ≠ i`. -/
theorem pairSt_updPeers_proj_other {α : Type} (proj : HComMulState → Fin 2 → α)
    (sub : AuthGMWSubState 3 cap κ ∅) {i i' j' : Fin 3} (hii' : i' ≠ i) (hij' : i' ≠ j')
    (f : Fin 3 → HComMulState → Fin 2 → HComMulState)
    (hf : ∀ j hm r r', r' ≠ r → proj (f j hm r) r' = proj hm r') :
    proj (pairSt (updPeers sub i f) (edge3 i' j')) (pairRoleOf i' j') =
      proj (pairSt sub (edge3 i' j')) (pairRoleOf i' j') := by
  rcases pairSt_updPeers_cases sub i f (edge3 i' j') with ⟨j, hij, he, hval⟩ | hval
  · rw [hval]
    exact hf j _ _ _ fun hr => hii' (edge3_role_inj hij' hij he hr).1
  · rw [hval]

/-- `AuthGMWSubWF` is preserved by `updPeers` when `f` preserves bank `cap`, `aborted`, and
`corrupt`. -/
theorem AuthGMWSubWF.updPeers {sub : AuthGMWSubState 3 cap κ ∅} (hwf : AuthGMWSubWF cap κ ∅ sub)
    (i : Fin 3) (f : Fin 3 → HComMulState → Fin 2 → HComMulState)
    (hc : ∀ j hm r r', ((f j hm r).hcomAnd.hcom.bank r').cap = (hm.hcomAnd.hcom.bank r').cap)
    (ha : ∀ j hm r r',
      ((f j hm r).hcomAnd.hcom.bank r').aborted = (hm.hcomAnd.hcom.bank r').aborted)
    (hcor : ∀ j hm r, (f j hm r).corrupt = hm.corrupt) :
    AuthGMWSubWF cap κ ∅ (updPeers sub i f) := by
  refine ⟨fun k => ?_, fun k => ?_, fun e r => ?_, fun e r => ?_, fun e => ?_⟩
  · change ((mhSt (Cslib.Crypto.Protocols.UC.updPeers sub i f)).bank k).cap = _
    rw [mhSt_updPeers]
    exact hwf.mhCap k
  · change ((mhSt (Cslib.Crypto.Protocols.UC.updPeers sub i f)).bank k).aborted = _
    rw [mhSt_updPeers]
    exact hwf.mhNab k
  · change ((pairSt (Cslib.Crypto.Protocols.UC.updPeers sub i f) e).hcomAnd.hcom.bank r).cap = _
    rcases pairSt_updPeers_cases sub i f e with ⟨j, _, _, hv⟩ | hv
    · rw [hv, hc]
      exact hwf.pairCap e r
    · rw [hv]
      exact hwf.pairCap e r
  · change ((pairSt (Cslib.Crypto.Protocols.UC.updPeers sub i f) e).hcomAnd.hcom.bank r).aborted = _
    rcases pairSt_updPeers_cases sub i f e with ⟨j, _, _, hv⟩ | hv
    · rw [hv, ha]
      exact hwf.pairNab e r
    · rw [hv]
      exact hwf.pairNab e r
  · change (pairSt (Cslib.Crypto.Protocols.UC.updPeers sub i f) e).corrupt = _
    rcases pairSt_updPeers_cases sub i f e with ⟨j, _, _, hv⟩ | hv
    · rw [hv, hcor]
      exact hwf.pairCor e
    · rw [hv]
      exact hwf.pairCor e

/-- Apply `f` uniformly to all three pairwise sessions of `sub`. -/
@[expose] def updAll3 (sub : AuthGMWSubState 3 cap κ ∅) (f : HComMulState → HComMulState) :
    AuthGMWSubState 3 cap κ ∅ :=
  Function.update (Function.update
    (Function.update sub authGMWE01.succ (f (pairSt sub authGMWE01)))
    authGMWE02.succ (f (pairSt sub authGMWE02)))
    authGMWE12.succ (f (pairSt sub authGMWE12))

/-- `updAll3` preserves session `0`. -/
theorem mhSt_updAll3 (sub : AuthGMWSubState 3 cap κ ∅) (f : HComMulState → HComMulState) :
    mhSt (updAll3 sub f) = mhSt sub := by
  simp only [updAll3, mhSt_update_succ]

/-- `pairSt` of `updAll3 sub f` at any edge `e` is `f (pairSt sub e)`. -/
theorem pairSt_updAll3 (sub : AuthGMWSubState 3 cap κ ∅) (f : HComMulState → HComMulState)
    (e : Fin (pairCount 3)) : pairSt (updAll3 sub f) e = f (pairSt sub e) := by
  rcases edge3_cases e with rfl | rfl | rfl <;> simp [updAll3]

/-- `AuthGMWSubWF` is preserved by `updAll3` when `f` preserves `cap`, `aborted`, and `corrupt`. -/
theorem AuthGMWSubWF.updAll3 {sub : AuthGMWSubState 3 cap κ ∅} (hwf : AuthGMWSubWF cap κ ∅ sub)
    (f : HComMulState → HComMulState)
    (hc : ∀ hm r, ((f hm).hcomAnd.hcom.bank r).cap = (hm.hcomAnd.hcom.bank r).cap)
    (ha : ∀ hm r, ((f hm).hcomAnd.hcom.bank r).aborted = (hm.hcomAnd.hcom.bank r).aborted)
    (hcor : ∀ hm, (f hm).corrupt = hm.corrupt) :
    AuthGMWSubWF cap κ ∅ (updAll3 sub f) := by
  refine ⟨fun i => ?_, fun i => ?_, fun e r => ?_, fun e r => ?_, fun e => ?_⟩
  · change ((mhSt (Cslib.Crypto.Protocols.UC.updAll3 sub f)).bank i).cap = _
    rw [mhSt_updAll3]
    exact hwf.mhCap i
  · change ((mhSt (Cslib.Crypto.Protocols.UC.updAll3 sub f)).bank i).aborted = _
    rw [mhSt_updAll3]
    exact hwf.mhNab i
  · change ((pairSt (Cslib.Crypto.Protocols.UC.updAll3 sub f) e).hcomAnd.hcom.bank r).cap = _
    rw [pairSt_updAll3, hc]
    exact hwf.pairCap e r
  · change ((pairSt (Cslib.Crypto.Protocols.UC.updAll3 sub f) e).hcomAnd.hcom.bank r).aborted = _
    rw [pairSt_updAll3, ha]
    exact hwf.pairNab e r
  · change (pairSt (Cslib.Crypto.Protocols.UC.updAll3 sub f) e).corrupt = _
    rw [pairSt_updAll3, hcor]
    exact hwf.pairCor e

/-! ### Reusable six-multiplication CPS runner -/

/-- Post-state of one completed pairwise multiplication on `HComMulState`. -/
@[expose] def hmMulDone (hm : HComMulState) (mId : ℕ) (sp : MulSpec) (u v : Bool) : HComMulState :=
  (((hm.setMul mId { hm.mulSlots mId with
      shares := some (u, v), outCommitted := fun _ => true,
      delivered := fun _ => true }).setBankBit 0 sp.idU u).setBankBit 1 sp.idV v)

/-- `hmMulDone` preserves `AuthGMWSubWF`. -/
theorem AuthGMWSubWF.mulDone {sub : AuthGMWSubState 3 cap κ ∅} (hwf : AuthGMWSubWF cap κ ∅ sub)
    (e : Fin (pairCount 3)) (mId : ℕ) (sp : MulSpec) (u v : Bool) :
    AuthGMWSubWF cap κ ∅ (Function.update sub e.succ (hmMulDone (sub e.succ) mId sp u v)) :=
  hwf.pairUpd e _
    (fun r => by fin_cases r <;> simp [hmMulDone, HComMulState.setBankBit, HComMulState.setMul])
    (fun r => by fin_cases r <;> simp [hmMulDone, HComMulState.setBankBit, HComMulState.setMul])
    rfl

/-- Bit lookup in `hmMulDone` when `sp.idU = sp.idV = idO`. -/
theorem hmMulDone_bits (hm : HComMulState) (mId : ℕ) (sp : MulSpec) (u v : Bool)
    (r : Fin 2) (id : ℕ) :
    ((hmMulDone hm mId sp u v).hcomAnd.hcom.bank r).bits id =
      if r = 0 then (if id = sp.idU then some u else (hm.hcomAnd.hcom.bank 0).bits id)
      else (if id = sp.idV then some v else (hm.hcomAnd.hcom.bank 1).bits id) := by
  fin_cases r <;>
    simp [hmMulDone, HComMulState.setBankBit, HComMulState.setMul, Function.update_apply]

/-- `mulSlots` lookup in `hmMulDone`. -/
theorem hmMulDone_mulSlots (hm : HComMulState) (mId m : ℕ) (sp : MulSpec) (u v : Bool) :
    (hmMulDone hm mId sp u v).mulSlots m =
      if m = mId then { hm.mulSlots mId with
        shares := some (u, v), outCommitted := fun _ => true, delivered := fun _ => true }
      else hm.mulSlots m := by
  simp [hmMulDone, HComMulState.setBankBit, HComMulState.setMul, Function.update_apply]

/-- `hmMulDone` preserves `andSlots`, `opened`, and `openDelivered`. -/
theorem hmMulDone_meta (hm : HComMulState) (mId : ℕ) (sp : MulSpec) (u v : Bool) :
    (hmMulDone hm mId sp u v).hcomAnd.andSlots = hm.hcomAnd.andSlots ∧
    (∀ r, ((hmMulDone hm mId sp u v).hcomAnd.hcom.bank r).opened =
      (hm.hcomAnd.hcom.bank r).opened) ∧
    (∀ r, ((hmMulDone hm mId sp u v).hcomAnd.hcom.bank r).openDelivered =
      (hm.hcomAnd.hcom.bank r).openDelivered) :=
  ⟨rfl, fun r => by fin_cases r <;> simp [hmMulDone, HComMulState.setBankBit, HComMulState.setMul],
    fun r => by fin_cases r <;> simp [hmMulDone, HComMulState.setBankBit, HComMulState.setMul]⟩

/-- Postcondition after completing two cross-term multiplications `(m1, m2)` on all three edges. -/
structure CrossMulPost (m1 m2 idO1 idO2 : ℕ) (vL vR : Fin 3 → Bool)
    (u1 v1 u2 v2 : Fin (pairCount 3) → Bool)
    (sub sub' : AuthGMWSubState 3 cap κ ∅) : Prop where
  /-- Well-formedness preserved. -/
  wf : AuthGMWSubWF cap κ ∅ sub'
  /-- Session `0` unchanged. -/
  mh : mhSt sub' = mhSt sub
  /-- First cross-term share parity on every edge. -/
  xor1 : ∀ e, (u1 e ^^ v1 e) = (vL (pair0 e) && vR (pair1 e))
  /-- Second cross-term share parity on every edge. -/
  xor2 : ∀ e, (u2 e ^^ v2 e) = (vR (pair0 e) && vL (pair1 e))
  /-- First multiplication delivered with shares `(u1 e, v1 e)`. -/
  mul1 : ∀ e, ((pairSt sub' e).mulSlots m1).delivered = (fun _ => true) ∧
    ((pairSt sub' e).mulSlots m1).shares = some (u1 e, v1 e)
  /-- Second multiplication delivered with shares `(u2 e, v2 e)`. -/
  mul2 : ∀ e, ((pairSt sub' e).mulSlots m2).delivered = (fun _ => true) ∧
    ((pairSt sub' e).mulSlots m2).shares = some (u2 e, v2 e)
  /-- First output slot holds the party's share. -/
  out1 : ∀ e r, ((pairSt sub' e).hcomAnd.hcom.bank r).bits idO1 =
    some (if r = 0 then u1 e else v1 e)
  /-- Second output slot holds the party's share. -/
  out2 : ∀ e r, ((pairSt sub' e).hcomAnd.hcom.bank r).bits idO2 =
    some (if r = 0 then u2 e else v2 e)
  /-- All other pairwise bits are unchanged. -/
  bitsOther : ∀ e r id, id ≠ idO1 → id ≠ idO2 →
    ((pairSt sub' e).hcomAnd.hcom.bank r).bits id = ((pairSt sub e).hcomAnd.hcom.bank r).bits id
  /-- All other multiplication slots are unchanged. -/
  mulOther : ∀ e m, m ≠ m1 → m ≠ m2 → (pairSt sub' e).mulSlots m = (pairSt sub e).mulSlots m
  /-- Pairwise AND slots are unchanged. -/
  andEq : ∀ e, (pairSt sub' e).hcomAnd.andSlots = (pairSt sub e).hcomAnd.andSlots
  /-- Pairwise openings are unchanged. -/
  openedEq : ∀ e r, ((pairSt sub' e).hcomAnd.hcom.bank r).opened =
    ((pairSt sub e).hcomAnd.hcom.bank r).opened
  /-- Pairwise opening deliveries are unchanged. -/
  openDelEq : ∀ e r, ((pairSt sub' e).hcomAnd.hcom.bank r).openDelivered =
    ((pairSt sub e).hcomAnd.hcom.bank r).openDelivered

/-- From `CrossMulPost`, the diagonal-plus-cross shares reconstruct `xor3 vL && xor3 vR`. -/
theorem CrossMulPost.xor3_prod {m1 m2 idO1 idO2 : ℕ} {vL vR : Fin 3 → Bool}
    {u1 v1 u2 v2 : Fin (pairCount 3) → Bool} {sub sub' : AuthGMWSubState 3 cap κ ∅}
    (h : CrossMulPost m1 m2 idO1 idO2 vL vR u1 v1 u2 v2 sub sub') :
    xor3 (fun i => (vL i && vR i) ^^
      (crossOf u1 v1 u2 v2 i (peerA3 i) ^^ crossOf u1 v1 u2 v2 i (peerB3 i))) =
      (xor3 vL && xor3 vR) :=
  xor3_and_of_cross vL vR (crossOf u1 v1 u2 v2) fun _ _ hij =>
    crossOf_xor_of_lt h.xor1 h.xor2 hij

/-- Precondition for running both cross-term multiplications `(m1, m2)` on a single edge `e`. -/
private def EdgeCrossPre (m1 m2 idL idR idO1 idO2 : ℕ) (vL vR : Fin 3 → Bool)
    (e : Fin (pairCount 3)) (hm : HComMulState) : Prop :=
  (hm.hcomAnd.hcom.bank 0).bits idL = some (vL (pair0 e)) ∧
  (hm.hcomAnd.hcom.bank 0).bits idR = some (vR (pair0 e)) ∧
  (hm.hcomAnd.hcom.bank 1).bits idL = some (vL (pair1 e)) ∧
  (hm.hcomAnd.hcom.bank 1).bits idR = some (vR (pair1 e)) ∧
  (∀ r, (hm.hcomAnd.hcom.bank r).bits idO1 = none ∧ (hm.hcomAnd.hcom.bank r).bits idO2 = none) ∧
  hm.mulSlots m1 = { req := fun _ => some ⟨idL, idR, idO1, idO1⟩ } ∧
  hm.mulSlots m2 = { req := fun _ => some ⟨idR, idL, idO2, idO2⟩ }

/-- Run both cross-term multiplications `(m1, m2)` on one edge `e` in CPS form. -/
private theorem runs_crossMul2_bind (e : Fin (pairCount 3)) {m1 m2 idL idR idO1 idO2 : ℕ}
    {vL vR : Fin 3 → Bool} {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hwf : AuthGMWSubWF cap κ ∅ sub)
    (hm1 : m1 < authGMWPairCap cap κ) (hm2 : m2 < authGMWPairCap cap κ)
    (hmne : m2 ≠ m1) (hO : idO2 ≠ idO1) (hL : idL ≠ idO1) (hR : idR ≠ idO1)
    (hpre : EdgeCrossPre m1 m2 idL idR idO1 idO2 vL vR e (pairSt sub e))
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ a1 a2 : Bool,
      let b1 := a1 ^^ (vL (pair0 e) && vR (pair1 e))
      let b2 := a2 ^^ (vR (pair0 e) && vL (pair1 e))
      let hm' := hmMulDone (hmMulDone (pairSt sub e) m1 ⟨idL, idR, idO1, idO1⟩ a1 b1)
        m2 ⟨idR, idL, idO2, idO2⟩ a2 b2
      AuthGMWRunsUnit cap κ ∅ st (Function.update sub e.succ hm') k P) :
    AuthGMWRunsUnit cap κ ∅ st sub
      (authGMWEnvRunMul e m1 >>= fun _ => authGMWEnvRunMul e m2 >>= fun _ => k) P := by
  obtain ⟨hL0, hR0, hL1, hR1, hOn, hms1, hms2⟩ := hpre
  let sp1 : MulSpec := ⟨idL, idR, idO1, idO1⟩
  let sp2 : MulSpec := ⟨idR, idL, idO2, idO2⟩
  refine AuthGMWRunsUnit.bind (runs_authGMWRunMul_honest e m1 sp1 (vL (pair0 e)) (vR (pair1 e))
    hwf hm1 (by simp [hms1, sp1]) (by simp [hms1, sp1]) (by simp [hms1]) (by simp [hms1])
    (by simp [hms1]) (by simp [hms1]) (by simp [hms1]) hL0 hR1 (hOn 0).1 (hOn 1).1) ?_
  rintro _ _ ⟨rfl, a1, rfl⟩
  let b1 := a1 ^^ (vL (pair0 e) && vR (pair1 e))
  have hwf1 : AuthGMWSubWF cap κ ∅ (Function.update sub e.succ (hmMulDone (sub e.succ) m1 sp1 a1
      b1)) := hwf.mulDone e m1 sp1 a1 b1
  have hm2' : (hmMulDone (pairSt sub e) m1 sp1 a1 b1).mulSlots m2 = { req := fun _ => some sp2 } :=
    by rw [hmMulDone_mulSlots, ite_eq_right hmne, hms2]
  refine AuthGMWRunsUnit.bind (runs_authGMWRunMul_honest e m2 sp2 (vR (pair0 e)) (vL (pair1 e))
    hwf1 hm2 (by simpa [hmMulDone, pairSt] using congrArg (fun s => s.req 0) hm2')
    (by simpa [hmMulDone, pairSt] using congrArg (fun s => s.req 1) hm2')
    (by simpa [hmMulDone, pairSt] using congrArg MulSlot.shares hm2')
    (by simpa [hmMulDone, pairSt] using congrArg (fun s => s.delivered 0) hm2')
    (by simpa [hmMulDone, pairSt] using congrArg (fun s => s.delivered 1) hm2')
    (by simpa [hmMulDone, pairSt] using congrArg (fun s => s.aborted 0) hm2')
    (by simpa [hmMulDone, pairSt] using congrArg (fun s => s.aborted 1) hm2')
    (by
      change ((pairSt (Function.update sub e.succ (hmMulDone (pairSt sub e) m1 sp1 a1 b1))
        e).hcomAnd.hcom.bank 0).bits idR = _
      rw [pairSt_update_succ, Function.update_self, hmMulDone_bits]
      simp [sp1, hR, hR0])
    (by
      change ((pairSt (Function.update sub e.succ (hmMulDone (pairSt sub e) m1 sp1 a1 b1))
        e).hcomAnd.hcom.bank 1).bits idL = _
      rw [pairSt_update_succ, Function.update_self, hmMulDone_bits]
      simp [sp1, hL, hL1])
    (by
      change ((pairSt (Function.update sub e.succ (hmMulDone (pairSt sub e) m1 sp1 a1 b1))
        e).hcomAnd.hcom.bank 0).bits idO2 = _
      rw [pairSt_update_succ, Function.update_self, hmMulDone_bits]
      simp [sp1, hO, (hOn 0).2])
    (by
      change ((pairSt (Function.update sub e.succ (hmMulDone (pairSt sub e) m1 sp1 a1 b1))
        e).hcomAnd.hcom.bank 1).bits idO2 = _
      rw [pairSt_update_succ, Function.update_self, hmMulDone_bits]
      simp [sp1, hO, (hOn 1).2])) ?_
  rintro _ _ ⟨rfl, a2, rfl⟩
  rw [authGMWUpdSubPair_self, authGMWUpdSubPair_idem]
  exact hk a1 a2

/-- Accumulating invariant for `runs_crossMul6_bind` indexed by the set `S` of completed edges. -/
private structure CrossMulAcc (S : Finset (Fin (pairCount 3))) (m1 m2 idL idR idO1 idO2 : ℕ)
    (vL vR : Fin 3 → Bool) (sub0 sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  wf : AuthGMWSubWF cap κ ∅ sub
  mh : mhSt sub = mhSt sub0
  todo : ∀ e, e ∉ S → pairSt sub e = pairSt sub0 e
  done : ∀ e ∈ S, ∃ a1 a2 : Bool,
    pairSt sub e = hmMulDone
      (hmMulDone (pairSt sub0 e) m1 ⟨idL, idR, idO1, idO1⟩ a1
        (a1 ^^ (vL (pair0 e) && vR (pair1 e))))
      m2 ⟨idR, idL, idO2, idO2⟩ a2 (a2 ^^ (vR (pair0 e) && vL (pair1 e)))

/-- Step `CrossMulAcc` across one unfinished edge `e`. -/
private theorem step_crossMulAcc {S : Finset (Fin (pairCount 3))} (e : Fin (pairCount 3))
    (he : e ∉ S) {m1 m2 idL idR idO1 idO2 : ℕ} {vL vR : Fin 3 → Bool}
    {st : AuthGMWHybridState 3} {sub0 sub : AuthGMWSubState 3 cap κ ∅}
    (hm1 : m1 < authGMWPairCap cap κ) (hm2 : m2 < authGMWPairCap cap κ)
    (hmne : m2 ≠ m1) (hO : idO2 ≠ idO1) (hL : idL ≠ idO1) (hR : idR ≠ idO1)
    (hpre : EdgeCrossPre m1 m2 idL idR idO1 idO2 vL vR e (pairSt sub0 e))
    (hacc : CrossMulAcc S m1 m2 idL idR idO1 idO2 vL vR sub0 sub)
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ sub', CrossMulAcc (insert e S) m1 m2 idL idR idO1 idO2 vL vR sub0 sub' →
      AuthGMWRunsUnit cap κ ∅ st sub' k P) :
    AuthGMWRunsUnit cap κ ∅ st sub
      (authGMWEnvRunMul e m1 >>= fun _ => authGMWEnvRunMul e m2 >>= fun _ => k) P := by
  refine runs_crossMul2_bind e hacc.wf hm1 hm2 hmne hO hL hR (hacc.todo e he ▸ hpre)
    fun a1 a2 => hk _ ?_
  refine ⟨?_, by rw [mhSt_update_succ, hacc.mh], fun e' he' => ?_, fun e' he' => ?_⟩
  · refine hacc.wf.pairUpd e _ (fun r => ?_) (fun r => ?_) rfl
    · fin_cases r <;> simp [hmMulDone, HComMulState.setBankBit, HComMulState.setMul]
    · fin_cases r <;> simp [hmMulDone, HComMulState.setBankBit, HComMulState.setMul]
  · have hne : e' ≠ e := fun h => he' (h ▸ Finset.mem_insert_self e S)
    rw [pairSt_update_succ, Function.update_of_ne hne]
    exact hacc.todo e' fun h => he' (Finset.mem_insert_of_mem h)
  · rcases Finset.mem_insert.mp he' with rfl | hmem
    · rw [pairSt_update_succ, Function.update_self, hacc.todo e' he]
      exact ⟨a1, a2, rfl⟩
    · have hne : e' ≠ e := fun h => he (h ▸ hmem)
      rw [pairSt_update_succ, Function.update_of_ne hne]
      exact hacc.done e' hmem

/-- Extract `CrossMulPost` once `CrossMulAcc` covers all three edges. -/
private theorem crossMulPost_of_all {m1 m2 idL idR idO1 idO2 : ℕ} {vL vR : Fin 3 → Bool}
    {sub sub' : AuthGMWSubState 3 cap κ ∅} (hmne : m2 ≠ m1) (hO : idO2 ≠ idO1)
    (hwf : AuthGMWSubWF cap κ ∅ sub') (hmh : mhSt sub' = mhSt sub)
    (hd : ∀ e, ∃ a1 a2 : Bool,
      pairSt sub' e = hmMulDone
        (hmMulDone (pairSt sub e) m1 ⟨idL, idR, idO1, idO1⟩ a1
          (a1 ^^ (vL (pair0 e) && vR (pair1 e))))
        m2 ⟨idR, idL, idO2, idO2⟩ a2 (a2 ^^ (vR (pair0 e) && vL (pair1 e)))) :
    ∃ u1 v1 u2 v2, CrossMulPost m1 m2 idO1 idO2 vL vR u1 v1 u2 v2 sub sub' := by
  choose u1 u2 hu using hd
  let v1 := fun e => u1 e ^^ (vL (pair0 e) && vR (pair1 e))
  let v2 := fun e => u2 e ^^ (vR (pair0 e) && vL (pair1 e))
  refine ⟨u1, v1, u2, v2, hwf, hmh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    dsimp only [v1]
    cases u1 e <;> cases (vL (pair0 e) && vR (pair1 e)) <;> rfl
  · intro e
    dsimp only [v2]
    cases u2 e <;> cases (vR (pair0 e) && vL (pair1 e)) <;> rfl
  · intro e
    rw [hu e, hmMulDone_mulSlots, ite_eq_right hmne.symm, hmMulDone_mulSlots, ite_eq_left rfl]
    exact ⟨rfl, rfl⟩
  · intro e
    rw [hu e, hmMulDone_mulSlots, ite_eq_left rfl]
    exact ⟨rfl, rfl⟩
  · intro e r
    rw [hu e, hmMulDone_bits]
    fin_cases r <;> simp [hO.symm, hmMulDone_bits, v1]
  · intro e r
    rw [hu e, hmMulDone_bits]
    fin_cases r <;> simp [v2]
  · intro e r id h1 h2
    rw [hu e, hmMulDone_bits]
    fin_cases r <;> simp [h1, h2, hmMulDone_bits]
  · intro e m h1 h2
    rw [hu e, hmMulDone_mulSlots, ite_eq_right h2, hmMulDone_mulSlots, ite_eq_right h1]
  · intro e
    rw [hu e, (hmMulDone_meta ..).1, (hmMulDone_meta ..).1]
  · intro e r
    rw [hu e, (hmMulDone_meta ..).2.1 r, (hmMulDone_meta ..).2.1 r]
  · intro e r
    rw [hu e, (hmMulDone_meta ..).2.2 r, (hmMulDone_meta ..).2.2 r]

/-- Run both cross-term multiplications `(m1, m2)` across all three edges `e01, e02, e12` in CPS
form, yielding `CrossMulPost`. -/
theorem runs_crossMul6_bind {m1 m2 idL idR idO1 idO2 : ℕ} (vL vR : Fin 3 → Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hwf : AuthGMWSubWF cap κ ∅ sub)
    (hm1 : m1 < authGMWPairCap cap κ) (hm2 : m2 < authGMWPairCap cap κ)
    (hmne : m2 ≠ m1) (hO : idO2 ≠ idO1) (hL : idL ≠ idO1) (hR : idR ≠ idO1)
    (hinL : ∀ i j, i ≠ j →
      ((pairSt sub (edge3 i j)).hcomAnd.hcom.bank (pairRoleOf i j)).bits idL = some (vL i))
    (hinR : ∀ i j, i ≠ j →
      ((pairSt sub (edge3 i j)).hcomAnd.hcom.bank (pairRoleOf i j)).bits idR = some (vR i))
    (hout : ∀ e r, ((pairSt sub e).hcomAnd.hcom.bank r).bits idO1 = none ∧
      ((pairSt sub e).hcomAnd.hcom.bank r).bits idO2 = none)
    (hreq1 : ∀ e, (pairSt sub e).mulSlots m1 = { req := fun _ => some ⟨idL, idR, idO1, idO1⟩ })
    (hreq2 : ∀ e, (pairSt sub e).mulSlots m2 = { req := fun _ => some ⟨idR, idL, idO2, idO2⟩ })
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ sub' u1 v1 u2 v2, CrossMulPost m1 m2 idO1 idO2 vL vR u1 v1 u2 v2 sub sub' →
      AuthGMWRunsUnit cap κ ∅ st sub' k P) :
    AuthGMWRunsUnit cap κ ∅ st sub
      (authGMWEnvRunMul authGMWE01 m1 >>= fun _ =>
       authGMWEnvRunMul authGMWE01 m2 >>= fun _ =>
       authGMWEnvRunMul authGMWE02 m1 >>= fun _ =>
       authGMWEnvRunMul authGMWE02 m2 >>= fun _ =>
       authGMWEnvRunMul authGMWE12 m1 >>= fun _ =>
       authGMWEnvRunMul authGMWE12 m2 >>= fun _ => k) P := by
  have hpre : ∀ e, EdgeCrossPre m1 m2 idL idR idO1 idO2 vL vR e (pairSt sub e) := fun e => by
    have hne := pair0_ne_pair1 e
    have h0L := hinL (pair0 e) (pair1 e) hne
    have h0R := hinR (pair0 e) (pair1 e) hne
    have h1L := hinL (pair1 e) (pair0 e) hne.symm
    have h1R := hinR (pair1 e) (pair0 e) hne.symm
    rw [edge3_pair0_pair1, pairRoleOf_pair0_pair1] at h0L h0R
    rw [edge3_comm, edge3_pair0_pair1, pairRoleOf_pair1_pair0] at h1L h1R
    exact ⟨h0L, h0R, h1L, h1R, hout e, hreq1 e, hreq2 e⟩
  have h0 : CrossMulAcc ∅ m1 m2 idL idR idO1 idO2 vL vR sub sub :=
    ⟨hwf, rfl, fun _ _ => rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
  refine step_crossMulAcc authGMWE01 (by decide) hm1 hm2 hmne hO hL hR (hpre _) h0 fun _ h1 => ?_
  refine step_crossMulAcc authGMWE02 (by decide) hm1 hm2 hmne hO hL hR (hpre _) h1 fun _ h2 => ?_
  refine step_crossMulAcc authGMWE12 (by decide) hm1 hm2 hmne hO hL hR (hpre _) h2 fun _ h3 => ?_
  have hall : ∀ e, e ∈ ({authGMWE12, authGMWE02, authGMWE01} : Finset (Fin (pairCount 3))) :=
    fun e => by rcases edge3_cases e with rfl | rfl | rfl <;> decide
  obtain ⟨u1, v1, u2, v2, hp⟩ := crossMulPost_of_all hmne hO h3.wf h3.mh fun e => h3.done e (hall e)
  exact hk _ u1 v1 u2 v2 hp

/-! ### Reusable sync-freshness, wire-frame, and sacrifice invariants -/

/-- Sync bookkeeping of wire `w` for slot kinds satisfying `K` is untouched. -/
structure SyncFresh (w : ℕ) (K : AuthGMWSyncKind → Prop) (st : AuthGMWHybridState 3)
    (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  /-- No sync mask committed. -/
  syncMask : ∀ i (sk : AuthGMWSyncKey 3), sk.wire = w → K sk.kind →
    (st.party i).syncMaskCommitted sk = false
  /-- No sync round verified. -/
  syncVer : ∀ i (sk : AuthGMWSyncKey 3), sk.wire = w → K sk.kind →
    (st.party i).syncVerified sk = false
  /-- No sync challenge. -/
  pubCh : ∀ sk : AuthGMWSyncKey 3, sk.wire = w → K sk.kind → st.pub.syncChallenge sk = none
  /-- No sync response. -/
  pubResp : ∀ sk : AuthGMWSyncKey 3, sk.wire = w → K sk.kind → st.pub.syncResponse sk = none
  /-- No `fMultiHCom` sync mask slot committed. -/
  mhMask : ∀ i v k r, K k → k.inBounds κ → r < κ + 1 →
    ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ w (.mask v k r)) = none
  /-- No pairwise sync mask slot committed. -/
  pMask : ∀ e role k r, K k → k.inBounds κ → r < κ + 1 →
    ((pairSt sub e).hcomAnd.hcom.bank role).bits (mpGMWPairSlot κ w (.mask k r)) = none

/-- A fresh wire has fresh sync bookkeeping for every slot kind. -/
theorem WireFresh.syncFresh {w : ℕ} {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : WireFresh w st sub) (K : AuthGMWSyncKind → Prop) : SyncFresh w K st sub :=
  ⟨fun i sk hw _ => h.syncMask i sk hw, fun i sk hw _ => h.syncVer i sk hw,
    fun sk hw _ => h.pubCh sk hw, fun sk hw _ => h.pubResp sk hw,
    fun i _ _ _ _ hk hr => h.mhBits i _ ⟨hk, hr⟩,
    fun e role _ _ _ hk hr => h.pBits e role _ ⟨hk, hr⟩⟩

/-- `SyncEffect k w` preserves `SyncFresh w K` on all kinds `k' ≠ k`. -/
theorem SyncFresh.of_sync {w : ℕ} {k : AuthGMWSyncKind} {K : AuthGMWSyncKind → Prop}
    {st st' : AuthGMWHybridState 3} {sub sub' : AuthGMWSubState 3 cap κ ∅}
    (h : SyncFresh w K st sub) (he : SyncEffect k w st st' sub sub') :
    SyncFresh w (fun k' => K k' ∧ k' ≠ k) st' sub' :=
  ⟨fun i sk hw ⟨hK, hne⟩ => (he.maskOther i sk (.inl hne)).trans (h.syncMask i sk hw hK),
    fun i sk hw ⟨hK, hne⟩ => (he.verOther i sk (.inl hne)).trans (h.syncVer i sk hw hK),
    fun sk hw ⟨hK, hne⟩ => (he.chOther sk (.inl hne)).trans (h.pubCh sk hw hK),
    fun sk hw ⟨hK, hne⟩ => (he.respOther sk (.inl hne)).trans (h.pubResp sk hw hK),
    fun i v k' r ⟨hK, hne⟩ hk' hr =>
      (he.mhBits i w (.mask v k' r) ⟨hk', hr⟩ (.inr fun _ _ heq => by
        cases heq
        exact hne rfl)).trans (h.mhMask i v k' r hK hk' hr),
    fun e role k' r ⟨hK, hne⟩ hk' hr =>
      (he.pBits e role w (.mask k' r) ⟨hk', hr⟩ (.inr fun _ heq => by
        cases heq
        exact hne rfl)).trans (h.pMask e role k' r hK hk' hr)⟩

/-- `SyncFresh` is preserved when sync fields and mask-slot bits are unchanged. -/
theorem SyncFresh.of_eq {w : ℕ} {K : AuthGMWSyncKind → Prop}
    {st st' : AuthGMWHybridState 3} {sub sub' : AuthGMWSubState 3 cap κ ∅}
    (h : SyncFresh w K st sub)
    (hsm : ∀ i, (st'.party i).syncMaskCommitted = (st.party i).syncMaskCommitted)
    (hsv : ∀ i, (st'.party i).syncVerified = (st.party i).syncVerified)
    (hpub : st'.pub = st.pub)
    (hmh : ∀ i v k r, k.inBounds κ → r < κ + 1 →
      ((mhSt sub').bank i).bits (mpGMWMultiSlot 3 κ w (.mask v k r)) =
        ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ w (.mask v k r)))
    (hp : ∀ e role k r, k.inBounds κ → r < κ + 1 →
      ((pairSt sub' e).hcomAnd.hcom.bank role).bits (mpGMWPairSlot κ w (.mask k r)) =
        ((pairSt sub e).hcomAnd.hcom.bank role).bits (mpGMWPairSlot κ w (.mask k r))) :
    SyncFresh w K st' sub' :=
  ⟨fun i sk hw hK => (congrFun (hsm i) sk).trans (h.syncMask i sk hw hK),
    fun i sk hw hK => (congrFun (hsv i) sk).trans (h.syncVer i sk hw hK),
    fun sk hw hK => hpub ▸ h.pubCh sk hw hK,
    fun sk hw hK => hpub ▸ h.pubResp sk hw hK,
    fun i v k r hK hk hr => (hmh i v k r hk hr).trans (h.mhMask i v k r hK hk hr),
    fun e role k r hK hk hr => (hp e role k r hk hr).trans (h.pMask e role k r hK hk hr)⟩

/-- Party-state update modifying only non-sync, non-open, non-sacrifice fields of wire `w`. -/
@[expose] def PartyOnlyWire (w : ℕ) (p p' : AuthGMWPartyState 3) : Prop :=
  p'.aborted = p.aborted ∧ p'.zeroCommitted = p.zeroCommitted ∧
  (∀ w', w' ≠ w → p'.wireCmd w' = p.wireCmd w' ∧ p'.started w' = p.started w' ∧
    p'.shareCommitted w' = p.shareCommitted w' ∧ p'.share w' = p.share w' ∧
    p'.ready w' = p.ready w') ∧
  p'.opened = p.opened ∧ p'.openVote = p.openVote ∧ p'.openStarted = p.openStarted ∧
  p'.openSent = p.openSent ∧ p'.sacStarted = p.sacStarted ∧
  p'.sacProdCommitted = p.sacProdCommitted ∧ p'.sacCoinCommitted = p.sacCoinCommitted ∧
  p'.sacCoinOpened = p.sacCoinOpened ∧ p'.sacDOpened = p.sacDOpened ∧
  p'.sacVOpened = p.sacVOpened ∧ p'.sacVerified = p.sacVerified ∧
  p'.syncMaskCommitted = p.syncMaskCommitted ∧ p'.syncVerified = p.syncVerified

/-- Reflexivity of `PartyOnlyWire`. -/
theorem PartyOnlyWire.refl (w : ℕ) (p : AuthGMWPartyState 3) : PartyOnlyWire w p p :=
  ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

/-- Facts about wires other than `w` (and `HonestBase`) transfer from `(st, sub)` to
`(st', sub')`. -/
structure WireFrame (w : ℕ) (st st' : AuthGMWHybridState 3)
    (sub sub' : AuthGMWSubState 3 cap κ ∅) : Prop where
  /-- Base facts transfer. -/
  base : HonestBase st sub → HonestBase st' sub'
  /-- Freshness of other wires transfers. -/
  fresh : ∀ w', w' ≠ w → WireFresh w' st sub → WireFresh w' st' sub'
  /-- Sharings of other wires transfer. -/
  shared : ∀ w' op s, w' ≠ w → WireShared w' op s st sub → WireShared w' op s st' sub'
  /-- Readiness of other wires is unchanged. -/
  ready : ∀ i w', w' ≠ w → (st'.party i).ready w' = (st.party i).ready w'

/-- Reflexivity of `WireFrame`. -/
theorem WireFrame.refl (w : ℕ) (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) :
    WireFrame w st st sub sub :=
  ⟨id, fun _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ => rfl⟩

/-- Transitivity of `WireFrame`. -/
theorem WireFrame.trans {w : ℕ} {st₁ st₂ st₃ : AuthGMWHybridState 3}
    {sub₁ sub₂ sub₃ : AuthGMWSubState 3 cap κ ∅} (h₁ : WireFrame w st₁ st₂ sub₁ sub₂)
    (h₂ : WireFrame w st₂ st₃ sub₂ sub₃) : WireFrame w st₁ st₃ sub₁ sub₃ :=
  ⟨fun h => h₂.base (h₁.base h), fun w' hw h => h₂.fresh w' hw (h₁.fresh w' hw h),
    fun w' op s hw h => h₂.shared w' op s hw (h₁.shared w' op s hw h),
    fun i w' hw => (h₂.ready i w' hw).trans (h₁.ready i w' hw)⟩

/-- Construct `WireFrame w` from a `PartyOnlyWire w` update and wire-`w`-only subroutine changes. -/
theorem WireFrame.of_parts {w : ℕ} {st st' : AuthGMWHybridState 3}
    {sub sub' : AuthGMWSubState 3 cap κ ∅}
    (hwf : AuthGMWSubWF cap κ ∅ sub → AuthGMWSubWF cap κ ∅ sub')
    (hp : ∀ i, PartyOnlyWire w (st.party i) (st'.party i)) (hpub : st'.pub = st.pub)
    (hzero : ∀ e r, ((pairSt sub' e).hcomAnd.hcom.bank r).bits mpGMWPairZero =
      ((pairSt sub e).hcomAnd.hcom.bank r).bits mpGMWPairZero)
    (hmh : ∀ i w' sl, w' ≠ w → sl.inBounds κ →
      ((mhSt sub').bank i).bits (mpGMWMultiSlot 3 κ w' sl) =
        ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ w' sl))
    (hpb : ∀ e r w' sl, w' ≠ w → sl.inBounds κ →
      ((pairSt sub' e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w' sl) =
        ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w' sl))
    (hpa : ∀ e r w' sl, w' ≠ w → sl.inBounds κ →
      (pairSt sub' e).hcomAnd.andSlots r (mpGMWPairSlot κ w' sl) =
        (pairSt sub e).hcomAnd.andSlots r (mpGMWPairSlot κ w' sl))
    (hpm : ∀ e w' m, w' ≠ w → m.inBounds κ →
      (pairSt sub' e).mulSlots (mpGMWMulId κ w' m) =
        (pairSt sub e).mulSlots (mpGMWMulId κ w' m)) :
    WireFrame w st st' sub sub' := by
  refine ⟨fun hb => ⟨hwf hb.wf, fun i => (hp i).1.trans (hb.aborted i),
      fun i => (hp i).2.1.trans (hb.zeroCommitted i),
      fun e r => (hzero e r).trans (hb.zeroSlot e r)⟩,
    fun w' hw' hf => ?_, fun w' op s hw' hs => ?_, fun i w' hw' => ((hp i).2.2.1 w' hw').2.2.2.2⟩
  · refine ⟨fun i => ((hp i).2.2.1 w' hw').1.trans (hf.wireCmd i),
      fun i => ((hp i).2.2.1 w' hw').2.1.trans (hf.started i),
      fun i => ((hp i).2.2.1 w' hw').2.2.1.trans (hf.shareCommitted i),
      fun i => ((hp i).2.2.1 w' hw').2.2.2.2.trans (hf.ready i),
      fun i => (congrFun (hp i).2.2.2.1 w').trans (hf.opened i),
      fun i r => (congrFun (hp i).2.2.2.2.1 (w', r)).trans (hf.openVote i r),
      fun i r => (congrFun (hp i).2.2.2.2.2.1 (w', r)).trans (hf.openStarted i r),
      fun i r => (congrFun (hp i).2.2.2.2.2.2.1 (w', r)).trans (hf.openSent i r),
      fun i t => (congrFun (hp i).2.2.2.2.2.2.2.1 (w', t)).trans (hf.sacStarted i t),
      fun i t => (congrFun (hp i).2.2.2.2.2.2.2.2.1 (w', t)).trans (hf.sacProdCommitted i t),
      fun i t => (congrFun (hp i).2.2.2.2.2.2.2.2.2.1 (w', t)).trans (hf.sacCoinCommitted i t),
      fun i t => (congrFun (hp i).2.2.2.2.2.2.2.2.2.2.1 (w', t)).trans (hf.sacCoinOpened i t),
      fun i t => (congrFun (hp i).2.2.2.2.2.2.2.2.2.2.2.1 (w', t)).trans (hf.sacDOpened i t),
      fun i t => (congrFun (hp i).2.2.2.2.2.2.2.2.2.2.2.2.1 (w', t)).trans (hf.sacVOpened i t),
      fun i t => (congrFun (hp i).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (w', t)).trans (hf.sacVerified i t),
      fun i sk hsk => (congrFun (hp i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 sk).trans
        (hf.syncMask i sk hsk),
      fun i sk hsk => (congrFun (hp i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 sk).trans
        (hf.syncVer i sk hsk),
      fun sk hsk => hpub ▸ hf.pubCh sk hsk, fun sk hsk => hpub ▸ hf.pubResp sk hsk,
      fun i sl hsl => (hmh i w' sl hw' hsl).trans (hf.mhBits i sl hsl),
      fun e r sl hsl => (hpb e r w' sl hw' hsl).trans (hf.pBits e r sl hsl),
      fun e r sl hsl => (hpa e r w' sl hw' hsl).trans (hf.pAnd e r sl hsl),
      fun e m hm => (hpm e w' m hw' hm).trans (hf.pMul e m hm)⟩
  · exact ⟨fun i => ((hp i).2.2.1 w' hw').1.trans (hs.wireCmd i),
      fun i => ((hp i).2.2.1 w' hw').2.1.trans (hs.started i),
      fun i => ((hp i).2.2.1 w' hw').2.2.1.trans (hs.shareCommitted i),
      fun i => ((hp i).2.2.1 w' hw').2.2.2.1.trans (hs.share i),
      fun i => (hmh i w' .share hw' trivial).trans (hs.mhShare i),
      fun i j hij => (hpb _ _ w' .share hw' trivial).trans (hs.pShare i j hij)⟩

/-- `WireFrame w` for updating a single party via `PartyOnlyWire w`. -/
theorem WireFrame.updParty {w : ℕ} {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (i : Fin 3) {p : AuthGMWPartyState 3} (hp : PartyOnlyWire w (st.party i) p) :
    WireFrame w st (st.updParty i p) sub sub :=
  WireFrame.of_parts id (fun j => by
    by_cases h : j = i
    · subst h
      simpa [AuthGMWHybridState.updParty] using hp
    · simpa [AuthGMWHybridState.updParty, h] using PartyOnlyWire.refl w (st.party j))
    rfl (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)

/-- `SyncEffect k w` induces `WireFrame w`. -/
theorem SyncEffect.wireFrame {k : AuthGMWSyncKind} {w : ℕ} {st st' : AuthGMWHybridState 3}
    {sub sub' : AuthGMWSubState 3 cap κ ∅} (he : SyncEffect k w st st' sub sub') :
    WireFrame w st st' sub sub' := by
  obtain ⟨M, B, V, hparty⟩ := he.party
  refine ⟨fun hb => ⟨he.wf, fun i => by simpa only [hparty i] using hb.aborted i,
      fun i => by simpa only [hparty i] using hb.zeroCommitted i,
      fun e r => (he.pZero e r).trans (hb.zeroSlot e r)⟩,
    fun w' hw' hf => ?_, fun w' op s hw' hs => ?_, fun i w' _ => by rw [hparty i]⟩
  · refine ⟨fun i => by simpa only [hparty i] using hf.wireCmd i,
      fun i => by simpa only [hparty i] using hf.started i,
      fun i => by simpa only [hparty i] using hf.shareCommitted i,
      fun i => by simpa only [hparty i] using hf.ready i,
      fun i => by simpa only [hparty i] using hf.opened i,
      fun i r => by simpa only [hparty i] using hf.openVote i r,
      fun i r => by simpa only [hparty i] using hf.openStarted i r,
      fun i r => by simpa only [hparty i] using hf.openSent i r,
      fun i t => by simpa only [hparty i] using hf.sacStarted i t,
      fun i t => by simpa only [hparty i] using hf.sacProdCommitted i t,
      fun i t => by simpa only [hparty i] using hf.sacCoinCommitted i t,
      fun i t => by simpa only [hparty i] using hf.sacCoinOpened i t,
      fun i t => by simpa only [hparty i] using hf.sacDOpened i t,
      fun i t => by simpa only [hparty i] using hf.sacVOpened i t,
      fun i t => by simpa only [hparty i] using hf.sacVerified i t,
      fun i sk hsk => (he.maskOther i sk (.inr (hsk ▸ hw'))).trans (hf.syncMask i sk hsk),
      fun i sk hsk => (he.verOther i sk (.inr (hsk ▸ hw'))).trans (hf.syncVer i sk hsk),
      fun sk hsk => (he.chOther sk (.inr (hsk ▸ hw'))).trans (hf.pubCh sk hsk),
      fun sk hsk => (he.respOther sk (.inr (hsk ▸ hw'))).trans (hf.pubResp sk hsk),
      fun i sl hsl => (he.mhBits i w' sl hsl (.inl hw')).trans (hf.mhBits i sl hsl),
      fun e r sl hsl => (he.pBits e r w' sl hsl (.inl hw')).trans (hf.pBits e r sl hsl),
      fun e r sl hsl => (congrFun (congrFun (he.pAnd e) r) _).trans (hf.pAnd e r sl hsl),
      fun e m hm => (congrFun (he.pMul e) _).trans (hf.pMul e m hm)⟩
  · exact ⟨fun i => by simpa only [hparty i] using hs.wireCmd i,
      fun i => by simpa only [hparty i] using hs.started i,
      fun i => by simpa only [hparty i] using hs.shareCommitted i,
      fun i => by simpa only [hparty i] using hs.share i,
      fun i => (he.mhBits i w' .share trivial (.inl hw')).trans (hs.mhShare i),
      fun i j hij => (he.pBits _ _ w' .share trivial (.inl hw')).trans (hs.pShare i j hij)⟩

/-- `SyncEffect k w` preserves `WireShared` on any wire (including `w` itself). -/
theorem SyncEffect.wireShared {k : AuthGMWSyncKind} {w w' : ℕ} {op : AuthGMWWireOp 3}
    {s : Fin 3 → Bool} {st st' : AuthGMWHybridState 3} {sub sub' : AuthGMWSubState 3 cap κ ∅}
    (he : SyncEffect k w st st' sub sub') (hs : WireShared w' op s st sub) :
    WireShared w' op s st' sub' := by
  obtain ⟨_, _, _, hparty⟩ := he.party
  refine ⟨fun i => by simpa only [hparty i] using hs.wireCmd i,
    fun i => by simpa only [hparty i] using hs.started i,
    fun i => by simpa only [hparty i] using hs.shareCommitted i,
    fun i => by simpa only [hparty i] using hs.share i,
    fun i => (he.mhBits i w' .share trivial (.inr fun _ _ h => by cases h)).trans (hs.mhShare i),
    fun i j hij =>
      (he.pBits _ _ w' .share trivial (.inr fun _ h => by cases h)).trans (hs.pShare i j hij)⟩

/-- `SyncEffect k w` preserves `OpenFresh`. -/
theorem SyncEffect.openFresh {k : AuthGMWSyncKind} {w : ℕ} {st st' : AuthGMWHybridState 3}
    {sub sub' : AuthGMWSubState 3 cap κ ∅} (he : SyncEffect k w st st' sub sub')
    (ho : OpenFresh st sub) : OpenFresh st' sub' := by
  obtain ⟨_, _, _, hparty⟩ := he.party
  refine ⟨fun i r => by simpa only [hparty i] using ho.openVote i r,
    fun i r => by simpa only [hparty i] using ho.openStarted i r,
    fun i r => by simpa only [hparty i] using ho.openSent i r,
    fun i => by simpa only [hparty i] using ho.opened i,
    fun e r rr =>
      (he.pBits e r 2 (.pad rr) trivial (.inr fun _ h => by cases h)).trans (ho.pBits e r rr),
    fun e rr => (congrFun (he.pMul e) _).trans (ho.pMul e rr)⟩

/-- `SyncEffect k 2` preserves `SacFresh fresh` whenever `k` is not `.sacMask t'` for `t' ≥ fresh`.
-/
theorem SyncEffect.sacFresh {k : AuthGMWSyncKind} {fresh : ℕ} {st st' : AuthGMWHybridState 3}
    {sub sub' : AuthGMWSubState 3 cap κ ∅} (he : SyncEffect k 2 st st' sub sub')
    (hk : ∀ t', fresh ≤ t' → AuthGMWSyncKind.sacMask t' ≠ k) (hs : SacFresh fresh st sub) :
    SacFresh fresh st' sub' := by
  obtain ⟨_, _, _, hparty⟩ := he.party
  refine ⟨fun i t' ht' => by simpa only [hparty i] using hs.sacStarted i t' ht',
    fun i t' ht' => by simpa only [hparty i] using hs.sacProdCommitted i t' ht',
    fun i t' ht' => by simpa only [hparty i] using hs.sacCoinCommitted i t' ht',
    fun i t' ht' => by simpa only [hparty i] using hs.sacCoinOpened i t' ht',
    fun i t' ht' => by simpa only [hparty i] using hs.sacDOpened i t' ht',
    fun i t' ht' => by simpa only [hparty i] using hs.sacVOpened i t' ht',
    fun i t' ht' => by simpa only [hparty i] using hs.sacVerified i t' ht',
    fun i s v t' r ht' => (he.maskOther i _ (.inl (hk t' ht'))).trans (hs.syncMask i s v t' r ht'),
    fun i s v t' r ht' => (he.verOther i _ (.inl (hk t' ht'))).trans (hs.syncVer i s v t' r ht'),
    fun s v t' r ht' => (he.chOther _ (.inl (hk t' ht'))).trans (hs.pubCh s v t' r ht'),
    fun s v t' r ht' => (he.respOther _ (.inl (hk t' ht'))).trans (hs.pubResp s v t' r ht'),
    fun i t' ht' htk =>
      ⟨(he.mhBits i 2 (.sacMask t') htk (.inr fun _ _ h => by cases h)).trans
          (hs.mhBits i t' ht' htk).1,
        (he.mhBits i 2 (.sacProd t') htk (.inr fun _ _ h => by cases h)).trans
          (hs.mhBits i t' ht' htk).2.1,
        (he.mhBits i 2 (.sacCoin t') htk (.inr fun _ _ h => by cases h)).trans
          (hs.mhBits i t' ht' htk).2.2⟩,
    fun i v t' r ht' htk hr =>
      (he.mhBits i 2 (.mask v (.sacMask t') r) ⟨htk, hr⟩ (.inr fun _ _ h => by
        cases h
        exact hk t' ht' rfl)).trans (hs.mhMask i v t' r ht' htk hr),
    fun e r t' ht' htk =>
      ⟨(he.pBits e r 2 (.sacMask t') htk (.inr fun _ h => by cases h)).trans
          (hs.pBits e r t' ht' htk).1,
        (he.pBits e r 2 (.sacMulAY t') htk (.inr fun _ h => by cases h)).trans
          (hs.pBits e r t' ht' htk).2.1,
        (he.pBits e r 2 (.sacMulYA t') htk (.inr fun _ h => by cases h)).trans
          (hs.pBits e r t' ht' htk).2.2⟩,
    fun e r t' r' ht' htk hr' =>
      (he.pBits e r 2 (.mask (.sacMask t') r') ⟨htk, hr'⟩ (.inr fun _ h => by
        cases h
        exact hk t' ht' rfl)).trans (hs.pMask e r t' r' ht' htk hr'),
    fun e t' ht' htk => by
      rw [he.pMul e]
      exact hs.pMul e t' ht' htk⟩

/-- Non-sacrifice AND-gate verification checks completed on wire `2 = and 0 1`. -/
structure AndChecks (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  /-- All `share`, `locAnd`, and `cross` sync rounds verified between every distinct pair. -/
  sync : ∀ i j r, i ≠ j → r < κ + 1 →
    (st.party i).syncVerified ⟨j, i, .share, 2, r⟩ = true ∧
    (st.party i).syncVerified ⟨j, i, .locAnd, 2, r⟩ = true ∧
    (st.party i).syncVerified ⟨j, i, .cross, 2, r⟩ = true
  /-- All six pairwise local-AND proofs are verified. -/
  andVer : ∀ e r, (pairSt sub e).hcomAnd.andSlots r (mpGMWPairSlot κ 2 .locAnd) =
    .verified (mpGMWPairSlot κ 0 .share) (mpGMWPairSlot κ 1 .share)
  /-- All six pairwise `mpGMWPairLinCross` openings equal `some false`. -/
  crossOp : ∀ e r, ((pairSt sub e).hcomAnd.hcom.bank r).opened (mpGMWPairLinCross κ 2) = some false
  /-- All six pairwise `mpGMWPairLinCross` openings are delivered. -/
  crossDel : ∀ e r,
    ((pairSt sub e).hcomAnd.hcom.bank r).openDelivered (mpGMWPairLinCross κ 2) = true
  /-- All three `fMultiHCom` `mpGMWLinAnd` openings equal `some false`. -/
  linOp : ∀ j, ((mhSt sub).bank j).opened (mpGMWLinAnd κ 2 j) = some false
  /-- All six `fMultiHCom` `mpGMWLinAnd` openings are delivered. -/
  linDel : ∀ i j, i ≠ j → ((mhSt sub).bank j).openDelivered (mpGMWLinAnd κ 2 j, i) = true

/-- Loop invariant across the `κ + 1` honest sacrifice rounds on wire `2 = and 0 1`: rounds
`< done` are verified by all three parties, and rounds `≥ fresh` are untouched. -/
structure SacInv (x y z : Fin 3 → Bool) (done fresh : ℕ)
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  /-- Base invariants. -/
  base : HonestBase st sub
  /-- Wire `0` shared as `x`. -/
  w0 : WireShared 0 (.input 0) x st sub
  /-- Wire `1` shared as `y`. -/
  w1 : WireShared 1 (.input 1) y st sub
  /-- Wire `2` shared as `z`. -/
  w2 : WireShared 2 (.gate (.and 0 1)) z st sub
  /-- Wire `2` not yet finalized. -/
  notReady2 : ∀ i, (st.party i).ready 2 = false
  /-- Non-sacrifice AND checks completed. -/
  checks : AndChecks st sub
  /-- Wire `2` opening untouched. -/
  openFresh : OpenFresh st sub
  /-- Sacrifice rounds `< done` verified by every party. -/
  sacDone : ∀ i t, t < done → (st.party i).sacVerified (2, t) = true
  /-- Sacrifice rounds `≥ fresh` untouched. -/
  sacFresh : SacFresh fresh st sub

/-- Party-state update modifying only sacrifice fields of round `(2, t)`. -/
@[expose] def PartyOnlySac (t : ℕ) (p p' : AuthGMWPartyState 3) : Prop :=
  p'.aborted = p.aborted ∧ p'.zeroCommitted = p.zeroCommitted ∧
  p'.wireCmd = p.wireCmd ∧ p'.started = p.started ∧ p'.shareCommitted = p.shareCommitted ∧
  p'.share = p.share ∧ p'.ready = p.ready ∧ p'.opened = p.opened ∧
  p'.openVote = p.openVote ∧ p'.openStarted = p.openStarted ∧ p'.openSent = p.openSent ∧
  p'.syncMaskCommitted = p.syncMaskCommitted ∧ p'.syncVerified = p.syncVerified ∧
  (∀ t', t' ≠ t → p'.sacStarted (2, t') = p.sacStarted (2, t') ∧
    p'.sacProdCommitted (2, t') = p.sacProdCommitted (2, t') ∧
    p'.sacCoinCommitted (2, t') = p.sacCoinCommitted (2, t') ∧
    p'.sacCoinOpened (2, t') = p.sacCoinOpened (2, t') ∧
    p'.sacDOpened (2, t') = p.sacDOpened (2, t') ∧
    p'.sacVOpened (2, t') = p.sacVOpened (2, t') ∧
    p'.sacVerified (2, t') = p.sacVerified (2, t'))

/-- Reflexivity of `PartyOnlySac`. -/
theorem PartyOnlySac.refl (t : ℕ) (p : AuthGMWPartyState 3) : PartyOnlySac t p p :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem SacFresh.weaken {t : ℕ} {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacFresh t st sub) : SacFresh (t + 1) st sub :=
  ⟨fun i t' ht => h.sacStarted i t' (by omega), fun i t' ht => h.sacProdCommitted i t' (by omega),
    fun i t' ht => h.sacCoinCommitted i t' (by omega),
    fun i t' ht => h.sacCoinOpened i t' (by omega), fun i t' ht => h.sacDOpened i t' (by omega),
    fun i t' ht => h.sacVOpened i t' (by omega), fun i t' ht => h.sacVerified i t' (by omega),
    fun i s v t' r ht => h.syncMask i s v t' r (by omega),
    fun i s v t' r ht => h.syncVer i s v t' r (by omega),
    fun s v t' r ht => h.pubCh s v t' r (by omega),
    fun s v t' r ht => h.pubResp s v t' r (by omega),
    fun i t' ht htk => h.mhBits i t' (by omega) htk,
    fun i v t' r ht htk hr => h.mhMask i v t' r (by omega) htk hr,
    fun e r t' ht htk => h.pBits e r t' (by omega) htk,
    fun e r t' r' ht htk hr => h.pMask e r t' r' (by omega) htk hr,
    fun e t' ht htk => h.pMul e t' (by omega) htk⟩

/-- Weaken `SacInv x y z t t` to `SacInv x y z t (t + 1)` at the start of round `t`. -/
theorem SacInv.weaken_fresh {x y z : Fin 3 → Bool} {t : ℕ} {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} (h : SacInv x y z t t st sub) :
    SacInv x y z t (t + 1) st sub :=
  { h with sacFresh := h.sacFresh.weaken }

/-- Upgrade `SacInv x y z t (t + 1)` to `SacInv x y z (t + 1) (t + 1)` once all parties verify
round `t`. -/
theorem SacInv.step_done {x y z : Fin 3 → Bool} {t : ℕ} {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} (h : SacInv x y z t (t + 1) st sub)
    (hv : ∀ i, (st.party i).sacVerified (2, t) = true) :
    SacInv x y z (t + 1) (t + 1) st sub :=
  { h with
    sacDone := fun i t' ht' => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt | rfl
      · exact h.sacDone i t' hlt
      · exact hv i }

/-- `SacInv x y z t (t + 1)` is preserved by a `PartyOnlySac t` update to party `i`. -/
theorem SacInv.updParty {x y z : Fin 3 → Bool} {t : ℕ} {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} (h : SacInv x y z t (t + 1) st sub)
    (i : Fin 3) {p : AuthGMWPartyState 3} (hp : PartyOnlySac t (st.party i) p) :
    SacInv x y z t (t + 1) (st.updParty i p) sub := by
  have hall : ∀ j, PartyOnlySac t (st.party j) ((st.updParty i p).party j) := fun j => by
    by_cases hj : j = i
    · subst hj
      simpa [AuthGMWHybridState.updParty] using hp
    · simpa [AuthGMWHybridState.updParty, hj] using PartyOnlySac.refl t (st.party j)
  have hws : ∀ {w op s}, WireShared w op s st sub → WireShared w op s (st.updParty i p) sub :=
    fun hw => ⟨fun j => (congrFun (hall j).2.2.1 _).trans (hw.wireCmd j),
      fun j => (congrFun (hall j).2.2.2.1 _).trans (hw.started j),
      fun j => (congrFun (hall j).2.2.2.2.1 _).trans (hw.shareCommitted j),
      fun j => (congrFun (hall j).2.2.2.2.2.1 _).trans (hw.share j), hw.mhShare, hw.pShare⟩
  have hsac := fun j t' (hne : t' ≠ t) =>
    (hall j).2.2.2.2.2.2.2.2.2.2.2.2.2 t' hne
  refine ⟨⟨h.base.wf, fun j => (hall j).1.trans (h.base.aborted j),
      fun j => (hall j).2.1.trans (h.base.zeroCommitted j), h.base.zeroSlot⟩,
    hws h.w0, hws h.w1, hws h.w2,
    fun j => (congrFun (hall j).2.2.2.2.2.2.1 2).trans (h.notReady2 j),
    { h.checks with
      sync := fun a b r hab hr => by
        rw [(hall a).2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact h.checks.sync a b r hab hr },
    ⟨fun j r => (congrFun (hall j).2.2.2.2.2.2.2.2.1 (2, r)).trans (h.openFresh.openVote j r),
      fun j r => (congrFun (hall j).2.2.2.2.2.2.2.2.2.1 (2, r)).trans (h.openFresh.openStarted j r),
      fun j r => (congrFun (hall j).2.2.2.2.2.2.2.2.2.2.1 (2, r)).trans (h.openFresh.openSent j r),
      fun j => (congrFun (hall j).2.2.2.2.2.2.2.1 2).trans (h.openFresh.opened j),
      h.openFresh.pBits, h.openFresh.pMul⟩,
    fun j t' ht' => (hsac j t' (by omega)).2.2.2.2.2.2.trans (h.sacDone j t' ht'),
    { h.sacFresh with
      sacStarted := fun j t' ht' => (hsac j t' (by omega)).1.trans (h.sacFresh.sacStarted j t' ht')
      sacProdCommitted := fun j t' ht' =>
        (hsac j t' (by omega)).2.1.trans (h.sacFresh.sacProdCommitted j t' ht')
      sacCoinCommitted := fun j t' ht' =>
        (hsac j t' (by omega)).2.2.1.trans (h.sacFresh.sacCoinCommitted j t' ht')
      sacCoinOpened := fun j t' ht' =>
        (hsac j t' (by omega)).2.2.2.1.trans (h.sacFresh.sacCoinOpened j t' ht')
      sacDOpened := fun j t' ht' =>
        (hsac j t' (by omega)).2.2.2.2.1.trans (h.sacFresh.sacDOpened j t' ht')
      sacVOpened := fun j t' ht' =>
        (hsac j t' (by omega)).2.2.2.2.2.1.trans (h.sacFresh.sacVOpened j t' ht')
      sacVerified := fun j t' ht' =>
        (hsac j t' (by omega)).2.2.2.2.2.2.trans (h.sacFresh.sacVerified j t' ht')
      syncMask := fun j s v t' r ht' =>
        (congrFun (hall j).2.2.2.2.2.2.2.2.2.2.2.1 _).trans (h.sacFresh.syncMask j s v t' r ht')
      syncVer := fun j s v t' r ht' =>
        (congrFun (hall j).2.2.2.2.2.2.2.2.2.2.2.2.1 _).trans (h.sacFresh.syncVer j s v t' r ht') }⟩

private theorem SacInv.of_mh {x y z : Fin 3 → Bool} {t : ℕ} {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} (h : SacInv x y z t (t + 1) st sub)
    (mh : MultiHComState 3)
    (hwf : AuthGMWSubWF cap κ ∅ (Function.update sub 0 mh))
    (hbits : ∀ i w sl, sl.inBounds κ →
      (w ≠ 2 ∨ (sl ≠ .sacMask t ∧ sl ≠ .sacProd t ∧ sl ≠ .sacCoin t)) →
      (mh.bank i).bits (mpGMWMultiSlot 3 κ w sl) =
        ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ w sl))
    (hlinOp : ∀ j, (mh.bank j).opened (mpGMWLinAnd κ 2 j) =
      ((mhSt sub).bank j).opened (mpGMWLinAnd κ 2 j))
    (hlinDel : ∀ i j, ((mhSt sub).bank j).openDelivered (mpGMWLinAnd κ 2 j, i) = true →
      (mh.bank j).openDelivered (mpGMWLinAnd κ 2 j, i) = true) :
    SacInv x y z t (t + 1) st (Function.update sub 0 mh) := by
  have hsh : ∀ {w op s}, WireShared w op s st sub →
      WireShared w op s st (Function.update sub 0 mh) := fun {w _ _} hw =>
    { hw with
      mhShare := fun i => by
        rw [mhSt_update_zero, hbits i w .share trivial
          (.inr ⟨(by rintro ⟨⟩), (by rintro ⟨⟩), (by rintro ⟨⟩)⟩)]
        exact hw.mhShare i
      pShare := fun i j hij => by
        rw [pairSt_update_zero]
        exact hw.pShare i j hij }
  refine ⟨⟨hwf, h.base.aborted, h.base.zeroCommitted, fun e r => by
      rw [pairSt_update_zero]
      exact h.base.zeroSlot e r⟩,
    hsh h.w0, hsh h.w1, hsh h.w2, h.notReady2,
    ⟨h.checks.sync,
      fun e r => by rw [pairSt_update_zero, h.checks.andVer e r],
      fun e r => by rw [pairSt_update_zero, h.checks.crossOp e r],
      fun e r => by rw [pairSt_update_zero, h.checks.crossDel e r],
      fun j => by rw [mhSt_update_zero, hlinOp j, h.checks.linOp j],
      fun i j hij => by simpa only [mhSt_update_zero] using hlinDel i j (h.checks.linDel i j hij)⟩,
    { h.openFresh with
      pBits := fun e r rr => by rw [pairSt_update_zero, h.openFresh.pBits e r rr]
      pMul := fun e rr => by rw [pairSt_update_zero, h.openFresh.pMul e rr] },
    h.sacDone,
    { h.sacFresh with
      mhBits := fun i t' ht' htk => by
        rw [mhSt_update_zero]
        refine ⟨(hbits i 2 (.sacMask t') htk (.inr ⟨?_, (by rintro ⟨⟩),
            (by rintro ⟨⟩)⟩)).trans (h.sacFresh.mhBits i t' ht' htk).1,
          (hbits i 2 (.sacProd t') htk (.inr ⟨(by rintro ⟨⟩), ?_,
            (by rintro ⟨⟩)⟩)).trans (h.sacFresh.mhBits i t' ht' htk).2.1,
          (hbits i 2 (.sacCoin t') htk (.inr ⟨(by rintro ⟨⟩), (by rintro ⟨⟩),
            ?_⟩)).trans (h.sacFresh.mhBits i t' ht' htk).2.2⟩
        all_goals
          rintro ⟨⟩
          omega
      mhMask := fun i v t' r ht' htk hr => by
        rw [mhSt_update_zero, hbits i 2 (.mask v (.sacMask t') r) ⟨htk, hr⟩
          (.inr ⟨(by rintro ⟨⟩), (by rintro ⟨⟩), (by rintro ⟨⟩)⟩)]
        exact h.sacFresh.mhMask i v t' r ht' htk hr
      pBits := fun e r t' ht' htk => by
        rw [pairSt_update_zero]
        exact h.sacFresh.pBits e r t' ht' htk
      pMask := fun e r t' r' ht' htk hr => by
        rw [pairSt_update_zero]
        exact h.sacFresh.pMask e r t' r' ht' htk hr
      pMul := fun e t' ht' htk => by
        rw [pairSt_update_zero]
        exact h.sacFresh.pMul e t' ht' htk }⟩

/-- `SacInv x y z t (t + 1)` is preserved by a round-`t`-only `fMultiHCom` bit commit at
`sl ∈ {sacMask t, sacProd t, sacCoin t}`. -/
theorem SacInv.of_mhBit {x y z : Fin 3 → Bool} {t : ℕ} (ht : t < κ + 1)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacInv x y z t (t + 1) st sub) (i : Fin 3) (sl : AuthGMWMultiSlot 3) (b : Bool)
    (hsl : sl = .sacMask t ∨ sl = .sacProd t ∨ sl = .sacCoin t) :
    SacInv x y z t (t + 1) st (Function.update sub 0 (mhUpdBank (sub 0) i fun bk =>
      { bk with bits := Function.update bk.bits (mpGMWMultiSlot 3 κ 2 sl) (some b) })) := by
  have hslB : sl.inBounds κ := by rcases hsl with rfl | rfl | rfl <;> exact ht
  refine h.of_mh (mhUpdBank (mhSt sub) i fun bk =>
      { bk with bits := Function.update bk.bits (mpGMWMultiSlot 3 κ 2 sl) (some b) })
    (h.base.wf.mhUpd i _ (fun _ => rfl) (fun _ => rfl))
    (fun j w sl' hsl' hne => ?_) (fun j => ?_) (fun a j hd => ?_)
  · by_cases hj : j = i
    · subst hj
      have hns : mpGMWMultiSlot 3 κ w sl' ≠ mpGMWMultiSlot 3 κ 2 sl :=
        mpGMWMultiSlot_ne_of hsl' hslB (hne.imp id fun ⟨h1, h2, h3⟩ => by
          rcases hsl with rfl | rfl | rfl
          · exact h1
          · exact h2
          · exact h3)
      rw [mhUpdBank_self]
      exact Function.update_of_ne hns _ _
    · rw [mhUpdBank_ne _ hj]
  · by_cases hj : j = i
    · subst hj
      rw [mhUpdBank_self]
    · rw [mhUpdBank_ne _ hj]
  · by_cases hj : j = i
    · subst hj
      rw [mhUpdBank_self]
      exact hd
    · rw [mhUpdBank_ne _ hj]
      exact hd

/-- `SacInv x y z t (t + 1)` is preserved by opening a list of length `≠ 4` in `fMultiHCom`. -/
theorem SacInv.of_mhOpen {x y z : Fin 3 → Bool} {t : ℕ}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacInv x y z t (t + 1) st sub) (i : Fin 3) {ids : List ℕ} (hlen : ids.length ≠ 4)
    (v : Bool) :
    SacInv x y z t (t + 1) st (Function.update sub 0 (mhUpdBank (sub 0) i fun bk =>
      { bk with opened := Function.update bk.opened ids (some v) })) := by
  refine h.of_mh (mhUpdBank (mhSt sub) i fun bk =>
      { bk with opened := Function.update bk.opened ids (some v) })
    (h.base.wf.mhUpd i _ (fun _ => rfl) (fun _ => rfl))
    (fun j _ _ _ _ => ?_) (fun j => ?_) (fun _ j hd => ?_)
  · by_cases hj : j = i
    · subst hj
      rw [mhUpdBank_self]
    · rw [mhUpdBank_ne _ hj]
  · by_cases hj : j = i
    · subst hj
      rw [mhUpdBank_self]
      exact Function.update_of_ne (mpGMWLinAnd_ne_of_length hlen) _ _
    · rw [mhUpdBank_ne _ hj]
  · by_cases hj : j = i
    · subst hj
      rw [mhUpdBank_self]
      exact hd
    · rw [mhUpdBank_ne _ hj]
      exact hd

/-- `SacInv x y z t (t + 1)` is preserved by `mhDelivComAll`. -/
theorem SacInv.of_mhDelivComAll {x y z : Fin 3 → Bool} {t : ℕ}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacInv x y z t (t + 1) st sub) (slot : ℕ) :
    SacInv x y z t (t + 1) st (Function.update sub 0 (mhDelivComAll slot (mhSt sub))) :=
  h.of_mh _ (h.base.wf.mhDelivComAll slot) (fun _ _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ hd => hd)

/-- `SacInv x y z t (t + 1)` is preserved by `mhDelivOpenAll`. -/
theorem SacInv.of_mhDelivOpenAll {x y z : Fin 3 → Bool} {t : ℕ}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : SacInv x y z t (t + 1) st sub) (ids : Fin 3 → List ℕ) :
    SacInv x y z t (t + 1) st (Function.update sub 0 (mhDelivOpenAll ids (mhSt sub))) :=
  h.of_mh _ (h.base.wf.mhDelivOpenAll ids) (fun _ _ _ _ _ => rfl) (fun _ => rfl) fun i j hd => by
    simp [mhDelivOpenAll, hd]

/-- `SacInv x y z t (t + 1)` is preserved by a round-`t`-only pairwise-session update. -/
theorem SacInv.of_pair {x y z : Fin 3 → Bool} {t : ℕ} {st : AuthGMWHybridState 3}
    {sub sub' : AuthGMWSubState 3 cap κ ∅} (h : SacInv x y z t (t + 1) st sub)
    (hwf : AuthGMWSubWF cap κ ∅ sub') (hmh : mhSt sub' = mhSt sub)
    (hzero : ∀ e r, ((pairSt sub' e).hcomAnd.hcom.bank r).bits mpGMWPairZero =
      ((pairSt sub e).hcomAnd.hcom.bank r).bits mpGMWPairZero)
    (hbits : ∀ e r w sl, sl.inBounds κ →
      (w ≠ 2 ∨ (sl ≠ .sacMask t ∧ sl ≠ .sacMulAY t ∧ sl ≠ .sacMulYA t)) →
      ((pairSt sub' e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl) =
        ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl))
    (hmul : ∀ e m, m.inBounds κ → m ≠ .sacAY t → m ≠ .sacYA t →
      (pairSt sub' e).mulSlots (mpGMWMulId κ 2 m) = (pairSt sub e).mulSlots (mpGMWMulId κ 2 m))
    (hand : ∀ e, (pairSt sub' e).hcomAnd.andSlots = (pairSt sub e).hcomAnd.andSlots)
    (hop : ∀ e r, ((pairSt sub' e).hcomAnd.hcom.bank r).opened =
      ((pairSt sub e).hcomAnd.hcom.bank r).opened)
    (hod : ∀ e r, ((pairSt sub' e).hcomAnd.hcom.bank r).openDelivered =
      ((pairSt sub e).hcomAnd.hcom.bank r).openDelivered) :
    SacInv x y z t (t + 1) st sub' := by
  have hsh : ∀ {w op s}, WireShared w op s st sub → WireShared w op s st sub' := fun {w _ _} hw =>
    { hw with
      mhShare := fun i => hmh ▸ hw.mhShare i
      pShare := fun i j hij =>
        (hbits _ _ w .share trivial (.inr ⟨(by rintro ⟨⟩), (by rintro ⟨⟩),
          (by rintro ⟨⟩)⟩)).trans (hw.pShare i j hij) }
  refine ⟨⟨hwf, h.base.aborted, h.base.zeroCommitted,
      fun e r => (hzero e r).trans (h.base.zeroSlot e r)⟩,
    hsh h.w0, hsh h.w1, hsh h.w2, h.notReady2,
    ⟨h.checks.sync,
      fun e r => (congrFun (congrFun (hand e) r) _).trans (h.checks.andVer e r),
      fun e r => (congrFun (hop e r) _).trans (h.checks.crossOp e r),
      fun e r => (congrFun (hod e r) _).trans (h.checks.crossDel e r),
      fun j => hmh ▸ h.checks.linOp j, fun i j hij => hmh ▸ h.checks.linDel i j hij⟩,
    { h.openFresh with
      pBits := fun e r rr =>
        (hbits e r 2 (.pad rr) trivial (.inr ⟨(by rintro ⟨⟩), (by rintro ⟨⟩),
          (by rintro ⟨⟩)⟩)).trans (h.openFresh.pBits e r rr)
      pMul := fun e rr =>
        (hmul e (.pad rr) trivial (by rintro ⟨⟩) (by rintro ⟨⟩)).trans
          (h.openFresh.pMul e rr) },
    h.sacDone,
    { h.sacFresh with
      mhBits := fun i t' ht' htk => hmh ▸ h.sacFresh.mhBits i t' ht' htk
      mhMask := fun i v t' r ht' htk hr => hmh ▸ h.sacFresh.mhMask i v t' r ht' htk hr
      pBits := fun e r t' ht' htk => by
        refine ⟨(hbits e r 2 (.sacMask t') htk (.inr ⟨?_, (by rintro ⟨⟩),
            (by rintro ⟨⟩)⟩)).trans (h.sacFresh.pBits e r t' ht' htk).1,
          (hbits e r 2 (.sacMulAY t') htk (.inr ⟨(by rintro ⟨⟩), ?_,
            (by rintro ⟨⟩)⟩)).trans (h.sacFresh.pBits e r t' ht' htk).2.1,
          (hbits e r 2 (.sacMulYA t') htk (.inr ⟨(by rintro ⟨⟩), (by rintro ⟨⟩),
            ?_⟩)).trans (h.sacFresh.pBits e r t' ht' htk).2.2⟩
        all_goals
          rintro ⟨⟩
          omega
      pMask := fun e r t' r' ht' htk hr =>
        (hbits e r 2 (.mask (.sacMask t') r') ⟨htk, hr⟩ (.inr ⟨(by rintro ⟨⟩),
          (by rintro ⟨⟩), (by rintro ⟨⟩)⟩)).trans (h.sacFresh.pMask e r t' r' ht' htk hr)
      pMul := fun e t' ht' htk => by
        refine ⟨(hmul e (.sacAY t') htk ?_ (by rintro ⟨⟩)).trans
            (h.sacFresh.pMul e t' ht' htk).1,
          (hmul e (.sacYA t') htk (by rintro ⟨⟩) ?_).trans
            (h.sacFresh.pMul e t' ht' htk).2⟩
        all_goals
          rintro ⟨⟩
          omega }⟩

/-- `SacInv x y z t (t + 1)` is preserved by `SyncEffect (.sacMask t) 2`. -/
theorem SacInv.of_sync {x y z : Fin 3 → Bool} {t : ℕ} {st st' : AuthGMWHybridState 3}
    {sub sub' : AuthGMWSubState 3 cap κ ∅} (h : SacInv x y z t (t + 1) st sub)
    (he : SyncEffect (.sacMask t) 2 st st' sub sub') :
    SacInv x y z t (t + 1) st' sub' := by
  obtain ⟨_, _, _, hparty⟩ := he.party
  refine ⟨he.wireFrame.base h.base, he.wireShared h.w0, he.wireShared h.w1, he.wireShared h.w2,
    fun i => by simpa only [hparty i] using h.notReady2 i,
    ⟨fun i j r hij hr =>
        ⟨(he.verOther i _ (.inl (by rintro ⟨⟩))).trans (h.checks.sync i j r hij hr).1,
          (he.verOther i _ (.inl (by rintro ⟨⟩))).trans (h.checks.sync i j r hij hr).2.1,
          (he.verOther i _ (.inl (by rintro ⟨⟩))).trans (h.checks.sync i j r hij hr).2.2⟩,
      fun e r => (congrFun (congrFun (he.pAnd e) r) _).trans (h.checks.andVer e r),
      fun e r => he.pOpened e r _ false (fun r' ch _ => mpGMWPairLinCross_ne_pairCheck κ 2 r' _ ch)
        (h.checks.crossOp e r),
      fun e r => he.pOpenDel e r _ (h.checks.crossDel e r),
      fun j => he.mhOpened j _ false (fun v' r ch _ =>
        mpGMWLinAnd_ne_of_length (mpGMWSyncCheckIds_length_ne_four κ 2 r v' _ ch))
        (h.checks.linOp j),
      fun i j hij => he.mhOpenDel j _ (h.checks.linDel i j hij)⟩,
    he.openFresh h.openFresh,
    fun i t' ht' => by simpa only [hparty i] using h.sacDone i t' ht',
    he.sacFresh (fun t' ht' => by
      rintro ⟨⟩
      omega) h.sacFresh⟩

end Updaters

end Cslib.Crypto.Protocols.UC

end
