/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSim
import CslibFrontier.Languages.Probabilistic.Oracle.Vector

/-!
# General `n`-Party Closed Step Laws for `authGMWProtocol`

Collapses the `hetSessionRouter` execution of `authGMWProtocol n cap` on arbitrary `n : ℕ` and
static corruption set `C : Finset (Fin n)` into a closed `PMF`-valued transition `realNetStep`
sharing the pure peer-collection and readiness helpers of `AuthGMWSim.lean`, together with the
initial-state law `eval_real_init` and characterization lemmas for `applyPairPeers`,
`foldOptXorPeers`, `allPeers`, `collectPeerCross`, and `mhCommitCrossAll`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.RealSnap`: unpacked `(st, mh, hm)` snapshot of a real-world
  `authGMWProtocol` state.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.packSub`, `packReal`: pack `(mh, hm)` into
  `AuthGMWSubState n cap κ C`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.realNetStep`: closed `PMF` semantics of
  `authGMWNetHandle` against `fMultiHCom n` and pairwise `fHComMul`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.RealM`, `IdealM`, `ExecQ`, `ExecSpec`: the closed real
  and ideal execution machines of `authGMWProtocol n cap` and `fAuthGMW n cap` with simulator
  `authGMWSim n cap`, and their shared execution-port query type and oracle spec.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.eval_real_init`: exact initial-state law of
  `corruptRouter C (authGMWProtocol n cap κ C)`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.closeEval_real_subNet_pair`: closed single-step evaluation
  of `corruptRouter C (authGMWProtocol n cap κ C)` on pairwise `fHComMul` session `e.succ`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSim

/-! ### Unpacked real-state snapshot and packing -/

/-- Unpacked real-world state of `authGMWProtocol n cap` separating session `0` (`fMultiHCom n`)
from the `pairCount n` pairwise `fHComMul` sessions. -/
@[ext]
structure RealSnap (n : ℕ) : Type where
  /-- Outer hybrid state. -/
  st : AuthGMWHybridState n
  /-- Session `0` (`fMultiHCom n`) state. -/
  mh : MultiHComState n
  /-- Pairwise `fHComMul` states indexed by `Fin (pairCount n)`. -/
  hm : PairMap n

/-- Pack `(mh, hm)` into the dependent subroutine state `AuthGMWSubState n cap κ C`. -/
@[expose] def packSub {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (mh : MultiHComState n) (hm : PairMap n) : AuthGMWSubState n cap κ C :=
  Fin.cases mh hm

/-- Pack a `RealSnap n` into the state of `corruptRouter C (authGMWProtocol n cap κ C)`. -/
@[expose] def packReal {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (r : RealSnap n) : (corruptRouter C (authGMWProtocol n cap κ C)).State :=
  (r.st, packSub cap κ C r.mh r.hm)

/-- Updating session `0` of `packSub` updates only `mh`. -/
theorem update_packSub_zero {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (mh mh' : MultiHComState n) (hm : PairMap n) :
    Function.update (packSub cap κ C mh hm) 0 mh' = packSub cap κ C mh' hm := by
  funext j
  refine Fin.cases ?_ (fun e => ?_) j
  · exact Function.update_self
      (β := fun j => (corruptRouter C (authGMWSubFamily n cap j κ C)).State)
      0 mh' (packSub cap κ C mh hm)
  · exact Function.update_of_ne (Fin.succ_ne_zero e) mh' _

/-- Updating session `e.succ` of `packSub` updates only `hm e`. -/
theorem update_packSub_succ {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (mh : MultiHComState n) (hm : PairMap n) (e : Fin (pairCount n)) (s' : HComMulState) :
    Function.update (packSub cap κ C mh hm) e.succ s' =
      packSub cap κ C mh (Function.update hm e s') := by
  funext j
  refine Fin.cases ?_ (fun e' => ?_) j
  · exact Function.update_of_ne (Fin.succ_ne_zero e).symm s' _
  · by_cases he : e' = e
    · subst he
      refine (Function.update_self
        (β := fun j => (corruptRouter C (authGMWSubFamily n cap j κ C)).State)
        e'.succ s' (packSub cap κ C mh hm)).trans ?_
      change s' = Function.update hm e' s' e'
      rw [Function.update_self]
    · refine (Function.update_of_ne
        (β := fun j => (corruptRouter C (authGMWSubFamily n cap j κ C)).State)
        (fun h => he (Fin.succ_inj.mp h)) s' (packSub cap κ C mh hm)).trans ?_
      change hm e' = Function.update hm e s' e'
      rw [Function.update_of_ne he]

/-- Initial state distribution of `corruptRouter C (authGMWProtocol n cap κ C)`. -/
theorem eval_real_init {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    (corruptRouter C (authGMWProtocol n cap κ C)).init.eval =
      PMF.pure (packReal cap κ C
        ⟨{}, (initState n κ (cap κ) C).mh, (initState n κ (cap κ) C).hm⟩) := by
  let sub0 := packSub cap κ C (initState n κ (cap κ) C).mh (initState n κ (cap κ) C).hm
  let R := hetSessionRouter C fun j => authGMWSubFamily n cap j κ C
  have hsub : R.init = pure (sub0 : R.State) := by
    have hf : ∀ j : Fin (pairCount n + 1),
        (corruptRouter C (authGMWSubFamily n cap j κ C)).init = pure (sub0 j) := fun j =>
      Fin.cases rfl (fun _ => rfl) j
    change OracleComp.pi (fun j => (corruptRouter C (authGMWSubFamily n cap j κ C)).init) =
      pure (sub0 : R.State)
    exact (congrArg OracleComp.pi (funext hf)).trans (OracleComp.pi_pure (sub0 : R.State))
  have hcomp : (corruptRouter C (authGMWProtocol n cap κ C)).init =
      pure (packReal cap κ C
        ⟨{}, (initState n κ (cap κ) C).mh, (initState n κ (cap κ) C).hm⟩) := by
    change (R.init >>= fun s2 =>
      pure (({} : AuthGMWHybridState n) : (authGMWHybrid n cap κ C).State) >>= fun s1 =>
        pure (s1, s2)) = _
    refine (congrArg (· >>= _) hsub).trans ?_
    exact (pure_bind (m := ProbComp) (sub0 : R.State) _).trans (pure_bind (m := ProbComp) _ _)
  exact (congrArg ProbComp.eval hcomp).trans (ProbComp.eval_pure _)

/-- Real-world routed query handler for pairwise `fHComMul` session `e`. -/
@[expose] def realPairRouted {n : ℕ} (C : Finset (Fin n)) (e : Fin (pairCount n))
    (subQ : RoutedNetQ n HComMulInput HComMulBackdoor) (s : HComMulState) :
    ProbComp (RoutedNetR HComMulOutput HComMulBackR × HComMulState) :=
  match subQ with
  | .inl (i, x) =>
    if i ∈ C then
      match pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
      | some role =>
        let res := s.stepInput role x
        pure (.inl res.1, res.2)
      | none => pure (.inl none, s)
    else pure (.inl none, s)
  | .inr bq => do
    let res ← s.stepBackdoor bq
    pure (.inr res.1, res.2)

/-- Closed single-step evaluation of `corruptRouter C (authGMWProtocol n cap κ C)` on a packed
state and pairwise `fHComMul` query `e.succ`. -/
theorem closeEval_real_subNet_pair {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (subQ : RoutedNetQ n HComMulInput HComMulBackdoor)
    (r : RealSnap n) :
    Machine.closeEval (((corruptRouter C (authGMWProtocol n cap κ C)).handle
        (.inr (.inr (.sub e.succ subQ)))).run (packReal cap κ C r)) =
      (realPairRouted C e subQ (r.hm e)).eval.map fun res =>
        (.inr (.inr ⟨e.succ, res.1⟩),
          packReal cap κ C { r with hm := Function.update r.hm e res.2 }) := by
  refine (closeEval_authGMWReal_subNet_pairMul n cap κ C e subQ r.st
    (packSub cap κ C r.mh r.hm)).trans ?_
  have hstep :
      (((fHComMul (authGMWPairCap cap)).embedPair (pair0 e) (pair1 e)
          (pair0_ne_pair1 e)).routedStep C subQ).run (r.hm e) =
        realPairRouted C e subQ (r.hm e) := by
    rcases subQ with ⟨i, x⟩ | bq
    · dsimp only [IdealFunctionality.routedStep, routeNet, IdealFunctionality.embedPair, fHComMul,
        realPairRouted, StateT.run]
      by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
      · cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
        | none => rfl
        | some _ => exact pure_bind (m := ProbComp) _ _
      · rfl
    · dsimp only [IdealFunctionality.routedStep, routeNet, IdealFunctionality.embedPair, fHComMul,
        realPairRouted, StateT.run]
      rfl
  change ((((fHComMul (authGMWPairCap cap)).embedPair (pair0 e) (pair1 e)
      (pair0_ne_pair1 e)).routedStep C subQ).run (r.hm e)).eval.map _ = _
  rw [hstep]
  refine congrArg (PMF.map · _) (funext fun ⟨out, s'⟩ => ?_)
  exact congrArg (fun x => ((.inr (.inr ⟨e.succ, out⟩) : AuthGMWRealR n),
    ((r.st, x) : (corruptRouter C (authGMWProtocol n cap κ C)).State)))
    (update_packSub_succ cap κ C r.mh r.hm e s')

/-! ### Characterization lemmas for pure peer folds and `applyPairPeers` -/

private theorem foldl_updPair_list {n : ℕ} (i : Fin n)
    (g : Fin 2 → Fin n → HComMulState → HComMulState) :
    ∀ (l : List (Fin n)), l.Nodup → ∀ (hm : PairMap n) (e : Fin (pairCount n)),
      (l.foldl (fun acc j =>
        if h : i ≠ j then Function.update acc (findPair i j h)
          (g (pairRoleOf i j) j (acc (findPair i j h)))
        else acc) hm) e =
      match pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
      | some role =>
        if edgeParty e (1 - role) ∈ l then g role (edgeParty e (1 - role)) (hm e) else hm e
      | none => hm e := by
  intro l hnd
  induction l with
  | nil =>
    intro hm e
    cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i <;> simp
  | cons j rest ih =>
    intro hm e
    obtain ⟨hjNot, hrest⟩ := List.nodup_cons.mp hnd
    simp only [List.foldl_cons]
    rw [ih hrest]
    cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
    | none =>
      by_cases hij : i ≠ j
      · rw [dite_eq_left hij, Function.update_of_ne]
        intro he
        rw [he, pairIndex_findPair_self hij] at hpi
        cases hpi
      · rw [dite_eq_right hij]
    | some role =>
      have hiEq : edgeParty e role = i := pairEmb_of_pairIndex_eq_some hpi
      obtain ⟨hneE, hfpE, hrE⟩ := findPair_of_pairEmb e role
      change edgeParty e role ≠ edgeParty e (1 - role) at hneE
      dsimp only
      set peer := edgeParty e (1 - role)
      have hneP : i ≠ peer := hiEq ▸ hneE
      have hfpP : findPair i peer hneP = e := by
        cases hiEq
        exact hfpE
      have hrP : pairRoleOf i peer = role := by
        cases hiEq
        exact hrE
      by_cases hjp : peer = j
      · subst hjp
        have hnr : peer ∉ rest := hjNot
        simp only [List.mem_cons, true_or, ↓reduceIte, hnr, dite_eq_left hneP, hfpP, hrP,
          Function.update_self]
      · have hmem : (peer ∈ j :: rest) ↔ (peer ∈ rest) := by simp [hjp]
        have hupd : (if h : i ≠ j then Function.update hm (findPair i j h)
            (g (pairRoleOf i j) j (hm (findPair i j h))) else hm) e = hm e := by
          by_cases hij : i ≠ j
          · rw [dite_eq_left hij, Function.update_of_ne]
            intro he
            exact hjp (findPair_right_inj hneP hij (hfpP.trans he))
          · rw [dite_eq_right hij]
        simp only [hmem, hupd]

/-- Folding pairwise updates over `List.finRange n` equals `applyPairPeers`. -/
theorem foldl_updPair_finRange {n : ℕ} (i : Fin n)
    (g : Fin 2 → Fin n → HComMulState → HComMulState) (hm : PairMap n) :
    (List.finRange n).foldl (fun acc j =>
      if h : i ≠ j then Function.update acc (findPair i j h)
        (g (pairRoleOf i j) j (acc (findPair i j h)))
      else acc) hm = applyPairPeers i g hm := by
  funext e
  rw [foldl_updPair_list i g (List.finRange n) (List.nodup_finRange n) hm e]
  dsimp only [applyPairPeers]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i <;> simp

private theorem foldl_allPeers_list {n : ℕ} (i : Fin n) (P : (j : Fin n) → i ≠ j → Bool)
    (l : List (Fin n)) (init : Bool) :
    l.foldl (fun ok j => if h : i ≠ j then ok && P j h else ok) init = true ↔
      init = true ∧ ∀ j ∈ l, ∀ h : i ≠ j, P j h = true := by
  induction l generalizing init with
  | nil => simp
  | cons j rest ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hij : i ≠ j
    · simp only [dite_eq_left hij, Bool.and_eq_true]
      constructor
      · rintro ⟨⟨hi, hj⟩, hr⟩
        exact ⟨hi, fun k hk hne => hk.elim (fun e => e ▸ hj) (fun hm => hr k hm hne)⟩
      · rintro ⟨hi, hall⟩
        exact ⟨⟨hi, hall j (.inl rfl) hij⟩, fun k hk hne => hall k (.inr hk) hne⟩
    · simp only [dite_eq_right hij]
      constructor
      · rintro ⟨hi, hr⟩
        exact ⟨hi, fun k hk hne => hk.elim (fun e => absurd (e ▸ hne) hij) (fun hm => hr k hm hne)⟩
      · rintro ⟨hi, hall⟩
        exact ⟨hi, fun k hk hne => hall k (.inr hk) hne⟩

/-- `allPeers i P = true` iff `P j h = true` for every peer `j ≠ i`. -/
theorem allPeers_eq_true_iff {n : ℕ} (i : Fin n) (P : (j : Fin n) → i ≠ j → Bool) :
    allPeers i P = true ↔ ∀ (j : Fin n) (h : i ≠ j), P j h = true := by
  simpa [allPeers] using foldl_allPeers_list i P (List.finRange n) true

private theorem foldl_optXor_list_some {n : ℕ} (i : Fin n)
    (f : (j : Fin n) → i ≠ j → Option Bool) (g : Fin n → Bool)
    (l : List (Fin n)) (a : Bool) :
    (∀ j ∈ l, ∀ h : i ≠ j, f j h = some (g j)) →
    l.foldl (fun acc j =>
      if h : i ≠ j then match acc, f j h with | some x, some y => some (x ^^ y) | _, _ => none
      else acc) (some a) =
      some ((l.filter (· ≠ i)).foldl (fun x j => x ^^ g j) a) := by
  induction l generalizing a with
  | nil => exact fun _ => rfl
  | cons j rest ih =>
    intro hall
    simp only [List.foldl_cons, List.filter_cons]
    by_cases h : i ≠ j
    · simp only [dite_eq_left h, hall j List.mem_cons_self h, decide_eq_true h.symm, ↓reduceIte,
        List.foldl_cons]
      exact ih (a ^^ g j) fun k hk hne => hall k (List.mem_cons_of_mem j hk) hne
    · simp only [dite_eq_right h, decide_eq_false (fun (e : j ≠ i) => h e.symm),
        Bool.false_eq_true, ↓reduceIte]
      exact ih a fun k hk hne => hall k (List.mem_cons_of_mem j hk) hne

private theorem foldl_optXor_list_isSome {n : ℕ} (i : Fin n)
    (f : (j : Fin n) → i ≠ j → Option Bool) (l : List (Fin n)) (acc : Option Bool) :
    (l.foldl (fun acc j =>
      if h : i ≠ j then match acc, f j h with | some x, some y => some (x ^^ y) | _, _ => none
      else acc) acc).isSome = true ↔
      acc.isSome = true ∧ ∀ j ∈ l, ∀ h : i ≠ j, (f j h).isSome = true := by
  induction l generalizing acc with
  | nil => simp
  | cons j rest ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases h : i ≠ j
    · simp only [dite_eq_left h]
      cases acc <;> cases hfj : f j h <;> simp only [Option.isSome_none, Option.isSome_some,
        Bool.false_eq_true, false_and, true_and, false_iff]
      · intro hall
        exact absurd (hall j (.inl rfl) h) (by simp [hfj])
      · constructor
        · intro hr k hk hne
          rcases hk with rfl | hm
          · simp [hfj]
          · exact hr k hm hne
        · intro hall k hk hne
          exact hall k (.inr hk) hne
    · simp only [dite_eq_right h]
      constructor
      · rintro ⟨ha, hr⟩
        exact ⟨ha, fun k hk hne => hk.elim (fun e => absurd (e ▸ hne) h) (fun hm => hr k hm hne)⟩
      · rintro ⟨ha, hall⟩
        exact ⟨ha, fun k hk hne => hall k (.inr hk) hne⟩

/-- `foldOptXorPeers i f = some v` iff every peer `j ≠ i` returns `some` and `v` is their XOR. -/
theorem foldOptXorPeers_eq_some_iff {n : ℕ} (i : Fin n) (f : (j : Fin n) → i ≠ j → Option Bool)
    (v : Bool) :
    foldOptXorPeers i f = some v ↔
      (∀ (j : Fin n) (h : i ≠ j), (f j h).isSome = true) ∧
        v = xorPeers i (fun j => if h : i ≠ j then (f j h).getD false else false) := by
  let g : Fin n → Bool := fun j => if h : i ≠ j then (f j h).getD false else false
  constructor
  · intro hv
    have hs : (foldOptXorPeers i f).isSome = true := by simp [hv]
    have hall := (foldl_optXor_list_isSome i f (List.finRange n) (some false)).mp hs
    have hfg : ∀ j ∈ List.finRange n, ∀ h : i ≠ j, f j h = some (g j) := fun j _ h => by
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hall.2 j (List.mem_finRange j) h)
      simp [g, h, hb]
    have heq := foldl_optXor_list_some i f g (List.finRange n) false hfg
    change foldOptXorPeers i f = some (xorPeers i g) at heq
    exact ⟨fun j h => hall.2 j (List.mem_finRange j) h, Option.some.inj (hv.symm.trans heq)⟩
  · rintro ⟨hall, rfl⟩
    refine foldl_optXor_list_some i f g (List.finRange n) false fun j _ h => ?_
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hall j h)
    simp [g, h, hb]

/-- `foldOptXorPeers` depends only on `isSome` for whether it returns `some` or `none`. -/
theorem foldOptXorPeers_isSome_congr {n : ℕ} (i : Fin n)
    {f₁ f₂ : (j : Fin n) → i ≠ j → Option Bool}
    (h : ∀ j (hne : i ≠ j), (f₁ j hne).isSome = (f₂ j hne).isSome) :
    (foldOptXorPeers i f₁).isSome = (foldOptXorPeers i f₂).isSome := by
  apply Bool.eq_iff_iff.mpr
  refine (foldl_optXor_list_isSome i f₁ (List.finRange n) (some false)).trans ?_
  refine Iff.trans ?_ (foldl_optXor_list_isSome i f₂ (List.finRange n) (some false)).symm
  simp only [h]

/-- `foldOptXorPeers` congruence. -/
theorem foldOptXorPeers_congr {n : ℕ} (i : Fin n)
    {f₁ f₂ : (j : Fin n) → i ≠ j → Option Bool}
    (h : ∀ j (hne : i ≠ j), f₁ j hne = f₂ j hne) :
    foldOptXorPeers i f₁ = foldOptXorPeers i f₂ := by
  have : f₁ = f₂ := funext fun j => funext fun hne => h j hne
  rw [this]

private theorem foldl_cross_list {n : ℕ} (i : Fin n)
    (f : (j : Fin n) → i ≠ j → Option Bool) (l : List (Fin n)) (ok : Bool) (tbl : Fin n → Bool) :
    let res := l.foldl (fun (acc : Bool × (Fin n → Bool)) j =>
      if h : i ≠ j then
        match f j h with
        | some b => (acc.1, Function.update acc.2 j b)
        | none => (false, acc.2)
      else acc) (ok, tbl)
    (res.1 = true ↔ ok = true ∧ ∀ j ∈ l, ∀ h : i ≠ j, (f j h).isSome = true) ∧
    (∀ j, res.2 j = if h : i ≠ j ∧ j ∈ l then
      match f j h.1 with | some b => b | none => tbl j
      else tbl j) := by
  induction l generalizing ok tbl with
  | nil => simp
  | cons j rest ih =>
    simp only [List.foldl_cons]
    by_cases hij : i ≠ j
    · simp only [dite_eq_left hij]
      cases hfj : f j hij with
      | none =>
        obtain ⟨h1, h2⟩ := ih false tbl
        refine ⟨?_, fun k => ?_⟩
        · rw [h1]
          simp only [Bool.false_eq_true, false_and, false_iff, not_and]
          intro _ hall
          exact absurd (hall j List.mem_cons_self hij) (by simp [hfj])
        · rw [h2 k]
          by_cases hkj : k = j
          · subst hkj
            by_cases hkr : k ∈ rest <;> simp [hij, hkr, hfj]
          · simp [hkj]
      | some b =>
        obtain ⟨h1, h2⟩ := ih ok (Function.update tbl j b)
        refine ⟨?_, fun k => ?_⟩
        · rw [h1]
          constructor
          · rintro ⟨ho, hr⟩
            refine ⟨ho, fun k hk hne => ?_⟩
            rcases List.mem_cons.mp hk with rfl | hm
            · simp [hfj]
            · exact hr k hm hne
          · rintro ⟨ho, hall⟩
            exact ⟨ho, fun k hk hne => hall k (List.mem_cons_of_mem j hk) hne⟩
        · rw [h2 k]
          by_cases hkj : k = j
          · subst hkj
            by_cases hkr : k ∈ rest <;> simp [hij, hkr, hfj]
          · simp [hkj]
    · simp only [dite_eq_right hij]
      obtain ⟨h1, h2⟩ := ih ok tbl
      refine ⟨?_, fun k => ?_⟩
      · rw [h1]
        constructor
        · rintro ⟨ho, hr⟩
          exact ⟨ho, fun k hk hne => (List.mem_cons.mp hk).elim
            (fun e => absurd (e ▸ hne) hij) (fun hm => hr k hm hne)⟩
        · rintro ⟨ho, hall⟩
          exact ⟨ho, fun k hk hne => hall k (List.mem_cons_of_mem j hk) hne⟩
      · rw [h2 k]
        by_cases hkj : k = j
        · subst hkj
          simp [hij]
        · simp [hkj]

/-- Characterization of `collectPeerCross`. -/
theorem collectPeerCross_spec {n : ℕ} (hm : PairMap n) (i : Fin n) (m1 m2 : ℕ) :
    let res := collectPeerCross hm i m1 m2
    (res.1 = true ↔ ∀ (j : Fin n) (h : i ≠ j),
      (authGMWExtractMulShare (pairReply hm i j h (.queryMul m1))).isSome = true ∧
      (authGMWExtractMulShare (pairReply hm i j h (.queryMul m2))).isSome = true) ∧
    (res.1 = true → ∀ j : Fin n, res.2 j =
      if h : i ≠ j then
        (authGMWExtractMulShare (pairReply hm i j h (.queryMul m1))).getD false ^^
        (authGMWExtractMulShare (pairReply hm i j h (.queryMul m2))).getD false
      else false) := by
  let f : (j : Fin n) → i ≠ j → Option Bool := fun j h =>
    match authGMWExtractMulShare (pairReply hm i j h (.queryMul m1)),
        authGMWExtractMulShare (pairReply hm i j h (.queryMul m2)) with
    | some u1, some u2 => some (u1 ^^ u2)
    | _, _ => none
  have hfold : collectPeerCross hm i m1 m2 =
      (List.finRange n).foldl (fun (acc : Bool × (Fin n → Bool)) j =>
        if h : i ≠ j then
          match f j h with
          | some b => (acc.1, Function.update acc.2 j b)
          | none => (false, acc.2)
        else acc) (true, fun _ => false) := by
    dsimp only [collectPeerCross]
    congr 1
    funext acc j
    by_cases h : i ≠ j
    · simp only [dite_eq_left h, f]
      cases authGMWExtractMulShare (pairReply hm i j h (.queryMul m1)) <;>
        cases authGMWExtractMulShare (pairReply hm i j h (.queryMul m2)) <;> rfl
    · simp only [dite_eq_right h]
  obtain ⟨h1, h2⟩ := foldl_cross_list i f (List.finRange n) true (fun _ => false)
  dsimp only
  rw [hfold]
  have hfSome : ∀ j (h : i ≠ j), (f j h).isSome = true ↔
      (authGMWExtractMulShare (pairReply hm i j h (.queryMul m1))).isSome = true ∧
      (authGMWExtractMulShare (pairReply hm i j h (.queryMul m2))).isSome = true := fun j h => by
    dsimp only [f]
    cases authGMWExtractMulShare (pairReply hm i j h (.queryMul m1)) <;>
      cases authGMWExtractMulShare (pairReply hm i j h (.queryMul m2)) <;> simp
  refine ⟨by simpa [hfSome] using h1, fun hok j => ?_⟩
  rw [h2 j]
  by_cases h : i ≠ j
  · have ⟨hs1, hs2⟩ := (hfSome j h).mp ((h1.mp hok).2 j (List.mem_finRange j) h)
    obtain ⟨u1, hu1⟩ := Option.isSome_iff_exists.mp hs1
    obtain ⟨u2, hu2⟩ := Option.isSome_iff_exists.mp hs2
    simp [h, f, hu1, hu2]
  · simp [h]

/-- Bank characterization of `mhCommitCrossAll` when all `.cross j` slots (`j ≠ i`) are fresh. -/
theorem mhCommitCrossAll_spec {n : ℕ} (κ w : ℕ) (i : Fin n) (cross : Fin n → Bool)
    (mh : MultiHComState n)
    (hlt : ∀ j, i ≠ j → mpGMWMultiSlot n κ w (.cross j) < (mh.bank i).cap)
    (hnone : ∀ j, i ≠ j → (mh.bank i).bits (mpGMWMultiSlot n κ w (.cross j)) = none) :
    (∀ k ≠ i, (mhCommitCrossAll κ w i cross mh).bank k = mh.bank k) ∧
    ((mhCommitCrossAll κ w i cross mh).bank i).cap = (mh.bank i).cap ∧
    ((mhCommitCrossAll κ w i cross mh).bank i).comDelivered = (mh.bank i).comDelivered ∧
    ((mhCommitCrossAll κ w i cross mh).bank i).opened = (mh.bank i).opened ∧
    ((mhCommitCrossAll κ w i cross mh).bank i).openDelivered = (mh.bank i).openDelivered ∧
    ((mhCommitCrossAll κ w i cross mh).bank i).aborted = (mh.bank i).aborted ∧
    (∀ j, i ≠ j → ((mhCommitCrossAll κ w i cross mh).bank i).bits
      (mpGMWMultiSlot n κ w (.cross j)) = some (cross j)) ∧
    (∀ id, (∀ j, i ≠ j → id ≠ mpGMWMultiSlot n κ w (.cross j)) →
      ((mhCommitCrossAll κ w i cross mh).bank i).bits id = (mh.bank i).bits id) := by
  have haux : ∀ (l : List (Fin n)), l.Nodup → ∀ (m : MultiHComState n),
      (∀ j, i ≠ j → mpGMWMultiSlot n κ w (.cross j) < (m.bank i).cap) →
      (∀ j ∈ l, i ≠ j → (m.bank i).bits (mpGMWMultiSlot n κ w (.cross j)) = none) →
      let m' := l.foldl (fun acc j =>
        if i ≠ j then mhCommit acc i (mpGMWMultiSlot n κ w (.cross j)) (cross j) else acc) m
      (∀ k ≠ i, m'.bank k = m.bank k) ∧
      (m'.bank i).cap = (m.bank i).cap ∧
      (m'.bank i).comDelivered = (m.bank i).comDelivered ∧
      (m'.bank i).opened = (m.bank i).opened ∧
      (m'.bank i).openDelivered = (m.bank i).openDelivered ∧
      (m'.bank i).aborted = (m.bank i).aborted ∧
      (∀ j ∈ l, i ≠ j → (m'.bank i).bits (mpGMWMultiSlot n κ w (.cross j)) = some (cross j)) ∧
      (∀ id, (∀ j ∈ l, i ≠ j → id ≠ mpGMWMultiSlot n κ w (.cross j)) →
        (m'.bank i).bits id = (m.bank i).bits id) := by
    intro l hnd
    induction l with
    | nil => simp
    | cons j rest ih =>
      intro m hmlt hmn
      obtain ⟨hjNot, hrest⟩ := List.nodup_cons.mp hnd
      simp only [List.foldl_cons]
      by_cases hij : i ≠ j
      · rw [ite_eq_left hij]
        let idj := mpGMWMultiSlot n κ w (.cross j)
        let bk' := { m.bank i with bits := Function.update (m.bank i).bits idj (some (cross j)) }
        have hstep : mhCommit m i idj (cross j) = { bank := Function.update m.bank i bk' } := by
          simp [mhCommit, MultiHComState.stepInput, idj, bk', hmlt j hij,
            hmn j List.mem_cons_self hij]
        rw [hstep]
        have hne_of : ∀ k ∈ rest,
            mpGMWMultiSlot n κ w (.cross k) ≠ idj := fun k hk =>
          mpGMWMultiSlot_ne_of trivial trivial
            (.inr fun h => hjNot (AuthGMWMultiSlot.cross.inj h ▸ hk))
        obtain ⟨ho, hc, hcd, hop, hod, hab, hset, hkeep⟩ :=
          ih hrest { bank := Function.update m.bank i bk' } (by simpa [bk'] using hmlt)
            (fun k hk hik => by
              simp only [bk', Function.update_self, Function.update_of_ne (hne_of k hk)]
              exact hmn k (List.mem_cons_of_mem j hk) hik)
        refine ⟨fun k hk => (ho k hk).trans (Function.update_of_ne hk _ _),
          by simpa [bk'] using hc, by simpa [bk'] using hcd, by simpa [bk'] using hop,
          by simpa [bk'] using hod, by simpa [bk'] using hab,
          fun k hk hik => ?_, fun id hid => ?_⟩
        · rcases List.mem_cons.mp hk with rfl | hkr
          · rw [hkeep _ (fun k' hk' _ => (hne_of k' hk').symm)]
            simp [bk', idj]
          · exact hset k hkr hik
        · rw [hkeep id (fun k hk hik => hid k (List.mem_cons_of_mem j hk) hik)]
          simp [bk', idj, hid j List.mem_cons_self hij]
      · rw [ite_eq_right hij]
        obtain ⟨ho, hc, hcd, hop, hod, hab, hset, hkeep⟩ :=
          ih hrest m hmlt (fun k hk hik => hmn k (List.mem_cons_of_mem j hk) hik)
        refine ⟨ho, hc, hcd, hop, hod, hab, fun k hk hik => ?_, fun id hid => ?_⟩
        · rcases List.mem_cons.mp hk with rfl | hkr
          · exact absurd hik hij
          · exact hset k hkr hik
        · exact hkeep id fun k hk hik => hid k (List.mem_cons_of_mem j hk) hik
  obtain ⟨ho, hc, hcd, hop, hod, hab, hset, hkeep⟩ :=
    haux (List.finRange n) (List.nodup_finRange n) mh hlt (fun j _ h => hnone j h)
  exact ⟨ho, hc, hcd, hop, hod, hab, fun j h => hset j (List.mem_finRange j) h,
    fun id hid => hkeep id fun j _ h => hid j h⟩

/-! ### Closed `PMF` semantics `realNetStep` -/

/-- Pure `startWire` body of the real protocol (for honest `i`). -/
@[expose] def realStartWire {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ) (op : AuthGMWWireOp n)
    (r : RealSnap n) : RealSnap n :=
  let p := r.st.party i
  if decide (w < c) && !p.aborted && !p.started w && op.deps.all p.ready &&
      decide (p.wireCmd w = some op) then
    match op with
    | .input owner =>
      if p.zeroCommitted then
        let req := HComMulInput.reqMul (mpGMWMulId κ w .input) (mpGMWSpecIn κ w)
        let hm' :=
          if hio : i = owner then applyPairPeers i (fun role _ => hmStep role req) r.hm
          else updPair i owner hio (fun role => hmStep role req) r.hm
        ⟨r.st.updParty i { p with started := Function.update p.started w true }, r.mh, hm'⟩
      else r
    | .gate (.and w₁ w₂) =>
      let loc := p.share w₁ && p.share w₂
      let mh' := mhCommit r.mh i (mpGMWMultiSlot n κ w .locAnd) loc
      let hm' := applyPairPeers i (fun role _ h =>
        let h1 := hmStep role (.commit (mpGMWPairSlot κ w .locAnd) loc) h
        let h2 := hmStep role (.proveAnd (mpGMWPairSlot κ w₁ .share) (mpGMWPairSlot κ w₂ .share)
          (mpGMWPairSlot κ w .locAnd)) h1
        let h3 := hmStep role (.reqMul (mpGMWMulId κ w .ab) (mpGMWSpecAB κ w w₁ w₂)) h2
        hmStep role (.reqMul (mpGMWMulId κ w .ba) (mpGMWSpecBA κ w w₁ w₂)) h3) r.hm
      ⟨r.st.updParty i { p with
        started := Function.update p.started w true
        locAnd := Function.update p.locAnd w loc }, mh', hm'⟩
    | .gate g =>
      let sh := mpGMWLocalShare i p.share g
      let mh1 := mhCommit r.mh i (mpGMWMultiSlot n κ w .share) sh
      let hm' := applyPairPeers i
        (fun role _ => hmStep role (.commit (mpGMWPairSlot κ w .share) sh)) r.hm
      let mh' := match mpGMWGateOpen κ i w (.gate g) with
        | some (ids, _) => (mh1.stepInput i (.openLin ids)).2
        | none => mh1
      ⟨r.st.updParty i { p with
        started := Function.update p.started w true
        shareCommitted := Function.update p.shareCommitted w true
        share := Function.update p.share w sh }, mh', hm'⟩
  else r

/-- Pure `finishInputShare` body of the real protocol (for honest `i`). -/
@[expose] def realFinishInput {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ) (r : RealSnap n) : RealSnap n :=
  let p := r.st.party i
  if decide (w < c) && !p.aborted && p.started w && !p.shareCommitted w then
    match p.wireCmd w with
    | some (.input owner) =>
      if hio : i = owner then
        match collectPeerMul r.hm i (mpGMWMulId κ w .input) with
        | some maskXor =>
          let sh := (p.inputVal w).getD false ^^ maskXor
          ⟨authGMWUpdShare r.st i w sh,
            mhCommit r.mh i (mpGMWMultiSlot n κ w .share) sh,
            applyPairPeers i (fun role _ => hmStep role (.commit (mpGMWPairSlot κ w .share) sh))
              r.hm⟩
        | none => r
      else
        match authGMWExtractMulShare
            (pairReply r.hm i owner hio (.queryMul (mpGMWMulId κ w .input))) with
        | some rv =>
          let hm1 := applyPairPeers i
            (fun role _ => hmStep role (.commit (mpGMWPairSlot κ w .share) rv)) r.hm
          let hm2 := updPair i owner hio
            (fun role => hmStep role (.openLin (mpGMWPairLinIn κ w))) hm1
          ⟨authGMWUpdShare r.st i w rv,
            mhCommit r.mh i (mpGMWMultiSlot n κ w .share) rv, hm2⟩
        | none => r
    | _ => r
  else r

/-- Pure `finishAndShare` body of the real protocol (for honest `i`). -/
@[expose] def realFinishAnd {n : ℕ} (κ c : ℕ) (i : Fin n) (w : ℕ) (r : RealSnap n) : RealSnap n :=
  let p := r.st.party i
  if decide (w < c) && !p.aborted && p.started w && !p.shareCommitted w then
    match p.wireCmd w with
    | some (.gate (.and _ _)) =>
      let collected := collectPeerCross r.hm i (mpGMWMulId κ w .ab) (mpGMWMulId κ w .ba)
      if collected.1 then
        let cross := collected.2
        let mh1 := mhCommitCrossAll κ w i cross r.mh
        let hm1 := applyPairPeers i (fun role j h =>
          hmStep role (.openLin (mpGMWPairLinCross κ w))
            (hmStep role (.commit (mpGMWPairSlot κ w .cross) (cross j)) h)) r.hm
        let sh := p.locAnd w ^^ xorPeers i cross
        let mh2 := ((mhCommit mh1 i (mpGMWMultiSlot n κ w .share) sh).stepInput i
          (.openLin (mpGMWLinAnd κ w i))).2
        let hm2 := applyPairPeers i
          (fun role _ => hmStep role (.commit (mpGMWPairSlot κ w .share) sh)) hm1
        let crossTbl := fun k : ℕ × Fin n => if k.1 = w then cross k.2 else p.crossShare k
        ⟨r.st.updParty i { p with
          shareCommitted := Function.update p.shareCommitted w true
          share := Function.update p.share w sh
          crossShare := crossTbl }, mh2, hm2⟩
      else r
    | _ => r
  else r

/-- Pure `sacStart` body of the real protocol given sampled mask bit `a`. -/
@[expose] def realSacStartBody {n : ℕ} (κ : ℕ) (i : Fin n) (w w₂ t : ℕ) (a : Bool)
    (r : RealSnap n) : RealSnap n :=
  let p := r.st.party i
  ⟨r.st.updParty i { p with
      sacStarted := Function.update p.sacStarted (w, t) true
      sacMask := Function.update p.sacMask (w, t) a },
    mhCommit r.mh i (mpGMWMultiSlot n κ w (.sacMask t)) a,
    applyPairPeers i (fun role _ h =>
      let h1 := hmStep role (.commit (mpGMWPairSlot κ w (.sacMask t)) a) h
      let h2 := hmStep role (.reqMul (mpGMWMulId κ w (.sacAY t)) (mpGMWSpecSacAY κ w w₂ t)) h1
      hmStep role (.reqMul (mpGMWMulId κ w (.sacYA t)) (mpGMWSpecSacYA κ w w₂ t)) h2) r.hm⟩

/-- Closed `PMF` semantics of the sacrificing-check branches (for honest caller `i`). -/
@[expose] noncomputable def realSacStep {n : ℕ} (κ c : ℕ) (q : AuthGMWNetQ n) (r : RealSnap n) :
    PMF (RealSnap n) :=
  match q with
  | .sacStart i w t =>
    let p := r.st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.aborted && p.started w &&
        !p.sacStarted (w, t) then
      match p.wireCmd w with
      | some (.gate (.and _ w₂)) => unifBool.eval.map fun a => realSacStartBody κ i w w₂ t a r
      | _ => PMF.pure r
    else PMF.pure r
  | .sacFinishProd i w t =>
    let p := r.st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.aborted && p.sacStarted (w, t) &&
        !p.sacProdCommitted (w, t) then
      match p.wireCmd w with
      | some (.gate (.and _ w₂)) =>
        match collectPeerMulPairXor r.hm i
            (mpGMWMulId κ w (.sacAY t)) (mpGMWMulId κ w (.sacYA t)) with
        | some crossXor =>
          let cProd := (p.sacMask (w, t) && p.share w₂) ^^ crossXor
          PMF.pure ⟨r.st.updParty i { p with
              sacProdCommitted := Function.update p.sacProdCommitted (w, t) true
              sacProd := Function.update p.sacProd (w, t) cProd },
            mhCommit r.mh i (mpGMWMultiSlot n κ w (.sacProd t)) cProd, r.hm⟩
        | none => PMF.pure r
      | _ => PMF.pure r
    else PMF.pure r
  | .sacCommitCoin i w t =>
    let p := r.st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.aborted && p.shareCommitted w &&
        p.sacProdCommitted (w, t) && !p.sacCoinCommitted (w, t) then
      match p.wireCmd w with
      | some (.gate (.and _ _)) =>
        if sacCommitCoinOk κ w t i p r.mh then
          unifBool.eval.map fun eBit =>
            ⟨r.st.updParty i { p with
                sacCoinCommitted := Function.update p.sacCoinCommitted (w, t) true
                sacCoinBit := Function.update p.sacCoinBit (w, t) eBit },
              mhCommit r.mh i (mpGMWMultiSlot n κ w (.sacCoin t)) eBit, r.hm⟩
        else PMF.pure r
      | _ => PMF.pure r
    else PMF.pure r
  | .sacOpenCoin i w t =>
    let p := r.st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.aborted && p.sacCoinCommitted (w, t) &&
        !p.sacCoinOpened (w, t) && sacOpenCoinOk κ w t i r.mh then
      PMF.pure ⟨r.st.updParty i { p with
          sacCoinOpened := Function.update p.sacCoinOpened (w, t) true },
        (r.mh.stepInput i (.openLin (mpGMWSacCoinIds n κ w t))).2, r.hm⟩
    else PMF.pure r
  | .sacOpenD i w t =>
    let p := r.st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.aborted && p.sacCoinOpened (w, t) &&
        !p.sacDOpened (w, t) then
      match p.wireCmd w with
      | some (.gate (.and w₁ _)) =>
        match collectPeerMHOpen r.mh i (mpGMWSacCoinIds n κ w t) with
        | some peerE =>
          let e := p.sacCoinBit (w, t) ^^ peerE
          PMF.pure ⟨r.st.updParty i { p with
              sacDOpened := Function.update p.sacDOpened (w, t) true
              sacCoinVal := Function.update p.sacCoinVal (w, t) e },
            (r.mh.stepInput i (.openLin (mpGMWSacDIds n κ w w₁ t e))).2, r.hm⟩
        | none => PMF.pure r
      | _ => PMF.pure r
    else PMF.pure r
  | .sacOpenV i w t =>
    let p := r.st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.aborted && p.sacDOpened (w, t) &&
        !p.sacVOpened (w, t) then
      match p.wireCmd w with
      | some (.gate (.and w₁ w₂)) =>
        let e := p.sacCoinVal (w, t)
        match collectPeerMHOpen r.mh i (mpGMWSacDIds n κ w w₁ t e) with
        | some peerD =>
          let d := p.sacMask (w, t) ^^ (e && p.share w₁) ^^ peerD
          PMF.pure ⟨r.st.updParty i { p with
              sacVOpened := Function.update p.sacVOpened (w, t) true
              sacDVal := Function.update p.sacDVal (w, t) d },
            (r.mh.stepInput i (.openLin (mpGMWSacVIds n κ w w₂ t e d))).2, r.hm⟩
        | none => PMF.pure r
      | _ => PMF.pure r
    else PMF.pure r
  | .sacVerify i w t =>
    let p := r.st.party i
    if decide (w < c) && decide (t < κ + 1) && !p.aborted && p.sacVOpened (w, t) &&
        !p.sacVerified (w, t) then
      match p.wireCmd w with
      | some (.gate (.and _ w₂)) =>
        let e := p.sacCoinVal (w, t)
        let d := p.sacDVal (w, t)
        match collectPeerMHOpen r.mh i (mpGMWSacVIds n κ w w₂ t e d) with
        | some peerV =>
          let vSelf := p.sacProd (w, t) ^^ (e && p.share w) ^^ (d && p.share w₂)
          if !(vSelf ^^ peerV) then
            PMF.pure ⟨r.st.updParty i { p with
              sacVerified := Function.update p.sacVerified (w, t) true }, r.mh, r.hm⟩
          else PMF.pure r
        | none => PMF.pure r
      | _ => PMF.pure r
    else PMF.pure r
  | _ => PMF.pure r

/-- Closed `PMF` semantics of the cross-functionality sync branches. -/
@[expose] noncomputable def realSyncStep {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (q : AuthGMWNetQ n) (r : RealSnap n) : PMF (AuthGMWNetR × RealSnap n) :=
  match q with
  | .syncCommitMask sk =>
    if hne : sk.sender ≠ sk.verifier then
      let p := r.st.party sk.sender
      if sk.sender ∉ C && sk.valid κ c && authGMWSyncSlotReady p sk.wire sk.kind &&
          !p.syncMaskCommitted sk then
        unifBool.eval.map fun mb =>
          (.ack, ⟨r.st.updParty sk.sender { p with
              syncMaskCommitted := Function.update p.syncMaskCommitted sk true
              syncMaskBit := Function.update p.syncMaskBit sk mb },
            mhCommit r.mh sk.sender
              (mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round)) mb,
            updPair sk.sender sk.verifier hne
              (fun role => hmStep role
                (.commit (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)) mb)) r.hm⟩)
      else PMF.pure (.ack, r)
    else PMF.pure (.ack, r)
  | .syncChallenge sk cCorrupt =>
    if hne : sk.verifier ≠ sk.sender then
      if sk.valid κ c && (r.st.pub.syncChallenge sk).isNone then
        if sk.verifier ∈ C then
          PMF.pure (.pubBit (some cCorrupt), { r with st := authGMWUpdSyncCh r.st sk cCorrupt })
        else if syncChalReady κ sk hne r.mh r.hm then
          unifBool.eval.map fun ch =>
            (.pubBit (some ch), { r with st := authGMWUpdSyncCh r.st sk ch })
        else PMF.pure (.pubBit none, r)
      else PMF.pure (.pubBit (r.st.pub.syncChallenge sk), r)
    else PMF.pure (.pubBit none, r)
  | .syncRespond sk zCorrupt =>
    if hne : sk.sender ≠ sk.verifier then
      if sk.valid κ c && (r.st.pub.syncResponse sk).isNone then
        match r.st.pub.syncChallenge sk with
        | some ch =>
          if sk.sender ∈ C then
            PMF.pure (.pubBit (some zCorrupt), { r with st := authGMWUpdSyncResp r.st sk zCorrupt })
          else
            let p := r.st.party sk.sender
            if authGMWSyncSlotReady p sk.wire sk.kind && p.syncMaskCommitted sk then
              let z := p.syncMaskBit sk ^^
                (ch && authGMWSyncLocalBit p sk.wire sk.verifier sk.kind)
              PMF.pure (.pubBit (some z),
                ⟨authGMWUpdSyncResp r.st sk z,
                  (r.mh.stepInput sk.sender
                    (.openLin (mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch))).2,
                  updPair sk.sender sk.verifier hne (fun role => hmStep role
                    (.openLin (mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch))) r.hm⟩)
            else PMF.pure (.pubBit none, r)
        | none => PMF.pure (.pubBit none, r)
      else PMF.pure (.pubBit (r.st.pub.syncResponse sk), r)
    else PMF.pure (.pubBit none, r)
  | .syncVerify sk =>
    if hne : sk.verifier ≠ sk.sender then
      let p := r.st.party sk.verifier
      if sk.verifier ∉ C && sk.valid κ c && !p.syncVerified sk then
        match r.st.pub.syncChallenge sk, r.st.pub.syncResponse sk with
        | some ch, some z =>
          if syncVerReady κ sk hne ch z r.mh r.hm then
            let p' := { p with syncVerified := Function.update p.syncVerified sk true }
            PMF.pure (.ack, { r with st := r.st.updParty sk.verifier p' })
          else PMF.pure (.ack, r)
        | _, _ => PMF.pure (.ack, r)
      else PMF.pure (.ack, r)
    else PMF.pure (.ack, r)
  | _ => PMF.pure (.ack, r)

/-- Pure semantics of `startOpen`, `sendOpen`, and `finalizeOpen` in the real protocol. -/
@[expose] def realOpenStep {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : AuthGMWNetQ n)
    (r : RealSnap n) : RealSnap n :=
  match q with
  | .startOpen i w recp =>
    if i ∈ C then
      if decide (w < c) && !r.st.pub.openReady (i, w, recp) then
        { r with st := authGMWUpdOpenReady r.st i w recp }
      else r
    else
      let p := r.st.party i
      if decide (w < c) && !p.aborted && p.ready w && p.zeroCommitted &&
          p.openVote (w, recp) && !p.openStarted (w, recp) then
        let st' := authGMWUpdOpenReady
          (r.st.updParty i
            { p with openStarted := Function.update p.openStarted (w, recp) true })
          i w recp
        let hm' :=
          if hir : i = recp then
            applyPairPeers i (fun role j =>
              let rRole := pairRoleOf recp j
              hmStep role (.reqMul (mpGMWMulId κ w (.pad rRole)) (mpGMWSpecPad κ w rRole))) r.hm
          else
            let rRole := pairRoleOf recp i
            updPair i recp hir (fun role =>
              hmStep role (.reqMul (mpGMWMulId κ w (.pad rRole)) (mpGMWSpecPad κ w rRole))) r.hm
        ⟨st', r.mh, hm'⟩
      else r
  | .sendOpen sender w recp =>
    if hne : sender ≠ recp then
      if sender ∈ C then r
      else
        let p := r.st.party sender
        if decide (w < c) && !p.aborted && p.openStarted (w, recp) && !p.openSent (w, recp) &&
            authGMWAllOpenStarted r.st.pub w recp then
          let rRole := pairRoleOf recp sender
          match authGMWExtractMulShare
              (pairReply r.hm sender recp hne (.queryMul (mpGMWMulId κ w (.pad rRole)))) with
          | some _ =>
            ⟨r.st.updParty sender { p with openSent := Function.update p.openSent (w, recp) true },
              r.mh,
              updPair sender recp hne
                (fun role => hmStep role (.openLin (mpGMWPairLinOpen κ w rRole))) r.hm⟩
          | none => r
        else r
    else r
  | .finalizeOpen w recp =>
    if recp ∈ C then r
    else
      let p := r.st.party recp
      if decide (w < c) && !p.aborted && p.openStarted (w, recp) && (p.opened w).isNone then
        match collectPeerOpen κ w r.hm recp with
        | some peerXor =>
          let p' := { p with opened := Function.update p.opened w (some (p.share w ^^ peerXor)) }
          { r with st := r.st.updParty recp p' }
        | none => r
      else r
  | _ => r

/-- Closed `PMF` semantics of `authGMWNetHandle` against `fMultiHCom n` and pairwise `fHComMul`. -/
@[expose] noncomputable def realNetStep {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (q : AuthGMWNetQ n) (r : RealSnap n) : PMF (AuthGMWNetR × RealSnap n) :=
  match q with
  | .initZero i =>
    if i ∈ C then PMF.pure (.ack, r)
    else
      let p := r.st.party i
      if !p.zeroCommitted then
        PMF.pure (.ack, ⟨r.st.updParty i { p with zeroCommitted := true }, r.mh,
          applyPairPeers i (fun role _ => hmStep role (.commit mpGMWPairZero false)) r.hm⟩)
      else PMF.pure (.ack, r)
  | .startWire i w op => PMF.pure (.ack, if i ∈ C then r else realStartWire κ c i w op r)
  | .finishInputShare i w => PMF.pure (.ack, if i ∈ C then r else realFinishInput κ c i w r)
  | .finishAndShare i w => PMF.pure (.ack, if i ∈ C then r else realFinishAnd κ c i w r)
  | .sacStart i _ _ | .sacFinishProd i _ _ | .sacCommitCoin i _ _ | .sacOpenCoin i _ _
  | .sacOpenD i _ _ | .sacOpenV i _ _ | .sacVerify i _ _ =>
    if i ∈ C then PMF.pure (.ack, r) else (realSacStep κ c q r).map (.ack, ·)
  | .syncCommitMask _ | .syncChallenge _ _ | .syncRespond _ _ | .syncVerify _ =>
    realSyncStep κ c C q r
  | .finalizeWire w op =>
    PMF.pure (.ack, if canFinalizePure κ c C r.st r.mh r.hm w op then
      { r with st := setReadyAll C w r.st } else r)
  | .startOpen _ _ _ | .sendOpen _ _ _ | .finalizeOpen _ _ =>
    PMF.pure (.ack, realOpenStep κ c C q r)
  | .abort => PMF.pure (.ack, { r with st := authGMWSetAbort C r.st })

/-! ### Closed real and ideal execution machines -/

section ExecMachines

variable {n : ℕ}

/-- Real-world closed machine `corruptRouter C (authGMWProtocol n cap κ C)`. -/
abbrev RealM (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :=
  corruptRouter C (authGMWProtocol n cap κ C)

/-- Ideal-world closed machine `execMachine (fAuthGMW n cap).toProtocol (authGMWSim n cap) κ C`. -/
abbrev IdealM (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :=
  execMachine (fAuthGMW n cap).toProtocol (authGMWSim n cap) κ C

/-- Execution-port query type shared by `RealM` and `IdealM`. -/
abbrev ExecQ (n : ℕ) : Type := (Fin n × AuthGMWInput n) ⊕ AuthGMWRealQ n

/-- Execution-port oracle spec shared by `RealM` and `IdealM`. -/
abbrev ExecSpec (n : ℕ) :=
  execSpec n (AuthGMWInput n) AuthGMWOutput (AuthGMWRealQ n) (AuthGMWRealR n)

end ExecMachines

end Cslib.Crypto.Protocols.UC.AuthGMWSim

end
