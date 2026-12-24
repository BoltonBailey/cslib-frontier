/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.TreeSpecialSound.Defs
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Ring

/-!
# Without-Replacement Multi-Round Tree-Finder and Presampling Coupling

Defines `InteractiveProver`, the recursive without-replacement multi-round tree-finder
`treeExtract`, its soundness (`treeExtract_sound`) and hard leaf-call ceiling
(`treeExtract_cost_le`), and the single-round deterministic presampling coupling
(`treeExtract_round_map_eq_detExtract`) reducing one round of `treeExtract` to `detExtract` on
presampled sub-extractor summaries (intermediate step toward #12979; multi-round extraction
probability and expected-query-count bounds consuming `detExtract` follow in a subsequent PR).

**Note for #12979 (`BulletproofIPA`):** `TranscriptTree` enforces pairwise-distinct challenges
(`Function.Injective chal`). Protocols such as `BulletproofIPA.IPATree` whose extractor requires
pairwise-distinct squares (`xᵢ² ≠ xⱼ²`) can instantiate `TranscriptTree` with `k_i` doubled (e.g.
`k_i = 7` nonzero challenges yield 4 distinct squares) or generalize distinctness to a
compatibility relation in a follow-up layer.

## Main definitions

* `Cslib.Crypto.Protocols.TreeSpecialSound.InteractiveProver`, `.run`, `.runOnChals`,
  `Cslib.Crypto.Protocols.TreeSpecialSound.allChalsUniform`: stateful multi-round public-coin
  interactive prover, its execution law, fixed-challenge execution, and uniform challenge law.
* `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtract`, `.maxExtractRuns`: recursive
  without-replacement multi-round tree-finder and its hard leaf-call ceiling `∏ |Chal_i|`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.summary`, `.detScan`, `.detExtract`: deterministic
  presampled single-round summary model coupled to `treeExtract`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.TailPerm`: bijections `Fin |C| ≃ C` conditioned on a
  fixed head element `π 0 = c₀`.

## Main results

* `InteractiveProver.run_eq_allChalsUniform_bind_runOnChals`: factoring `P.run` into uniform
  challenges followed by `P.runOnChals`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtract_done`, `.treeExtract_zero`: `@[simp]`
  base-case and zero-branching equations for opaque `treeExtract`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtract_sound`: every returned `TranscriptTree`
  satisfies `AllAccept`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtract_cost_le`: every outcome in `support`
  makes at most `maxExtractRuns rs` base-leaf prover invocations.
* `Cslib.Crypto.Protocols.TreeSpecialSound.treeExtract_round_map_eq_detExtract`: exact single-round
  presampling coupling between `treeExtract` (projected via `(isSome, cost)`) and `detExtract`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.scanChallenges_mem_cs`,
  `.scanChallenges_map_fst_congr`, `.scanChallenges_one_map_firstKey`: output-membership,
  cost-independence, and single-hit `List.find?` coupling of `scanChallenges`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.uniform_tailPerm_bind`: sampling a uniform head `c₀`
  followed by a uniform `TailPerm C c₀` equals sampling a uniform bijection `Fin |C| ≃ C`.

## References

* [T. Attema, S. Fehr, M. Klooß, *Fiat-Shamir Transformation of Multi-Round Interactive
  Proofs*][AFK2022], *J. Cryptol.* 36:36 (2023) open-access extended version of TCC 2022 (LNCS
  13747, pp. 113-142), Section 2.2 (printed/PDF pp. 8-10; Definition 6 on pp. 8-9), Section 3
  (printed/PDF pp. 16-21; Figure 2 and Lemma 2 on pp. 17-19), Section 6.1 (printed/PDF pp. 29-34;
  Figure 4 recursive sub-extractors `E_1, ..., E_mu` on p. 30 and Proposition 1 on pp. 31-32), and
  Section 6.2 (arbitrary per-round challenge sets, printed/PDF pp. 34-35).
-/

public section

namespace Cslib.Crypto.Protocols.TreeSpecialSound

open Cslib Cslib.Probability

/-! ## 1. Multi-Round Interactive Prover -/

/-- Multi-round stateful public-coin prover over a protocol round list `rs`. -/
inductive InteractiveProver (Resp : Type) : List RoundSpec → Type 1 where
  /-- Base case (0 remaining rounds): sample the final prover response. -/
  | done (resp : PMF Resp) : InteractiveProver Resp []
  /-- Recursive round: sample `(msg, state)`, then continue on any challenge `c : hd.Chal`. -/
  | step {hd : RoundSpec} {tl : List RoundSpec} (State : Type)
      (first : PMF (hd.Msg × State))
      (next : State → hd.Chal → InteractiveProver Resp tl) :
      InteractiveProver Resp (hd :: tl)

/-- Execute a multi-round public-coin prover with independent uniform challenges. -/
@[expose] noncomputable def InteractiveProver.run {Resp : Type} :
    {rs : List RoundSpec} → InteractiveProver Resp rs → PMF (AllMsgs rs × AllChals rs × Resp)
  | [], .done resp =>
    resp.map fun r => (PUnit.unit, PUnit.unit, r)
  | hd :: _, .step _ first next => do
    let (msg, st) ← first
    let c ← PMF.uniformOfFintype hd.Chal
    let (ms, cs, r) ← (next st c).run
    return ((msg, ms), (c, cs), r)

/-- Independent uniform distribution over all round challenges `AllChals rs`. -/
@[expose] noncomputable def allChalsUniform : (rs : List RoundSpec) → PMF (AllChals rs)
  | [] => PMF.pure PUnit.unit
  | hd :: tl =>
    (PMF.uniformOfFintype hd.Chal).bind fun c => (allChalsUniform tl).map fun cs => (c, cs)

/-- Execute a multi-round public-coin prover on a fixed challenge tuple `AllChals rs`, returning
the conditional distribution over prover messages and final response `(AllMsgs rs × Resp)`. -/
@[expose] noncomputable def InteractiveProver.runOnChals {Resp : Type} :
    {rs : List RoundSpec} → InteractiveProver Resp rs → AllChals rs → PMF (AllMsgs rs × Resp)
  | [], .done resp, _ => resp.map fun r => (PUnit.unit, r)
  | _ :: _, .step _ first next, (c, cs) =>
    first.bind fun (m, st) => ((next st c).runOnChals cs).map fun (ms, r) => ((m, ms), r)

/-- `InteractiveProver.run` equals sampling uniform challenges `cs ← allChalsUniform rs` and
running `P.runOnChals cs`. -/
theorem InteractiveProver.run_eq_allChalsUniform_bind_runOnChals {Resp : Type} :
    {rs : List RoundSpec} → (P : InteractiveProver Resp rs) →
      P.run = (allChalsUniform rs).bind fun cs =>
        (P.runOnChals cs).map fun (ms, r) => (ms, cs, r)
  | [], .done resp => by
    change resp.map (fun r => (PUnit.unit, PUnit.unit, r)) =
      (PMF.pure PUnit.unit).bind fun cs =>
        (resp.map fun r => (PUnit.unit, r)).map fun (ms, r) => (ms, cs, r)
    rw [PMF.pure_bind, PMF.map_comp]
    rfl
  | hd :: tl, .step _ first next => by
    have ih (st c) := run_eq_allChalsUniform_bind_runOnChals (next st c)
    change (first.bind fun p => (PMF.uniformOfFintype hd.Chal).bind fun c =>
        (next p.2 c).run.bind fun q => PMF.pure ((p.1, q.1), (c, q.2.1), q.2.2)) =
      ((PMF.uniformOfFintype hd.Chal).bind fun c =>
        (allChalsUniform tl).map fun cs => (c, cs)).bind fun ccs =>
          (first.bind fun p => ((next p.2 ccs.1).runOnChals ccs.2).map
            fun mr => ((p.1, mr.1), mr.2)).map fun mr => (mr.1, ccs, mr.2)
    simp_rw [ih]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    pmf_swap

/-! ## 2. Without-Replacement Tree-Finder (`treeExtract`) -/

/-- Without-replacement challenge scanner accumulating `total` distinct accepting responses from
`sub` over a duplicate-free challenge list `cs`. -/
noncomputable def scanChallenges {C : Type} {α : Type*} (total : ℕ)
    (sub : C → PMF (Option α × ℕ)) :
    (need : ℕ) → (cs : List C) → (acc : List (C × α)) → (cost : ℕ) →
    (acc.length + need = total) → (acc.map Prod.fst).Nodup → cs.Nodup →
    (∀ x ∈ cs, x ∉ acc.map Prod.fst) →
    PMF (Option { l : List (C × α) // l.length = total ∧ (l.map Prod.fst).Nodup } × ℕ)
  | 0, _, acc, cost, hLen, hNodup, _, _ =>
    PMF.pure (some ⟨acc, by simpa only [Nat.add_zero] using hLen, hNodup⟩, cost)
  | _ + 1, [], _, cost, _, _, _, _ =>
    PMF.pure (none, cost)
  | need' + 1, c :: cs', acc, cost, hLen, hNodup, hCsNodup, hDisj => do
    let (r, dc) ← sub c
    have hCs' : cs'.Nodup := (List.nodup_cons.mp hCsNodup).2
    have hcNot : c ∉ cs' := (List.nodup_cons.mp hCsNodup).1
    have hDisjKeep : ∀ x ∈ cs', x ∉ acc.map Prod.fst :=
      fun x hx => hDisj x (List.mem_cons_of_mem c hx)
    match r with
    | none =>
      scanChallenges total sub (need' + 1) cs' acc (cost + dc) hLen hNodup hCs' hDisjKeep
    | some t =>
      let acc' := (c, t) :: acc
      have hLen' : acc'.length + need' = total := by
        simp only [acc', List.length_cons]
        omega
      have hNodup' : (acc'.map Prod.fst).Nodup := by
        simp only [acc', List.map_cons, List.nodup_cons]
        exact ⟨hDisj c List.mem_cons_self, hNodup⟩
      have hDisj' : ∀ x ∈ cs', x ∉ acc'.map Prod.fst := by
        intro x hx hmem
        simp only [acc', List.map_cons, List.mem_cons] at hmem
        rcases hmem with rfl | hmem'
        · exact hcNot hx
        · exact hDisjKeep x hx hmem'
      scanChallenges total sub need' cs' acc' (cost + dc) hLen' hNodup' hCs' hDisj'

private def mkNodeFromList {hd : RoundSpec} {tl : List RoundSpec} {Resp : Type}
    {k : ℕ} {rest : List ℕ} (msg : hd.Msg)
    (l : { acc : List (hd.Chal × TranscriptTree Resp tl rest) //
      acc.length = k ∧ (acc.map Prod.fst).Nodup }) :
    TranscriptTree Resp (hd :: tl) (k :: rest) :=
  let chal : Fin k → hd.Chal := fun i => (l.val[i.val]'(by omega)).1
  have hinj : Function.Injective chal := by
    intro i j hEq
    have hij := (List.nodup_iff_injective_getElem.mp l.property.2)
      (a₁ := ⟨i.val, by
        simp only [List.length_map, l.property.1]
        exact i.isLt⟩)
      (a₂ := ⟨j.val, by
        simp only [List.length_map, l.property.1]
        exact j.isLt⟩)
      (by simpa only [List.getElem_map, chal] using hEq)
    exact Fin.ext (congrArg (Fin.val (n := (l.val.map Prod.fst).length)) hij)
  let children : Fin k → TranscriptTree Resp tl rest :=
    fun i => (l.val[i.val]'(by omega)).2
  .node msg chal hinj children

/-- Splits `List.ofFn π` for a bijection `π : Fin |C| ≃ C` into its head `π 0` and tail. -/
theorem list_ofFn_eq_cons_tail {C : Type} [Fintype C] [Nonempty C]
    (π : Fin (Fintype.card C) ≃ C) :
    List.ofFn π = π ⟨0, Fintype.card_pos⟩ :: (List.ofFn π).tail := by
  have hne : List.ofFn π ≠ [] := by
    simp only [ne_eq, List.ofFn_eq_nil_iff]
    exact Fintype.card_pos.ne'
  have hhead : (List.ofFn π).head hne = π ⟨0, Fintype.card_pos⟩ := by
    rw [List.head_eq_getElem, List.getElem_ofFn]
  exact ((List.cons_head_tail hne).symm).trans (by rw [hhead])

/-- Bijections `Fin |C| ≃ C` conditioned on a fixed head challenge `π 0 = c₀`. -/
abbrev TailPerm (C : Type) [Fintype C] [Nonempty C] (c₀ : C) : Type :=
  {π : Fin (Fintype.card C) ≃ C // π ⟨0, Fintype.card_pos⟩ = c₀}

/-- `TailPerm C c₀` is nonempty for every `c₀ : C`. -/
instance instNonemptyTailPerm {C : Type} [Fintype C] [Nonempty C] (c₀ : C) :
    Nonempty (TailPerm C c₀) := by
  classical
  let π₀ := (Fintype.equivFin C).symm
  refine ⟨⟨π₀.trans (Equiv.swap (π₀ ⟨0, Fintype.card_pos⟩) c₀), ?_⟩⟩
  simp only [Equiv.trans_apply, Equiv.swap_apply_left]

/-- Sampling a uniform head `c : C` and then a uniform `TailPerm C c` yields a uniform bijection
`Fin |C| ≃ C`. -/
theorem uniform_tailPerm_bind {C γ : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    (f : (Fin (Fintype.card C) ≃ C) → PMF γ) :
    ((PMF.uniformOfFintype C).bind fun c =>
      (PMF.uniformOfFintype (TailPerm C c)).bind fun π => f π.val) =
      (@PMF.uniformOfFintype (Fin (Fintype.card C) ≃ C) _
        ⟨(Fintype.equivFin C).symm⟩).bind f := by
  let c₀ : C := Classical.arbitrary C
  let swapEquiv (c : C) : TailPerm C c₀ ≃ TailPerm C c :=
    { toFun := fun τ => ⟨τ.val.trans (Equiv.swap c₀ c), by
        simp only [Equiv.trans_apply, τ.property, Equiv.swap_apply_left]⟩
      invFun := fun π => ⟨π.val.trans (Equiv.swap c₀ c), by
        simp only [Equiv.trans_apply, π.property, Equiv.swap_apply_right]⟩
      left_inv := fun τ => Subtype.ext (by
        ext i
        simp only [Equiv.trans_apply, Equiv.swap_apply_self])
      right_inv := fun π => Subtype.ext (by
        ext i
        simp only [Equiv.trans_apply, Equiv.swap_apply_self]) }
  have hSwap (c : C) :
      ((PMF.uniformOfFintype (TailPerm C c)).bind fun π => f π.val) =
        (PMF.uniformOfFintype (TailPerm C c₀)).bind fun τ =>
          f (τ.val.trans (Equiv.swap c₀ c)) :=
    (Probability.PMF.uniformOfFintype_bind_bijective (swapEquiv c).bijective fun _ => rfl).symm
  rw [congrArg (PMF.bind (PMF.uniformOfFintype C)) (funext hSwap)]
  let e : C × TailPerm C c₀ ≃ (Fin (Fintype.card C) ≃ C) :=
    { toFun := fun p => p.2.val.trans (Equiv.swap c₀ p.1)
      invFun := fun π => (π ⟨0, Fintype.card_pos⟩,
        ⟨π.trans (Equiv.swap c₀ (π ⟨0, Fintype.card_pos⟩)), by
          simp only [Equiv.trans_apply, Equiv.swap_apply_right]⟩)
      left_inv := fun ⟨c, τ⟩ => Prod.ext
        (by simp only [Equiv.trans_apply, τ.property, Equiv.swap_apply_left])
        (Subtype.ext (by
          ext i
          simp only [Equiv.trans_apply, τ.property, Equiv.swap_apply_left, Equiv.swap_apply_self]))
      right_inv := fun π => by
        ext i
        simp only [Equiv.trans_apply, Equiv.swap_apply_self] }
  have : Nonempty (Fin (Fintype.card C) ≃ C) := ⟨(Fintype.equivFin C).symm⟩
  exact Probability.PMF.uniformOfFintype_bind_bind_equiv e f

/-- Recursive without-replacement tree-finder over `InteractiveProver`: probes `π 0` first and
only scans `(List.ofFn π).tail` when `π 0` yields a valid subtree. Returns `some tree` together
with total base-leaf prover invocations `cost`. -/
noncomputable def treeExtract {Resp : Type} :
    {rs : List RoundSpec} → {ks : List ℕ} → ks.length = rs.length →
    InteractiveProver Resp rs →
    (AllMsgs rs → AllChals rs → Resp → Bool) →
    PMF (Option (TranscriptTree Resp rs ks) × ℕ)
  | [], [], _, .done resp, check =>
    resp.map fun r =>
      if check PUnit.unit PUnit.unit r then (some (.leaf r), 1) else (none, 1)
  | hd :: _, 0 :: _, _, .step _ first _, _ =>
    first.map fun p =>
      (some (.node p.1 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)), 0)
  | hd :: tl, (k' + 1) :: rest, hLen, .step _ first next, check =>
    first.bind fun p =>
      let N := Fintype.card hd.Chal
      (@PMF.uniformOfFintype (Fin N ≃ hd.Chal) _ ⟨(Fintype.equivFin hd.Chal).symm⟩).bind fun π =>
        let c0 := π ⟨0, Fintype.card_pos⟩
        let sub : hd.Chal → PMF (Option (TranscriptTree Resp tl rest) × ℕ) := fun c =>
          treeExtract (Nat.succ.inj hLen) (next p.2 c)
            fun ms cs r => check (p.1, ms) (c, cs) r
        (sub c0).bind fun r0 =>
          match r0.1 with
          | none => PMF.pure (none, r0.2)
          | some t0 =>
            let tail := (List.ofFn π).tail
            have hOfFn : (List.ofFn π).Nodup := List.nodup_ofFn.mpr π.injective
            have hConsNodup : (c0 :: tail).Nodup := (list_ofFn_eq_cons_tail π) ▸ hOfFn
            have hTailNodup : tail.Nodup := (List.nodup_cons.mp hConsNodup).2
            have hDisj : ∀ x ∈ tail, x ∉ ([c0] : List hd.Chal) := by
              intro x hx hmem
              rw [List.mem_singleton] at hmem
              subst hmem
              exact (List.nodup_cons.mp hConsNodup).1 hx
            (scanChallenges (k' + 1) sub k' tail [(c0, t0)] r0.2
              (by
                simp only [List.length_singleton]
                omega)
              (by simp only [List.map_cons, List.map_nil, List.nodup_singleton])
              hTailNodup hDisj).bind fun accRes =>
                PMF.pure (accRes.1.map fun acc => mkNodeFromList p.1 acc, accRes.2)

/-- Base-case equation for opaque `treeExtract` on a 0-round `.done` prover. -/
@[simp] theorem treeExtract_done {Resp : Type} (resp : PMF Resp)
    (check : AllMsgs [] → AllChals [] → Resp → Bool) :
    treeExtract (rs := []) (ks := []) rfl (.done resp) check =
      resp.map fun r =>
        if check PUnit.unit PUnit.unit r then (some (.leaf r), 1) else (none, 1) := by
  rfl

/-- Zero-branching equation for opaque `treeExtract` on `0 :: rest`. -/
@[simp] theorem treeExtract_zero {Resp : Type} {hd : RoundSpec} {tl : List RoundSpec}
    {rest : List ℕ} (hLen : (0 :: rest).length = (hd :: tl).length)
    {State : Type} (first : PMF (hd.Msg × State))
    (next : State → hd.Chal → InteractiveProver Resp tl)
    (check : AllMsgs (hd :: tl) → AllChals (hd :: tl) → Resp → Bool) :
    treeExtract hLen (.step State first next) check =
      first.map fun p =>
        (some (.node p.1 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)), 0) := by
  rfl

/-- Invariant preservation for `scanChallenges`: if every supported accepting call to `sub c`
satisfies `P c t` and every entry of `acc` satisfies `P`, then every entry of a successful scan
output satisfies `P`. -/
theorem mem_support_scanChallenges {C : Type} {α : Type*} {total : ℕ}
    {sub : C → PMF (Option α × ℕ)} {P : C → α → Prop}
    (hSub : ∀ c t n, (some t, n) ∈ (sub c).support → P c t) :
    ∀ {need : ℕ} {cs : List C} {acc : List (C × α)} {cost : ℕ}
      {hLen : acc.length + need = total} {hNodup : (acc.map Prod.fst).Nodup}
      {hCsNodup : cs.Nodup} {hDisj : ∀ x ∈ cs, x ∉ acc.map Prod.fst}
      {l : { l : List (C × α) // l.length = total ∧ (l.map Prod.fst).Nodup }} {costOut : ℕ},
      (∀ ct ∈ acc, P ct.1 ct.2) →
      (some l, costOut) ∈
        (scanChallenges total sub need cs acc cost hLen hNodup hCsNodup hDisj).support →
      ∀ ct ∈ l.val, P ct.1 ct.2
  | 0, _, acc, _, _, _, _, _, _, _, hAcc, hMem => by
    simp only [scanChallenges, PMF.mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hMem
    rcases hMem with ⟨rfl, _⟩
    exact hAcc
  | _ + 1, [], _, _, _, _, _, _, _, _, _, hMem => by
    simp only [scanChallenges, PMF.mem_support_pure_iff, Prod.mk.injEq, reduceCtorEq,
      false_and] at hMem
  | need' + 1, c :: cs', acc, cost, hLen, hNodup, hCsNodup, hDisj, l, costOut, hAcc, hMem => by
    unfold scanChallenges at hMem
    supp_cases hMem with ⟨⟨r, dc⟩, hr, hNext⟩
    cases r with
    | none =>
      exact mem_support_scanChallenges hSub hAcc hNext
    | some t =>
      refine mem_support_scanChallenges hSub (fun ct hct => ?_) hNext
      rcases List.mem_cons.mp hct with rfl | hct'
      · exact hSub c t dc hr
      · exact hAcc ct hct'

/-- Every entry in a successful `scanChallenges` output either came from `acc` or has its challenge
in `cs`. -/
theorem scanChallenges_mem_cs {C : Type} {α : Type*} {total : ℕ}
    {sub : C → PMF (Option α × ℕ)} :
    ∀ {need : ℕ} {cs : List C} {acc : List (C × α)} {cost : ℕ}
      {hLen : acc.length + need = total} {hNodup : (acc.map Prod.fst).Nodup}
      {hCsNodup : cs.Nodup} {hDisj : ∀ x ∈ cs, x ∉ acc.map Prod.fst}
      {l : { l : List (C × α) // l.length = total ∧ (l.map Prod.fst).Nodup }} {costOut : ℕ},
      (some l, costOut) ∈
        (scanChallenges total sub need cs acc cost hLen hNodup hCsNodup hDisj).support →
      ∀ ct ∈ l.val, ct ∈ acc ∨ ct.1 ∈ cs
  | 0, _, _, _, _, _, _, _, _, _, hMem, ct, hct => by
    simp only [scanChallenges, PMF.mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hMem
    rcases hMem with ⟨rfl, _⟩
    exact Or.inl hct
  | _ + 1, [], _, _, _, _, _, _, _, _, hMem, _, _ => by
    simp only [scanChallenges, PMF.mem_support_pure_iff, Prod.mk.injEq, reduceCtorEq,
      false_and] at hMem
  | _ + 1, c :: cs', _, _, _, _, _, _, _, _, hMem, ct, hct => by
    unfold scanChallenges at hMem
    supp_cases hMem with ⟨⟨r, _⟩, _, hNext⟩
    cases r with
    | none =>
      exact (scanChallenges_mem_cs hNext ct hct).imp_right (List.mem_cons_of_mem c)
    | some _ =>
      rcases scanChallenges_mem_cs hNext ct hct with ha | hc
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact Or.inr List.mem_cons_self
        · exact Or.inl ha'
      · exact Or.inr (List.mem_cons_of_mem c hc)

/-- The output distribution `(scanChallenges ...).map Prod.fst` ignores both the running `cost`
accumulator and the per-call costs of `sub`. -/
theorem scanChallenges_map_fst_congr {C : Type} {α : Type*} {total : ℕ}
    {sub₁ sub₂ : C → PMF (Option α × ℕ)}
    (hsub : ∀ c, (sub₁ c).map Prod.fst = (sub₂ c).map Prod.fst) :
    ∀ {need : ℕ} {cs : List C} {acc : List (C × α)} {cost₁ cost₂ : ℕ}
      {hLen : acc.length + need = total} {hNodup : (acc.map Prod.fst).Nodup}
      {hCsNodup : cs.Nodup} {hDisj : ∀ x ∈ cs, x ∉ acc.map Prod.fst},
      (scanChallenges total sub₁ need cs acc cost₁ hLen hNodup hCsNodup hDisj).map Prod.fst =
        (scanChallenges total sub₂ need cs acc cost₂ hLen hNodup hCsNodup hDisj).map Prod.fst
  | 0, _, _, _, _, _, _, _, _ => by simp only [scanChallenges, PMF.pure_map]
  | _ + 1, [], _, _, _, _, _, _, _ => by simp only [scanChallenges, PMF.pure_map]
  | need' + 1, c :: cs', acc, cost₁, cost₂, hLen, hNodup, hCsNodup, hDisj => by
    have hCs' : cs'.Nodup := (List.nodup_cons.mp hCsNodup).2
    have hcNot : c ∉ cs' := (List.nodup_cons.mp hCsNodup).1
    have hDisjKeep : ∀ x ∈ cs', x ∉ acc.map Prod.fst :=
      fun x hx => hDisj x (List.mem_cons_of_mem c hx)
    let cont : Option α →
        PMF (Option { l : List (C × α) // l.length = total ∧ (l.map Prod.fst).Nodup }) :=
      fun r => match r with
        | none => (scanChallenges total sub₂ (need' + 1) cs' acc 0 hLen hNodup hCs'
            hDisjKeep).map Prod.fst
        | some t => (scanChallenges total sub₂ need' cs' ((c, t) :: acc) 0
            (by simp only [List.length_cons]; omega)
            (by simp only [List.map_cons, List.nodup_cons]
                exact ⟨hDisj c List.mem_cons_self, hNodup⟩)
            hCs' (fun x hx hm => by
              simp only [List.map_cons, List.mem_cons] at hm
              rcases hm with rfl | hm'
              · exact hcNot hx
              · exact hDisjKeep x hx hm')).map Prod.fst
    simp only [scanChallenges, Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
    calc (sub₁ c).bind _
        = (sub₁ c).bind (cont ∘ Prod.fst) :=
          congrArg (PMF.bind (sub₁ c)) (funext fun ⟨r, _⟩ => by
            cases r <;> exact scanChallenges_map_fst_congr hsub)
      _ = ((sub₁ c).map Prod.fst).bind cont := (PMF.bind_map _ _ _).symm
      _ = ((sub₂ c).map Prod.fst).bind cont := by rw [hsub c]
      _ = (sub₂ c).bind (cont ∘ Prod.fst) := PMF.bind_map _ _ _
      _ = (sub₂ c).bind _ :=
          congrArg (PMF.bind (sub₂ c)) (funext fun ⟨r, _⟩ => by
            cases r <;> exact scanChallenges_map_fst_congr (fun _ => rfl))

/-- **Soundness of `treeExtract`**: every `TranscriptTree` returned in `support` satisfies
`AllAccept check` along all root-to-leaf transcripts. -/
theorem treeExtract_sound {Resp : Type} :
    ∀ {rs : List RoundSpec} {ks : List ℕ} {hLen : ks.length = rs.length}
      {P : InteractiveProver Resp rs} {check : AllMsgs rs → AllChals rs → Resp → Bool}
      {t : TranscriptTree Resp rs ks} {cost : ℕ},
      (some t, cost) ∈ (treeExtract hLen P check).support → t.AllAccept check
  | [], [], _, .done resp, check, t, cost, hMem => by
    simp only [treeExtract, PMF.mem_support_map_iff] at hMem
    obtain ⟨r, _, hEq⟩ := hMem
    by_cases hc : check PUnit.unit PUnit.unit r = true
    · simp only [hc, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at hEq
      obtain ⟨rfl, _⟩ := hEq
      exact hc
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, reduceCtorEq,
        false_and] at hEq
  | hd :: _, 0 :: _, _, .step _ first _, check, t, cost, hMem => by
    simp only [treeExtract, PMF.mem_support_map_iff] at hMem
    obtain ⟨p, _, hEq⟩ := hMem
    obtain ⟨h1, _⟩ := Prod.mk.inj hEq
    have ht := Option.some.inj h1
    subst ht
    intro i
    exact i.elim0
  | hd :: tl, (k' + 1) :: rest, hLen, .step _ first next, check, t, cost, hMem => by
    unfold treeExtract at hMem
    supp_cases hMem with ⟨p, _, π, ⟨r0, c0⟩, hr0, hRest⟩
    cases r0 with
    | none =>
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq, reduceCtorEq, false_and] at hRest
    | some t0 =>
      supp_cases hRest with ⟨⟨lOpt, costOut⟩, hl, hSome, _⟩
      cases lOpt with
      | none => simp only [Option.map_none, reduceCtorEq] at hSome
      | some l =>
        have ht0 : t0.AllAccept (fun ms cs r =>
            check (p.1, ms) (π ⟨0, Fintype.card_pos⟩, cs) r) := treeExtract_sound hr0
        have hSub : ∀ c (t' : TranscriptTree Resp tl rest) (n : ℕ),
            (some t', n) ∈ (treeExtract (Nat.succ.inj hLen) (next p.2 c)
              fun ms cs r => check (p.1, ms) (c, cs) r).support →
            t'.AllAccept (fun ms cs r => check (p.1, ms) (c, cs) r) := fun _ _ _ hn =>
          treeExtract_sound hn
        have hAll := mem_support_scanChallenges hSub (fun ct hct => by
          simp only [List.mem_singleton] at hct
          subst hct
          exact ht0) hl
        have ht : mkNodeFromList p.1 l = t := (Option.some.inj hSome).symm
        subst ht
        intro i
        exact hAll _ (List.getElem_mem (by
          simp only [l.property.1]
          exact i.isLt))

/-- Hard worst-case leaf-call ceiling `∏ |Chal_i|` for `treeExtract`. -/
@[expose] def maxExtractRuns (rs : List RoundSpec) : ℕ :=
  (rs.map fun r => Fintype.card r.Chal).prod

/-- Cost monotonicity for `scanChallenges`: every supported output has total cost at least the
initial `cost`. -/
theorem le_scanChallenges_cost {C : Type} {α : Type*} {total : ℕ}
    {sub : C → PMF (Option α × ℕ)} :
    ∀ {need : ℕ} {cs : List C} {acc : List (C × α)} {cost : ℕ}
      {hLen : acc.length + need = total} {hNodup : (acc.map Prod.fst).Nodup}
      {hCsNodup : cs.Nodup} {hDisj : ∀ x ∈ cs, x ∉ acc.map Prod.fst}
      {out : Option { l : List (C × α) // l.length = total ∧ (l.map Prod.fst).Nodup } × ℕ},
      out ∈ (scanChallenges total sub need cs acc cost hLen hNodup hCsNodup hDisj).support →
      cost ≤ out.2
  | 0, _, _, cost, _, _, _, _, _, h => by
    simp only [scanChallenges, PMF.mem_support_pure_iff] at h
    subst h
    exact le_rfl
  | _ + 1, [], _, cost, _, _, _, _, _, h => by
    simp only [scanChallenges, PMF.mem_support_pure_iff] at h
    subst h
    exact le_rfl
  | need' + 1, c :: cs', acc, cost, hLen, hNodup, hCsNodup, hDisj, out, h => by
    unfold scanChallenges at h
    supp_cases h with ⟨⟨r, dc⟩, _, hNext⟩
    cases r <;> exact le_trans (Nat.le_add_right cost dc) (le_scanChallenges_cost hNext)

/-- Worst-case cost ceiling for `scanChallenges`: when each call to `sub c` has cost `≤ M`, the
final cost is at most `cost + cs.length * M`. -/
theorem scanChallenges_cost_le {C : Type} {α : Type*} {total M : ℕ}
    {sub : C → PMF (Option α × ℕ)} (hM : ∀ c r dc, (r, dc) ∈ (sub c).support → dc ≤ M) :
    ∀ {need : ℕ} {cs : List C} {acc : List (C × α)} {cost : ℕ}
      {hLen : acc.length + need = total} {hNodup : (acc.map Prod.fst).Nodup}
      {hCsNodup : cs.Nodup} {hDisj : ∀ x ∈ cs, x ∉ acc.map Prod.fst}
      {out : Option { l : List (C × α) // l.length = total ∧ (l.map Prod.fst).Nodup } × ℕ},
      out ∈ (scanChallenges total sub need cs acc cost hLen hNodup hCsNodup hDisj).support →
      out.2 ≤ cost + cs.length * M
  | 0, cs, acc, cost, _, _, _, _, out, hMem => by
    simp only [scanChallenges, PMF.mem_support_pure_iff] at hMem
    subst hMem
    exact Nat.le_add_right cost _
  | _ + 1, [], _, cost, _, _, _, _, out, hMem => by
    simp only [scanChallenges, PMF.mem_support_pure_iff] at hMem
    subst hMem
    simp only [List.length_nil, zero_mul, Nat.add_zero, le_refl]
  | need' + 1, c :: cs', acc, cost, hLen, hNodup, hCsNodup, hDisj, out, hMem => by
    unfold scanChallenges at hMem
    supp_cases hMem with ⟨⟨r, dc⟩, hdc, hNext⟩
    have hdc_le := hM c r dc hdc
    cases r with
    | none =>
      have hRec := scanChallenges_cost_le hM hNext
      simp only [List.length_cons, Nat.succ_mul]
      omega
    | some t =>
      have hRec := scanChallenges_cost_le hM hNext
      simp only [List.length_cons, Nat.succ_mul]
      omega

/-- Every outcome in the support of `treeExtract` makes at most `maxExtractRuns rs` calls. -/
theorem treeExtract_cost_le {Resp : Type} :
    ∀ {rs : List RoundSpec} {ks : List ℕ} {hLen : ks.length = rs.length}
      {P : InteractiveProver Resp rs} {check : AllMsgs rs → AllChals rs → Resp → Bool}
      {out : Option (TranscriptTree Resp rs ks) × ℕ},
      out ∈ (treeExtract hLen P check).support → out.2 ≤ maxExtractRuns rs
  | [], [], _, .done resp, check, out, hMem => by
    simp only [treeExtract, PMF.mem_support_map_iff] at hMem
    obtain ⟨r, _, rfl⟩ := hMem
    split_ifs <;> simp only [maxExtractRuns, List.map_nil, List.prod_nil, le_refl]
  | hd :: _, 0 :: _, _, .step _ first _, _, out, hMem => by
    simp only [treeExtract, PMF.mem_support_map_iff] at hMem
    obtain ⟨p, _, rfl⟩ := hMem
    exact Nat.zero_le _
  | hd :: tl, (k' + 1) :: rest, hLen, .step _ first next, check, out, hMem => by
    unfold treeExtract at hMem
    supp_cases hMem with ⟨p, _, π, ⟨r0, dc0⟩, hdc0, hRest⟩
    have hdc0_le : dc0 ≤ maxExtractRuns tl := treeExtract_cost_le hdc0
    cases r0 with
    | none =>
      simp only [PMF.mem_support_pure_iff] at hRest
      subst hRest
      simp only [maxExtractRuns, List.map_cons, List.prod_cons]
      exact le_trans hdc0_le (Nat.le_mul_of_pos_left _ Fintype.card_pos)
    | some t0 =>
      supp_cases hRest with ⟨⟨accOpt, cost⟩, hScan, hEq⟩
      subst hEq
      have hScan_le := scanChallenges_cost_le
        (fun _ _ _ hdc => treeExtract_cost_le (rs := tl) hdc) hScan
      have hTailLen : (List.ofFn π).tail.length = Fintype.card hd.Chal - 1 := by
        simp only [List.length_tail, List.length_ofFn]
      have hNpos : 1 ≤ Fintype.card hd.Chal := Fintype.card_pos
      calc cost ≤ dc0 + (List.ofFn π).tail.length * maxExtractRuns tl := hScan_le
        _ ≤ maxExtractRuns tl + (Fintype.card hd.Chal - 1) * maxExtractRuns tl := by
          rw [hTailLen]
          exact Nat.add_le_add_right hdc0_le _
        _ = (1 + (Fintype.card hd.Chal - 1)) * maxExtractRuns tl := by ring
        _ = Fintype.card hd.Chal * maxExtractRuns tl := by
          rw [Nat.add_sub_cancel' hNpos]
        _ = maxExtractRuns (hd :: tl) := by
          simp only [maxExtractRuns, List.map_cons, List.prod_cons]

/-! ## 3. Deterministic Presampled Challenge Model (`detScan`, `detExtract`) -/

/-- Deterministic projection onto finite `Bool × Fin (M + 1)` for `PMF.pi` equivalence. -/
@[expose] def summary (M : ℕ) {α : Type*} (x : Option α × ℕ) : Bool × Fin (M + 1) :=
  (x.1.isSome, ⟨min x.2 M, Nat.lt_succ_of_le (min_le_right _ _)⟩)

/-- Deterministic challenge scan on presampled oracle summary `ω : C → Bool × Fin (M + 1)`. -/
@[expose] def detScan {C : Type} {M : ℕ} (ω : C → Bool × Fin (M + 1)) :
    ℕ → List C → ℕ → Bool × ℕ
  | 0, _, cost => (true, cost)
  | _ + 1, [], cost => (false, cost)
  | need + 1, c :: cs, cost =>
    let entry := ω c
    if entry.1 then detScan ω need cs (cost + entry.2.val)
    else detScan ω (need + 1) cs (cost + entry.2.val)

/-- Deterministic round extractor on presampled oracle `ω` and challenge ordering `π`. -/
@[expose] def detExtract {C : Type} [Fintype C] [Nonempty C] {M : ℕ}
    (k : ℕ) (ω : C → Bool × Fin (M + 1)) (π : Fin (Fintype.card C) ≃ C) : Bool × ℕ :=
  match k with
  | 0 => (true, 0)
  | k' + 1 =>
    let e0 := ω (π ⟨0, Fintype.card_pos⟩)
    if e0.1 then detScan ω k' (List.ofFn π).tail e0.2.val
    else (false, e0.2.val)

private theorem detScan_update_unused {C : Type} [DecidableEq C] {M : ℕ}
    (ω : C → Bool × Fin (M + 1)) (c : C) (v : Bool × Fin (M + 1)) :
    ∀ need cs cost, c ∉ cs →
      detScan (Function.update ω c v) need cs cost = detScan ω need cs cost
  | 0, _, _, _ => by simp only [detScan]
  | _ + 1, [], _, _ => by simp only [detScan]
  | need' + 1, x :: cs', cost, hNot => by
    have hne : x ≠ c := fun h => hNot (h ▸ List.mem_cons_self)
    have hNot' : c ∉ cs' := fun h => hNot (List.mem_cons_of_mem x h)
    simp only [detScan, Function.update_of_ne hne]
    split_ifs <;> exact detScan_update_unused ω c v _ cs' _ hNot'

private theorem bind_pi_map_of_unused {C α β : Type*} [Fintype C] [DecidableEq C] [Finite α]
    (p : C → PMF α) (c : C) (G : α → (C → α) → β)
    (hUnused : ∀ v ω v', G v (Function.update ω c v') = G v ω) :
    (p c).bind (fun v => (Probability.PMF.pi p).map (G v)) =
      (Probability.PMF.pi p).map fun ω => G (ω c) ω := by
  have h : (p c).bind (fun v => (Probability.PMF.pi p).map (G v)) =
      (p c).bind (fun v => (Probability.PMF.pi p).bind fun ω =>
        PMF.pure (G (Function.update ω c v c) (Function.update ω c v))) := by
    refine congrArg _ (funext fun v => ?_)
    rw [← PMF.bind_pure_comp]
    exact congrArg _ (funext fun ω => by
      simp only [Function.comp_def, Function.update_self, hUnused])
  rw [h, Probability.PMF.bind_pi_function_update (F := fun ω => PMF.pure (G (ω c) ω)),
    Function.update_eq_self]
  rfl

private theorem bind_sub_map_summary {C : Type} {α β : Type*} [Fintype C] {M : ℕ}
    (sub : C → PMF (Option α × ℕ)) (hM : ∀ c r dc, (r, dc) ∈ (sub c).support → dc ≤ M)
    (c : C) (G : Bool → ℕ → (C → Bool × Fin (M + 1)) → β) :
    (sub c).bind (fun p =>
        (Probability.PMF.pi fun x => (sub x).map (summary M)).map fun ω => G p.1.isSome p.2 ω) =
      ((sub c).map (summary M)).bind fun v =>
        (Probability.PMF.pi fun x => (sub x).map (summary M)).map fun ω => G v.1 v.2.val ω := by
  rw [PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support (sub c) _ _ fun ⟨r, dc⟩ hdc => ?_
  simp only [Function.comp_def, summary, min_eq_left (hM c r dc hdc)]

/-- Couples `scanChallenges` (projected to `(isSome, cost)`) to deterministic `detScan` on
presampled `summary M` outcomes. -/
theorem scanChallenges_map_eq_detScan {C : Type} {α : Type*} [Fintype C]
    {total M : ℕ} {sub : C → PMF (Option α × ℕ)}
    (hM : ∀ c r dc, (r, dc) ∈ (sub c).support → dc ≤ M) :
    ∀ {need : ℕ} {cs : List C} {acc : List (C × α)} {cost : ℕ}
      {hLen : acc.length + need = total} {hNodup : (acc.map Prod.fst).Nodup}
      {hCsNodup : cs.Nodup} {hDisj : ∀ x ∈ cs, x ∉ acc.map Prod.fst},
      (scanChallenges total sub need cs acc cost hLen hNodup hCsNodup hDisj).map
          (fun x => (x.1.isSome, x.2)) =
        (Probability.PMF.pi fun c => (sub c).map (summary M)).map
          fun ω => detScan ω need cs cost
  | 0, _, _, _, _, _, _, _ => by
    simp only [scanChallenges, detScan, PMF.pure_map, Option.isSome_some]
    exact (PMF.map_const _ _).symm
  | _ + 1, [], _, _, _, _, _, _ => by
    simp only [scanChallenges, detScan, PMF.pure_map, Option.isSome_none]
    exact (PMF.map_const _ _).symm
  | need' + 1, c :: cs', acc, cost, hLen, hNodup, hCsNodup, hDisj => by
    classical
    have hcNot : c ∉ cs' := (List.nodup_cons.mp hCsNodup).1
    let pSub : ∀ x : C, PMF (Bool × Fin (M + 1)) := fun x => (sub x).map (summary M)
    simp only [scanChallenges, Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
    trans (sub c).bind fun p =>
        (Probability.PMF.pi pSub).map fun ω =>
          detScan ω (if p.1.isSome then need' else need' + 1) cs' (cost + p.2)
    · refine congrArg (PMF.bind (sub c)) (funext fun ⟨r, dc⟩ => ?_)
      cases r with
      | none =>
        simpa only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using
          scanChallenges_map_eq_detScan hM (need := need' + 1) (cs := cs')
      | some _ =>
        simpa only [Option.isSome_some, ↓reduceIte] using
          scanChallenges_map_eq_detScan hM (need := need') (cs := cs')
    · rw [bind_sub_map_summary sub hM c
        (fun b dc ω => detScan ω (if b then need' else need' + 1) cs' (cost + dc))]
      rw [bind_pi_map_of_unused pSub c
        (fun v ω => detScan ω (if v.1 then need' else need' + 1) cs' (cost + v.2.val))
        (fun _ ω v' => detScan_update_unused ω c v' _ cs' _ hcNot)]
      refine congrArg _ (funext fun ω => ?_)
      by_cases hω : (ω c).1 <;>
        simp only [Function.comp_def, detScan, hω, Bool.false_eq_true, ↓reduceIte]

/-- Couples the first-hit challenge of `scanChallenges 1` (starting from an empty accumulator) to
`List.find?` on presampled independent Boolean success indicators. -/
theorem scanChallenges_one_map_firstKey {C : Type} {α : Type*} [Fintype C]
    (sub : C → PMF (Option α × ℕ)) :
    ∀ {cs : List C} (cost : ℕ) (hCsNodup : cs.Nodup),
      (scanChallenges 1 sub 1 cs [] cost rfl List.nodup_nil hCsNodup
          (fun _ _ h => by cases h)).map
          (fun o => o.1.map fun l => (l.val[0]'(by rw [l.property.1]; decide)).1) =
        (Probability.PMF.pi fun c => (sub c).map fun o => o.1.isSome).map
          fun ω => cs.find? ω
  | [], _, _ => by
    simp only [scanChallenges, PMF.pure_map, Option.map_none, List.find?_nil]
    exact (PMF.map_const _ _).symm
  | c :: cs', cost, hCsNodup => by
    classical
    have ⟨hcNot, hCs'⟩ := List.nodup_cons.mp hCsNodup
    let pB : C → PMF Bool := fun x => (sub x).map fun o => o.1.isSome
    have hfind_upd : ∀ (ω : C → Bool) (v : Bool),
        cs'.find? (Function.update ω c v) = cs'.find? ω := fun ω v => by
      clear hCs' hCsNodup
      induction cs' with
      | nil => rfl
      | cons x xs ih =>
        have hne : x ≠ c := fun h => hcNot (h ▸ List.mem_cons_self)
        simp only [List.find?_cons, Function.update_of_ne hne,
          ih (fun h => hcNot (List.mem_cons_of_mem x h))]
    simp only [scanChallenges, Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
    trans (sub c).bind fun p =>
        (Probability.PMF.pi pB).map fun ω => if p.1.isSome then some c else cs'.find? ω
    · refine congrArg (PMF.bind (sub c)) (funext fun ⟨r, dc⟩ => ?_)
      cases r with
      | none =>
        simpa only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using
          scanChallenges_one_map_firstKey sub (cost + dc) hCs'
      | some _ =>
        simp only [PMF.pure_map, Option.map_some, List.getElem_cons_zero,
          Option.isSome_some, ↓reduceIte]
        exact (PMF.map_const _ _).symm
    · refine (show _ = (pB c).bind fun b =>
          (Probability.PMF.pi pB).map fun ω => if b then some c else cs'.find? ω from
        (PMF.bind_map _ _ _).symm).trans ?_
      rw [bind_pi_map_of_unused pB c
        (fun b ω => if b then some c else cs'.find? ω)
        (fun b ω v' => by cases b <;> simp only [↓reduceIte, Bool.false_eq_true, hfind_upd])]
      refine congrArg (PMF.map · _) (funext fun ω => ?_)
      cases hω : ω c <;> simp [hω]

/-- Couples probing the head challenge `π 0` followed by `detScan` on `(List.ofFn π).tail` to
`detExtract` on presampled summaries `ω ← PMF.pi pSub`. -/
theorem detScan_head_bind_eq_detExtract {C : Type} [Fintype C] [Nonempty C]
    {M : ℕ} (k' : ℕ) (pSub : C → PMF (Bool × Fin (M + 1))) (π : Fin (Fintype.card C) ≃ C) :
    (pSub (π ⟨0, Fintype.card_pos⟩)).bind (fun v =>
      (Probability.PMF.pi pSub).map fun ω =>
        if v.1 then detScan ω k' (List.ofFn π).tail v.2.val else (false, v.2.val)) =
      (Probability.PMF.pi pSub).map fun ω => detExtract (k' + 1) ω π := by
  classical
  let c0 := π ⟨0, Fintype.card_pos⟩
  have hc0Not : c0 ∉ (List.ofFn π).tail :=
    (List.nodup_cons.mp ((list_ofFn_eq_cons_tail π) ▸ List.nodup_ofFn.mpr π.injective)).1
  exact bind_pi_map_of_unused pSub c0
    (fun v ω => if v.1 then detScan ω k' (List.ofFn π).tail v.2.val else (false, v.2.val))
    (fun v ω v' => by
      split_ifs
      · exact detScan_update_unused ω c0 v' k' _ _ hc0Not
      · rfl)

/-- Couples one round of `treeExtract` (projected to `(isSome, cost)`) to `detExtract` on
presampled sub-extractor summaries `ω` and uniform `π`. -/
theorem treeExtract_round_map_eq_detExtract {Resp : Type} {hd : RoundSpec}
    {tl : List RoundSpec} {k' : ℕ} {rest : List ℕ} (hLen : rest.length = tl.length)
    {State : Type} (first : PMF (hd.Msg × State))
    (next : State → hd.Chal → InteractiveProver Resp tl)
    (check : AllMsgs (hd :: tl) → AllChals (hd :: tl) → Resp → Bool) :
    (treeExtract (rs := hd :: tl) (ks := (k' + 1) :: rest)
        (by simp only [List.length_cons, hLen]) (.step State first next) check).map
        (fun x => (x.1.isSome, x.2)) =
      first.bind fun p =>
        let pSub : ∀ c : hd.Chal, PMF (Bool × Fin (maxExtractRuns tl + 1)) := fun c =>
          (treeExtract hLen (next p.2 c) fun ms cs r => check (p.1, ms) (c, cs) r).map
            (summary (maxExtractRuns tl))
        (Probability.PMF.pi pSub).bind fun ω =>
          (@PMF.uniformOfFintype (Fin (Fintype.card hd.Chal) ≃ hd.Chal) _
              ⟨(Fintype.equivFin hd.Chal).symm⟩).map fun π => detExtract (k' + 1) ω π := by
  classical
  have hNon : Nonempty (Fin (Fintype.card hd.Chal) ≃ hd.Chal) := ⟨(Fintype.equivFin hd.Chal).symm⟩
  simp only [treeExtract, PMF.map_bind]
  refine congrArg (PMF.bind first) (funext fun p => ?_)
  let sub : hd.Chal → PMF (Option (TranscriptTree Resp tl rest) × ℕ) := fun c =>
    treeExtract hLen (next p.2 c) fun ms cs r => check (p.1, ms) (c, cs) r
  let M := maxExtractRuns tl
  have hM : ∀ c r dc, (r, dc) ∈ (sub c).support → dc ≤ M := fun _ _ _ h => treeExtract_cost_le h
  let pSub : ∀ c : hd.Chal, PMF (Bool × Fin (M + 1)) := fun c => (sub c).map (summary M)
  have hSwap : (@PMF.uniformOfFintype (Fin (Fintype.card hd.Chal) ≃ hd.Chal) _ hNon).bind
      (fun π => (Probability.PMF.pi pSub).map fun ω => detExtract (k' + 1) ω π) =
      (Probability.PMF.pi pSub).bind fun ω =>
        (@PMF.uniformOfFintype (Fin (Fintype.card hd.Chal) ≃ hd.Chal) _ hNon).map
          fun π => detExtract (k' + 1) ω π := by
    pmf_swap
  rw [← hSwap]
  refine congrArg (PMF.bind _) (funext fun π => ?_)
  let c0 := π ⟨0, Fintype.card_pos⟩
  trans (sub c0).bind fun r0 =>
      (Probability.PMF.pi pSub).map fun ω =>
        if r0.1.isSome then detScan ω k' (List.ofFn π).tail r0.2 else (false, r0.2)
  · refine congrArg (PMF.bind (sub c0)) (funext fun ⟨r0, cost0⟩ => ?_)
    cases r0 with
    | none =>
      simp only [PMF.pure_map, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact (PMF.map_const _ _).symm
    | some t0 =>
      simp only [Option.isSome_some, ↓reduceIte, PMF.map_bind, PMF.pure_map, Option.isSome_map]
      exact scanChallenges_map_eq_detScan hM (total := k' + 1)
        (need := k') (cs := (List.ofFn π).tail) (acc := [(c0, t0)]) (cost := cost0)
  · rw [bind_sub_map_summary sub hM c0
      (fun b dc ω => if b then detScan ω k' (List.ofFn π).tail dc else (false, dc))]
    exact detScan_head_bind_eq_detExtract k' pSub π

-- Non-vacuous 1-round witness on a non-trivial predicate (`check` accepts challenges `0, 1` and
-- rejects `2`): `treeExtract` succeeds with positive probability (`cost ≤ 3`, `AllAccept check`),
-- while a 2-branch tree containing challenge `2` fails `AllAccept check`.
private example :
    let r : RoundSpec := { Msg := Unit, Chal := Fin 3 }
    let check : AllMsgs [r] → AllChals [r] → Unit → Bool := fun _ cs _ => decide (cs.1 ≠ 2)
    let P : InteractiveProver Unit [r] :=
      .step Unit (PMF.pure ((), ())) (fun _ _ => .done (PMF.pure ()))
    (∃ t cost, (some t, cost) ∈ (treeExtract (rs := [r]) (ks := [2]) rfl P check).support ∧
        t.AllAccept check ∧ cost ≤ 3) ∧
      ¬ (TranscriptTree.node (hd := r) (tl := []) (k := 2) (rest := []) ()
          (fun i : Fin 2 => ⟨i.val + 1, by omega⟩)
          (fun _ _ h => Fin.ext (by
            have hv := congrArg Fin.val h
            dsimp only at hv
            omega))
          (fun _ => .leaf ())).AllAccept check := by
  let r : RoundSpec := { Msg := Unit, Chal := Fin 3 }
  let check : AllMsgs [r] → AllChals [r] → Unit → Bool := fun _ cs _ => decide (cs.1 ≠ 2)
  let P : InteractiveProver Unit [r] :=
    .step Unit (PMF.pure ((), ())) (fun _ _ => .done (PMF.pure ()))
  constructor
  · have hsub (c : Fin 3) (hc : c ≠ 2) :
        (some (TranscriptTree.leaf ()), 1) ∈
          (treeExtract (rs := []) (ks := []) rfl (.done (PMF.pure ()))
            (fun ms cs resp => check ((), ms) (c, cs) resp)).support := by
      simp only [treeExtract, check, PMF.mem_support_map_iff, PMF.mem_support_pure_iff]
      exact ⟨(), trivial, by simp only [hc, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]⟩
    have hπ : (Equiv.refl (Fin 3)) ∈
        (@PMF.uniformOfFintype (Fin (Fintype.card (Fin 3)) ≃ Fin 3) _
          ⟨(Fintype.equivFin (Fin 3)).symm⟩).support :=
      Probability.PMF.mem_support_uniformOfFintype _
    have hscan : ∀ (cs : List (Fin 3)) (hLen hNod hCs hDisj), cs = [1, 2] →
        (some ⟨[(1, .leaf ()), (0, .leaf ())], by decide, by decide⟩, 2) ∈
          (scanChallenges 2
            (fun c => treeExtract (rs := []) (ks := []) rfl (.done (PMF.pure ()))
              (fun ms cs resp => check ((), ms) (c, cs) resp))
            1 cs [(0, .leaf ())] 1 hLen hNod hCs hDisj).support := by
      rintro _ hLen hNod hCs hDisj rfl
      simp only [scanChallenges, Probability.PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff]
      exact ⟨(some (.leaf ()), 1), hsub 1 (by decide), by simp only [PMF.mem_support_pure_iff]⟩
    let l : { acc : List (Fin 3 × TranscriptTree Unit [] []) //
        acc.length = 2 ∧ (acc.map Prod.fst).Nodup } :=
      ⟨[(1, .leaf ()), (0, .leaf ())], by decide, by decide⟩
    have hmem : (some (mkNodeFromList (hd := r) (tl := []) () l), 2) ∈
        (treeExtract (rs := [r]) (ks := [2]) rfl P check).support := by
      refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨((), ()), ?_, ?_⟩
      · simp only [PMF.mem_support_pure_iff]
      · refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨Equiv.refl (Fin 3), hπ, ?_⟩
        refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨(some (.leaf ()), 1), hsub 0 (by decide), ?_⟩
        refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨(some l, 2), hscan _ _ _ _ _ (by decide), ?_⟩
        simp only [PMF.mem_support_pure_iff]
        rfl
    exact ⟨mkNodeFromList () l, 2, hmem, treeExtract_sound hmem, by decide⟩
  · intro hAll
    have h1 := hAll 1
    simp only [TranscriptTree.AllAccept] at h1
    exact absurd h1 (by decide)

end Cslib.Crypto.Protocols.TreeSpecialSound
