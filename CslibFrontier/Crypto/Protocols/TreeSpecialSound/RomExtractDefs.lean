/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.TreeSpecialSound.Extractor
public import CslibFrontier.Languages.Probabilistic.Forking
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Constructive 1-Round `Q`-Query Classical-ROM Extractor: Definitions & Soundness

Defines named-query acceptance `namedAccept`, the rewound single-challenge oracle `romSub` (built
on `Cslib.Probability.Forking.glue`), and the constructive 1-round `Q`-query classical-ROM tree
extractor `romTreeExtract1`, together with soundness (`romTreeExtract1_sound`), hard per-execution
run ceiling (`romTreeExtract1_cost_le`), run-count summability (`summable_romTreeExtract1_runs`),
and presampling coupling to `detExtract` (`bind_branchStep_eq_detExtract`) (step toward #12979 /
[AFK2022], *J. Cryptol.* 36:36 (2023) open-access extended version, Section 3, printed/PDF
pp. 16-21, Figure 2, Lemma 2 on pp. 17-19, and Lemma 3 on pp. 20-21, and Section 4, printed/PDF
pp. 21-23, Figure 3 on p. 22 and Lemma 4 on pp. 22-23).

**Model scope:** `romTreeExtract1` operates in `Cslib.OracleComp.runWithAnswers`'s Bellare–Neven
fresh-answer-tape model (distinct-query tapes padded by `default` past `Q`). A consistent
memoized lazy-RO wrapper with unqueried verifier-query padding (`Q → Q + 1`) layers on top of
this base extractor.

## Main definitions

* `Cslib.Crypto.Protocols.TreeSpecialSound.RomExtractedWitness`, `.RomRunTrace`, `.romRunTrace`:
  extracted `k`-transcript witness bundle and deterministic execution trace on a presampled tape.
* `Cslib.Crypto.Protocols.TreeSpecialSound.namedAccept`, `.romNamedAcceptProb`, `.romSub`,
  `.romScanTail`, `.romTreeExtract1`, `.branchStep`: named-query acceptance, rewinding subroutine,
  and constructive `Q`-query classical-ROM tree extractor.

## Main results

* `Cslib.Crypto.Protocols.TreeSpecialSound.bind_branchStep_eq_detExtract`: presampling coupling
  from each named-query branch of `romTreeExtract1` to `detExtract`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.romTreeExtract1_sound`: every extracted witness has
  supported coins, injective challenges, and accepting executions sharing `w.query` at `w.index`.
* `Cslib.Crypto.Protocols.TreeSpecialSound.romTreeExtract1_zero_cost_eq_one`,
  `.romTreeExtract1_cost_le`, `.summable_romTreeExtract1_runs`: hard `1 ≤ cost ≤ |H|` bounds
  and run-count summability.

## References

* [T. Attema, S. Fehr, M. Klooß, *Fiat-Shamir Transformation of Multi-Round Interactive
  Proofs*][AFK2022], *J. Cryptol.* 36:36 (2023) open-access extended version of TCC 2022 (LNCS
  13747, pp. 113-142), Section 3 (printed/PDF pp. 16-21; Figure 2 and Lemma 2 on pp. 17-19, and
  Lemma 3 on pp. 20-21) and Section 4 (printed/PDF pp. 21-23; Figure 3 on p. 22 and Lemma 4
  without-replacement 1-round ROM extractor on pp. 22-23).
* [M. Bellare, G. Neven, *Multi-Signatures in the Plain Public-Key Model and a General Forking
  Lemma*][BellareNeven2006], Section 3, Lemma 1 (General Forking Lemma, fresh-answer-tape
  `h_1, ..., h_q` model and named index `J in {0, ..., q}`, 10-page author PDF pp. 4-5; ACM CCS
  2006 printed pp. 393-394).
-/

public section

namespace Cslib.Crypto.Protocols.TreeSpecialSound

open Cslib Cslib.Probability
open scoped BigOperators ENNReal

/-! ## 1. Named Acceptance, Rewound Subroutine, Extractor, and Soundness -/

/-- Bundled witness produced by a 1-round `Q`-query `k`-special-soundness ROM extractor. -/
structure RomExtractedWitness (Query H S β : Type) (Q k : ℕ) where
  /-- Initial coins `s` shared by all extracted executions. -/
  coins : S
  /-- Named query position `j < Q` at which all executions fork. -/
  index : Fin Q
  /-- Common oracle query `q` asked at position `index`. -/
  query : Query
  /-- Pairwise distinct oracle responses `Fin k → H` at `index`. -/
  chals : Fin k → H
  /-- Corresponding accepting prover outputs `Fin k → β`. -/
  resps : Fin k → β

/-- Trace of running an oracle program on fixed answers: optional named query index, output
value, and list of queries made. -/
structure RomRunTrace (Query β : Type) where
  /-- Optional named query position returned by the program. -/
  namedIdx : Option ℕ
  /-- Prover output value. -/
  output : β
  /-- Ordered list of oracle queries asked during execution. -/
  queries : List Query

/-- Deterministic run trace of `P s` on presampled answer tape `ans`. -/
@[expose] def romRunTrace {Query H S β : Type} {Q : ℕ} (default : H)
    (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β)) (s : S)
    (ans : Fin Q → H) : RomRunTrace Query β :=
  match OracleComp.runWithAnswers default (P s) (List.ofFn ans) with
  | ((idx, out), qs) => ⟨idx, out, qs⟩

private theorem romRunTrace_eq {Query H S β : Type} {Q : ℕ} (default : H)
    (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β)) (s : S)
    (ans : Fin Q → H) :
    let tr := romRunTrace default P s ans
    OracleComp.runWithAnswers default (P s) (List.ofFn ans) =
      ((tr.namedIdx, tr.output), tr.queries) :=
  rfl

/-- Runs `P s` deterministically on presampled answers `ans` and checks whether it validly names
a query position `j < Q` whose query-answer pair `(q, ans j)` and return value `b` satisfy
`accept`. -/
@[expose] def namedAccept {Query H S β : Type} (default : H) (Q : ℕ)
    (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (ans : Fin Q → H) :
    Option (Fin Q × Query × β) :=
  let tr := romRunTrace default P s ans
  match hIdx : OracleComp.validIndex Q tr.queries.length tr.namedIdx with
  | none => none
  | some j =>
    let hlt : j.val < tr.queries.length := (OracleComp.validIndex_eq_some hIdx).2
    let q := tr.queries[j.val]'hlt
    if accept s q (ans j) tr.output then some (j, q, tr.output) else none

/-- Unpacks `namedAccept = some (j, q, b)` into `validIndex`, query, output equality, and
acceptance predicate. -/
theorem namedAccept_eq_some {Query H S β : Type} {default : H} {Q : ℕ}
    {P : S → OracleComp (fun _ : Query => H) (Option ℕ × β)}
    {accept : S → Query → H → β → Bool} {s : S} {ans : Fin Q → H}
    {j : Fin Q} {q : Query} {b : β}
    (h : namedAccept default Q P accept s ans = some (j, q, b)) :
    let tr := romRunTrace default P s ans
    OracleComp.validIndex Q tr.queries.length tr.namedIdx = some j ∧
      b = tr.output ∧ ∃ hlt : j.val < tr.queries.length,
        tr.queries[j.val]'hlt = q ∧ accept s q (ans j) b = true := by
  dsimp only [namedAccept] at h
  split at h
  · simp only [reduceCtorEq] at h
  · next j' hIdx =>
    split_ifs at h with hAcc
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hIdx, rfl, (OracleComp.validIndex_eq_some hIdx).2, rfl, hAcc⟩

private theorem namedAccept_same_prefix_query {Query H S β : Type} {default : H} {Q : ℕ}
    {P : S → OracleComp (fun _ : Query => H) (Option ℕ × β)}
    {accept : S → Query → H → β → Bool} {s : S} {ans₁ ans₂ : Fin Q → H}
    {j : Fin Q} {q₁ q₂ : Query} {b₁ b₂ : β}
    (h₁ : namedAccept default Q P accept s ans₁ = some (j, q₁, b₁))
    (h₂ : namedAccept default Q P accept s ans₂ = some (j, q₂, b₂))
    (hTake : (List.ofFn ans₁).take j.val = (List.ofFn ans₂).take j.val) :
    q₁ = q₂ := by
  obtain ⟨_, _, hlt₁, hq₁, _⟩ := namedAccept_eq_some h₁
  obtain ⟨_, _, hlt₂, hq₂, _⟩ := namedAccept_eq_some h₂
  have hTakeRun := OracleComp.take_runWithAnswers default (P s) hTake
  rw [romRunTrace_eq default P s ans₁, romRunTrace_eq default P s ans₂] at hTakeRun
  dsimp only at hTakeRun
  exact Option.some.inj (by
    simpa only [List.getElem?_take, Nat.lt_succ_self, ↓reduceIte,
      List.getElem?_eq_getElem hlt₁, List.getElem?_eq_getElem hlt₂, hq₁, hq₂] using
      congrArg (·[j.val]?) hTakeRun)

/-- Probability over coins `s ← first` and uniform answers `ans ← U(Fin Q → H)` that `P s`
validly names a query and passes `accept`. -/
@[expose] noncomputable def romNamedAcceptProb {Query H S β : Type} [Fintype H] [Nonempty H]
    (default : H) (Q : ℕ) (first : PMF S)
    (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) : ℝ :=
  ((first.bind fun s => (PMF.uniformOfFintype (Fin Q → H)).map fun ans =>
    (namedAccept default Q P accept s ans).isSome) true).toReal

/-- Single-challenge rewound subroutine at named index `j` and prefix tape `ans`: keeps answers
strictly before `j` equal to `ans`, sets answer `c` at `j`, samples fresh suffix answers
`r' ← U(Fin Q → H)` after `j`, and accepts iff `namedAccept` still names `j`. -/
@[expose] noncomputable def romSub {Query H S β : Type} [Fintype H] [Nonempty H]
    (default : H) (Q : ℕ) (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (j : Fin Q) (ans : Fin Q → H) (c : H) :
    PMF (Option β × ℕ) :=
  (PMF.uniformOfFintype (Fin Q → H)).map fun r' =>
    match namedAccept default Q P accept s (Forking.glue j ans c r') with
    | some (j', _, b') => (if j' = j then some b' else none, 1)
    | none => (none, 1)

private theorem romSub_glue {Query H S β : Type} [Fintype H] [Nonempty H]
    (default : H) (Q : ℕ) (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (j : Fin Q)
    (b : Fin Q → H) (t : H) (r : Fin Q → H) :
    romSub default Q P accept s j (Forking.glue j b t r) = romSub default Q P accept s j b := by
  funext c
  simp only [romSub, Forking.glue_glue]

/-- Every execution of `romSub` records query cost `1`. -/
theorem romSub_cost_eq_one {Query H S β : Type} [Fintype H] [Nonempty H]
    {default : H} {Q : ℕ} {P : S → OracleComp (fun _ : Query => H) (Option ℕ × β)}
    {accept : S → Query → H → β → Bool} {s : S} {j : Fin Q} {ans : Fin Q → H} {c : H}
    {r : Option β} {dc : ℕ} (h : (r, dc) ∈ (romSub default Q P accept s j ans c).support) :
    dc = 1 := by
  simp only [romSub, PMF.mem_support_map_iff] at h
  obtain ⟨r', _, hr⟩ := h
  cases hN : namedAccept default Q P accept s (Forking.glue j ans c r') <;>
    simp only [hN] at hr <;> exact (Prod.mk.inj hr).2.symm

/-- Tail without-replacement challenge scan after an accepting initial execution `(j, q, b₀)` on
tape `ans`. -/
noncomputable def romScanTail {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k' : ℕ) (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (j : Fin Q) (q : Query)
    (ans : Fin Q → H) (b₀ : β) :
    PMF (Option (RomExtractedWitness Query H S β Q (k' + 1)) × ℕ) := do
  let π ← PMF.uniformOfFintype (TailPerm H (ans j))
  let tail := (List.ofFn π.val).tail
  have hCons : (ans j :: tail).Nodup := by
    have hEq : ans j :: tail = List.ofFn π.val := by
      have h := list_ofFn_eq_cons_tail π.val
      rw [π.property] at h
      exact h.symm
    exact hEq ▸ List.nodup_ofFn.mpr π.val.injective
  have hDisj : ∀ x ∈ tail, x ∉ ([ans j] : List H) := fun x hx hmem => by
    rw [List.mem_singleton] at hmem
    subst hmem
    exact (List.nodup_cons.mp hCons).1 hx
  let res ← scanChallenges (k' + 1) (romSub default Q P accept s j ans) k' tail
    [(ans j, b₀)] 1
    (by simp only [List.length_singleton]; omega)
    (by simp only [List.map_cons, List.map_nil, List.nodup_singleton])
    (List.nodup_cons.mp hCons).2 hDisj
  let out : Option (RomExtractedWitness Query H S β Q (k' + 1)) :=
    res.1.map fun ⟨l, hlLen, _⟩ =>
      ⟨s, j, q,
        fun i => (l[i.val]'(by rw [hlLen]; exact i.isLt)).1,
        fun i => (l[i.val]'(by rw [hlLen]; exact i.isLt)).2⟩
  PMF.pure (out, res.2)

/-- Constructive 1-round `k`-special-soundness classical-ROM extractor for a `Q`-query oracle
program `P`: executes `P s` once on uniform presampled answers `ans`, and if `namedAccept` yields
`(j, q, b₀)`, draws a uniformly random tail permutation `π` starting at `ans j` and scans the
remaining challenges without replacement via `scanChallenges`. -/
@[expose] noncomputable def romTreeExtract1 {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k : ℕ) (first : PMF S)
    (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) :
    PMF (Option (RomExtractedWitness Query H S β Q k) × ℕ) :=
  match k with
  | 0 => do
    let s ← first
    let ans ← PMF.uniformOfFintype (Fin Q → H)
    match namedAccept default Q P accept s ans with
    | none => PMF.pure (none, 1)
    | some (j, q, _) => PMF.pure (some ⟨s, j, q, Fin.elim0, Fin.elim0⟩, 1)
  | k' + 1 => do
    let s ← first
    let ans ← PMF.uniformOfFintype (Fin Q → H)
    match namedAccept default Q P accept s ans with
    | none => PMF.pure (none, 1)
    | some (j, q, b₀) => romScanTail default Q k' P accept s j q ans b₀

private theorem romScanTail_sound {Query H S β : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    {default : H} {Q k' : ℕ} {P : S → OracleComp (fun _ : Query => H) (Option ℕ × β)}
    {accept : S → Query → H → β → Bool} {s : S} {j : Fin Q} {q : Query}
    {ans : Fin Q → H} {b₀ : β}
    (hNamed0 : namedAccept default Q P accept s ans = some (j, q, b₀))
    {w : RomExtractedWitness Query H S β Q (k' + 1)} {cost : ℕ}
    (hw : (some w, cost) ∈ (romScanTail default Q k' P accept s j q ans b₀).support) :
    w.coins = s ∧ w.index = j ∧ w.query = q ∧ Function.Injective w.chals ∧
      ∀ i : Fin (k' + 1), accept s q (w.chals i) (w.resps i) = true ∧
        ∃ r : Fin Q → H, r j = w.chals i ∧
          namedAccept default Q P accept s r = some (j, q, w.resps i) := by
  unfold romScanTail at hw
  supp_cases hw with ⟨π, ⟨res1, resCost⟩, hRes, hOut, _⟩
  cases res1 with
  | none => simp only [Option.map_none, reduceCtorEq] at hOut
  | some acc =>
    obtain ⟨l, hlLen, hlNodup⟩ := acc
    obtain rfl := Option.some.inj hOut
    let Inv : H → β → Prop := fun c b =>
      accept s q c b = true ∧
        ∃ r : Fin Q → H, r j = c ∧ namedAccept default Q P accept s r = some (j, q, b)
    have hInv0 : ∀ cb ∈ ([(ans j, b₀)] : List (H × β)), Inv cb.1 cb.2 := by
      intro cb hcb
      rw [List.mem_singleton] at hcb
      subst hcb
      exact ⟨(namedAccept_eq_some hNamed0).2.2.choose_spec.2, ans, rfl, hNamed0⟩
    have hInvSub : ∀ c b dc, (some b, dc) ∈ (romSub default Q P accept s j ans c).support →
        Inv c b := by
      intro c b dc hMem
      simp only [romSub, PMF.mem_support_map_iff] at hMem
      obtain ⟨r', _, hMatch⟩ := hMem
      cases hN : namedAccept default Q P accept s (Forking.glue j ans c r') with
      | none => simp only [hN, Prod.mk.injEq, reduceCtorEq, false_and] at hMatch
      | some jq =>
        rcases jq with ⟨j', q', b'⟩
        simp only [hN] at hMatch
        split_ifs at hMatch with hj
        · subst j'
          obtain rfl := Option.some.inj (Prod.mk.inj hMatch).1
          have hq' : q' = q :=
            (namedAccept_same_prefix_query hNamed0 hN (Forking.take_ofFn_glue j ans c r').symm).symm
          subst q'
          have hAcc := (namedAccept_eq_some hN).2.2.choose_spec.2
          rw [Forking.glue_self] at hAcc
          exact ⟨hAcc, Forking.glue j ans c r', Forking.glue_self j ans c r', hN⟩
        · exact absurd (Prod.mk.inj hMatch).1 (by simp only [reduceCtorEq, not_false_eq_true])
    have hResAcc := mem_support_scanChallenges hInvSub hInv0 hRes
    refine ⟨rfl, rfl, rfl, fun i₁ i₂ hCh => ?_, fun i => hResAcc _ (List.getElem_mem _)⟩
    have hMap : (l.map Prod.fst)[i₁.val]'(by rw [List.length_map, hlLen]; exact i₁.isLt) =
        (l.map Prod.fst)[i₂.val]'(by rw [List.length_map, hlLen]; exact i₂.isLt) := by
      rw [List.getElem_map, List.getElem_map]
      exact hCh
    exact Fin.ext ((List.Nodup.getElem_inj_iff hlNodup).mp hMap)

/-- **Soundness of 1-round classical-ROM tree extraction**: every witness `w` output by
`romTreeExtract1` uses supported coins `w.coins ∈ first.support`, pairwise distinct oracle
responses `w.chals`, and valid executions `w.resps` satisfying `accept w.coins w.query (w.chals i)
(w.resps i) = true` whose `w.index`-th query is `w.query`. -/
theorem romTreeExtract1_sound {Query H S β : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    {default : H} {Q k : ℕ} {first : PMF S}
    {P : S → OracleComp (fun _ : Query => H) (Option ℕ × β)}
    {accept : S → Query → H → β → Bool}
    {w : RomExtractedWitness Query H S β Q k} {cost : ℕ}
    (hw : (some w, cost) ∈ (romTreeExtract1 default Q k first P accept).support) :
    w.coins ∈ first.support ∧ Function.Injective w.chals ∧
      ∀ i : Fin k, accept w.coins w.query (w.chals i) (w.resps i) = true ∧
        ∃ ans : Fin Q → H, ans w.index = w.chals i ∧
          namedAccept default Q P accept w.coins ans = some (w.index, w.query, w.resps i) := by
  cases k with
  | zero =>
    unfold romTreeExtract1 at hw
    supp_cases hw with ⟨s, hs, ans, hMatch⟩
    cases hN : namedAccept default Q P accept s ans with
    | none =>
      simp only [hN, PMF.mem_support_pure_iff, Prod.mk.injEq, reduceCtorEq, false_and] at hMatch
    | some jqb =>
      rcases jqb with ⟨j, q, b₀⟩
      simp only [hN, PMF.mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hMatch
      obtain ⟨rfl, _⟩ := hMatch
      exact ⟨hs, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k' =>
    unfold romTreeExtract1 at hw
    supp_cases hw with ⟨s, hs, ans, hMatch⟩
    cases hN : namedAccept default Q P accept s ans with
    | none =>
      simp only [hN, PMF.mem_support_pure_iff, Prod.mk.injEq, reduceCtorEq, false_and] at hMatch
    | some jqb =>
      rcases jqb with ⟨j, q, b₀⟩
      simp only [hN] at hMatch
      obtain ⟨hCoins, hIdx, hQeq, hInj, hAcc⟩ := romScanTail_sound hN hMatch
      rw [hCoins, hIdx, hQeq]
      exact ⟨hs, hInj, hAcc⟩

private theorem romScanTail_cost_bounds {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    {default : H} {Q k' : ℕ} {P : S → OracleComp (fun _ : Query => H) (Option ℕ × β)}
    {accept : S → Query → H → β → Bool} {s : S} {j : Fin Q} {q : Query}
    {ans : Fin Q → H} {b₀ : β}
    {out : Option (RomExtractedWitness Query H S β Q (k' + 1))} {cost : ℕ}
    (hw : (out, cost) ∈ (romScanTail default Q k' P accept s j q ans b₀).support) :
    1 ≤ cost ∧ cost ≤ Fintype.card H := by
  unfold romScanTail at hw
  supp_cases hw with ⟨π, res, hRes, _, rfl⟩
  have hGe : 1 ≤ res.2 := le_scanChallenges_cost hRes
  have hLe := scanChallenges_cost_le (M := 1) (fun _ _ _ h => le_of_eq (romSub_cost_eq_one h)) hRes
  have hLenTail : (List.ofFn π.val).tail.length = Fintype.card H - 1 := by
    simp only [List.length_tail, List.length_ofFn]
  have hPos : 1 ≤ Fintype.card H := Fintype.card_pos
  rw [hLenTail, mul_one] at hLe
  omega

/-- For `k = 0`, every supported execution of `romTreeExtract1` makes exactly `1` run. -/
theorem romTreeExtract1_zero_cost_eq_one {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    {default : H} {Q : ℕ} {first : PMF S}
    {P : S → OracleComp (fun _ : Query => H) (Option ℕ × β)}
    {accept : S → Query → H → β → Bool}
    {out : Option (RomExtractedWitness Query H S β Q 0) × ℕ}
    (h : out ∈ (romTreeExtract1 default Q 0 first P accept).support) :
    out.2 = 1 := by
  unfold romTreeExtract1 at h
  supp_cases h with ⟨s, _, ans, hMatch⟩
  cases hN : namedAccept default Q P accept s ans <;>
    simp only [hN, PMF.mem_support_pure_iff] at hMatch <;>
    exact congrArg Prod.snd hMatch

/-- Every execution of `romTreeExtract1` makes between `1` and `|H|` calls to `P`. -/
theorem romTreeExtract1_cost_le {Query H S β : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    {default : H} {Q k : ℕ} {first : PMF S}
    {P : S → OracleComp (fun _ : Query => H) (Option ℕ × β)}
    {accept : S → Query → H → β → Bool}
    {out : Option (RomExtractedWitness Query H S β Q k) × ℕ}
    (h : out ∈ (romTreeExtract1 default Q k first P accept).support) :
    1 ≤ out.2 ∧ out.2 ≤ Fintype.card H := by
  cases k with
  | zero =>
    rw [romTreeExtract1_zero_cost_eq_one h]
    exact ⟨le_rfl, Fintype.card_pos⟩
  | succ k' =>
    unfold romTreeExtract1 at h
    supp_cases h with ⟨s, _, ans, hMatch⟩
    cases hN : namedAccept default Q P accept s ans with
    | none =>
      simp only [hN, PMF.mem_support_pure_iff] at hMatch
      exact (congrArg Prod.snd hMatch).symm ▸ ⟨le_rfl, Fintype.card_pos⟩
    | some jqb =>
      rcases jqb with ⟨j, q, b₀⟩
      simp only [hN] at hMatch
      exact romScanTail_cost_bounds hMatch

/-- Summability of run counts under `romTreeExtract1`. -/
theorem summable_romTreeExtract1_runs {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k : ℕ) (first : PMF S)
    (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) :
    Summable fun out : Option (RomExtractedWitness Query H S β Q k) × ℕ =>
      (romTreeExtract1 default Q k first P accept out).toReal * (out.2 : ℝ) := by
  have hm := Probability.PMF.summable_toReal (romTreeExtract1 default Q k first P accept)
  refine (hm.mul_right (Fintype.card H : ℝ)).of_nonneg_of_le
    (fun out => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)) fun out => ?_
  by_cases hMem : out ∈ (romTreeExtract1 default Q k first P accept).support
  · exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast (romTreeExtract1_cost_le hMem).2) ENNReal.toReal_nonneg
  · rw [((romTreeExtract1 default Q k first P accept).apply_eq_zero_iff out).mpr hMem,
      ENNReal.toReal_zero, zero_mul, zero_mul]

/-! ## 2. Presampling Coupling of `romScanTail` and Branch Extraction -/

private theorem tailPerm_detScan_congr {H : Type} [Fintype H] [Nonempty H] [DecidableEq H]
    {c₁ c₂ : H} (hc : c₁ = c₂) (k' : ℕ) (pSub : H → PMF (Bool × Fin 2)) :
    ((PMF.uniformOfFintype (TailPerm H c₁)).bind fun π =>
      (Probability.PMF.pi pSub).map fun ω => detScan ω k' (List.ofFn π.val).tail 1) =
      ((PMF.uniformOfFintype (TailPerm H c₂)).bind fun π =>
        (Probability.PMF.pi pSub).map fun ω => detScan ω k' (List.ofFn π.val).tail 1) := by
  subst hc
  rfl

private theorem romScanTail_map_eq {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k' : ℕ) (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (j : Fin Q) (q : Query)
    (b : Fin Q → H) (t : H) (r : Fin Q → H) (b₀ : β) :
    let pSub : H → PMF (Bool × Fin 2) := fun c =>
      (romSub default Q P accept s j b c).map (summary 1)
    (romScanTail default Q k' P accept s j q (Forking.glue j b t r) b₀).map
        (fun x => (x.1.isSome, x.2)) =
      (PMF.uniformOfFintype (TailPerm H t)).bind fun π =>
        (Probability.PMF.pi pSub).map fun ω => detScan ω k' (List.ofFn π.val).tail 1 := by
  intro pSub
  have hSub : romSub default Q P accept s j (Forking.glue j b t r) =
      romSub default Q P accept s j b :=
    romSub_glue default Q P accept s j b t r
  refine Eq.trans ?_ (tailPerm_detScan_congr (Forking.glue_self j b t r) k' pSub)
  simp only [romScanTail, Probability.PMF.monad_bind_eq_bind, PMF.map_bind]
  refine congrArg (PMF.bind (PMF.uniformOfFintype (TailPerm H (Forking.glue j b t r j))))
    (funext fun π => ?_)
  simp only [PMF.pure_map, Option.isSome_map, hSub]
  exact (PMF.bind_pure_comp (fun x : Option _ × ℕ => (x.1.isSome, x.2)) _).trans
    (scanChallenges_map_eq_detScan (M := 1) fun _ _ _ h => le_of_eq (romSub_cost_eq_one h))

/-- Single named-query branch execution returning `(extractedBool, runCost)` whenever `namedAccept`
selects index `j`, and `(false, 1)` otherwise. -/
@[expose] noncomputable def branchStep {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k' : ℕ) (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (j : Fin Q) (ans : Fin Q → H) :
    PMF (Bool × ℕ) :=
  match namedAccept default Q P accept s ans with
  | some (j', q, b₀) =>
    if j' = j then
      (romScanTail default Q k' P accept s j' q ans b₀).map fun x => (x.1.isSome, x.2)
    else PMF.pure (false, 1)
  | none => PMF.pure (false, 1)

private theorem branchStep_pointwise {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k' : ℕ) (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (j : Fin Q) (b : Fin Q → H)
    (t : H) (r : Fin Q → H) :
    let pSub : H → PMF (Bool × Fin 2) := fun c =>
      (romSub default Q P accept s j b c).map (summary 1)
    let subFn : Option (Fin Q × Query × β) → Option β × ℕ
      | some (j', _, b') => (if j' = j then some b' else none, 1)
      | none => (none, 1)
    branchStep default Q k' P accept s j (Forking.glue j b t r) =
      (PMF.uniformOfFintype (TailPerm H t)).bind fun π =>
        (Probability.PMF.pi pSub).map fun ω =>
          let sm := summary 1 (subFn (namedAccept default Q P accept s (Forking.glue j b t r)))
          if sm.1 then detScan ω k' (List.ofFn π.val).tail sm.2.val
          else (false, sm.2.val) := by
  intro pSub subFn
  dsimp only [branchStep]
  cases hN : namedAccept default Q P accept s (Forking.glue j b t r) with
  | none =>
    simp only [subFn, summary, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.min_self]
    have h1 : (Probability.PMF.pi pSub).map (fun _ => (false, 1)) = PMF.pure (false, 1) :=
      PMF.map_const _ _
    simp only [h1, PMF.bind_const]
  | some jqb =>
    rcases jqb with ⟨j', q, b₀⟩
    by_cases hj : j' = j
    · subst hj
      simp only [subFn, summary, ↓reduceIte, Option.isSome_some, Nat.min_self]
      exact romScanTail_map_eq default Q k' P accept s j' q b t r b₀
    · simp only [subFn, summary, hj, ↓reduceIte, Option.isSome_none, Bool.false_eq_true,
        Nat.min_self]
      have h1 : (Probability.PMF.pi pSub).map (fun _ => (false, 1)) = PMF.pure (false, 1) :=
        PMF.map_const _ _
      simp only [h1, PMF.bind_const]

private theorem branchStep_coupled {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) (Q k' : ℕ) (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (j : Fin Q) (b : Fin Q → H) :
    let pSub : H → PMF (Bool × Fin 2) := fun c =>
      (romSub default Q P accept s j b c).map (summary 1)
    ((PMF.uniformOfFintype H).bind fun t =>
      (PMF.uniformOfFintype (Fin Q → H)).bind fun r =>
        branchStep default Q k' P accept s j (Forking.glue j b t r)) =
      (Probability.PMF.pi pSub).bind fun ω =>
        (@PMF.uniformOfFintype (Fin (Fintype.card H) ≃ H) _
          ⟨(Fintype.equivFin H).symm⟩).map fun π => detExtract (k' + 1) ω π := by
  classical
  intro pSub
  have hInner (t : H) :
      ((PMF.uniformOfFintype (Fin Q → H)).bind fun r =>
        branchStep default Q k' P accept s j (Forking.glue j b t r)) =
      (PMF.uniformOfFintype (TailPerm H t)).bind fun π =>
        (Probability.PMF.pi pSub).map fun ω => detExtract (k' + 1) ω π.val := by
    let subFn (r : Fin Q → H) : Option β × ℕ :=
      match namedAccept default Q P accept s (Forking.glue j b t r) with
      | some (j', _, b') => (if j' = j then some b' else none, 1)
      | none => (none, 1)
    have hMapP :
        (PMF.uniformOfFintype (Fin Q → H)).map (fun r => summary 1 (subFn r)) = pSub t := by
      dsimp only [pSub, romSub]
      rw [PMF.map_comp]
      rfl
    rw [congrArg (PMF.bind _) (funext fun r =>
        branchStep_pointwise default Q k' P accept s j b t r), PMF.bind_comm]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (TailPerm H t))) (funext fun π => ?_)
    have hDet := detScan_head_bind_eq_detExtract k' pSub π.val
    rw [π.property] at hDet
    rw [← hDet, ← hMapP, PMF.bind_map]
    rfl
  rw [congrArg (PMF.bind (PMF.uniformOfFintype H)) (funext hInner),
    uniform_tailPerm_bind fun π =>
      (Probability.PMF.pi pSub).map fun ω => detExtract (k' + 1) ω π]
  pmf_swap

/-- Couples the `j`-th named-query branch of `romTreeExtract1` to `detExtract` on presampled
`romSub` summaries `pSub` and uniform permutation `π`. -/
theorem bind_branchStep_eq_detExtract {Query H S β : Type}
    [Fintype H] [Nonempty H] [DecidableEq H]
    (default : H) {Q : ℕ} (k' : ℕ) (P : S → OracleComp (fun _ : Query => H) (Option ℕ × β))
    (accept : S → Query → H → β → Bool) (s : S) (j : Fin Q) :
    (PMF.uniformOfFintype (Fin Q → H)).bind (branchStep default Q k' P accept s j) =
      (PMF.uniformOfFintype (Fin Q → H)).bind fun b =>
        let pSub : H → PMF (Bool × Fin 2) := fun c =>
          (romSub default Q P accept s j b c).map (summary 1)
        (Probability.PMF.pi pSub).bind fun ω =>
          (@PMF.uniformOfFintype (Fin (Fintype.card H) ≃ H) _
            ⟨(Fintype.equivFin H).symm⟩).map fun π => detExtract (k' + 1) ω π := by
  rw [← Forking.bind_glue j (branchStep default Q k' P accept s j)]
  exact congrArg (PMF.bind (PMF.uniformOfFintype (Fin Q → H)))
    (funext fun b => branchStep_coupled default Q k' P accept s j b)

-- Non-vacuous 1-round `Q = 1`, `k = 2` classical-ROM witness over `H = Fin 3`:
-- `P` makes one query `()` and names index `0`; `accept` passes on `{0, 1}` and rejects `2`,
-- so `romTreeExtract1` extracts a valid 2-transcript witness with `1 ≤ cost ≤ 3` and never
-- outputs challenge `2`.
private example :
    let P : Unit → OracleComp (fun _ : Unit => Fin 3) (Option ℕ × Fin 3) :=
      fun _ => OracleComp.query () >>= fun h => pure (some 0, h)
    let accept : Unit → Unit → Fin 3 → Fin 3 → Bool := fun _ _ h b => decide (h ≠ 2 ∧ b = h)
    (∃ w cost, (some w, cost) ∈ (romTreeExtract1 (0 : Fin 3) 1 2 (PMF.pure ()) P accept).support ∧
        Function.Injective w.chals ∧ 1 ≤ cost ∧ cost ≤ 3) ∧
      (∀ w cost, (some w, cost) ∈ (romTreeExtract1 (0 : Fin 3) 1 2 (PMF.pure ()) P accept).support →
        ∀ i : Fin 2, w.chals i ≠ 2) := by
  intro P accept
  have hAcc (c : Fin 3) :
      namedAccept (0 : Fin 3) 1 P accept () (fun _ => c) =
        if c = 2 then none else some (0, (), c) := by
    fin_cases c <;>
      simp only [namedAccept, romRunTrace, P, accept, OracleComp.runWithAnswers_query_bind,
        OracleComp.runWithAnswers_pure, List.ofFn_succ, List.ofFn_zero, OracleComp.validIndex] <;>
      decide
  have hG (c : Fin 3) :
      Forking.glue (0 : Fin 1) (fun _ => (0 : Fin 3)) c (fun _ => 0) = fun _ => c := by
    funext j
    rw [Subsingleton.elim j 0]
    exact Forking.glue_self 0 _ c _
  refine ⟨?_, fun w cost hw i => ?_⟩
  · let ω0 : Fin 3 → Bool × Fin 2 := fun c => (decide (c ≠ 2), ⟨1, by decide⟩)
    have hω0 (c : Fin 3) :
        ω0 c ∈ ((romSub (0 : Fin 3) 1 P accept () 0 (fun _ => 0) c).map (summary 1)).support := by
      simp only [romSub, PMF.map_comp, PMF.mem_support_map_iff]
      refine ⟨fun _ => 0, PMF.mem_support_uniformOfFintype _, ?_⟩
      simp only [Function.comp_def, hG, hAcc]
      fin_cases c <;> rfl
    have hMap := romScanTail_map_eq (0 : Fin 3) 1 1 P accept () 0 () (fun _ => 0) 0 (fun _ => 0) 0
    rw [hG 0] at hMap
    have hTrue : (true, 2) ∈ ((romScanTail (0 : Fin 3) 1 1 P accept () 0 () (fun _ => 0) 0).map
        fun x => (x.1.isSome, x.2)).support := by
      rw [hMap, PMF.mem_support_bind_iff]
      refine ⟨⟨Equiv.refl (Fin 3), rfl⟩, PMF.mem_support_uniformOfFintype _, ?_⟩
      rw [PMF.mem_support_map_iff]
      exact ⟨ω0, (Probability.PMF.mem_support_pi_iff _ _).mpr hω0, by decide⟩
    rw [PMF.mem_support_map_iff] at hTrue
    obtain ⟨⟨wOpt, cost⟩, hTailMem, hEq⟩ := hTrue
    cases wOpt with
    | none => simp only [Option.isSome_none, Prod.mk.injEq, Bool.false_eq_true, false_and] at hEq
    | some w =>
      have hw : (some w, cost) ∈
          (romTreeExtract1 (0 : Fin 3) 1 2 (PMF.pure ()) P accept).support := by
        unfold romTreeExtract1
        simp only [Probability.PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff]
        refine ⟨(), by simp only [PMF.mem_support_pure_iff], fun _ => 0,
          PMF.mem_support_uniformOfFintype _, ?_⟩
        simpa only [hAcc 0, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte] using hTailMem
      exact ⟨w, cost, hw, (romTreeExtract1_sound hw).2.1, romTreeExtract1_cost_le hw⟩
  · have hA := ((romTreeExtract1_sound hw).2.2 i).1
    simp only [accept, decide_eq_true_eq] at hA
    exact hA.1

end Cslib.Crypto.Protocols.TreeSpecialSound
