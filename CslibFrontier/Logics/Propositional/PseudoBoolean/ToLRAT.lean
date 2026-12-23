/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.OfLRAT
import CslibFrontier.Logics.Propositional.PseudoBoolean.NormalForm

/-! # Clausal VeriPB proofs are LRUP (RUP-only LRAT) certificates

A VeriPB kernel proof [Bogaerts, Gocht, McCreesh and Nordström][BogaertsGochtMcCreeshNordstrom2023]
for a CNF formula, read as the pseudo-Boolean constraints `Cslib.Logic.PL.Clause.toPB` of its
clauses, whose steps are *clausal* (`Cslib.Logic.PL.VeriPB.Step.isClausal`), translates back into
a **RUP-only LRAT (LRUP) certificate without RAT steps** (the RUP fragment of
[Cruz-Filipe et al.][CruzFilipeHeuleHuntKaufmannSchneiderKamp2017]) that
`Cslib.Logic.PL.CNF.checkLRUP` accepts (`Cslib.Logic.PL.VeriPB.checkLRUP_toLRUP`). A step is
clausal when it is a deletion or a `rup` step whose constraint normalizes to degree at most `1`.
That is how clauses are recognized up to `Cslib.Logic.PL.PBConstr.normalize`: a normalized
constraint has positive coefficients on distinct variables, so of degree `1` it is the clause of
its literals, whatever its coefficients, and of degree `0` it holds everywhere. Every clause
normalizes to degree at most `1` (`Cslib.Logic.PL.Clause.degree_normalize_toPB_le`), so the
translation of LRUP into VeriPB lands in this fragment.

**Scope (LRUP, not full LRAT).** The linear equivalence below holds strictly between the clausal
`rup`/`del` fragment of `VeriPB.check` and **RUP-only LRAT (LRUP, `CNF.checkLRUP`)**. Full LRAT
with RAT steps (`Cslib.Logic.PL.CNF.checkLRATRat`) is **not** simulated by clausal `rup`/`del`
`VeriPB.check`: full LRAT simulates Extended Resolution and refutes `PHP^{n+1}_n` in polynomial
size (Cook, 1976), whereas clausal `rup`/`del` `VeriPB.check` translates into LRUP and therefore
requires exponential size on `PHP^{n+1}_n`
(`Cslib.Logic.PL.CNF.two_pow_le_of_checkLRUP_pigeonhole`). Simulating RAT and PR steps requires
`VeriPB.checkRed` with witness-based `red` steps (tracked in
[#8981](https://github.com/cslib-community/cslib-frontier/issues/8981)).

The back-translation `Cslib.Logic.PL.VeriPB.toLRUP` keeps the kernel numbers as certificate
numbers, so it renumbers nothing. A `rup` step of degree `1` becomes a RUP step for its clause; a
`rup` step of degree `0` is dropped, since its constraint propagates nothing; a deletion stays a
deletion, which `checkLRUP` reads the same way. The proof ends with an empty-clause step whose
single hint is the conclusion: a contradiction among clauses is the empty clause. The hints of a
RUP step are read along the LRUP database from the negated clause
(`Cslib.Logic.PL.VeriPB.lrupHints`): the `~` hint is dropped, hints that leave two literals of
their clause on the current LRUP trail are dropped, unit hints are kept, and the hints stop at the
first falsified clause.

**Why this is correct.** On a clause, pseudo-Boolean propagation is unit propagation
(`Cslib.Logic.PL.VeriPB.propagate_eq_unitStep`, `Cslib.Logic.PL.VeriPB.propagate_toPB`). The LRUP
trail contains the negated clause from the start, while the kernel's trail gains it only at the
`~` hint, so the LRUP trail always contains the kernel's. More literals assumed true keep a
falsified clause falsified and a unit clause unit or falsified
(`Cslib.Logic.PL.Clause.residual_mono`), so the LRUP propagation conflicts no later than the
kernel's. The LRUP trail stays consistent, since the clause of a normalized constraint has no
complementary literals, so the `~` hint never conflicts in the kernel.

**Size.** The certificate has at most one step and one hint more than the proof
(`Cslib.Logic.PL.VeriPB.size_toLRUP_le`, `Cslib.Logic.PL.VeriPB.lrupHintCount_toLRUP_le`), for
the final empty-clause step. With the embedding `Cslib.Logic.PL.CNF.toVeriPB`, RUP-only LRAT
(LRUP) and the clausal `rup`/`del` fragment of `VeriPB.check` simulate each other with linear
overhead in steps and hints (`Cslib.Logic.PL.VeriPB.exists_clausal_check_of_checkLRUP`,
`Cslib.Logic.PL.VeriPB.exists_checkLRUP_of_clausal_check`).

## Main definitions

* `Cslib.Logic.PL.VeriPB.Step.isClausal`: the clausal fragment.
* `Cslib.Logic.PL.VeriPB.lrupHints`: the LRUP hints of a kernel RUP step.
* `Cslib.Logic.PL.VeriPB.toLRUP`: the back-translation to LRUP.

## Main results

* `Cslib.Logic.PL.Clause.residual_mono`: the residual of a clause is monotone in the trail.
* `Cslib.Logic.PL.VeriPB.checkLRUP_toLRUP`: an accepted clausal kernel proof translates into an
  accepted LRUP certificate.
* `Cslib.Logic.PL.VeriPB.size_toLRUP_le`, `Cslib.Logic.PL.VeriPB.lrupHintCount_toLRUP_le`: the
  size bounds.
* `Cslib.Logic.PL.VeriPB.exists_clausal_check_of_checkLRUP`,
  `Cslib.Logic.PL.VeriPB.exists_checkLRUP_of_clausal_check`: the linear equivalence between
  RUP-only LRAT (LRUP) and the clausal `rup`/`del` fragment of `VeriPB.check`.

## References

* [L. Cruz-Filipe, M. J. H. Heule, W. A. Hunt, Jr., M. Kaufmann and P. Schneider-Kamp,
  *Efficient Certified RAT Verification*][CruzFilipeHeuleHuntKaufmannSchneiderKamp2017]
* [B. Bogaerts, S. Gocht, C. McCreesh, J. Nordström, *Certified Dominance and Symmetry Breaking for
  Combinatorial Optimisation*][BogaertsGochtMcCreeshNordstrom2023]
-/

public section

namespace Cslib.Logic.PL

open Std.Tactic.BVDecide (LRAT.IntAction)
open PBConstr

/-- **More literals assumed true keep a residual empty, and keep a unit residual unit or make it
empty.** -/
theorem Clause.residual_mono {c : Clause ℕ} {t t' : List (Literal ℕ)} (h : ∀ l ∈ t, l ∈ t') :
    (c.residual t = .empty → c.residual t' = .empty) ∧
      ∀ l, c.residual t = .unit l → c.residual t' = .empty ∨ c.residual t' = .unit l := by
  refine ⟨fun he => ?_, fun l hu => ?_⟩
  · exact residual_eq_empty_iff.2 fun m hm => h _ (residual_eq_empty_iff.1 he m hm)
  · obtain ⟨-, -, hall⟩ := residual_eq_unit_iff.1 hu
    exact residual_of_forall_ne fun m hm hne => h _ (hall m hm hne)

namespace VeriPB

/-- **A clausal step**: a `rup` step whose constraint normalizes to degree at most `1`, or a
deletion. A normalized constraint has positive coefficients on distinct variables, so one of
degree `1` is the clause of its literals, and one of degree `0` holds everywhere. -/
@[expose] def Step.isClausal : Step → Bool
  | .rup c _ => decide (c.normalize.degree ≤ 1)
  | .del _ => true
  | _ => false

/-- The clause of a constraint: the literals of its normal form. -/
@[expose] def clauseOf (c : PBConstr) : Clause ℕ := c.normalize.terms.map (·.2)

/-- **The LRUP hints of a kernel RUP step**, read along the LRUP database `L` from the trail `t`:
the `~` hint is dropped, since `CNF.checkLRUP` starts from the negated clause; a hint naming no
clause of `L` is dropped, as is a hint whose clause has two literals left; a unit hint is kept,
and its literal joins the trail; and the hints stop at the first falsified clause. -/
@[expose] def lrupHints (L : List (ℕ × Clause ℕ)) : List (Literal ℕ) → List Hint → List ℕ
  | _, [] => []
  | t, .neg :: hs => lrupHints L t hs
  | t, .id p :: hs =>
    match L.lookup p with
    | none => lrupHints L t hs
    | some d =>
      match d.residual t with
      | .empty => [p]
      | .unit l => p :: lrupHints L (l :: t) hs
      | .other => lrupHints L t hs

/-- **The back-translation of kernel steps** into LRUP (RUP-only LRAT) steps, from the LRUP
database `L` and the next kernel number `n`, with the contradiction `q` named by the conclusion.
Certificate numbers are kernel numbers, so no renaming is needed.
* A `rup` step for a constraint of degree `1` becomes a RUP step for its clause, numbered `n`, with
  the hints `Cslib.Logic.PL.VeriPB.lrupHints`. A `rup` step for a constraint of degree `0` derives
  a constraint that holds everywhere and propagates nothing; it is dropped, and so are hints
  naming it.
* A deletion is the same deletion: `checkLRUP` ignores numbers that name no clause.
* At the end, an empty-clause step with the single hint `q`. -/
@[expose] def toLRUPAux (q : ℕ) : List (ℕ × Clause ℕ) → ℕ → List Step → List LRAT.IntAction
  | _, n, [] => [.addEmpty n #[q]]
  | L, n, .rup c hs :: ss =>
    if c.normalize.degree = 1 then
      .addRup n (clauseOf c).toDIMACS
          (lrupHints L ((clauseOf c).map Std.Internal.Sat.Literal.negate) hs).toArray ::
        toLRUPAux q ((n, clauseOf c) :: L) (n + 1) ss
    else toLRUPAux q L (n + 1) ss
  | L, n, .del ids :: ss =>
    .del ids.toArray :: toLRUPAux q (L.filter fun e => !ids.contains e.1) n ss
  | _, _, _ :: _ => []

/-- **A clausal kernel proof as an LRUP (RUP-only LRAT) certificate** for `φ`, whose clauses keep
their numbers `1, 2, …` (`Cslib.Logic.PL.VeriPB.toLRUPAux`). -/
@[expose] def toLRUP (φ : CNF ℕ) (P : Proof) : Array LRAT.IntAction :=
  (toLRUPAux P.conclusion φ.lratDB (φ.length + 1) P.steps).toArray

/-! ### Correctness -/

/-- A constraint of the kernel database with its clause in the LRUP database, if any. -/
private structure Ent where
  /-- The kernel number, also the certificate number. -/
  num : ℕ
  /-- The constraint. -/
  constr : PBConstr
  /-- The clause, or none for a constraint that propagates nothing. -/
  clause : Option (Clause ℕ)

private def pbPart (J : List Ent) : List (ℕ × PBConstr) := J.map fun e => (e.num, e.constr)

private def lrupPart (J : List Ent) : List (ℕ × Clause ℕ) :=
  J.filterMap fun e => e.clause.map (e.num, ·)

/-- **The constraint agrees with its clause**: on every consistent trail, propagating the
constraint is unit propagation of the clause, or does nothing when there is no clause. -/
private def Agrees (e : Ent) : Prop :=
  ∀ ρ, TrailConsistent ρ → propagate ρ e.constr = e.clause.elim (some ρ) (·.unitStep ρ)

private theorem pbPart_map_fst (J : List Ent) : (pbPart J).map (·.1) = J.map Ent.num := by
  simp [pbPart, Function.comp_def]

private theorem lookup_lrupPart_eq_none {J : List Ent} {p : ℕ} (h : p ∉ J.map Ent.num) :
    (lrupPart J).lookup p = none :=
  List.lookup_eq_none_iff.2 fun e he => by
    simp only [lrupPart, List.mem_filterMap, Option.map_eq_some_iff] at he
    grind

private theorem lookup_pbPart {J : List Ent} (hJ : (J.map Ent.num).Nodup) {p : ℕ}
    {N : PBConstr} (h : lookup (pbPart J) p = some N) :
    ∃ e ∈ J, e.constr = N ∧ (lrupPart J).lookup p = e.clause := by
  induction J with
  | nil => simp [lookup, pbPart] at h
  | cons e J ih =>
    simp only [List.map_cons, List.nodup_cons] at hJ
    by_cases hp : e.num = p
    · subst hp
      simp only [lookup, pbPart, List.map_cons, List.find?_cons, BEq.rfl, Option.map_some,
        Option.some.injEq] at h
      refine ⟨e, List.mem_cons_self, h, ?_⟩
      cases hc : e.clause with
      | none => simpa [lrupPart, hc] using lookup_lrupPart_eq_none hJ.1
      | some d => simp [lrupPart, hc]
    · obtain ⟨e', he', hc, hl⟩ := ih hJ.2 (by simpa [lookup, pbPart, hp] using h)
      refine ⟨e', List.mem_cons_of_mem _ he', hc, ?_⟩
      cases hcl : e.clause with
      | none => simpa [lrupPart, hcl] using hl
      | some d => simpa [lrupPart, hcl, List.lookup_cons, beq_false_of_ne (Ne.symm hp)] using hl

/-- **The kernel hints propagate as their LRUP hints do**, from an LRUP trail `t` that contains
the kernel trail and the negated clause `t₀`; the negation `neg` of the clause never conflicts on
such a trail and adds only literals of `t`. -/
private theorem propagateHints_lrupHints {J : List Ent} (hJ : (J.map Ent.num).Nodup)
    (hA : ∀ e ∈ J, Agrees e) {neg : PBConstr} {t₀ : List (Literal ℕ)}
    (hneg : ∀ ρ t, TrailConsistent t → (∀ l ∈ t₀, l ∈ t) → (∀ l ∈ ρ, l ∈ t) →
      ∃ ρ', propagate ρ neg = some ρ' ∧ ∀ l ∈ ρ', l ∈ t) :
    ∀ (hs : List Hint) (t ρ : List (Literal ℕ)), TrailConsistent t → (∀ l ∈ t₀, l ∈ t) →
      (∀ l ∈ ρ, l ∈ t) → rupHints (pbPart J) neg hs ρ = true →
      CNF.propagateHints (lrupPart J) t (lrupHints (lrupPart J) t hs) = true
  | [], _, _, _, _, _, h => by simp [rupHints] at h
  | .neg :: hs, t, ρ, ht, h₀, hρ, h => by
    obtain ⟨ρ', hp, hρ'⟩ := hneg ρ t ht h₀ hρ
    simp only [rupHints, resolve, hp] at h
    exact propagateHints_lrupHints hJ hA hneg hs t ρ' ht h₀ hρ' h
  | .id p :: hs, t, ρ, ht, h₀, hρ, h => by
    have hρc : TrailConsistent ρ :=
      trailConsistent_iff.2 fun l hl hn => trailConsistent_iff.1 ht l (hρ l hl) (hρ _ hn)
    simp only [rupHints, resolve] at h
    rcases hN : lookup (pbPart J) p with _ | N
    · simp [hN] at h
    obtain ⟨e, he, rfl, hl⟩ := lookup_pbPart hJ hN
    simp only [hN, hA e he ρ hρc] at h
    rcases hc : e.clause with _ | d
    · simpa [lrupHints, hl, hc] using
        propagateHints_lrupHints hJ hA hneg hs t ρ ht h₀ hρ (by simpa [hc] using h)
    simp only [hc, Option.elim_some] at h
    rw [hc] at hl
    have hmono := Clause.residual_mono (c := d) hρ
    rcases hr : d.residual t with _ | l | _
    · simp [lrupHints, CNF.propagateHints, CNF.propagateWith, hl, hr]
    · obtain ⟨-, hlt, -⟩ := Clause.residual_eq_unit_iff.1 hr
      have ⟨ρ', hstep, hρ'⟩ : ∃ ρ', d.unitStep ρ = some ρ' ∧ ∀ m ∈ ρ', m ∈ l :: t := by
        rw [Clause.unitStep_def]
        rcases hρr : d.residual ρ with _ | l' | _
        · simp [hmono.1 hρr] at hr
        · have hl' : l' = l := by grind [hmono.2 l' hρr]
          exact ⟨_, rfl, fun m hm => by split_ifs at hm <;> grind⟩
        · exact ⟨ρ, rfl, fun m hm => List.mem_cons_of_mem _ (hρ m hm)⟩
      rw [hstep] at h
      simpa [lrupHints, hl, hr, CNF.propagateHints, CNF.propagateWith] using
        propagateHints_lrupHints hJ hA hneg hs (l :: t) ρ' (ht.cons hlt)
          (fun m hm => List.mem_cons_of_mem _ (h₀ m hm)) hρ' h
    · have hρr : d.residual ρ = .other := by
        cases hρr : d.residual ρ <;> grind [hmono.1, hmono.2]
      simp only [Clause.unitStep_def, hρr] at h
      simpa [lrupHints, hl, hr] using propagateHints_lrupHints hJ hA hneg hs t ρ ht h₀ hρ h

/-- **The negation of a constraint of degree `1`** never conflicts on a consistent trail that
contains the negation of its clause, and adds only literals of that trail. -/
private theorem negate_ok {c : PBConstr} (hd : c.normalize.degree = 1) (ρ t : List (Literal ℕ))
    (ht : TrailConsistent t) (h₀ : ∀ l ∈ (clauseOf c).map Std.Internal.Sat.Literal.negate, l ∈ t)
    (hρ : ∀ l ∈ ρ, l ∈ t) : ∃ ρ', propagate ρ c.negate = some ρ' ∧ ∀ l ∈ ρ', l ∈ t := by
  have hmem : ∀ y ∈ c.normalize.terms, Std.Internal.Sat.Literal.negate y.2 ∈ t := fun y hy =>
    h₀ _ (List.mem_map_of_mem (List.mem_map_of_mem hy))
  have hnf : (c.negate.terms.filter fun x => !falsified ρ x) = c.negate.terms :=
    List.filter_eq_self.2 fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      simp only [falsified, negate_negate, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not]
      exact fun hyρ => trailConsistent_iff.1 ht _ (hρ _ hyρ) (hmem y hy)
  have hs : ¬ slack ρ c.negate < 0 := by
    rw [slack, hnf]
    simp only [negate, hd, coeffSum, List.map_map, Function.comp_def]
    omega
  exact ⟨_, by rw [propagate, ite_eq_right hs], fun l hl => by grind [negate]⟩

/-- The negated clause of a normalized constraint is a consistent trail: its variables are
distinct. -/
private theorem consistent_clauseOf (c : PBConstr) :
    TrailConsistent ((clauseOf c).map Std.Internal.Sat.Literal.negate) :=
  trailConsistent_iff.2 fun x hx hnx => by
    simp only [clauseOf, List.map_map, Function.comp_def, List.mem_map] at hx hnx
    obtain ⟨⟨a, v, b⟩, hy, rfl⟩ := hx
    obtain ⟨⟨a', v', b'⟩, hz, hzy⟩ := hnx
    have heq := List.inj_on_of_nodup_map (nodup_termVar_normalize c) hz hy (by
      simp only [Std.Internal.Sat.Literal.negate, Prod.mk.injEq] at hzy
      simp [hzy.1])
    cases b <;> simp_all [Std.Internal.Sat.Literal.negate]

private theorem lrupPart_filter (J : List Ent) (p : ℕ → Bool) :
    lrupPart (J.filter fun e => p e.num) = (lrupPart J).filter fun e => p e.1 := by
  simp only [lrupPart, List.filterMap_filter, List.filter_filterMap]
  congr 1
  funext e
  cases e.clause with
  | none => simp
  | some _ => cases hp : p e.num <;> simp [Option.filter, hp]

/-- **The invariant of the back-translation**: from kernel and LRUP databases that agree, a
clausal run of kernel steps ending at a database that names the contradiction `q` translates into
LRUP steps that `CNF.checkLRUP` accepts. -/
private theorem checkLRUP_aux (q : ℕ) {D : List (ℕ × PBConstr)} {m : ℕ}
    (hq : namesContra D q = true) :
    ∀ (ss : List Step) (J : List Ent) (n : ℕ), IdOk (pbPart J) n → (∀ e ∈ J, Agrees e) →
      ss.all Step.isClausal = true → runSteps (pbPart J) n ss = some (D, m) →
      CNF.checkLRUPAux (lrupPart J) (toLRUPAux q (lrupPart J) n ss) = true
  | [], J, n, hid, hA, _, hrun => by
    obtain ⟨rfl, -⟩ := by simpa [runSteps] using hrun
    obtain ⟨N, hN, hcon⟩ := (Option.any_eq_true _ _).1 hq
    obtain ⟨e, he, rfl, hl⟩ := lookup_pbPart (pbPart_map_fst J ▸ hid.nodup) hN
    have hagree := hA e he [] (by simp [trailConsistent_iff])
    have hcon : coeffSum e.constr.terms < e.constr.degree := of_decide_eq_true hcon
    have hnone : propagate [] e.constr = none := by
      simp [propagate, slack, falsified]
      omega
    rw [hnone] at hagree
    cases hc : e.clause with
    | none => simp [hc] at hagree
    | some d =>
      simp only [hc, Option.elim_some, Clause.unitStep_def] at hagree
      cases hr : d.residual [] <;> simp [hr] at hagree
      rw [hc] at hl
      simp [toLRUPAux, CNF.checkLRUPAux, CNF.propagateHints, CNF.propagateWith, hl, hr]
  | .rup c hs :: ss, J, n, hid, hA, hcl, hrun => by
    have hJ : (J.map Ent.num).Nodup := pbPart_map_fst J ▸ hid.nodup
    simp only [List.all_cons, Bool.and_eq_true, Step.isClausal, decide_eq_true_eq] at hcl
    obtain ⟨hdeg, hcl⟩ := hcl
    simp only [runSteps, runStep] at hrun
    split_ifs at hrun with hr
    by_cases h1 : c.normalize.degree = 1
    · have hprop := propagateHints_lrupHints hJ hA (negate_ok h1) hs _ [] (consistent_clauseOf c)
        (fun _ h => h) (by simp) hr
      simp only [toLRUPAux, h1, ↓reduceIte, CNF.checkLRUPAux, Clause.ofDIMACS_toDIMACS,
        hprop, Bool.true_and]
      exact checkLRUP_aux q hq ss (⟨n, c.normalize, some (clauseOf c)⟩ :: J) (n + 1)
        (hid.cons le_rfl _) (List.forall_mem_cons.2 ⟨fun ρ _ => propagate_eq_unitStep
          (nodup_termVar_normalize c) (fun _ ht => pos_of_mem_normalize ht) h1 ρ, hA⟩) hcl hrun
    · simp only [toLRUPAux, h1, ↓reduceIte]
      exact checkLRUP_aux q hq ss (⟨n, c.normalize, none⟩ :: J) (n + 1) (hid.cons le_rfl _)
        (List.forall_mem_cons.2 ⟨fun ρ _ =>
          propagate_of_degree_eq_zero (show c.normalize.degree = 0 by omega) ρ, hA⟩) hcl hrun
  | .del ids :: ss, J, n, hid, hA, hcl, hrun => by
    simp only [List.all_cons, Bool.and_eq_true, Step.isClausal, true_and] at hcl
    simp only [runSteps, runStep] at hrun
    split_ifs at hrun
    have hp : pbPart (J.filter fun e => !ids.contains e.num) =
        (pbPart J).filter fun e => !ids.contains e.1 := by
      simp [pbPart, List.filter_map, Function.comp_def]
    simpa only [toLRUPAux, CNF.checkLRUPAux, ← lrupPart_filter J (fun i => !ids.contains i)] using
      checkLRUP_aux q hq ss _ n (hp ▸ hid.filter _)
        (fun e he => hA e (List.mem_of_mem_filter he)) hcl (hp ▸ hrun)
  | .pol _ :: _, _, _, _, _, hcl, _ | .rupSearch _ :: _, _, _, _, _, hcl, _
  | .pbc .. :: _, _, _, _, _, hcl, _ => by
    simp [Step.isClausal] at hcl

/-- **Clausal VeriPB proofs are LRUP (RUP-only LRAT) certificates**: if `VeriPB.check` accepts a
proof for the clauses of `φ` read as pseudo-Boolean constraints, and its steps are clausal `rup`
steps and deletions, `CNF.checkLRUP` accepts its back-translation `toLRUP`. -/
theorem checkLRUP_toLRUP {φ : CNF ℕ} {P : Proof} (hP : P.steps.all Step.isClausal = true)
    (h : check (φ.map Clause.toPB) P = true) : φ.checkLRUP (toLRUP φ P) = true := by
  let J : List Ent := φ.lratDB.map fun e => ⟨e.1, e.2.toPB.normalize, some e.2⟩
  have hl : lrupPart J = φ.lratDB := by simp [J, lrupPart, List.filterMap_map]
  have hp : pbPart J = initDb (φ.map Clause.toPB) := by
    simp [J, pbPart, initDb, CNF.lratDB, List.zipIdx_map, Function.comp_def]
  have hA : ∀ e ∈ J, Agrees e := fun _ he => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
    exact fun ρ hρ => propagate_toPB x.2 hρ
  simp only [check, List.length_map] at h
  split at h
  · rename_i D m hrun
    rw [CNF.checkLRUP, toLRUP, List.toList_toArray, ← hl]
    exact checkLRUP_aux _ h _ J _ (hp ▸ List.length_map Clause.toPB ▸ idOk_initDb _) hA hP
      (hp ▸ hrun)
  · cases h

/-! ### Size -/

private theorem length_lrupHints_le (L : List (ℕ × Clause ℕ)) (t : List (Literal ℕ))
    (hs : List Hint) : (lrupHints L t hs).length ≤ hs.length := by
  fun_induction lrupHints L t hs <;> simp_all <;> omega

private theorem toLRUPAux_size (q : ℕ) (L : List (ℕ × Clause ℕ)) (n : ℕ) (ss : List Step) :
    (toLRUPAux q L n ss).length ≤ ss.length + 1 ∧
      CNF.lrupHintCount (toLRUPAux q L n ss) ≤ hintCount ss + 1 := by
  fun_induction toLRUPAux q L n ss with
  | case2 L n c hs ss _ ih =>
    have := length_lrupHints_le L ((clauseOf c).map Std.Internal.Sat.Literal.negate) hs
    simp_all [CNF.lrupHintCount, hintCount, Step.hintCount]
    omega
  | case3 =>
    simp_all [hintCount, Step.hintCount]
    omega
  | _ => simp_all [CNF.lrupHintCount, hintCount, Step.hintCount]

/-- **The back-translation has at most one step more than the proof**: the empty-clause step for
the conclusion. -/
theorem size_toLRUP_le (φ : CNF ℕ) (P : Proof) : (toLRUP φ P).size ≤ P.steps.length + 1 := by
  simpa [toLRUP] using (toLRUPAux_size P.conclusion φ.lratDB (φ.length + 1) P.steps).1

/-- **The back-translation has at most one hint more than the proof**: the hint of the
empty-clause step. -/
theorem lrupHintCount_toLRUP_le (φ : CNF ℕ) (P : Proof) :
    CNF.lrupHintCount (toLRUP φ P).toList ≤ hintCount P.steps + 1 := by
  simpa [toLRUP] using (toLRUPAux_size P.conclusion φ.lratDB (φ.length + 1) P.steps).2

/-! ### Linear equivalence (LRUP vs. clausal `VeriPB.check`) -/

/-- **Clausal kernel proofs simulate LRUP (RUP-only LRAT)**: an accepted LRUP certificate
(`CNF.checkLRUP`, without RAT steps) of `S` steps and `H` hints gives an accepted clausal
`VeriPB.check` proof of at most `S` steps and `H + S` hints (`Cslib.Logic.PL.CNF.toVeriPB`). Full
LRAT with RAT steps (`CNF.checkLRATRat`) is not simulated by clausal `rup`/`del` `VeriPB.check`
and requires `VeriPB.checkRed` (#8981). -/
theorem exists_clausal_check_of_checkLRUP {φ : CNF ℕ} {cert : Array LRAT.IntAction}
    (h : φ.checkLRUP cert = true) :
    ∃ P : Proof, check (φ.map Clause.toPB) P = true ∧ P.steps.all Step.isClausal = true ∧
      P.steps.length ≤ cert.size ∧
        hintCount P.steps ≤ CNF.lrupHintCount cert.toList + cert.size := by
  refine ⟨φ.toVeriPB cert, CNF.check_toVeriPB h, List.all_eq_true.2 fun s hs => ?_,
    CNF.length_toVeriPB_le φ cert, CNF.hintCount_toVeriPB_le φ cert⟩
  rcases CNF.toVeriPB_fragment φ cert s hs with ⟨d, hs, rfl⟩ | ⟨ids, rfl⟩
  · simpa [Step.isClausal] using Clause.degree_normalize_toPB_le d
  · rfl

/-- **LRUP (RUP-only LRAT) simulates clausal kernel proofs**: an accepted clausal `VeriPB.check`
proof of `S` steps and `H` hints gives an accepted LRUP certificate (`CNF.checkLRUP`, hence also
accepted by full LRAT `CNF.checkLRATRat`) of at most `S + 1` steps and `H + 1` hints
(`Cslib.Logic.PL.VeriPB.toLRUP`). With
`Cslib.Logic.PL.VeriPB.exists_clausal_check_of_checkLRUP`, **RUP-only LRAT (LRUP)** and the
clausal `rup`/`del` fragment of `VeriPB.check` linearly simulate each other, size counting steps
and hints. (Full LRAT with RAT steps is not simulated in the forward direction by clausal
`rup`/`del` `VeriPB.check`, which requires `VeriPB.checkRed`, #8981.) -/
theorem exists_checkLRUP_of_clausal_check {φ : CNF ℕ} {P : Proof}
    (hP : P.steps.all Step.isClausal = true) (h : check (φ.map Clause.toPB) P = true) :
    ∃ cert : Array LRAT.IntAction, φ.checkLRUP cert = true ∧ cert.size ≤ P.steps.length + 1 ∧
      CNF.lrupHintCount cert.toList ≤ hintCount P.steps + 1 :=
  ⟨toLRUP φ P, checkLRUP_toLRUP hP h, size_toLRUP_le φ P, lrupHintCount_toLRUP_le φ P⟩

end VeriPB

end Cslib.Logic.PL
