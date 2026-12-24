/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.ExtendedFrege
public import CslibFrontier.Logics.Propositional.Frege.ExtendedResolutionAndCircuitFrege.Basic
public import CslibFrontier.Logics.Propositional.Frege.Resolution
import Mathlib.Tactic.Linarith

/-!
# Compiling Frege and Extended Frege into Circuit Frege (`EF → CF`)

Constructs an internal propositional DAG compiler over `Cslib.Logic.PL.CF.PropGate` and proves:

* factor-`1` inclusion from `Frege.proofSize`-measured Frege refutations into Circuit Frege
  (`Cslib.Logic.PL.CF.RefutableInSize.of_frege`), and
* the quadratic simulation `EF → CF` (`80 * (s + 1) ^ 2`) eliminating extension variables by
  compiling each extension definition `v ↔ ψ` into a shared wire in an acyclic formula DAG
  (`Cslib.Logic.PL.EF.RefutableInSize.toCF`) [Krajicek1995, Jerabek2004].

## Main results

* `Cslib.Logic.PL.CF.RefutableInSize.of_frege`: factor-`1` inclusion `Frege ≤ CF`.
* `Cslib.Logic.PL.EF.RefutableInSize.toCF`: quadratic simulation `EF → CF` (`80 * (s + 1) ^ 2`).

## Implementation notes

* `compileDag` appends new gates monotonically via `dagSnoc`, keeping all earlier wire indices
  and unfolded formulas invariant (`compileDag_prefix`, `dagWireFormula_congr`).
* For an `EF` extension line `v ↔ ψ`, the compiler extends the shared DAG with `ψ`, updates the
  wire environment `env` at `v`, and compiles the `Frege` derivation of `v ↔ v` over the shared
  DAG wire of `A = ψ[env]`, paying `≤ 13 * n + 221` total gates per extension step.

## References

* [E. Jeřábek, *Dual weak pigeonhole principle, Boolean complexity, and derandomization*,
  Section 2][Jerabek2004]
* [J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*,
  Section 4.5][Krajicek1995]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Logic.PL

variable {V : Type*}

/-! ### Internal DAG builder and `Frege → CF` inclusion -/

namespace CF

private abbrev PropDag (V : Type*) (n : ℕ) := (k : Fin n) → PropGate V k.val

private def dagWireFormula {n : ℕ} (D : PropDag V n) (k : Fin n) : Frege.Formula V :=
  match D k with
  | .falsum => ⊥
  | .atom v => .atom v
  | .and i j => .and
      (dagWireFormula D ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩)
      (dagWireFormula D ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
  | .or i j => .or
      (dagWireFormula D ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩)
      (dagWireFormula D ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
  | .imp i j => .imp
      (dagWireFormula D ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩)
      (dagWireFormula D ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
termination_by k.val
decreasing_by
  all_goals exact Fin.isLt _

private theorem dagWireFormula_congr {n₁ n₂ : ℕ} {D₁ : PropDag V n₁} {D₂ : PropDag V n₂}
    (hle : n₁ ≤ n₂) (hpre : ∀ k : Fin n₁, D₂ (Fin.castLE hle k) = D₁ k) (k : Fin n₁) :
    dagWireFormula D₂ (Fin.castLE hle k) = dagWireFormula D₁ k := by
  fun_induction dagWireFormula D₁ k with
  | case1 k hk | case2 k _ hk =>
    rw [dagWireFormula.eq_def, hpre k, hk]
  | case3 k _ _ hk ih1 ih2 | case4 k _ _ hk ih1 ih2 | case5 k _ _ hk ih1 ih2 =>
    rw [dagWireFormula.eq_def, hpre k, hk]
    exact congrArg₂ _ ih1 ih2

private def dagToCircuit {n : ℕ} (D : PropDag V n) (w : Fin n) : PropCircuit V where
  lastIdx := w.val
  gate k := D ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt w.isLt)⟩

private theorem dagToCircuit_gateCount_le {n : ℕ} (D : PropDag V n) (w : Fin n) :
    (dagToCircuit D w).gateCount ≤ n := w.isLt

private def emptyDag : PropDag V 0 := fun k => k.elim0

private theorem dagToCircuit_wireFormula {n : ℕ} (D : PropDag V n) (w : Fin n)
    (k : Fin ((dagToCircuit D w).lastIdx + 1)) :
    (dagToCircuit D w).wireFormula k =
      dagWireFormula D ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt w.isLt)⟩ := by
  fun_induction PropCircuit.wireFormula (dagToCircuit D w) k with
  | case1 k hk | case2 k _ hk =>
    rw [dagWireFormula.eq_def]
    simp only [dagToCircuit] at hk
    rw [hk]
  | case3 k _ _ hk ih1 ih2 | case4 k _ _ hk ih1 ih2 | case5 k _ _ hk ih1 ih2 =>
    rw [dagWireFormula.eq_def]
    simp only [dagToCircuit] at hk
    rw [hk]
    exact congrArg₂ _ ih1 ih2

private theorem dagToCircuit_toFormula {n : ℕ} (D : PropDag V n) (w : Fin n) :
    (dagToCircuit D w).toFormula = dagWireFormula D w :=
  dagToCircuit_wireFormula D w (Fin.last (dagToCircuit D w).lastIdx)

private def dagSnoc {n : ℕ} (D : PropDag V n) (g : PropGate V n) : PropDag V (n + 1) :=
  Fin.lastCases (motive := fun k => PropGate V k.val) g D

private theorem dagSnoc_castSucc {n : ℕ} (D : PropDag V n) (g : PropGate V n) (k : Fin n) :
    dagSnoc D g k.castSucc = D k :=
  Fin.lastCases_castSucc (motive := fun k => PropGate V k.val) k

private theorem dagSnoc_last {n : ℕ} (D : PropDag V n) (g : PropGate V n) :
    dagSnoc D g (Fin.last n) = g :=
  Fin.lastCases_last (motive := fun k => PropGate V k.val)

private theorem dagWireFormula_snoc_castSucc {n : ℕ} (D : PropDag V n) (g : PropGate V n)
    (k : Fin n) :
    dagWireFormula (dagSnoc D g) k.castSucc = dagWireFormula D k :=
  dagWireFormula_congr (Nat.le_succ n) (dagSnoc_castSucc D g) k

private structure DagCompiled (V : Type*) (n : ℕ) where
  size : ℕ
  le : n ≤ size
  dag : PropDag V size
  out : Fin size

private def shiftEnv {W : Type*} {n m : ℕ} (h : n ≤ m) (env : W → Option (Fin n)) (w : W) :
    Option (Fin m) :=
  (env w).map (Fin.castLE h)

private def compileDag {W : Type*} {n : ℕ} (D : PropDag V n)
    (env : W → Option (Fin n)) (base : W → Option V) :
    Frege.Formula W → DagCompiled V n
  | .falsum => ⟨n + 1, Nat.le_succ n, dagSnoc D .falsum, Fin.last n⟩
  | .atom w =>
      match env w with
      | some i => ⟨n, le_rfl, D, i⟩
      | none =>
          match base w with
          | some u => ⟨n + 1, Nat.le_succ n, dagSnoc D (.atom u), Fin.last n⟩
          | none => ⟨n + 1, Nat.le_succ n, dagSnoc D .falsum, Fin.last n⟩
  | .and A B =>
      let rA := compileDag D env base A
      let rB := compileDag rA.dag (shiftEnv rA.le env) base B
      ⟨rB.size + 1, Nat.le_trans rA.le (Nat.le_trans rB.le (Nat.le_succ _)),
        dagSnoc rB.dag (.and (Fin.castLE rB.le rA.out) rB.out), Fin.last rB.size⟩
  | .or A B =>
      let rA := compileDag D env base A
      let rB := compileDag rA.dag (shiftEnv rA.le env) base B
      ⟨rB.size + 1, Nat.le_trans rA.le (Nat.le_trans rB.le (Nat.le_succ _)),
        dagSnoc rB.dag (.or (Fin.castLE rB.le rA.out) rB.out), Fin.last rB.size⟩
  | .imp A B =>
      let rA := compileDag D env base A
      let rB := compileDag rA.dag (shiftEnv rA.le env) base B
      ⟨rB.size + 1, Nat.le_trans rA.le (Nat.le_trans rB.le (Nat.le_succ _)),
        dagSnoc rB.dag (.imp (Fin.castLE rB.le rA.out) rB.out), Fin.last rB.size⟩

private theorem compileDag_size_le {W : Type*} {n : ℕ} (D : PropDag V n)
    (env : W → Option (Fin n)) (base : W → Option V) (φ : Frege.Formula W) :
    (compileDag D env base φ).size ≤ n + φ.size := by
  induction φ generalizing n with
  | falsum => simp [compileDag, Proposition.size]
  | atom w =>
    simp only [compileDag, Proposition.size]
    cases env w with
    | some _ => exact Nat.le_succ n
    | none => cases base w <;> exact le_rfl
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    have := ihA D env
    have := ihB (compileDag D env base A).dag (shiftEnv (compileDag D env base A).le env)
    simp only [compileDag, Proposition.size]
    omega

private theorem compileDag_prefix {W : Type*} {n : ℕ} (D : PropDag V n)
    (env : W → Option (Fin n)) (base : W → Option V) (φ : Frege.Formula W)
    (k : Fin n) :
    (compileDag D env base φ).dag (Fin.castLE (compileDag D env base φ).le k) = D k := by
  induction φ generalizing n with
  | falsum => exact dagSnoc_castSucc D .falsum k
  | atom w =>
    generalize hr : compileDag D env base (.atom w) = r
    cases h : env w with
    | some _ =>
      simp only [compileDag, h] at hr
      subst hr
      rfl
    | none =>
      cases hb : base w <;> simp only [compileDag, h, hb] at hr <;> subst hr <;>
        exact dagSnoc_castSucc D _ k
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    let rA := compileDag D env base A
    let rB := compileDag rA.dag (shiftEnv rA.le env) base B
    exact (dagSnoc_castSucc rB.dag _ (Fin.castLE rB.le (Fin.castLE rA.le k))).trans
      ((ihB rA.dag (shiftEnv rA.le env) (Fin.castLE rA.le k)).trans (ihA D env k))

private def envSubst {W : Type*} {n : ℕ} (D : PropDag V n) (env : W → Option (Fin n))
    (base : W → Option V) (w : W) : Frege.Formula V :=
  match env w with
  | some i => dagWireFormula D i
  | none =>
      match base w with
      | some u => .atom u
      | none => ⊥

private theorem compileDag_wireFormula {W : Type*} {n : ℕ} (D : PropDag V n)
    (env : W → Option (Fin n)) (base : W → Option V) (φ : Frege.Formula W) :
    dagWireFormula (compileDag D env base φ).dag (compileDag D env base φ).out =
      φ.subst (envSubst D env base) := by
  induction φ generalizing n with
  | falsum =>
    simp only [compileDag, Proposition.subst]
    rw [dagWireFormula.eq_def, dagSnoc_last]
    rfl
  | atom w =>
    generalize hr : compileDag D env base (.atom w) = r
    cases h : env w with
    | some _ =>
      simp only [compileDag, h] at hr
      subst hr
      simp only [Proposition.subst, envSubst, h]
    | none =>
      cases hb : base w <;> simp only [compileDag, h, hb] at hr <;> subst hr <;>
        simp only [Proposition.subst, envSubst, h, hb] <;>
        rw [dagWireFormula.eq_def, dagSnoc_last]
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [compileDag, Proposition.subst]
    rw [dagWireFormula.eq_def, dagSnoc_last]
    refine congrArg₂ _
      ((dagWireFormula_snoc_castSucc ..).trans
        ((dagWireFormula_congr _ (compileDag_prefix _ _ base B) _).trans (ihA D env)))
      ((dagWireFormula_snoc_castSucc ..).trans ((ihB _ _).trans (Frege.subst_congr fun w _ => ?_)))
    simp only [envSubst, shiftEnv]
    cases env w with
    | none => rfl
    | some i => exact dagWireFormula_congr _ (compileDag_prefix D env base A) i

private def compileCircuit {W : Type*} {n : ℕ} (D : PropDag V n)
    (env : W → Option (Fin n)) (base : W → Option V) (φ : Frege.Formula W) : PropCircuit V :=
  let r := compileDag D env base φ
  dagToCircuit r.dag r.out

private theorem compileCircuit_toFormula {W : Type*} {n : ℕ} (D : PropDag V n)
    (env : W → Option (Fin n)) (base : W → Option V) (φ : Frege.Formula W) :
    (compileCircuit D env base φ).toFormula = φ.subst (envSubst D env base) :=
  (dagToCircuit_toFormula ..).trans (compileDag_wireFormula D env base φ)

private theorem compileCircuit_gateCount_le {W : Type*} {n : ℕ} (D : PropDag V n)
    (env : W → Option (Fin n)) (base : W → Option V) (φ : Frege.Formula W) :
    (compileCircuit D env base φ).gateCount ≤ n + φ.size :=
  (dagToCircuit_gateCount_le ..).trans (compileDag_size_le D env base φ)

private theorem isProof_map_compileCircuit {W : Type*} {n : ℕ} (D : PropDag V n)
    (env : W → Option (Fin n)) (base : W → Option V)
    {Γ₀ : List (Frege.Formula W)} {Γ : List (Frege.Formula V)}
    {L : List (Frege.Formula W)} {cs : List (PropCircuit V)}
    (hL : Frege.IsProof Γ₀ L) (hcs : IsProof Γ cs)
    (hΓ : ∀ γ ∈ Γ₀, γ.subst (envSubst D env base) ∈ Γ) :
    IsProof Γ (L.map (compileCircuit D env base) ++ cs) := by
  induction hL with
  | nil => exact hcs
  | hyp _ hφ ih => exact ih.hyp ((compileCircuit_toFormula ..).symm ▸ hΓ _ hφ)
  | ax _ hφ ih => exact ih.ax ((compileCircuit_toFormula ..).symm ▸ hφ.subst _)
  | mp _ h₁ h₂ ih =>
    exact ih.mp (List.mem_append_left _ (List.mem_map_of_mem h₁))
      (List.mem_append_left _ (List.mem_map_of_mem h₂))
      (by simp only [compileCircuit_toFormula, Frege.subst_imp])

private theorem dagSize_map_compileCircuit_le {W : Type*} {n : ℕ} (D : PropDag V n)
    (env : W → Option (Fin n)) (base : W → Option V) (L : List (Frege.Formula W)) :
    dagSize (L.map (compileCircuit D env base)) ≤ L.length * n + Frege.proofSize L := by
  induction L with
  | nil => simp [dagSize]
  | cons φ L ih =>
    have := compileCircuit_gateCount_le D env base φ
    simp only [dagSize, List.map_cons, List.sum_cons, List.length_cons,
      Frege.proofSize_cons] at ih ⊢
    lia

/-- Factor-`1` inclusion from `Frege.proofSize`-measured `Frege` refutations into
`Circuit Frege`. -/
theorem RefutableInSize.of_frege {Γ L : List (Frege.Formula V)} {s : ℕ}
    (hL : Frege.IsProof Γ L) (hbot : (⊥ : Frege.Formula V) ∈ L) (hs : Frege.proofSize L ≤ s) :
    RefutableInSize Γ s := by
  let f := compileCircuit (emptyDag : PropDag V 0) (fun _ => none) some
  have hf : ∀ φ : Frege.Formula V, (f φ).toFormula = φ := fun φ =>
    (compileCircuit_toFormula ..).trans (Frege.subst_var φ)
  refine ⟨L.map f, ?_, ⟨f ⊥, List.mem_map_of_mem hbot, hf ⊥⟩, ?_⟩
  · simpa only [List.append_nil] using isProof_map_compileCircuit emptyDag (fun _ => none) some
      hL .nil (fun γ hγ => (Frege.subst_var γ).symm ▸ hγ)
  · have hsz := dagSize_map_compileCircuit_le emptyDag (fun _ => none) some L
    simp only [mul_zero, zero_add] at hsz
    exact hsz.trans hs

end CF

/-! ### Quadratic simulation `EF → CF` -/

section EFToCF

private theorem subst_relabel_toFormula [DecidableEq V] (c : Clause V) :
    ((c.relabel (Sum.inl : V → V ⊕ ℕ)).toFormula).subst
      (Sum.elim Proposition.atom (fun _ => ⊥)) = c.toFormula := by
  simp only [Clause.toFormula, Clause.relabel,
    List.dedup_map_of_injective (Sum.inl_injective.prodMap Function.injective_id),
    Frege.subst_imps, List.map_map]
  exact congrArg (Frege.Formula.imps · ⊥) (List.map_congr_left fun ⟨_, b⟩ _ => by cases b <;> rfl)

private theorem cf_derive_iff_self {Γ : List (Frege.Formula V)} {cs : List (CF.PropCircuit V)}
    (hcs : CF.IsProof Γ cs) {n : ℕ} (D : CF.PropDag V n) (w : Fin n) :
    ∃ cs', CF.IsProof Γ (cs' ++ cs) ∧
      (∃ C ∈ cs', C.toFormula = Frege.Formula.iff (CF.dagWireFormula D w) (CF.dagWireFormula D w)) ∧
      CF.dagSize cs' ≤ 13 * n + 221 := by
  obtain ⟨L0, hL0, hiff, hlen, hsz⟩ :=
    Frege.DerivableInLinesAndFormulaSize.iff_refl (Γ := ([] : List (Frege.Formula Unit))) (.atom ())
  let env : Unit → Option (Fin n) := fun _ => some w
  refine ⟨L0.map (CF.compileCircuit D env (fun _ => none)),
    CF.isProof_map_compileCircuit D env (fun _ => none) hL0 hcs (by simp),
    ⟨_, List.mem_map_of_mem hiff, (CF.compileCircuit_toFormula ..).trans rfl⟩, ?_⟩
  have h1 := CF.dagSize_map_compileCircuit_le D env (fun _ => none) L0
  have h2 := Frege.proofSize_le_mul hsz
  simp only [Proposition.size] at h2
  nlinarith

private theorem length_le_proofSize {W : Type*} (L : List (Frege.Formula W)) :
    L.length ≤ Frege.proofSize L := by
  induction L with
  | nil => exact le_rfl
  | cons φ L ih =>
    have := Frege.Formula.one_le_size φ
    simp only [List.length_cons, Frege.proofSize_cons]
    omega

/-- **Krajíček (1995, Section 4.5) / Jeřábek (2004, Lemma 2.4) Quadratic Simulation `EF → CF`.** -/
theorem EF.RefutableInSize.toCF [DecidableEq V] {φ : CNF V} {s : ℕ}
    (h : EF.RefutableInSize ((φ.relabel (Sum.inl : V → V ⊕ ℕ)).map Clause.toFormula) s) :
    CF.RefutableInSize (φ.map Clause.toFormula) (80 * (s + 1) ^ 2) := by
  obtain ⟨L, hL, hbot, hs⟩ := EF.derivableInSize_iff_of_infinite.1 h
  set Γ₀ := (φ.relabel (Sum.inl : V → V ⊕ ℕ)).map Clause.toFormula
  set Γ := φ.map Clause.toFormula
  set base : V ⊕ ℕ → Option V := Sum.elim some (fun _ => none)
  let Inv (L' : List (Frege.Formula (V ⊕ ℕ))) : Prop :=
    ∃ (n : ℕ) (D : CF.PropDag V n) (env : V ⊕ ℕ → Option (Fin n)) (cs : List (CF.PropCircuit V)),
      n ≤ Frege.proofSize L' ∧ (∀ γ ∈ Γ₀, γ.subst (CF.envSubst D env base) ∈ Γ) ∧
      CF.IsProof Γ cs ∧ (∀ χ ∈ L', ∃ C ∈ cs, C.toFormula = χ.subst (CF.envSubst D env base)) ∧
      CF.dagSize cs ≤ (13 * Frege.proofSize L' + 221) * L'.length + Frege.proofSize L'
  have hmain : ∀ {L' : List (Frege.Formula (V ⊕ ℕ))}, EF.IsProof Γ₀ ⊥ L' → Inv L' := by
    intro L' hL'
    have hstep : ∀ {L' : List (Frege.Formula (V ⊕ ℕ))} {n : ℕ} {D : CF.PropDag V n}
        {env : V ⊕ ℕ → Option (Fin n)} {cs : List (CF.PropCircuit V)} {ψ : Frege.Formula (V ⊕ ℕ)},
        n ≤ Frege.proofSize L' → (∀ γ ∈ Γ₀, γ.subst (CF.envSubst D env base) ∈ Γ) →
        (∀ χ ∈ L', ∃ C ∈ cs, C.toFormula = χ.subst (CF.envSubst D env base)) →
        CF.dagSize cs ≤ (13 * Frege.proofSize L' + 221) * L'.length + Frege.proofSize L' →
        (∀ C : CF.PropCircuit V, C.toFormula = ψ.subst (CF.envSubst D env base) →
          CF.IsProof Γ (C :: cs)) → Inv (ψ :: L') := by
      intro L' n D env cs ψ hn hΓ hmem hsz hpf
      let C := CF.compileCircuit D env base ψ
      have hCform : C.toFormula = ψ.subst (CF.envSubst D env base) := CF.compileCircuit_toFormula ..
      have hCsz : C.gateCount ≤ n + ψ.size := CF.compileCircuit_gateCount_le ..
      refine ⟨n, D, env, C :: cs, hn.trans (Nat.le_add_left _ _), hΓ, hpf C hCform,
        List.forall_mem_cons.2 ⟨⟨C, List.mem_cons_self, hCform⟩, fun χ hχ =>
          let ⟨C', hC'm, hC'f⟩ := hmem χ hχ
          ⟨C', List.mem_cons_of_mem _ hC'm, hC'f⟩⟩, ?_⟩
      simp only [CF.dagSize, List.map_cons, List.sum_cons, Frege.proofSize_cons,
        List.length_cons] at hsz ⊢
      nlinarith [Frege.Formula.one_le_size ψ]
    induction hL' with
    | nil =>
      refine ⟨0, CF.emptyDag, fun _ => none, [], le_rfl, fun γ hγ => ?_, .nil, by simp, le_rfl⟩
      obtain ⟨_, hc', rfl⟩ := List.mem_map.1 hγ
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      have hsub : CF.envSubst (CF.emptyDag : CF.PropDag V 0) (fun _ => none) base =
          Sum.elim Proposition.atom (fun _ => ⊥) := funext fun w => by cases w <;> rfl
      rw [hsub, subst_relabel_toFormula]
      exact List.mem_map_of_mem hc
    | @hyp _ ψ _ hψ ih =>
      obtain ⟨_, _, _, _, hn, hΓ, hcs, hmem, hsz⟩ := ih
      exact hstep hn hΓ hmem hsz fun _ hC => hcs.hyp (hC ▸ hΓ ψ hψ)
    | @ax _ ψ _ hax ih =>
      obtain ⟨_, _, _, _, hn, hΓ, hcs, hmem, hsz⟩ := ih
      exact hstep hn hΓ hmem hsz fun _ hC => hcs.ax (hC ▸ hax.subst _)
    | @mp _ ψ χ _ h₁ h₂ ih =>
      obtain ⟨_, _, _, _, hn, hΓ, hcs, hmem, hsz⟩ := ih
      obtain ⟨C₁, hC₁m, hC₁f⟩ := hmem ψ h₁
      obtain ⟨C₂, hC₂m, hC₂f⟩ := hmem (.imp ψ χ) h₂
      exact hstep hn hΓ hmem hsz fun _ hC =>
        hcs.mp hC₁m hC₂m (hC₂f.trans (congrArg₂ Proposition.imp hC₁f.symm hC.symm))
    | @ext L' v ψ _ hvψ hvΓ _ hvL ih =>
      obtain ⟨n, D, env, cs, hn, hΓ, hcs, hmem, hsz⟩ := ih
      let r := CF.compileDag D env base ψ
      let env' : V ⊕ ℕ → Option (Fin r.size) :=
        Function.update (CF.shiftEnv r.le env) v (some r.out)
      have hsub_ne (w : V ⊕ ℕ) (hw : w ≠ v) :
          CF.envSubst r.dag env' base w = CF.envSubst D env base w := by
        simp only [CF.envSubst, env', CF.shiftEnv, Function.update_of_ne hw]
        cases env w with
        | none => rfl
        | some i => exact CF.dagWireFormula_congr r.le (CF.compileDag_prefix D env base ψ) i
      have hcongr {θ : Frege.Formula (V ⊕ ℕ)} (hv : v ∉ θ.atoms) :
          θ.subst (CF.envSubst r.dag env' base) = θ.subst (CF.envSubst D env base) :=
        Frege.subst_congr fun w hw => hsub_ne w fun h => hv (h ▸ hw)
      obtain ⟨cs', hcs', ⟨Ciff, hCiffm, hCifff⟩, hcs'sz⟩ := cf_derive_iff_self hcs r.dag r.out
      have hrsize : r.size ≤ n + ψ.size := CF.compileDag_size_le D env base ψ
      have hn' : r.size ≤ Frege.proofSize (Frege.Formula.iff (.atom v) ψ :: L') := by
        simp only [Frege.proofSize_cons, Frege.Formula.size_iff, Proposition.size]
        omega
      refine ⟨r.size, r.dag, env', cs' ++ cs, hn', fun γ hγ => (hcongr (hvΓ γ hγ)).symm ▸ hΓ γ hγ,
        hcs', List.forall_mem_cons.2 ⟨⟨Ciff, List.mem_append_left _ hCiffm, ?_⟩, fun χ hχ =>
          let ⟨C', hC'm, hC'f⟩ := hmem χ hχ
          ⟨C', List.mem_append_right _ hC'm, hC'f.trans (hcongr (hvL χ hχ)).symm⟩⟩, ?_⟩
      · simp only [hCifff, Frege.subst_iff, Proposition.subst, CF.envSubst, env',
          Function.update_self, hcongr hvψ, r, CF.compileDag_wireFormula]
      · simp only [CF.dagSize, List.map_append, List.sum_append] at hcs'sz hsz ⊢
        simp only [Frege.proofSize_cons, Frege.Formula.size_iff, Proposition.size,
          List.length_cons] at hn' hsz ⊢
        nlinarith
  obtain ⟨_, _, _, cs, -, -, hcs, hmem, hsz⟩ := hmain hL
  obtain ⟨Cbot, hCbotm, hCbotf⟩ := hmem ⊥ hbot
  have hlen : L.length ≤ s := (length_le_proofSize L).trans hs
  exact ⟨cs, hcs, ⟨Cbot, hCbotm, hCbotf⟩, by cases s <;> nlinarith⟩

end EFToCF

end Cslib.Logic.PL
