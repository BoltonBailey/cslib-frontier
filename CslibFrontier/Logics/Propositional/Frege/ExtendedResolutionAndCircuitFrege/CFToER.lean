/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege.ExtendedResolutionAndCircuitFrege.Basic
public import CslibFrontier.Logics.Propositional.Frege.Resolution
import CslibFrontier.Logics.Propositional.TseitinCNF
import Mathlib.Tactic.Linarith

/-!
# Quadratic Simulation of Circuit Frege by Extended Resolution (`CF → ER`)

Proves the Tseitin / Jeřábek quadratic simulation `CF → ER` (`100 * (s + 1) ^ 2`), translating
any extension-free DAG Circuit Frege refutation of `φ.map Clause.toFormula` of total DAG size
`s` into an Extended Resolution refutation of `φ` of size at most `100 * (s + 1) ^ 2`
(`Cslib.Logic.PL.CF.RefutableInSize.toER`) [Tseitin1983, Jerabek2004].

## Main results

* `Cslib.Logic.PL.CF.RefutableInSize.toER`: quadratic simulation `CF → ER` (`100 * (s + 1) ^ 2`).

## Implementation notes

* Every compound gate wire `w` across the `CF` proof is assigned a fresh Tseitin extension atom
  `Sum.inr (wireIdx w)` with polarity encoding conjunction directly (`+`) and disjunction or
  implication via De Morgan negation (`-`), plus one shared falsity extension atom `Sum.inr 1`
  defined as `Sum.inr 0 ∧ ¬ Sum.inr 0`.
* Phase 1 derives pairwise equivalence clauses `[ū, v]` for all pairs of equal-formula wires in
  at most `4 * dagSize cs ^ 2` resolution steps by strong induction on formula size.
* Phase 2 replays every hypothesis clause, Frege axiom instance (in `≤ 18` steps each), and modus
  ponens inference as unit subclauses `[wireLit w]`, finally resolving the output of `⊥` against
  `[(.inr 1, false)]` to obtain `[]`.

## References

* [E. Jeřábek, *Dual weak pigeonhole principle, Boolean complexity, and derandomization*,
  Section 2][Jerabek2004]
* [G. S. Tseitin, *On the complexity of derivation in propositional calculus*][Tseitin1983]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Logic.PL

/-! ### Resolution subclause and growth combinators -/

section ResSubclause

variable {W : Type*}

private def HasSubclause (ls : List (Clause W)) (S : List (Literal W)) : Prop :=
  ∃ c ∈ ls, ∀ l ∈ c, l ∈ S

private theorem hasSubclause_mono {ls : List (Clause W)} {S S' : List (Literal W)}
    (h : HasSubclause ls S) (hsub : ∀ l ∈ S, l ∈ S') : HasSubclause ls S' :=
  let ⟨c, hc, hcs⟩ := h
  ⟨c, hc, fun l hl => hsub l (hcs l hl)⟩

private theorem hasSubclause_of_mem {ls : List (Clause W)} {c : Clause W}
    (hc : c ∈ ls) : HasSubclause ls c :=
  ⟨c, hc, fun _ hl => hl⟩

private theorem nil_mem_of_hasSubclause_nil {ls : List (Clause W)}
    (h : HasSubclause ls []) : [] ∈ ls :=
  let ⟨_, hc, hsub⟩ := h
  List.eq_nil_iff_forall_not_mem.2 (fun l hl => List.not_mem_nil (hsub l hl)) ▸ hc

private def EquivAvail (ls : List (Clause W)) (a b : Literal W) : Prop :=
  a = b ∨ HasSubclause ls [a.negate, b]

private theorem EquivAvail.negate {ls : List (Clause W)} {a b : Literal W}
    (h : EquivAvail ls b a) : EquivAvail ls a.negate b.negate := by
  rcases h with rfl | hcl
  · exact Or.inl rfl
  · refine Or.inr (hasSubclause_mono hcl fun _ hl => ?_)
    simp only [List.mem_cons, negate_negate] at hl ⊢
    tauto

variable [DecidableEq W] {ψ : CNF W}

private abbrev ResGrows (ψ : CNF W) (ls ls' : List (Clause W)) (n : ℕ) : Prop :=
  LineProof.Grows (CNF.resolutionRules W) {c | c ∈ ψ} ls ls' n

private theorem ResGrows.refl {ls : List (Clause W)} (h : ψ.IsProof ls) : ResGrows ψ ls ls 0 :=
  LineProof.Grows.refl (CNF.isProof_iff_lineProof.1 h)

private theorem ResGrows.proof {ls ls' : List (Clause W)} {n : ℕ} (h : ResGrows ψ ls ls' n) :
    ψ.IsProof ls' :=
  CNF.isProof_iff_lineProof.2 h.lineProof

private theorem ResGrows.trans {ls₁ ls₂ ls₃ : List (Clause W)} {m n : ℕ}
    (h₁ : ResGrows ψ ls₁ ls₂ m) (h₂ : ResGrows ψ ls₂ ls₃ n) : ResGrows ψ ls₁ ls₃ (m + n) :=
  LineProof.GrowsWith.trans h₁ h₂

private theorem ResGrows.hasSubclause {ls ls' : List (Clause W)} {n : ℕ}
    (h : ResGrows ψ ls ls' n) {S : List (Literal W)} (hs : HasSubclause ls S) :
    HasSubclause ls' S :=
  let ⟨c, hc, hsub⟩ := hs
  ⟨c, h.subset hc, hsub⟩

private theorem EquivAvail.of_grows {ls ls' : List (Clause W)} {n : ℕ}
    (g : ResGrows ψ ls ls' n) {a b : Literal W} (h : EquivAvail ls a b) : EquivAvail ls' a b :=
  h.imp_right fun hs => g.hasSubclause hs

private def ResDer (ψ : CNF W) (ls : List (Clause W)) (n : ℕ) (S : List (Literal W)) : Prop :=
  ∃ m, ψ.IsProof (m ++ ls) ∧ m.length ≤ n ∧ HasSubclause (m ++ ls) S

private theorem ResDer.toGrows {ls : List (Clause W)} {n : ℕ} {S : List (Literal W)}
    (h : ResDer ψ ls n S) : ∃ ls', ResGrows ψ ls ls' n ∧ HasSubclause ls' S :=
  let ⟨m, hp, hm, hs⟩ := h
  ⟨m ++ ls, LineProof.Grows.of_append (CNF.isProof_iff_lineProof.1 hp) hm, hs⟩

private theorem ResDer.of_sub {ls : List (Clause W)} (h : ψ.IsProof ls)
    {S : List (Literal W)} (hs : HasSubclause ls S) : ResDer ψ ls 0 S :=
  ⟨[], h, le_rfl, hs⟩

private theorem ResDer.mono {ls : List (Clause W)} {m n : ℕ} {S S' : List (Literal W)}
    (h : ResDer ψ ls m S) (hmn : m ≤ n)
    (hsub : ∀ l ∈ S, l ∈ S' := by grind only [List.mem_cons, List.not_mem_nil]) :
    ResDer ψ ls n S' :=
  let ⟨m₁, hp, hm, hs⟩ := h
  ⟨m₁, hp, hm.trans hmn, hasSubclause_mono hs hsub⟩

private theorem ResDer.mono_n {ls : List (Clause W)} {m n : ℕ} {S : List (Literal W)}
    (h : ResDer ψ ls m S) (hmn : m ≤ n) : ResDer ψ ls n S :=
  h.mono hmn fun _ hl => hl

private theorem ResDer.cut {ls : List (Clause W)} {n₁ n₂ : ℕ} {a : Literal W}
    {S₁ S₂ S : List (Literal W)}
    (h₁ : ResDer ψ ls n₁ S₁) (h₂ : ResDer ψ ls n₂ S₂)
    (hs₁ : ∀ l ∈ S₁, l = a ∨ l ∈ S := by grind only [List.mem_cons, List.not_mem_nil])
    (hs₂ : ∀ l ∈ S₂, l = a.negate ∨ l ∈ S := by grind only [List.mem_cons, List.not_mem_nil]) :
    ResDer ψ ls (n₁ + n₂ + 1) S := by
  obtain ⟨m₁, hp₁, hm₁, c₁, hc₁, hcs₁⟩ := h₁
  obtain ⟨m₂, hp₂, hm₂, c₂, hc₂, hcs₂⟩ := h₂
  have hmem {m : List (Clause W)} {x : Clause W} (hx : x ∈ m ++ ls) : x ∈ m ++ (m₁ ++ ls) := by
    simp only [List.mem_append] at hx ⊢
    tauto
  have hcat : ∀ m : List (Clause W), ψ.IsProof (m ++ ls) → ψ.IsProof (m ++ (m₁ ++ ls)) := by
    intro m hm
    induction m with
    | nil => exact hp₁
    | cons _ _ ih =>
      cases hm with
      | mem h hc => exact (ih h).mem hc
      | resolvent v h h1 h2 hv1 hv2 => exact (ih h).resolvent v (hmem h1) (hmem h2) hv1 hv2
  have hp₃ : ψ.IsProof ((m₂ ++ m₁) ++ ls) := by simpa only [List.append_assoc] using hcat m₂ hp₂
  have hc₁' : c₁ ∈ (m₂ ++ m₁) ++ ls := by
    simpa only [List.append_assoc] using List.mem_append_right m₂ hc₁
  have hc₂' : c₂ ∈ (m₂ ++ m₁) ++ ls := by simpa only [List.append_assoc] using hmem hc₂
  have hlen : (m₂ ++ m₁).length ≤ n₁ + n₂ + 1 := by
    simp only [List.length_append]
    omega
  by_cases ha₁ : a ∈ c₁
  · by_cases ha₂ : a.negate ∈ c₂
    · refine ⟨CNF.resolveOn a c₁ c₂ :: (m₂ ++ m₁), hp₃.resolveOn hc₁' hc₂' ha₁ ha₂, ?_,
        CNF.resolveOn a c₁ c₂, List.mem_cons_self, fun l hl => (CNF.mem_resolveOn.1 hl).elim
          (fun ⟨hl₁, hne⟩ => (hs₁ l (hcs₁ l hl₁)).resolve_left hne)
          (fun ⟨hl₂, hne⟩ => (hs₂ l (hcs₂ l hl₂)).resolve_left hne)⟩
      simp only [List.length_cons, List.length_append]
      omega
    · exact ⟨m₂ ++ m₁, hp₃, hlen, c₂, hc₂',
        fun l hl => (hs₂ l (hcs₂ l hl)).resolve_left fun e => ha₂ (e ▸ hl)⟩
  · exact ⟨m₂ ++ m₁, hp₃, hlen, c₁, hc₁',
      fun l hl => (hs₁ l (hcs₁ l hl)).resolve_left fun e => ha₁ (e ▸ hl)⟩

private theorem ResDer.rw {ls : List (Clause W)} {n : ℕ} {a b : Literal W}
    {S₁ S : List (Literal W)} (h : ResDer ψ ls n S₁) (heq : EquivAvail ls a b)
    (hs : ∀ l ∈ S₁, l = a ∨ l ∈ S := by grind only [List.mem_cons, List.not_mem_nil]) :
    ResDer ψ ls (n + 1) (b :: S) := by
  rcases heq with rfl | hcl
  · exact h.mono (Nat.le_succ n) fun l hl => List.mem_cons.2 (hs l hl)
  · obtain ⟨m, hp, hm, c, hc, hcs⟩ := h
    have hls : ψ.IsProof ls := by
      clear hc hcs hm hcl
      induction m with
      | nil => exact hp
      | cons _ _ ih => cases hp <;> exact ih ‹_›
    exact (ResDer.cut ⟨m, hp, hm, c, hc, hcs⟩ (ResDer.of_sub hls hcl) (a := a) (S := b :: S)
      (fun l hl => (hs l hl).imp_right (List.mem_cons_of_mem b))).mono_n (by omega)

private theorem ResDer.impElim {ls : List (Clause W)} {n₁ n₂ : ℕ} {lw wImp a b : Literal W}
    {S : List (Literal W)} (hlw : lw ∈ S)
    (hw : ResDer ψ ls n₁ [lw, wImp])
    (hg : ResDer ψ ls 0 [wImp.negate, a.negate, b])
    (ha : ResDer ψ ls n₂ (a :: S)) :
    ResDer ψ ls (n₁ + n₂ + 2) (b :: S) :=
  (ha.cut (hw.cut hg (a := wImp) (S := [lw, a.negate, b])) (a := a) (S := b :: S)
    (by grind only [List.mem_cons])).mono_n (by omega)

end ResSubclause

/-! ### Gate inversion lemmas for `CF.PropCircuit.wireFormula` -/

section WireInversion

variable {V : Type*}

private theorem wireFormula_eq_bot {C : CF.PropCircuit V} {k : Fin (C.lastIdx + 1)}
    (h : C.wireFormula k = ⊥) : C.gate k = .falsum := by
  rw [CF.PropCircuit.wireFormula.eq_def] at h
  cases hg : C.gate k <;> simp_all

private theorem wireFormula_eq_atom {C : CF.PropCircuit V} {k : Fin (C.lastIdx + 1)} {v : V}
    (h : C.wireFormula k = .atom v) : C.gate k = .atom v := by
  rw [CF.PropCircuit.wireFormula.eq_def] at h
  cases hg : C.gate k <;> simp_all

private theorem wireFormula_eq_and {C : CF.PropCircuit V} {k : Fin (C.lastIdx + 1)}
    {A B : Frege.Formula V} (h : C.wireFormula k = .and A B) :
    ∃ i j : Fin k.val, C.gate k = .and i j ∧
      C.wireFormula ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩ = A ∧
      C.wireFormula ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ = B := by
  rw [CF.PropCircuit.wireFormula.eq_def] at h
  cases hg : C.gate k <;> simp_all

private theorem wireFormula_eq_or {C : CF.PropCircuit V} {k : Fin (C.lastIdx + 1)}
    {A B : Frege.Formula V} (h : C.wireFormula k = .or A B) :
    ∃ i j : Fin k.val, C.gate k = .or i j ∧
      C.wireFormula ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩ = A ∧
      C.wireFormula ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ = B := by
  rw [CF.PropCircuit.wireFormula.eq_def] at h
  cases hg : C.gate k <;> simp_all

private theorem wireFormula_eq_imp {C : CF.PropCircuit V} {k : Fin (C.lastIdx + 1)}
    {A B : Frege.Formula V} (h : C.wireFormula k = .imp A B) :
    ∃ i j : Fin k.val, C.gate k = .imp i j ∧
      C.wireFormula ⟨i.val, Nat.lt_trans i.isLt k.isLt⟩ = A ∧
      C.wireFormula ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ = B := by
  rw [CF.PropCircuit.wireFormula.eq_def] at h
  cases hg : C.gate k <;> simp_all

end WireInversion

/-! ### Wire indexing and `ValidExtSeq` construction for `CF → ER` -/

section WireEncoding

variable {V : Type*}

private abbrev WireAddr (cs : List (CF.PropCircuit V)) :=
  Sigma fun i : Fin cs.length => Fin (cs[i].lastIdx + 1)

private abbrev childAddr {cs : List (CF.PropCircuit V)} (i : Fin cs.length)
    {k : Fin (cs[i].lastIdx + 1)} (a : Fin k.val) : WireAddr cs :=
  ⟨i, ⟨a.val, Nat.lt_trans a.isLt k.isLt⟩⟩

private def prefixGates (cs : List (CF.PropCircuit V)) (i : ℕ) : ℕ :=
  ((cs.take i).map CF.PropCircuit.gateCount).sum

private theorem prefixGates_succ {cs : List (CF.PropCircuit V)} (i : Fin cs.length) :
    prefixGates cs (i.val + 1) = prefixGates cs i.val + cs[i].gateCount := by
  simp only [prefixGates, List.take_succ_eq_append_getElem i.isLt, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]
  rfl

private theorem prefixGates_mono {cs : List (CF.PropCircuit V)} {i j : ℕ} (h : i ≤ j) :
    prefixGates cs i ≤ prefixGates cs j := by
  have hsum : ∀ {l₁ l₂ : List ℕ}, List.Sublist l₁ l₂ → l₁.sum ≤ l₂.sum := fun hs => by
    induction hs with
    | slnil => exact le_rfl
    | cons _ _ ih => exact ih.trans (Nat.le_add_left ..)
    | cons_cons _ _ ih => exact Nat.add_le_add_left ih _
  exact hsum ((List.take_sublist_take_left h).map CF.PropCircuit.gateCount)

private def wireIdx {cs : List (CF.PropCircuit V)} (w : WireAddr cs) : ℕ :=
  2 + prefixGates cs w.1.val + w.2.val

private def litOfGate (idx : ℕ) {k : ℕ} : CF.PropGate V k → Literal (V ⊕ ℕ)
  | .falsum => (.inr 1, true)
  | .atom v => (.inl v, true)
  | .and _ _ => (.inr idx, true)
  | .or _ _ => (.inr idx, false)
  | .imp _ _ => (.inr idx, false)

private def wireLit {cs : List (CF.PropCircuit V)} (w : WireAddr cs) : Literal (V ⊕ ℕ) :=
  litOfGate (wireIdx w) (cs[w.1].gate w.2)

private def wireFormulaOf {cs : List (CF.PropCircuit V)} (w : WireAddr cs) : Frege.Formula V :=
  cs[w.1].wireFormula w.2

private def LitIdxLt (l : Literal (V ⊕ ℕ)) (N : ℕ) : Prop :=
  ∀ k : ℕ, l.1 = .inr k → k < N

private theorem litIdxLt_negate {l : Literal (V ⊕ ℕ)} {N : ℕ} (h : LitIdxLt l N) :
    LitIdxLt l.negate N :=
  fun k hk => h k hk

private theorem wireLit_idxLt {cs : List (CF.PropCircuit V)} (w : WireAddr cs) :
    LitIdxLt (wireLit w) (wireIdx w + 1) := by
  intro k hk
  unfold wireLit at hk
  cases hg : cs[w.1].gate w.2 <;> simp_all [litOfGate, wireIdx]

private theorem wireLit_child_idxLt {cs : List (CF.PropCircuit V)} {i : Fin cs.length}
    {k : Fin (cs[i].lastIdx + 1)} (a : Fin k.val) :
    LitIdxLt (wireLit (childAddr i a)) (wireIdx (cs := cs) ⟨i, k⟩) := by
  intro m hm
  have h1 := wireLit_idxLt (childAddr i a) m hm
  have := a.isLt
  simp only [wireIdx] at h1 ⊢
  omega

private def extDefOfGate {cs : List (CF.PropCircuit V)} (i : Fin cs.length)
    (k : Fin (cs[i].lastIdx + 1)) (idx : ℕ) : CF.PropGate V k.val → Option (ER.ExtDef V)
  | .falsum => none
  | .atom _ => none
  | .and a b => some ⟨idx, wireLit (childAddr i a), wireLit (childAddr i b)⟩
  | .or a b => some ⟨idx, (wireLit (childAddr i a)).negate, (wireLit (childAddr i b)).negate⟩
  | .imp a b => some ⟨idx, wireLit (childAddr i a), (wireLit (childAddr i b)).negate⟩

private def gateExtDef? {cs : List (CF.PropCircuit V)} (w : WireAddr cs) :
    Option (ER.ExtDef V) :=
  extDefOfGate w.1 w.2 (wireIdx w) (cs[w.1].gate w.2)

private def allWires (cs : List (CF.PropCircuit V)) : List (WireAddr cs) :=
  (List.finRange cs.length).flatMap fun i =>
    (List.finRange (cs[i].lastIdx + 1)).map fun k => ⟨i, k⟩

private theorem mem_allWires {cs : List (CF.PropCircuit V)} (w : WireAddr cs) :
    w ∈ allWires cs := by
  simp only [allWires, List.mem_flatMap, List.mem_map]
  exact ⟨w.1, List.mem_finRange w.1, w.2, List.mem_finRange w.2, rfl⟩

private theorem length_allWires (cs : List (CF.PropCircuit V)) :
    (allWires cs).length = CF.dagSize cs := by
  simp only [allWires, CF.dagSize, List.length_flatMap, List.length_map, List.length_finRange]
  congr 1
  exact List.ext_getElem (by simp) fun n h1 h2 => by
    simp only [List.getElem_map, List.getElem_finRange]
    rfl

private theorem pairwise_wireIdx_allWires (cs : List (CF.PropCircuit V)) :
    (allWires cs).Pairwise (fun u v => wireIdx u < wireIdx v) := by
  rw [allWires, List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, (List.pairwise_lt_finRange cs.length).imp fun {i j} hij u hu v hv => ?_⟩
  · rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange _).imp fun {a b} hab => by
      simp only [wireIdx]
      exact Nat.add_lt_add_left hab _
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hu
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hv
    have hsucc : prefixGates cs (i.val + 1) = prefixGates cs i.val + cs[i].gateCount :=
      prefixGates_succ (cs := cs) i
    have hmono : prefixGates cs (i.val + 1) ≤ prefixGates cs j.val :=
      prefixGates_mono (cs := cs) (Nat.succ_le_of_lt hij)
    have ha : a.val < cs[i].gateCount := a.isLt
    change 2 + prefixGates cs i.val + a.val < 2 + prefixGates cs j.val + b.val
    omega

private def botExtDef (V : Type*) : ER.ExtDef V :=
  ⟨1, (.inr 0, true), (.inr 0, false)⟩

private def csExtDefs (cs : List (CF.PropCircuit V)) : List (ER.ExtDef V) :=
  ((allWires cs).filterMap gateExtDef?).reverse ++ [botExtDef V]

private theorem length_csExtDefs_le (cs : List (CF.PropCircuit V)) :
    (csExtDefs cs).length ≤ CF.dagSize cs + 1 := by
  have := (List.length_filterMap_le gateExtDef? (allWires cs)).trans_eq (length_allWires cs)
  simp only [csExtDefs, List.length_append, List.length_reverse, List.length_singleton]
  omega

private theorem validExtSeq_of_desc {ds : List (ER.ExtDef V)}
    (hlhs : ∀ d ∈ ds, LitIdxLt d.lhs d.idx) (hrhs : ∀ d ∈ ds, LitIdxLt d.rhs d.idx)
    (hdesc : ds.Pairwise (fun d e => e.idx < d.idx)) :
    ER.ValidExtSeq ds := by
  induction ds with
  | nil => exact .nil
  | cons d ds ih =>
    rw [List.pairwise_cons] at hdesc
    refine .cons
      (ih (fun e he => hlhs e (List.mem_cons_of_mem _ he))
        (fun e he => hrhs e (List.mem_cons_of_mem _ he)) hdesc.2)
      (fun h => Nat.lt_irrefl _ (hlhs d List.mem_cons_self d.idx h))
      (fun h => Nat.lt_irrefl _ (hrhs d List.mem_cons_self d.idx h)) fun e he => ?_
    have hed : e.idx < d.idx := hdesc.1 e he
    exact ⟨Nat.ne_of_lt hed,
      fun h => Nat.lt_irrefl _ (Nat.lt_trans (hlhs e (List.mem_cons_of_mem _ he) d.idx h) hed),
      fun h => Nat.lt_irrefl _ (Nat.lt_trans (hrhs e (List.mem_cons_of_mem _ he) d.idx h) hed)⟩

private theorem validExtSeq_csExtDefs (cs : List (CF.PropCircuit V)) :
    ER.ValidExtSeq (csExtDefs cs) := by
  have hgate_idx : ∀ w : WireAddr cs, ∀ d : ER.ExtDef V, gateExtDef? w = some d →
      d.idx = wireIdx w ∧ 2 ≤ d.idx ∧ LitIdxLt d.lhs d.idx ∧ LitIdxLt d.rhs d.idx := by
    intro w d hd
    have h2 : 2 ≤ wireIdx w := Nat.le_trans (Nat.le_add_right 2 _) (Nat.le_add_right _ _)
    unfold gateExtDef? at hd
    cases hg : cs[w.1].gate w.2 <;> rw [hg] at hd <;> simp only [extDefOfGate, Option.some.injEq,
      reduceCtorEq] at hd
    · exact hd ▸ ⟨rfl, h2, wireLit_child_idxLt _, wireLit_child_idxLt _⟩
    · exact hd ▸ ⟨rfl, h2, litIdxLt_negate (wireLit_child_idxLt _),
        litIdxLt_negate (wireLit_child_idxLt _)⟩
    · exact hd ▸ ⟨rfl, h2, wireLit_child_idxLt _, litIdxLt_negate (wireLit_child_idxLt _)⟩
  have hself : ∀ d ∈ csExtDefs cs, LitIdxLt d.lhs d.idx ∧ LitIdxLt d.rhs d.idx := by
    intro d hd
    simp only [csExtDefs, List.mem_append, List.mem_reverse, List.mem_filterMap,
      List.mem_singleton] at hd
    rcases hd with ⟨w, -, hdw⟩ | rfl
    · exact ⟨(hgate_idx w d hdw).2.2.1, (hgate_idx w d hdw).2.2.2⟩
    · refine ⟨fun k hk => ?_, fun k hk => ?_⟩ <;>
      · simp only [botExtDef, Sum.inr.injEq] at hk ⊢
        omega
  have hfm : ((allWires cs).filterMap gateExtDef?).Pairwise (fun d e => d.idx < e.idx) :=
    (pairwise_wireIdx_allWires cs).filterMap gateExtDef? fun u v huv d hd e he =>
      (hgate_idx u d hd).1.symm ▸ (hgate_idx v e he).1.symm ▸ huv
  have hdesc : (csExtDefs cs).Pairwise (fun d e => e.idx < d.idx) := by
    rw [csExtDefs, List.pairwise_append]
    refine ⟨List.pairwise_reverse.2 hfm, List.pairwise_singleton _ _, fun d hd e he => ?_⟩
    obtain ⟨w, -, hdw⟩ := List.mem_filterMap.1 (List.mem_reverse.1 hd)
    have := (hgate_idx w d hdw).2.1
    rw [List.mem_singleton.1 he]
    simp only [botExtDef]
    omega
  exact validExtSeq_of_desc (fun d hd => (hself d hd).1) (fun d hd => (hself d hd).2) hdesc

private theorem gateExtDef?_mem_csExtDefs {cs : List (CF.PropCircuit V)} (w : WireAddr cs)
    {d : ER.ExtDef V} (hd : gateExtDef? w = some d) : d ∈ csExtDefs cs := by
  simp only [csExtDefs, List.mem_append, List.mem_reverse, List.mem_filterMap]
  exact Or.inl ⟨w, mem_allWires w, hd⟩

private theorem botExtDef_mem_csExtDefs (cs : List (CF.PropCircuit V)) :
    botExtDef V ∈ csExtDefs cs := by
  simp only [csExtDefs, List.mem_append, List.mem_singleton, or_true]

/-! ### Gate defining clauses available in `ls` -/

private structure GateClausesAvail {cs : List (CF.PropCircuit V)} (ls : List (Clause (V ⊕ ℕ))) :
    Prop where
  botNeg : HasSubclause ls [(.inr 1, false)]
  memExt : ∀ d ∈ csExtDefs cs, ∀ c ∈ d.clauses, c ∈ ls

private theorem GateClausesAvail.of_grows [DecidableEq V] {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls ls' : List (Clause (V ⊕ ℕ))} {n : ℕ}
    (g : ResGrows ψ ls ls' n) (h : GateClausesAvail (cs := cs) ls) :
    GateClausesAvail (cs := cs) ls' :=
  ⟨g.hasSubclause h.botNeg, fun d hd c hc => g.subset (h.memExt d hd c hc)⟩

private theorem GateClausesAvail.extTriple {cs : List (CF.PropCircuit V)}
    {ls : List (Clause (V ⊕ ℕ))} (h : GateClausesAvail (cs := cs) ls)
    (w : WireAddr cs) {lhs rhs : Literal (V ⊕ ℕ)}
    (hdw : gateExtDef? w = some ⟨wireIdx w, lhs, rhs⟩) :
    HasSubclause ls [(.inr (wireIdx w), false), lhs] ∧
      HasSubclause ls [(.inr (wireIdx w), false), rhs] ∧
      HasSubclause ls [(.inr (wireIdx w), true), lhs.negate, rhs.negate] := by
  let d : ER.ExtDef V := ⟨wireIdx w, lhs, rhs⟩
  have hd : d ∈ csExtDefs cs := gateExtDef?_mem_csExtDefs w hdw
  exact ⟨hasSubclause_of_mem (h.memExt d hd _ List.mem_cons_self),
    hasSubclause_of_mem (h.memExt d hd _ (List.mem_cons_of_mem _ List.mem_cons_self)),
    hasSubclause_of_mem (h.memExt d hd _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩

private theorem GateClausesAvail.andClauses {cs : List (CF.PropCircuit V)}
    {ls : List (Clause (V ⊕ ℕ))} (h : GateClausesAvail (cs := cs) ls)
    {i : Fin cs.length} {k : Fin (cs[i].lastIdx + 1)} {a b : Fin k.val}
    (hg : cs[i].gate k = .and a b) :
    HasSubclause ls [(wireLit (cs := cs) ⟨i, k⟩).negate, wireLit (childAddr i a)] ∧
      HasSubclause ls [(wireLit (cs := cs) ⟨i, k⟩).negate, wireLit (childAddr i b)] ∧
      HasSubclause ls [wireLit (cs := cs) ⟨i, k⟩,
        (wireLit (childAddr i a)).negate, (wireLit (childAddr i b)).negate] := by
  have hdw : gateExtDef? (cs := cs) ⟨i, k⟩ =
      some ⟨wireIdx (cs := cs) ⟨i, k⟩, wireLit (childAddr i a), wireLit (childAddr i b)⟩ := by
    simp only [gateExtDef?, hg, extDefOfGate]
  have hu : wireLit (cs := cs) ⟨i, k⟩ = (.inr (wireIdx (cs := cs) ⟨i, k⟩), true) := by
    simp only [wireLit, hg, litOfGate]
  rw [hu]
  exact h.extTriple ⟨i, k⟩ hdw

private theorem GateClausesAvail.orClauses {cs : List (CF.PropCircuit V)}
    {ls : List (Clause (V ⊕ ℕ))} (h : GateClausesAvail (cs := cs) ls)
    {i : Fin cs.length} {k : Fin (cs[i].lastIdx + 1)} {a b : Fin k.val}
    (hg : cs[i].gate k = .or a b) :
    HasSubclause ls [wireLit (cs := cs) ⟨i, k⟩, (wireLit (childAddr i a)).negate] ∧
      HasSubclause ls [wireLit (cs := cs) ⟨i, k⟩, (wireLit (childAddr i b)).negate] ∧
      HasSubclause ls [(wireLit (cs := cs) ⟨i, k⟩).negate,
        wireLit (childAddr i a), wireLit (childAddr i b)] := by
  have hdw : gateExtDef? (cs := cs) ⟨i, k⟩ =
      some ⟨wireIdx (cs := cs) ⟨i, k⟩, (wireLit (childAddr i a)).negate,
        (wireLit (childAddr i b)).negate⟩ := by
    simp only [gateExtDef?, hg, extDefOfGate]
  have hu : wireLit (cs := cs) ⟨i, k⟩ = (.inr (wireIdx (cs := cs) ⟨i, k⟩), false) := by
    simp only [wireLit, hg, litOfGate]
  obtain ⟨h1, h2, h3⟩ := h.extTriple ⟨i, k⟩ hdw
  rw [negate_negate, negate_negate] at h3
  rw [hu]
  exact ⟨h1, h2, h3⟩

private theorem GateClausesAvail.impClauses {cs : List (CF.PropCircuit V)}
    {ls : List (Clause (V ⊕ ℕ))} (h : GateClausesAvail (cs := cs) ls)
    {i : Fin cs.length} {k : Fin (cs[i].lastIdx + 1)} {a b : Fin k.val}
    (hg : cs[i].gate k = .imp a b) :
    HasSubclause ls [wireLit (cs := cs) ⟨i, k⟩, wireLit (childAddr i a)] ∧
      HasSubclause ls [wireLit (cs := cs) ⟨i, k⟩, (wireLit (childAddr i b)).negate] ∧
      HasSubclause ls [(wireLit (cs := cs) ⟨i, k⟩).negate,
        (wireLit (childAddr i a)).negate, wireLit (childAddr i b)] := by
  have hdw : gateExtDef? (cs := cs) ⟨i, k⟩ =
      some ⟨wireIdx (cs := cs) ⟨i, k⟩, wireLit (childAddr i a),
        (wireLit (childAddr i b)).negate⟩ := by
    simp only [gateExtDef?, hg, extDefOfGate]
  have hu : wireLit (cs := cs) ⟨i, k⟩ = (.inr (wireIdx (cs := cs) ⟨i, k⟩), false) := by
    simp only [wireLit, hg, litOfGate]
  obtain ⟨h1, h2, h3⟩ := h.extTriple ⟨i, k⟩ hdw
  rw [negate_negate] at h3
  rw [hu]
  exact ⟨h1, h2, h3⟩

end WireEncoding

/-! ### Phase 1: Pairwise equivalence clauses `[ū, v]` for equal-formula wires -/

section Phase1Equiv

variable {V : Type*} [DecidableEq V]

private theorem resGrows_equiv_disj {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))}
    (h : ψ.IsProof ls) {u v a₁ a₂ b₁ b₂ : Literal (V ⊕ ℕ)}
    (heqa : EquivAvail ls a₁ a₂) (heqb : EquivAvail ls b₁ b₂)
    (hu3 : HasSubclause ls [u.negate, a₁, b₁])
    (hv1 : HasSubclause ls [v, a₂.negate]) (hv2 : HasSubclause ls [v, b₂.negate]) :
    ∃ ls', ResGrows ψ ls ls' 4 ∧ EquivAvail ls' u v := by
  have h1 := ((ResDer.of_sub h hu3).rw heqa (S := [u.negate, b₁])).rw heqb (S := [u.negate, a₂])
  have h2 := (h1.cut (ResDer.of_sub h hv1) (a := a₂) (S := [u.negate, v, b₂])).cut
    (ResDer.of_sub h hv2) (a := b₂) (S := [u.negate, v])
  obtain ⟨ls', g', hs'⟩ := (h2.mono_n (n := 4) (by omega)).toGrows
  exact ⟨ls', g', Or.inr hs'⟩

private theorem resGrows_equiv_pair {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls) (u v : WireAddr cs)
    (hform : wireFormulaOf u = wireFormulaOf v)
    (hprev : ∀ u' v' : WireAddr cs, wireFormulaOf u' = wireFormulaOf v' →
      (wireFormulaOf u').size < (wireFormulaOf u).size →
      EquivAvail ls (wireLit u') (wireLit v')) :
    ∃ ls', ResGrows ψ ls ls' 4 ∧ EquivAvail ls' (wireLit u) (wireLit v) := by
  rcases u with ⟨i₁, k₁⟩
  rcases v with ⟨i₂, k₂⟩
  have hleaf (hleafEq : wireLit (cs := cs) ⟨i₁, k₁⟩ = wireLit ⟨i₂, k₂⟩) :
      ∃ ls', ResGrows ψ ls ls' 4 ∧ EquivAvail ls' (wireLit ⟨i₁, k₁⟩) (wireLit ⟨i₂, k₂⟩) :=
    ⟨ls, (ResGrows.refl h).mono (Nat.zero_le 4), Or.inl hleafEq⟩
  have hsub {a₁ b₁ : Fin k₁.val} {a₂ b₂ : Fin k₂.val}
      (hsa : (wireFormulaOf (childAddr i₁ a₁)).size < (wireFormulaOf ⟨i₁, k₁⟩).size)
      (hsb : (wireFormulaOf (childAddr i₁ b₁)).size < (wireFormulaOf ⟨i₁, k₁⟩).size)
      (ha : wireFormulaOf (childAddr i₂ a₂) = wireFormulaOf (childAddr i₁ a₁))
      (hb : wireFormulaOf (childAddr i₂ b₂) = wireFormulaOf (childAddr i₁ b₁)) :
      EquivAvail ls (wireLit (childAddr i₁ a₁)) (wireLit (childAddr i₂ a₂)) ∧
      EquivAvail ls (wireLit (childAddr i₂ a₂)) (wireLit (childAddr i₁ a₁)) ∧
      EquivAvail ls (wireLit (childAddr i₁ b₁)) (wireLit (childAddr i₂ b₂)) :=
    ⟨hprev _ _ ha.symm hsa, hprev _ _ ha (ha.symm ▸ hsa), hprev _ _ hb.symm hsb⟩
  have hdef := CF.PropCircuit.wireFormula.eq_def cs[i₁] k₁
  cases hg₁ : cs[i₁].gate k₁ with
  | falsum =>
    have hf₁ : wireFormulaOf ⟨i₁, k₁⟩ = ⊥ := by simpa only [wireFormulaOf, hg₁] using hdef
    have hg₂ := wireFormula_eq_bot (hform.symm.trans hf₁)
    exact hleaf (by simp only [wireLit, hg₁, hg₂, litOfGate])
  | atom x =>
    have hf₁ : wireFormulaOf ⟨i₁, k₁⟩ = .atom x := by simpa only [wireFormulaOf, hg₁] using hdef
    have hg₂ := wireFormula_eq_atom (hform.symm.trans hf₁)
    exact hleaf (by simp only [wireLit, hg₁, hg₂, litOfGate])
  | and a₁ b₁ =>
    have hf₁ : wireFormulaOf ⟨i₁, k₁⟩ =
        .and (wireFormulaOf (childAddr i₁ a₁)) (wireFormulaOf (childAddr i₁ b₁)) := by
      simpa only [wireFormulaOf, hg₁] using hdef
    obtain ⟨a₂, b₂, hg₂, ha₂, hb₂⟩ := wireFormula_eq_and (hform.symm.trans hf₁)
    obtain ⟨heqa, -, heqb⟩ := hsub (hf₁ ▸ Nat.lt_succ_of_le (Nat.le_add_right _ _))
      (hf₁ ▸ Nat.lt_succ_of_le (Nat.le_add_left _ _)) ha₂ hb₂
    obtain ⟨hu1, hu2, -⟩ := hg.andClauses hg₁
    obtain ⟨-, -, hv3⟩ := hg.andClauses hg₂
    obtain ⟨ls', g', heq'⟩ := resGrows_equiv_disj
      (u := (wireLit (cs := cs) ⟨i₂, k₂⟩).negate) (v := (wireLit (cs := cs) ⟨i₁, k₁⟩).negate) h
      heqa.negate heqb.negate (by simpa only [negate_negate] using hv3)
      (by simpa only [negate_negate] using hu1) (by simpa only [negate_negate] using hu2)
    exact ⟨ls', g', by simpa only [negate_negate] using heq'.negate⟩
  | or a₁ b₁ =>
    have hf₁ : wireFormulaOf ⟨i₁, k₁⟩ =
        .or (wireFormulaOf (childAddr i₁ a₁)) (wireFormulaOf (childAddr i₁ b₁)) := by
      simpa only [wireFormulaOf, hg₁] using hdef
    obtain ⟨a₂, b₂, hg₂, ha₂, hb₂⟩ := wireFormula_eq_or (hform.symm.trans hf₁)
    obtain ⟨heqa, -, heqb⟩ := hsub (hf₁ ▸ Nat.lt_succ_of_le (Nat.le_add_right _ _))
      (hf₁ ▸ Nat.lt_succ_of_le (Nat.le_add_left _ _)) ha₂ hb₂
    exact resGrows_equiv_disj h heqa heqb (hg.orClauses hg₁).2.2
      (hg.orClauses hg₂).1 (hg.orClauses hg₂).2.1
  | imp a₁ b₁ =>
    have hf₁ : wireFormulaOf ⟨i₁, k₁⟩ =
        .imp (wireFormulaOf (childAddr i₁ a₁)) (wireFormulaOf (childAddr i₁ b₁)) := by
      simpa only [wireFormulaOf, hg₁] using hdef
    obtain ⟨a₂, b₂, hg₂, ha₂, hb₂⟩ := wireFormula_eq_imp (hform.symm.trans hf₁)
    obtain ⟨-, heqa', heqb⟩ := hsub (hf₁ ▸ Nat.lt_succ_of_le (Nat.le_add_right _ _))
      (hf₁ ▸ Nat.lt_succ_of_le (Nat.le_add_left _ _)) ha₂ hb₂
    exact resGrows_equiv_disj h heqa'.negate heqb (hg.impClauses hg₁).2.2
      (by simpa only [negate_negate] using (hg.impClauses hg₂).1) (hg.impClauses hg₂).2.1

private theorem resGrows_equiv_all {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls) :
    ∃ ls', ResGrows ψ ls ls' (4 * CF.dagSize cs ^ 2) ∧
      ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
        EquivAvail ls' (wireLit u) (wireLit v) := by
  let le : WireAddr cs × WireAddr cs → WireAddr cs × WireAddr cs → Bool :=
    fun p q => decide ((wireFormulaOf q.1).size ≤ (wireFormulaOf p.1).size)
  let allPairs : List (WireAddr cs × WireAddr cs) :=
    (allWires cs).flatMap fun u => (allWires cs).map fun v => (u, v)
  let ps := allPairs.mergeSort le
  have hmem_ps (u v : WireAddr cs) : (u, v) ∈ ps :=
    List.mem_mergeSort.2
      (List.mem_flatMap.2 ⟨u, mem_allWires u, List.mem_map.2 ⟨v, mem_allWires v, rfl⟩⟩)
  have hpw : ps.Pairwise (fun p q => (wireFormulaOf q.1).size ≤ (wireFormulaOf p.1).size) :=
    (List.pairwise_mergeSort (by grind) (by grind) allPairs).imp fun h => of_decide_eq_true h
  have hrun : ∀ (qs : List (WireAddr cs × WireAddr cs)),
      qs.Pairwise (fun p q => (wireFormulaOf q.1).size ≤ (wireFormulaOf p.1).size) →
      (∀ p ∈ qs, ∀ u' v' : WireAddr cs, (wireFormulaOf u').size < (wireFormulaOf p.1).size →
        (u', v') ∈ qs) →
      ∃ ls', ResGrows ψ ls ls' (4 * qs.length) ∧
        ∀ p ∈ qs, wireFormulaOf p.1 = wireFormulaOf p.2 →
          EquivAvail ls' (wireLit p.1) (wireLit p.2) := fun qs => by
    induction qs with
    | nil => exact fun _ _ => ⟨ls, ResGrows.refl h, by simp⟩
    | cons p qs ih =>
      intro hqpw hcl
      rw [List.pairwise_cons] at hqpw
      obtain ⟨ls1, g1, h1⟩ := ih hqpw.2 fun q hq u' v' hlt =>
        (List.mem_cons.1 (hcl q (List.mem_cons_of_mem _ hq) u' v' hlt)).resolve_left fun e => by
          have := hqpw.1 q hq
          grind
      by_cases hf : wireFormulaOf p.1 = wireFormulaOf p.2
      · obtain ⟨ls2, g2, h2⟩ := resGrows_equiv_pair g1.proof (hg.of_grows g1) p.1 p.2 hf
          fun u' v' huf hlt => h1 (u', v')
            ((List.mem_cons.1 (hcl p List.mem_cons_self u' v' hlt)).resolve_left fun e => by grind)
            huf
        refine ⟨ls2, (g1.trans g2).mono ?_,
          List.forall_mem_cons.2 ⟨fun _ => h2, fun q hq hqf => (h1 q hq hqf).of_grows g2⟩⟩
        simp only [List.length_cons]
        omega
      · refine ⟨ls1, g1.mono ?_, List.forall_mem_cons.2 ⟨fun h => absurd h hf, h1⟩⟩
        simp only [List.length_cons]
        omega
  obtain ⟨ls', g', h'⟩ := hrun ps hpw fun _ _ u' v' _ => hmem_ps u' v'
  have hlen : ps.length = CF.dagSize cs ^ 2 := by
    simp [ps, allPairs, length_allWires, sq]
  exact ⟨ls', hlen ▸ g', fun u v hf => h' (u, v) (hmem_ps u v) hf⟩

end Phase1Equiv

/-! ### Phase 2: Replaying hypotheses, the 9 Frege axioms, and modus ponens in `ER` -/

section Phase2Replay

variable {V : Type*} [DecidableEq V]

private theorem resGrows_hyp_imps {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {i : Fin cs.length} (Δ : List (Literal V)) :
    ∀ {k : Fin (cs[i].lastIdx + 1)} {S : List (Literal (V ⊕ ℕ))} {ls : List (Clause (V ⊕ ℕ))},
      ψ.IsProof ls → GateClausesAvail (cs := cs) ls →
      cs[i].wireFormula k = Frege.Formula.imps (Δ.map Literal.negFormula) ⊥ →
      HasSubclause ls (Δ.map (Prod.map Sum.inl id) ++ S) →
      ∃ ls', ResGrows ψ ls ls' (4 * Δ.length) ∧
        HasSubclause ls' (wireLit (cs := cs) ⟨i, k⟩ :: S) := by
  induction Δ with
  | nil =>
    intro k S ls h _ _ hS
    exact ⟨ls, ResGrows.refl h, hasSubclause_mono hS fun _ hl => List.mem_cons_of_mem _ hl⟩
  | cons l Δ ih =>
    intro k S ls h hg hk hS
    simp only [List.map_cons, Frege.Formula.imps_cons] at hk
    obtain ⟨a, b, hab, ha, hb⟩ := wireFormula_eq_imp hk
    let wa : WireAddr cs := childAddr i a
    let wb : WireAddr cs := childAddr i b
    let w : WireAddr cs := ⟨i, k⟩
    obtain ⟨hw1, hw2, -⟩ := hg.impClauses hab
    let sub {S} := ResDer.of_sub (ψ := ψ) h (S := S)
    have hstep : ResDer ψ ls 3 (Δ.map (Prod.map Sum.inl id) ++ (wireLit w :: S)) := by
      rcases l with ⟨v, pol⟩
      cases pol with
      | false =>
        have hwa : wireLit wa = (.inl v, true) := by
          simp only [wireLit, wa, wireFormula_eq_atom ha, litOfGate]
        exact ((sub (hwa ▸ hw1)).cut (sub hS) (a := (.inl v, true))
          (by grind only [List.mem_cons, List.mem_append, List.not_mem_nil])
          (fun _ hl => by
            simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hl ⊢
            tauto)).mono_n (by omega)
      | true =>
        obtain ⟨a1, a2, ha12, ha1, ha2⟩ := wireFormula_eq_imp ha
        let wa1 : WireAddr cs := childAddr i (k := wa.2) a1
        let wa2 : WireAddr cs := childAddr i (k := wa.2) a2
        have hlit1 : wireLit wa1 = (.inl v, true) := by
          simp only [wireLit, wa1, wireFormula_eq_atom ha1, litOfGate]
        have hlit2 : wireLit wa2 = (.inr 1, true) := by
          simp only [wireLit, wa2, wireFormula_eq_bot ha2, litOfGate]
        have ha3 : HasSubclause ls [(wireLit wa).negate, (.inl v, false), (.inr 1, true)] := by
          have h' : HasSubclause ls [(wireLit wa).negate, (wireLit wa1).negate, wireLit wa2] :=
            (hg.impClauses ha12).2.2
          rw [hlit1, hlit2] at h'
          exact h'
        have hneg := (sub hw1).cut ((sub ha3).cut (sub hg.botNeg) (a := (.inr 1, true))
          (S := [(wireLit wa).negate, (.inl v, false)]) (hs₂ := by grind))
          (a := wireLit wa) (S := [wireLit w, (.inl v, false)])
        exact ((sub hS).cut hneg (a := (.inl v, true))
          (fun _ hl => by
            simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hl ⊢
            tauto)
          (fun _ hl => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at hl ⊢
            rcases hl with rfl | rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inl rfl)).mono_n (by omega)
    obtain ⟨ls1, g1, h1⟩ := hstep.toGrows
    obtain ⟨ls2, g2, h2⟩ := ih g1.proof (hg.of_grows g1) hb h1
    obtain ⟨ls3, g3, h3⟩ := ((ResDer.of_sub g2.proof h2).cut
      (ResDer.of_sub g2.proof ((g1.trans g2).hasSubclause hw2))
      (a := wireLit wb) (S := wireLit w :: S) (by grind only [List.mem_cons])).toGrows
    refine ⟨ls3, ((g1.trans g2).trans g3).mono ?_, h3⟩
    simp only [List.length_cons]
    omega

/-! #### Individual axiom scheme derivations -/

private theorem resGrows_ax_k {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) {A B : Frege.Formula V}
    (hform : cs[i].toFormula = Frege.Formula.imp A (Frege.Formula.imp B A)) :
    ResDer ψ ls 18 [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  obtain ⟨a1, w1, hgw, ha1, hw1⟩ := wireFormula_eq_imp hform
  obtain ⟨_, a2, hgw1, -, ha2⟩ := wireFormula_eq_imp hw1
  obtain ⟨hwI1, hwI2, -⟩ := hg.impClauses hgw
  obtain ⟨-, hw1I2, -⟩ := hg.impClauses hgw1
  let sub {S} := ResDer.of_sub (ψ := ψ) h (S := S)
  let lw := wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩
  exact ((((sub hwI1).rw
      (heq (childAddr i a1) (childAddr i a2) (ha1.trans ha2.symm)) (S := [lw])).cut
      (sub hw1I2) (a := wireLit (childAddr i a2)) (S := [lw, wireLit (childAddr i w1)])).cut
      (sub hwI2) (a := wireLit (childAddr i w1)) (S := [lw])).mono_n (by omega)

private theorem resGrows_ax_s {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) {A B C : Frege.Formula V}
    (hform : cs[i].toFormula = Frege.Formula.imp (Frege.Formula.imp A (Frege.Formula.imp B C))
      (Frege.Formula.imp (Frege.Formula.imp A B) (Frege.Formula.imp A C))) :
    ResDer ψ ls 18 [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  obtain ⟨w1, w2, hgw, hw1, hw2⟩ := wireFormula_eq_imp hform
  obtain ⟨a1, w11, hgw1, ha1, hw11⟩ := wireFormula_eq_imp hw1
  obtain ⟨b1, c1, hgw11, hb1, hc1⟩ := wireFormula_eq_imp hw11
  obtain ⟨w21, w22, hgw2, hw21, hw22⟩ := wireFormula_eq_imp hw2
  obtain ⟨a2, b2, hgw21, ha2, hb2⟩ := wireFormula_eq_imp hw21
  obtain ⟨a3, c2, hgw22, ha3, hc2⟩ := wireFormula_eq_imp hw22
  obtain ⟨hwI1, hwI2, -⟩ := hg.impClauses hgw
  obtain ⟨-, -, hw1I3⟩ := hg.impClauses hgw1
  obtain ⟨-, -, hw11I3⟩ := hg.impClauses hgw11
  obtain ⟨hw2I1, hw2I2, -⟩ := hg.impClauses hgw2
  obtain ⟨-, -, hw21I3⟩ := hg.impClauses hgw21
  obtain ⟨hw22I1, hw22I2, -⟩ := hg.impClauses hgw22
  let sub {S} := ResDer.of_sub (ψ := ψ) h (S := S)
  let lw := wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩
  have h1 := (sub hw2I1).cut (sub hwI2) (a := wireLit (childAddr i w2))
    (S := [lw, wireLit (childAddr i w21)])
  have h2 := (sub hw2I2).cut (sub hwI2) (a := wireLit (childAddr i w2))
    (S := [lw, (wireLit (childAddr i w22)).negate])
  have h3 := (sub hw22I1).cut h2 (a := wireLit (childAddr i w22))
    (S := [lw, wireLit (childAddr i a3)])
  have h4 := (sub hw22I2).cut h2 (a := wireLit (childAddr i w22))
    (S := [lw, (wireLit (childAddr i c2)).negate])
  have h5 := h3.rw (heq (childAddr i a3) (childAddr i a2) (ha3.trans ha2.symm)) (S := [lw])
  have h6 := h3.rw (heq (childAddr i a3) (childAddr i a1) (ha3.trans ha1.symm)) (S := [lw])
  have h9 := (ResDer.impElim (S := [lw]) List.mem_cons_self h1 (sub hw21I3) h5).rw
    (heq (childAddr i b2) (childAddr i b1) (hb2.trans hb1.symm)) (S := [lw])
  have h11 := (ResDer.impElim (S := [lw]) List.mem_cons_self (sub hwI1) (sub hw1I3) h6).mono
    le_rfl (S' := [lw, wireLit (childAddr i w11)])
  have h14 := (ResDer.impElim (S := [lw]) List.mem_cons_self h11 (sub hw11I3) h9).rw
    (heq (childAddr i c1) (childAddr i c2) (hc1.trans hc2.symm)) (S := [lw])
  exact (h14.cut h4 (a := wireLit (childAddr i c2)) (S := [lw])).mono_n (by omega)

private theorem resGrows_ax_dne {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) {A : Frege.Formula V}
    (hform : cs[i].toFormula = Frege.Formula.imp (Proposition.neg (Proposition.neg A)) A) :
    ResDer ψ ls 18 [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  obtain ⟨w1, a2, hgw, hw1, ha2⟩ := wireFormula_eq_imp hform
  obtain ⟨w2, f1, hgw1, hw2, hf1⟩ := wireFormula_eq_imp hw1
  obtain ⟨a1, _, hgw2, ha1, -⟩ := wireFormula_eq_imp hw2
  have hlitf1 : wireLit (childAddr i f1) = (.inr 1, true) := by
    simp only [wireLit, wireFormula_eq_bot hf1, litOfGate]
  obtain ⟨hwI1, hwI2, -⟩ := hg.impClauses hgw
  obtain ⟨-, -, hw1I3⟩ := hg.impClauses hgw1
  obtain ⟨hw2I1, -, -⟩ := hg.impClauses hgw2
  let sub {S} := ResDer.of_sub (ψ := ψ) h (S := S)
  let lw := wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩
  have h1 := (sub (hlitf1 ▸ hw1I3)).cut (sub hg.botNeg) (a := (.inr 1, true))
    (S := [(wireLit (childAddr i w1)).negate, (wireLit (childAddr i w2)).negate]) (hs₂ := by grind)
  have h2 := (sub hwI1).cut h1 (a := wireLit (childAddr i w1))
    (S := [lw, (wireLit (childAddr i w2)).negate])
  have h3 := ((sub hw2I1).cut h2 (a := wireLit (childAddr i w2))
    (S := [lw, wireLit (childAddr i a1)])).rw
    (heq (childAddr i a1) (childAddr i a2) (ha1.trans ha2.symm)) (S := [lw])
  exact (h3.cut (sub hwI2) (a := wireLit (childAddr i a2)) (S := [lw])).mono_n (by omega)

private theorem resGrows_ax_andElim {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) {A B X : Frege.Formula V}
    (hform : cs[i].toFormula = Frege.Formula.imp (.and A B) X) (hX : X = A ∨ X = B) :
    ResDer ψ ls 18 [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  obtain ⟨w1, x2, hgw, hw1, hx2⟩ := wireFormula_eq_imp hform
  obtain ⟨a1, b1, hgw1, ha1, hb1⟩ := wireFormula_eq_and hw1
  obtain ⟨hwI1, hwI2, -⟩ := hg.impClauses hgw
  obtain ⟨hw1A1, hw1A2, -⟩ := hg.andClauses hgw1
  let sub {S} := ResDer.of_sub (ψ := ψ) h (S := S)
  let lw := wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩
  have hgo {r : WireAddr cs} (hpr : HasSubclause ls [(wireLit (childAddr i w1)).negate, wireLit r])
      (hr : wireFormulaOf r = wireFormulaOf (childAddr i x2)) : ResDer ψ ls 18 [lw] :=
    ((((sub hwI1).cut (sub hpr) (a := wireLit (childAddr i w1)) (S := [lw, wireLit r])).rw
        (heq r (childAddr i x2) hr) (S := [lw])).cut (sub hwI2)
        (a := wireLit (childAddr i x2)) (S := [lw])).mono_n (by omega)
  rcases hX with rfl | rfl
  · exact hgo hw1A1 (ha1.trans hx2.symm)
  · exact hgo hw1A2 (hb1.trans hx2.symm)

private theorem resGrows_ax_andIntro {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) {A B : Frege.Formula V}
    (hform : cs[i].toFormula = Frege.Formula.imp A (Frege.Formula.imp B (.and A B))) :
    ResDer ψ ls 18 [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  obtain ⟨a1, w1, hgw, ha1, hw1⟩ := wireFormula_eq_imp hform
  obtain ⟨b1, w2, hgw1, hb1, hw2⟩ := wireFormula_eq_imp hw1
  obtain ⟨a2, b2, hgw2, ha2, hb2⟩ := wireFormula_eq_and hw2
  obtain ⟨hwI1, hwI2, -⟩ := hg.impClauses hgw
  obtain ⟨hw1I1, hw1I2, -⟩ := hg.impClauses hgw1
  obtain ⟨-, -, hw2A3⟩ := hg.andClauses hgw2
  let sub {S} := ResDer.of_sub (ψ := ψ) h (S := S)
  let lw := wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩
  have h1 := ((sub hw1I1).cut (sub hwI2) (a := wireLit (childAddr i w1))
    (S := [lw, wireLit (childAddr i b1)])).rw
    (heq (childAddr i b1) (childAddr i b2) (hb1.trans hb2.symm)) (S := [lw])
  have h2 := (sub hw1I2).cut (sub hwI2) (a := wireLit (childAddr i w1))
    (S := [lw, (wireLit (childAddr i w2)).negate])
  have h3 := (sub hwI1).rw (heq (childAddr i a1) (childAddr i a2) (ha1.trans ha2.symm)) (S := [lw])
  have h5 := (sub hw2A3).cut h2 (a := wireLit (childAddr i w2))
    (S := [lw, (wireLit (childAddr i a2)).negate, (wireLit (childAddr i b2)).negate])
  exact (h1.cut (h3.cut h5 (a := wireLit (childAddr i a2))
      (S := [lw, (wireLit (childAddr i b2)).negate]))
    (a := wireLit (childAddr i b2)) (S := [lw])).mono_n (by omega)

private theorem resGrows_ax_orIntro {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) {A B X : Frege.Formula V}
    (hform : cs[i].toFormula = Frege.Formula.imp X (.or A B)) (hX : X = A ∨ X = B) :
    ResDer ψ ls 18 [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  obtain ⟨x1, w1, hgw, hx1, hw1⟩ := wireFormula_eq_imp hform
  obtain ⟨a2, b2, hgw1, ha2, hb2⟩ := wireFormula_eq_or hw1
  obtain ⟨hwI1, hwI2, -⟩ := hg.impClauses hgw
  obtain ⟨hw1O1, hw1O2, -⟩ := hg.orClauses hgw1
  let sub {S} := ResDer.of_sub (ψ := ψ) h (S := S)
  let lw := wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩
  have hgo {r : WireAddr cs} (hpr : HasSubclause ls [wireLit (childAddr i w1), (wireLit r).negate])
      (hr : wireFormulaOf (childAddr i x1) = wireFormulaOf r) : ResDer ψ ls 18 [lw] :=
    ((((sub hpr).cut (sub hwI2) (a := wireLit (childAddr i w1)) (S := [lw, (wireLit r).negate])).rw
        (heq (childAddr i x1) r hr).negate (S := [lw])).cut (sub hwI1)
        (a := (wireLit (childAddr i x1)).negate) (S := [lw])
        (hs₂ := by grind only [List.mem_cons, List.not_mem_nil, negate_negate])).mono_n (by omega)
  rcases hX with rfl | rfl
  · exact hgo hw1O1 (hx1.trans ha2.symm)
  · exact hgo hw1O2 (hx1.trans hb2.symm)

private theorem resGrows_ax_orElim {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) {A B C : Frege.Formula V}
    (hform : cs[i].toFormula = Frege.Formula.imp (Frege.Formula.imp A C)
      (Frege.Formula.imp (Frege.Formula.imp B C) (Frege.Formula.imp (.or A B) C))) :
    ResDer ψ ls 18 [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  obtain ⟨w1, w2, hgw, hw1, hw2⟩ := wireFormula_eq_imp hform
  obtain ⟨a1, c1, hgw1, ha1, hc1⟩ := wireFormula_eq_imp hw1
  obtain ⟨w21, w22, hgw2, hw21, hw22⟩ := wireFormula_eq_imp hw2
  obtain ⟨b1, c2, hgw21, hb1, hc2⟩ := wireFormula_eq_imp hw21
  obtain ⟨w3, c3, hgw22, hw3, hc3⟩ := wireFormula_eq_imp hw22
  obtain ⟨a2, b2, hgw3, ha2, hb2⟩ := wireFormula_eq_or hw3
  obtain ⟨hwI1, hwI2, -⟩ := hg.impClauses hgw
  obtain ⟨-, -, hw1I3⟩ := hg.impClauses hgw1
  obtain ⟨hw2I1, hw2I2, -⟩ := hg.impClauses hgw2
  obtain ⟨-, -, hw21I3⟩ := hg.impClauses hgw21
  obtain ⟨hw22I1, hw22I2, -⟩ := hg.impClauses hgw22
  obtain ⟨-, -, hw3O3⟩ := hg.orClauses hgw3
  let sub {S} := ResDer.of_sub (ψ := ψ) h (S := S)
  let lw := wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩
  have h1 := (sub hw2I1).cut (sub hwI2) (a := wireLit (childAddr i w2))
    (S := [lw, wireLit (childAddr i w21)])
  have h2 := (sub hw2I2).cut (sub hwI2) (a := wireLit (childAddr i w2))
    (S := [lw, (wireLit (childAddr i w22)).negate])
  have h3 := (sub hw22I1).cut h2 (a := wireLit (childAddr i w22))
    (S := [lw, wireLit (childAddr i w3)])
  have h4 := (sub hw22I2).cut h2 (a := wireLit (childAddr i w22))
    (S := [lw, (wireLit (childAddr i c3)).negate])
  have h7 := (((h3.cut (sub hw3O3) (a := wireLit (childAddr i w3))
      (S := [lw, wireLit (childAddr i a2), wireLit (childAddr i b2)])).rw
      (heq (childAddr i a2) (childAddr i a1) (ha2.trans ha1.symm))
      (S := [lw, wireLit (childAddr i b2)])).rw
      (heq (childAddr i b2) (childAddr i b1) (hb2.trans hb1.symm))
      (S := [lw, wireLit (childAddr i a1)])).mono le_rfl
      (S' := [wireLit (childAddr i a1), lw, wireLit (childAddr i b1)])
  have h10 := (ResDer.impElim (S := [lw, wireLit (childAddr i b1)]) List.mem_cons_self
    (sub hwI1) (sub hw1I3) h7).rw (heq (childAddr i c1) (childAddr i c3) (hc1.trans hc3.symm))
    (S := [lw, wireLit (childAddr i b1)])
  have h11 := (h10.cut h4 (a := wireLit (childAddr i c3))
    (S := [lw, wireLit (childAddr i b1)])).mono le_rfl (S' := [wireLit (childAddr i b1), lw])
  have h14 := (ResDer.impElim (S := [lw]) List.mem_cons_self h1 (sub hw21I3) h11).rw
    (heq (childAddr i c2) (childAddr i c3) (hc2.trans hc3.symm)) (S := [lw])
  exact (h14.cut h4 (a := wireLit (childAddr i c3)) (S := [lw])).mono_n (by omega)

private theorem resGrows_axiom {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls)
    (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    (i : Fin cs.length) (hax : Frege.IsAxiom cs[i].toFormula) :
    ResDer ψ ls 18 [wireLit (cs := cs) ⟨i, Fin.last cs[i].lastIdx⟩] := by
  generalize hform : cs[i].toFormula = F at hax
  cases hax with
  | k _ _ => exact resGrows_ax_k h hg heq i hform
  | s _ _ _ => exact resGrows_ax_s h hg heq i hform
  | dne _ => exact resGrows_ax_dne h hg heq i hform
  | andElimL _ _ => exact resGrows_ax_andElim h hg heq i hform (Or.inl rfl)
  | andElimR _ _ => exact resGrows_ax_andElim h hg heq i hform (Or.inr rfl)
  | andIntro _ _ => exact resGrows_ax_andIntro h hg heq i hform
  | orIntroL _ _ => exact resGrows_ax_orIntro h hg heq i hform (Or.inl rfl)
  | orIntroR _ _ => exact resGrows_ax_orIntro h hg heq i hform (Or.inr rfl)
  | orElim _ _ _ => exact resGrows_ax_orElim h hg heq i hform

/-! #### Replaying a `CF` derivation line by line -/

private theorem resGrows_replay_cf {φ : CNF V} {cs : List (CF.PropCircuit V)}
    {ψ : CNF (V ⊕ ℕ)} (hφ : ∀ c ∈ φ, c.relabel Sum.inl ∈ ψ)
    {ls : List (Clause (V ⊕ ℕ))} (h : ψ.IsProof ls) (hg : GateClausesAvail (cs := cs) ls)
    (heq : ∀ u v : WireAddr cs, wireFormulaOf u = wireFormulaOf v →
      EquivAvail ls (wireLit u) (wireLit v))
    {cs0 : List (CF.PropCircuit V)} (hcs0 : CF.IsProof (φ.map Clause.toFormula) cs0)
    (idxOf : Fin cs0.length → Fin cs.length) (hidx : ∀ j : Fin cs0.length, cs[idxOf j] = cs0[j]) :
    ∃ ls', ResGrows ψ ls ls' (18 * CF.dagSize cs0) ∧
      ∀ j : Fin cs0.length, HasSubclause ls' [wireLit (cs := cs) ⟨idxOf j, Fin.last _⟩] := by
  induction hcs0 with
  | nil => exact ⟨ls, ResGrows.refl h, fun j => j.elim0⟩
  | @hyp cs1 C _ hC ih =>
    obtain ⟨ls1, g1, h1⟩ := ih (fun j => idxOf j.succ) (fun j => hidx j.succ)
    let j0 : Fin cs.length := idxOf ⟨0, Nat.succ_pos _⟩
    have hj0 : cs[j0] = C := hidx ⟨0, Nat.succ_pos _⟩
    obtain ⟨c, hc, hcf⟩ := List.mem_map.1 hC
    have hcf' : cs[j0].toFormula = Frege.Formula.imps (c.dedup.map Literal.negFormula) ⊥ :=
      hj0 ▸ hcf.symm
    have g2 : ResGrows ψ ls1 (c.relabel Sum.inl :: ls1) 1 :=
      LineProof.Grows.hyp g1.lineProof (hφ c hc)
    have hS : HasSubclause (c.relabel Sum.inl :: ls1) (c.dedup.map (Prod.map Sum.inl id) ++ []) :=
      ⟨c.relabel Sum.inl, List.mem_cons_self, fun _ hl => by
        obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
        exact List.append_nil _ ▸ List.mem_map.2 ⟨l0, List.mem_dedup.2 hl0, rfl⟩⟩
    obtain ⟨ls3, g3, h3⟩ := resGrows_hyp_imps (cs := cs) (i := j0) c.dedup g2.proof
      (hg.of_grows (g1.trans g2)) hcf' hS
    have hlen : ∀ (Δ : List (Literal V)) (k : Fin (cs[j0].lastIdx + 1)),
        cs[j0].wireFormula k = Frege.Formula.imps (Δ.map Literal.negFormula) ⊥ →
          Δ.length ≤ k.val := fun Δ => by
      induction Δ with
      | nil => exact fun _ _ => Nat.zero_le _
      | cons _ Δ ihΔ =>
        intro k hk
        obtain ⟨_, b, -, -, hb⟩ := wireFormula_eq_imp (by simpa [Frege.Formula.imps_cons] using hk)
        exact Nat.succ_le_of_lt
          (Nat.lt_of_le_of_lt (ihΔ ⟨b.val, Nat.lt_trans b.isLt k.isLt⟩ hb) b.isLt)
    have := hlen c.dedup (Fin.last cs[j0].lastIdx) hcf'
    have := congrArg CF.PropCircuit.lastIdx hj0
    refine ⟨ls3, ((g1.trans g2).trans g3).mono ?_,
      Fin.cases h3 fun j => (g2.trans g3).hasSubclause (h1 j)⟩
    simp only [CF.dagSize, List.map_cons, List.sum_cons, CF.PropCircuit.gateCount]
    omega
  | @ax _ C _ hax ih =>
    obtain ⟨ls1, g1, h1⟩ := ih (fun j => idxOf j.succ) (fun j => hidx j.succ)
    obtain ⟨ls2, g2, h2⟩ := (resGrows_axiom g1.proof (hg.of_grows g1)
      (fun u v hf => (heq u v hf).of_grows g1) (idxOf ⟨0, Nat.succ_pos _⟩)
      (hidx ⟨0, Nat.succ_pos _⟩ ▸ hax)).toGrows
    refine ⟨ls2, (g1.trans g2).mono ?_, Fin.cases h2 fun j => g2.hasSubclause (h1 j)⟩
    simp only [CF.dagSize, List.map_cons, List.sum_cons, CF.PropCircuit.gateCount]
    omega
  | @mp cs1 A B C _ hA hB himp ih =>
    obtain ⟨ls1, g1, h1⟩ := ih (fun j => idxOf j.succ) (fun j => hidx j.succ)
    let j0 : Fin cs.length := idxOf ⟨0, Nat.succ_pos _⟩
    obtain ⟨mA, hmA, hAeq⟩ := List.mem_iff_getElem.1 hA
    obtain ⟨mB, hmB, hBeq⟩ := List.mem_iff_getElem.1 hB
    let jA : Fin cs.length := idxOf (⟨mA, hmA⟩ : Fin cs1.length).succ
    let jB : Fin cs.length := idxOf (⟨mB, hmB⟩ : Fin cs1.length).succ
    have himp' : cs[jB].toFormula = Frege.Formula.imp cs[jA].toFormula cs[j0].toFormula := by
      rw [(hidx (⟨mB, hmB⟩ : Fin cs1.length).succ).trans hBeq,
        (hidx (⟨mA, hmA⟩ : Fin cs1.length).succ).trans hAeq, hidx ⟨0, Nat.succ_pos _⟩, himp]
      rfl
    obtain ⟨a, b, hgb, ha, hb⟩ := wireFormula_eq_imp himp'
    let sub {S} := ResDer.of_sub (ψ := ψ) g1.proof (S := S)
    obtain ⟨ls2, g2, h2⟩ := ((((sub (h1 ⟨mA, hmA⟩)).rw
        ((heq ⟨jA, Fin.last _⟩ (childAddr jB a) ha.symm).of_grows g1) (S := [])).cut
        ((sub (h1 ⟨mB, hmB⟩)).cut (sub ((hg.of_grows g1).impClauses hgb).2.2)
          (a := wireLit (cs := cs) ⟨jB, Fin.last _⟩)
          (S := [(wireLit (childAddr jB a)).negate, wireLit (childAddr jB b)]))
        (a := wireLit (childAddr jB a)) (S := [wireLit (childAddr jB b)])).rw
        ((heq (childAddr jB b) ⟨j0, Fin.last _⟩ hb).of_grows g1) (S := [])).toGrows
    refine ⟨ls2, (g1.trans g2).mono ?_, Fin.cases h2 fun j => g2.hasSubclause (h1 j)⟩
    simp only [CF.dagSize, List.map_cons, List.sum_cons, CF.PropCircuit.gateCount]
    omega

end Phase2Replay

/-- **Tseitin (1968) / Jeřábek (2004) Quadratic Simulation `CF → ER`.** -/
theorem CF.RefutableInSize.toER {V : Type*} [DecidableEq V] {φ : CNF V} {s : ℕ}
    (h : CF.RefutableInSize (φ.map Clause.toFormula) s) :
    ER.RefutableInSize φ (100 * (s + 1) ^ 2) := by
  obtain ⟨cs, hcs, ⟨Cbot, hCbotm, hCbotf⟩, hsz⟩ := h
  let ds := csExtDefs cs
  let ψ : CNF (V ⊕ ℕ) := φ.relabel Sum.inl ++ ds.flatMap ER.ExtDef.clauses
  obtain ⟨ls0, (g0 : ResGrows ψ [] ls0 _), hmem0⟩ := LineProof.Grows.collect
    (R := CNF.resolutionRules (V ⊕ ℕ)) (Γ := {c | c ∈ ψ}) .nil (xs := ds.flatMap ER.ExtDef.clauses)
    fun _ hc => Or.inl (List.mem_append_right _ hc)
  have hbot_mem : botExtDef V ∈ ds := botExtDef_mem_csExtDefs cs
  have hbot1 : [(.inr 1, false), (.inr 0, true)] ∈ ls0 :=
    hmem0 _ (List.mem_flatMap.2 ⟨botExtDef V, hbot_mem, by simp [ER.ExtDef.clauses, botExtDef]⟩)
  have hbot2 : [(.inr 1, false), (.inr 0, false)] ∈ ls0 :=
    hmem0 _ (List.mem_flatMap.2 ⟨botExtDef V, hbot_mem, by simp [ER.ExtDef.clauses, botExtDef]⟩)
  obtain ⟨ls1, g1, hbotNeg⟩ := ((ResDer.of_sub g0.proof (hasSubclause_of_mem hbot1)).cut
    (ResDer.of_sub g0.proof (hasSubclause_of_mem hbot2)) (a := (.inr 0, true))
    (S := [(.inr 1, false)]) (by grind) (by grind)).toGrows
  have hg1 : GateClausesAvail (cs := cs) ls1 :=
    ⟨hbotNeg, fun d hd c hc => g1.subset (hmem0 c (List.mem_flatMap.2 ⟨d, hd, hc⟩))⟩
  obtain ⟨ls2, g2, heq2⟩ := resGrows_equiv_all g1.proof hg1
  obtain ⟨ls3, g3, h3⟩ := resGrows_replay_cf (cs := cs) (φ := φ)
    (fun _ hc => List.mem_append_left _ (List.mem_map_of_mem hc))
    g2.proof (hg1.of_grows g2) heq2 hcs id fun _ => rfl
  obtain ⟨mB, hmB, hBeq⟩ := List.mem_iff_getElem.1 hCbotm
  let jB : Fin cs.length := ⟨mB, hmB⟩
  have hbot_lit : wireLit (cs := cs) ⟨jB, Fin.last cs[jB].lastIdx⟩ = (.inr 1, true) := by
    have hgate : cs[jB].gate (Fin.last cs[jB].lastIdx) = .falsum :=
      wireFormula_eq_bot (show cs[jB].toFormula = ⊥ from hBeq ▸ hCbotf)
    simp only [wireLit, hgate, litOfGate]
  obtain ⟨ls4, g4, hnilSub⟩ := ((ResDer.of_sub g3.proof (hbot_lit ▸ h3 jB)).cut
    (ResDer.of_sub g3.proof ((g2.trans g3).hasSubclause hbotNeg))
    (a := (.inr 1, true)) (S := []) (by grind) (by grind)).toGrows
  have hgall := (((g0.trans g1).trans g2).trans g3).trans g4
  have hlen_ext : (ds.flatMap ER.ExtDef.clauses).length = 3 * ds.length := by
    simp [List.length_flatMap, ER.ExtDef.clauses, List.sum_replicate, Nat.mul_comm]
  have hds_le : ds.length ≤ s + 1 := (length_csExtDefs_le cs).trans (Nat.add_le_add_right hsz 1)
  have hls4_le := hgall.length_of_nil
  exact ⟨ds, ls4, validExtSeq_csExtDefs cs, hgall.proof,
    nil_mem_of_hasSubclause_nil hnilSub, by nlinarith⟩

end Cslib.Logic.PL
