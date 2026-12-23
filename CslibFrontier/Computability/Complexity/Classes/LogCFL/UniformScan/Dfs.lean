/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan.Defs

/-!
# Depth-First Proof-Tree Verification Correctness for `UniformScan`

Proves the continuation-passing correctness and halting-time specification for the pushdown DFS
subroutine of `scanMachine`: pushing and popping bit-encoded right-child gate indices, branching
over binary OR-child guesses, and summing continuation counts over every `ProofTree` rooted at a
given gate.

## Main definitions

* `Cslib.Complexity.LogCFL.UniformScan.dfsTime`: per-layer upper bound on DFS step count.

## Main results

* `Cslib.Complexity.LogCFL.UniformScan.dfsTime_mono`: monotonicity of `dfsTime bits` in layer.
* `Cslib.Complexity.LogCFL.UniformScan.dfsTime_le`: exponential-in-layer bound
  `dfsTime bits L ≤ 2 ^ (L + 1) * (2 * bits + 10)`.
* `Cslib.Complexity.LogCFL.UniformScan.dfs_lift`: continuation-passing DFS theorem showing that
  starting at gate `cur` of layer `L` halts within `dfsTime gateBits L + T_k` steps and sums the
  leaf-continuation count over every proof tree `t : ProofTree circuitW cur` weighted by `weightW`.

## Implementation notes

The proof of `dfs_lift` proceeds by strong induction on the circuit layer `L`, decomposing
`ProofTree C cur` at each internal gate kind via explicit equivalences (`proofTreeAndUnaryEquiv`,
`proofTreeAndBinaryEquiv`, `proofTreeOrEquiv`) so the branch-count sum aligns directly with
`Equiv.sum_comp`.

## References

* [K. Reinhardt, E. Allender, *Making Nondeterminism Unambiguous*, SIAM J. Comput. 29(4),
  Theorem 4.1][ReinhardtAllender2000]
-/

public section

namespace Cslib.Complexity.LogCFL.UniformScan

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.Complexity.LogCFL.BalancedEncoding
open _root_.Turing _root_.Turing.AuxPDA

section DfsProofs

attribute [local instance low] Classical.propDecidable

/-! ### `ProofTree` decomposition equivalences -/

section ProofTreeEquivs

variable {G : Type*} {C : LayeredSemiUnboundedCircuit G} {cur : G}

private def proofTreeAndUnaryEquiv {c : G} (hk : C.kind cur = .and (.unary c)) :
    ProofTree C c ≃ ProofTree C cur where
  toFun := ProofTree.andUnary hk
  invFun
    | @ProofTree.andUnary _ _ _ _ h sub =>
        (AndInputs.unary.inj (GateKind.and.inj (h.symm.trans hk))) ▸ sub
    | .leaf h | .andBinary h _ _ | .orChoice h _ _ => by cases hk.symm.trans h
  left_inv _ := rfl
  right_inv
    | @ProofTree.andUnary _ _ _ _ h _ => by
        cases hk.symm.trans h
        rfl
    | .leaf h | .andBinary h _ _ | .orChoice h _ _ => by cases hk.symm.trans h

private def proofTreeAndBinaryEquiv {l r : G} (hk : C.kind cur = .and (.binary l r)) :
    ProofTree C l × ProofTree C r ≃ ProofTree C cur where
  toFun p := ProofTree.andBinary hk p.1 p.2
  invFun
    | @ProofTree.andBinary _ _ _ _ _ h tl tr => by
        cases h.symm.trans hk
        exact (tl, tr)
    | .leaf h | .andUnary h _ | .orChoice h _ _ => by cases hk.symm.trans h
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv
    | @ProofTree.andBinary _ _ _ _ _ h _ _ => by
        cases hk.symm.trans h
        rfl
    | .leaf h | .andUnary h _ | .orChoice h _ _ => by cases hk.symm.trans h

private def proofTreeOrEquiv (hk : C.kind cur = .or) :
    (Σ c : {c : G // C.orChild cur c}, ProofTree C c.val) ≃ ProofTree C cur where
  toFun p := ProofTree.orChoice hk p.1.property p.2
  invFun
    | .orChoice (c := c) _ hch sub => ⟨⟨c, hch⟩, sub⟩
    | .leaf h | .andUnary h _ | .andBinary h _ _ => by cases hk.symm.trans h
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv
    | .orChoice _ _ _ => rfl
    | .leaf h | .andUnary h _ | .andBinary h _ _ => by cases hk.symm.trans h

end ProofTreeEquivs

/-! ### Stack push, stack pop, and OR-child guess lifting -/

variable {k : ℕ} {StackSym State : Type} [Fintype StackSym] [Fintype State]

section PrivateDfsLift

variable {M : AuxPDA k Bool StackSym State} {cSpace At Dt : ℕ} {targetAccept : Bool} {w : List Bool}

private theorem pushNat_lift (r : ℕ) (st : ScanState) (stk : List BitStackSym) {t K : ℕ}
    (hph : st.phase = .dfsPushDelim ∨ st.phase = .dfsPushBit) (hval : st.dfs.pushVal = r)
    (hcont : ∀ pv pb,
      RunsTo (scanMachine M cSpace targetAccept) w t
        { st with phase := .dfsStep, dfs := { st.dfs with pushVal := pv, pushBit := pb } }
        ((bitsOfNat r).map some ++ stk) K) :
    RunsTo (scanMachine M cSpace targetAccept) w (Nat.size r + 1 + t) st stk K := by
  induction r using Nat.strong_induction_on generalizing st stk with
  | ind r ih =>
    cases r with
    | zero =>
      exact RunsTo.scanStep (st' := { st with phase := .dfsStep }) (stk' := stk)
        (by rcases hph with h | h <;> simp [scanNextPhase, h, hval])
        (by simpa [bitsOfNat] using hcont st.dfs.pushVal st.dfs.pushBit)
    | succ m =>
      have hsz := Nat.size_div_two_add_one (Nat.succ_ne_zero m)
      exact RunsTo.scanStep (st' := { st with
          phase := .dfsPushBit
          dfs := { st.dfs with pushBit := decide ((m + 1) % 2 = 1), pushVal := (m + 1) / 2 } })
        (by rcases hph with h | h <;> simp [scanNextPhase, h, hval])
        (ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide)) _ _ (Or.inr rfl) rfl
          fun pv pb => by
            rw [bitsOfNat_map_some_div_two (Nat.succ_ne_zero m) stk]
            exact hcont pv pb) (hle := by grind)

private theorem popBits_lift (bs : List Bool) (st : ScanState) (stk : List BitStackSym) {t K : ℕ}
    (hph : st.phase = .dfsPopBit)
    (hcont : ∀ pa,
      RunsTo (scanMachine M cSpace targetAccept) w t
        { st with phase := .dfsStep, dfs := { st.dfs with
            dfsCur := bs.foldl (fun a b => 2 * a + b.toNat) st.dfs.popAcc, popAcc := pa } }
        stk K) :
    RunsTo (scanMachine M cSpace targetAccept) w (bs.length + 2 + t) st
      (bs.map some ++ (none :: stk)) K := by
  induction bs generalizing st with
  | nil =>
    simp only [List.map_nil, List.nil_append]
    exact RunsTo.scanStep
      (st' := { st with phase := .dfsPopDone, dfs := { st.dfs with dfsCur := st.dfs.popAcc } })
      (by simp [scanNextPhase, hph])
      (RunsTo.scanStep
        (st' := { st with phase := .dfsStep, dfs := { st.dfs with dfsCur := st.dfs.popAcc } })
        (by simp [scanNextPhase]) (by simpa using hcont st.dfs.popAcc))
  | cons b bs ih =>
    exact RunsTo.scanStep (st' := { st with
        phase := .dfsPopBit, dfs := { st.dfs with popAcc := 2 * st.dfs.popAcc + b.toNat } })
      (by simp [scanNextPhase, hph])
      (ih _ rfl fun pa => by simpa [List.foldl_cons] using hcont pa) (hle := by grind)

private theorem popNat_from_leaf_lift (r : ℕ) (st : ScanState) (stk : List BitStackSym) {t K : ℕ}
    (hph : st.phase = .dfsStep) (hcur : st.dfs.dfsCur = 0)
    (hcont : ∀ pa,
      RunsTo (scanMachine M cSpace targetAccept) w t
        { st with dfs := { st.dfs with dfsCur := r, popAcc := pa } } stk K) :
    RunsTo (scanMachine M cSpace targetAccept) w (Nat.size r + 2 + t) st
      (pushEncodedNat r stk) K := by
  have hlen := bitsOfNat_length r
  cases hbits : bitsOfNat r with
  | nil =>
    obtain rfl := eq_zero_of_bitsOfNat_eq_nil hbits
    simp only [pushEncodedNat_zero]
    exact RunsTo.scanStep
      (st' := { st with phase := .dfsPopDone, dfs := { st.dfs with dfsCur := 0 } })
      (by simp [scanNextPhase, hph, hcur, gateKindTag])
      (RunsTo.scanStep (st' := { st with phase := .dfsStep, dfs := { st.dfs with dfsCur := 0 } })
        (by simp [scanNextPhase]) (by simpa [hph] using hcont st.dfs.popAcc))
  | cons b bs =>
    rw [show pushEncodedNat r stk = some b :: (bs.map some ++ (none :: stk)) by
      simp [pushEncodedNat, hbits]]
    exact RunsTo.scanStep
      (st' := { st with phase := .dfsPopBit, dfs := { st.dfs with popAcc := b.toNat } })
      (by simp [scanNextPhase, hph, hcur, gateKindTag])
      (popBits_lift bs _ stk (t := t) rfl fun pa => by
        simpa [foldl_of_bitsOfNat_eq_cons hbits, hph] using hcont pa) (hle := by grind)

private theorem guessOr_lift {cur : Fin (gatesW M cSpace At Dt w)}
    (rem : ℕ) (st : ScanState) (stk : List BitStackSym) {t : ℕ}
    (K : Fin (gatesW M cSpace At Dt w) → ℕ)
    (hcfg : st.cfg = cfgW M cSpace At Dt w) (hph : st.phase = .dfsGuessOr)
    (hcur : st.dfs.dfsCur = cur.val) (hrem : st.dfs.guessRem = rem)
    (hcont : ∀ (v : Fin (gatesW M cSpace At Dt w)), (circuitW M cSpace At Dt w).orChild cur v →
      RunsTo (scanMachine M cSpace targetAccept) w t
        { st with phase := .dfsStep, dfs := { st.dfs with
            dfsCur := v.val, guessRem := 0, guessVal := v.val,
            qBit1 := (w[orChildQuery1 (k := k) (StackSym := StackSym) (State' := Option State)
              (surfW M cSpace w) (roundsW At Dt w) w.length (sN cSpace w) cur.val]?).getD false } }
        stk (K v)) :
    RunsTo (scanMachine M cSpace targetAccept) w (rem + (t + 3)) st stk
      (∑ v ∈ Finset.range (2 ^ rem),
        if hv : st.dfs.guessVal * 2 ^ rem + v < gatesW M cSpace At Dt w then
          if (circuitW M cSpace At Dt w).orChild cur ⟨st.dfs.guessVal * 2 ^ rem + v, hv⟩ then
            K ⟨st.dfs.guessVal * 2 ^ rem + v, hv⟩
          else 0
        else 0) := by
  induction rem generalizing st with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, add_zero]
    refine RunsTo.det (by simp [scanHalted, hph]) (by simp [scanBranches, hph, hrem]) rfl
      (stk' := stk) (by
        simp only [scanMachine_stackOp, scanMachine_stepState, scanNextPhase, hph, hrem,
          lt_self_iff_false, ↓reduceIte]
        split_ifs <;> rfl) ?_
    simp only [scanMachine_stepState, scanNextPhase, hcfg, hph, hrem, cfgW_fields,
      lt_self_iff_false, ↓reduceIte]
    by_cases hvN : st.dfs.guessVal < gatesW M cSpace At Dt w
    · simp only [hvN, ↓reduceIte, ↓reduceDIte]
      refine RunsTo.scanStep rfl ?_ (hle := le_rfl)
      simp only [scanMachine_stepState, scanNextPhase, scanQuery_dfsOrQ1, eq_self, hcur,
        cfgW_fields]
      have hor := orChildBool_query_eq M cSpace At Dt w cur ⟨st.dfs.guessVal, hvN⟩
      refine RunsTo.scanStep rfl ?_ (stk' := stk) (hstk := by
        simp only [scanMachine_stepState, scanNextPhase]
        split_ifs <;> rfl) (hle := le_rfl)
      simp only [scanMachine_stepState, scanNextPhase, scanQuery_dfsOrQ2, eq_self, cfgW_fields,
        hor, decide_eq_true_eq]
      by_cases hch : (circuitW M cSpace At Dt w).orChild cur ⟨st.dfs.guessVal, hvN⟩
      · simp only [hch, ↓reduceIte]
        simpa [hcfg, hrem, sN] using hcont ⟨st.dfs.guessVal, hvN⟩ hch
      · simp only [hch, ↓reduceIte]
        exact haltReject_run M cSpace targetAccept w _ _ stk rfl
    · simp only [hvN, ↓reduceIte, ↓reduceDIte]
      exact haltReject_run M cSpace targetAccept w _ _ stk rfl
  | succ rem ih =>
    let stB (b : Bool) : ScanState := { st with
      phase := .dfsGuessOr
      dfs := { st.dfs with guessVal := 2 * st.dfs.guessVal + b.toNat, guessRem := rem } }
    refine (RunsTo.branch (by simp [scanHalted, hph]) (by simp [scanBranches, hph, hrem])
      (by simp [scanNextPhase, hph, hrem, stB]) rfl
      (ih (stB false) hcfg rfl hcur rfl hcont)
      (by simp [scanNextPhase, hph, hrem, stB]) rfl
      (ih (stB true) hcfg rfl hcur rfl hcont)).mono_eq (by omega) ?_
    simp only [stB, pow_succ, mul_two, Finset.sum_range_add]
    congr 1 <;> refine Finset.sum_congr rfl fun v _ => ?_ <;>
      simp only [Bool.toNat_false, Bool.toNat_true, add_zero, Nat.add_mul, one_mul, two_mul,
        Nat.mul_add, Nat.add_assoc]

end PrivateDfsLift

variable (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ) (targetAccept : Bool) (w : List Bool)

/-! ### Per-layer DFS time bound and continuation-passing DFS theorem -/

/-- Per-layer DFS time upper bound (linear in `2 ^ layer * gateBits`). -/
@[expose] def dfsTime (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | L + 1 => (bits + 5) + 2 * dfsTime bits L + (bits + 5)

theorem dfsTime_mono (bits : ℕ) : Monotone (dfsTime bits) :=
  monotone_nat_of_le_succ fun _ => by
    simp only [dfsTime]
    omega

theorem dfsTime_le (bits L : ℕ) : dfsTime bits L ≤ 2 ^ (L + 1) * (2 * bits + 10) := by
  have haux : ∀ n, dfsTime bits n + (2 * bits + 10) ≤ 2 ^ n * (2 * bits + 10) := fun n => by
    induction n with
    | zero => simp [dfsTime]
    | succ n ih =>
      have := Nat.mul_le_mul_left 2 ih
      simp only [dfsTime, pow_succ', Nat.mul_assoc]
      omega
  exact (Nat.le_add_right _ _).trans
    ((haux L).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_succ L))))

/-- Continuation-passing DFS theorem: from any gate `cur` at layer `L` with arbitrary stack `stk`,
if reaching the true leaf `0` with stack `stk` and accumulated weight `st.dfs.dfsW + t.weight wt`
(for any proof tree `t : ProofTree circuitW cur`) halts in `T_k` steps with count `K d0.dfsW`, then
starting at `cur` halts in `dfsTime gateBits L + T_k` steps and sums `K (dfsW + t.weight wt)` over
every `t : ProofTree circuitW cur`. -/
theorem dfs_lift {seed : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w) :
    ∀ (L : ℕ) (cur : Fin (gatesW M cSpace At Dt w))
      [Fintype (ProofTree (circuitW M cSpace At Dt w) cur)],
      (circuitW M cSpace At Dt w).layer cur = L →
      ∀ (st : ScanState) (stk : List BitStackSym) (T_k : ℕ) (K : ℕ → ℕ),
        st.cfg = cfgW M cSpace At Dt w →
        st.outer.seed = seed →
        st.phase = .dfsStep →
        st.dfs.dfsCur = cur.val →
        (∀ (t : ProofTree (circuitW M cSpace At Dt w) cur) (d0 : DfsState),
          d0.dfsCur = 0 →
          d0.dfsW = st.dfs.dfsW + t.weight (weightW M cSpace At Dt w seed hseed) →
          RunsTo (scanMachine M cSpace targetAccept) w T_k { st with dfs := d0 } stk (K d0.dfsW)) →
        RunsTo (scanMachine M cSpace targetAccept) w
          (dfsTime (cfgW M cSpace At Dt w).gateBits L + T_k)
          st stk (∑ t : ProofTree (circuitW M cSpace At Dt w) cur,
            K (st.dfs.dfsW + t.weight (weightW M cSpace At Dt w seed hseed))) := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro cur instCur hL st stk T_k K hcfg hsd hph hcur hleaf
    rcases st with ⟨_, _, res, outer, scan, dfs⟩
    rcases hcfg, hph with ⟨rfl, rfl⟩
    dsimp only at hsd hcur
    classical
    let C := circuitW M cSpace At Dt w
    let wt := weightW M cSpace At Dt w seed hseed
    let bits := (cfgW M cSpace At Dt w).gateBits
    let _ (g : Fin (gatesW M cSpace At Dt w)) : Fintype (ProofTree C g) := Fintype.ofFinite _
    cases Subsingleton.elim instCur inferInstance
    have hgk := gateKind_circuitW M cSpace At Dt w cur
    match hk : C.kind cur with
    | .leaf false =>
      rw [hk] at hgk
      exact hgk.elim
    | .leaf true =>
      obtain rfl : L = 0 :=
        hL.symm.trans ((circuitW_inNormalForm M cSpace At Dt w).layer_zero_of_leaf hk)
      rw [hk] at hgk
      have hwt0 := wt_leaf_zero M cSpace At Dt w hseed cur true hk
      rw [Finset.sum_eq_single_of_mem (.leaf hk) (Finset.mem_univ _)
        (fun t _ ht => by cases t <;> first | exact absurd rfl ht | cases hk.symm.trans ‹_›)]
      simpa [dfsTime, ProofTree.weight, hwt0] using
        hleaf (.leaf hk) dfs (hcur.trans (by grind [gateKindTag]))
          (by simp [ProofTree.weight, hwt0])
    | .and (.unary c) =>
      rw [hk] at hgk
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨C.layer c, (hL ▸ C.layer_andUnary hk).symm⟩
      rw [← Equiv.sum_comp (proofTreeAndUnaryEquiv hk)]
      simp only [proofTreeAndUnaryEquiv, Equiv.coe_fn_mk, ProofTree.weight, ← Nat.add_assoc]
      exact RunsTo.scanStep (t := dfsTime bits L' + T_k)
        (st' := ⟨cfgW M cSpace At Dt w, .dfsStep, res, outer, scan,
          { dfs with dfsCur := c.val, dfsW := dfs.dfsW + wt cur }⟩)
        (by simp [scanNextPhase, hsd, hcur, hgk.1, hgk.2,
          evalGateWeight_eq_wt M cSpace At Dt w hseed cur, wt])
        (ih L' (Nat.lt_succ_self L') c (Nat.succ.inj ((C.layer_andUnary hk).trans hL))
          _ stk T_k K rfl hsd rfl rfl fun sub d0 hd0 hw0 =>
          hleaf (.andUnary hk sub) d0 hd0 (by simpa [ProofTree.weight, Nat.add_assoc] using hw0))
        (hle := by grind [dfsTime])
    | .and (.binary l r) =>
      rw [hk] at hgk
      have hlr := C.layer_andBinary hk
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨C.layer l, (hL ▸ hlr.1).symm⟩
      rw [← Equiv.sum_comp (proofTreeAndBinaryEquiv hk), Fintype.sum_prod_type]
      simp only [proofTreeAndBinaryEquiv, Equiv.coe_fn_mk, ProofTree.weight, ← Nat.add_assoc]
      exact RunsTo.scanStep
        (t := Nat.size r.val + 1 +
          (dfsTime bits L' + (Nat.size r.val + 2 + (dfsTime bits L' + T_k))))
        (st' := ⟨cfgW M cSpace At Dt w, .dfsPushDelim, res, outer, scan,
          { dfs with dfsCur := l.val, dfsW := dfs.dfsW + wt cur, pushVal := r.val }⟩)
        (by simp [scanNextPhase, hsd, hcur, hgk.1, hgk.2.1, hgk.2.2,
          evalGateWeight_eq_wt M cSpace At Dt w hseed cur, wt])
        (pushNat_lift r.val _ (none :: stk) (Or.inl rfl) rfl fun _ _ =>
          ih L' (Nat.lt_succ_self L') l (Nat.succ.inj (hlr.1.trans hL)) _ (pushEncodedNat r.val stk)
            (Nat.size r.val + 2 + (dfsTime bits L' + T_k))
            (fun wAcc => ∑ tr : ProofTree C r, K (wAcc + tr.weight wt)) rfl hsd rfl rfl
            fun tl d0 hd0 hw0 => popNat_from_leaf_lift r.val _ stk rfl hd0 fun _ =>
              ih L' (Nat.lt_succ_self L') r (Nat.succ.inj (hlr.2.trans hL)) _ stk T_k K
                rfl hsd rfl rfl fun tr d0' hd0' hw0' =>
                  hleaf (.andBinary hk tl tr) d0' hd0'
                    (by simpa [ProofTree.weight, hw0, Nat.add_assoc] using hw0'))
        (stk' := none :: stk) (hle := by grind [dfsTime, Nat.size_le_size r.isLt.le])
    | .or =>
      rw [hk] at hgk
      obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (hL ▸ ((circuitW_inNormalForm M cSpace At Dt w).pos_even_of_or hk).1.ne')
      have hwt0 := wt_or_zero M cSpace At Dt w hseed cur hk
      let K_ch (v : Fin (gatesW M cSpace At Dt w)) : ℕ :=
        ∑ sub : ProofTree C v, K (dfs.dfsW + sub.weight wt)
      have hsum : (∑ t : ProofTree C cur, K (dfs.dfsW + t.weight wt)) =
          ∑ v ∈ Finset.range (2 ^ bits),
            if hv : 0 * 2 ^ bits + v < gatesW M cSpace At Dt w then
              if C.orChild cur ⟨0 * 2 ^ bits + v, hv⟩ then K_ch ⟨0 * 2 ^ bits + v, hv⟩ else 0
            else 0 := by
        simp only [zero_mul, zero_add, bits, cfgW_gateBits]
        rw [← Equiv.sum_comp (proofTreeOrEquiv hk), Fintype.sum_sigma,
          ← Finset.sum_subset (Finset.range_mono (Nat.lt_size_self _).le) fun v _ hv => by
            simp [show ¬v < gatesW M cSpace At Dt w by simpa using hv],
          ← Fin.sum_univ_eq_sum_range]
        simp [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, proofTreeOrEquiv,
          ProofTree.weight, K_ch, wt, hwt0]
      exact hsum ▸ RunsTo.scanStep (t := bits + (dfsTime bits L' + T_k + 3))
        (st' := ⟨cfgW M cSpace At Dt w, .dfsGuessOr, res, outer, scan,
          { dfs with guessRem := bits, guessVal := 0 }⟩)
        (by simp [scanNextPhase, hcur, hgk, bits])
        (guessOr_lift (cur := cur) bits _ stk K_ch rfl rfl hcur rfl fun v hch =>
          ih L' (Nat.lt_succ_self L') v (Nat.succ.inj ((C.layer_orChild hk hch).trans hL))
            _ stk T_k K rfl hsd rfl rfl fun sub d0 hd0' hw0' =>
              hleaf (.orChoice hk hch sub) d0 hd0'
                (by simpa [ProofTree.weight, wt, hwt0] using hw0'))
        (hle := by grind [dfsTime])

end DfsProofs

end Cslib.Complexity.LogCFL.UniformScan
