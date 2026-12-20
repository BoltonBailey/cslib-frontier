/-
Copyright (c) 2026 vhalan anandarajah. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vhalan anandarajah
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Circuit.SimulationDepth
import CslibFrontier.Foundations.Data.Nat.Choose.PrimePowerDvd
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset

/-!
# Prime-power modular gates

For a prime `p`, [BeigelTarui1994, Fact 2.2] tests divisibility by `p ^ k`
using the binomial coefficients at `p ^ j` for `j < k`. One conjunction per
subset computes each coefficient as a Hamming weight. This gives a depth-three
gate simulation (`primePowerGateCircuit`), a circuit-level simulation of MOD_{p^k} circuits
by MOD_p circuits (`exists_modGate_prime_simulation_primePow`), and nonuniform class equalities
`ACⁱ[p^k] = ACⁱ[p]` and `AC⁰[p^k] = AC⁰[p]` [Smolensky1987].

## Main definitions

* `primePowerGateCircuit`: the circuit replacing a single prime-power MOD gate.

## Main results

* `computes_primePowerGateCircuit`, `depth_primePowerGateCircuit_le` and
  `size_primePowerGateCircuit_le` give the semantics and resource bounds.
* `exists_modGate_prime_simulation_primePow` simulates an arbitrary `MOD_{p^k}` circuit over MOD_p
  in depth `≤ 3 * C.depth` and polynomial size.
* `ACMod_primePow_subset`, `ACMod_subset_ACMod_of_dvd`, and `ACMod_primePow_eq` give the
  polylogarithmic-depth inclusions and collapse `ACⁱ[p^k] = ACⁱ[p]` for positive exponents.
* `AC0Mod_prime_power_subset` gives the constant-depth inclusion for every exponent.
* `AC0Mod_prime_power_eq` gives constant-depth equality for positive exponents.
* `modGate_mem_AC0Mod_of_dvd` reduces MOD_q to MOD_r when `q ∣ r` and `0 < r`.

## References

* [R. Beigel, J. Tarui, *On ACC*, Fact 2.2][BeigelTarui1994] supplies the divisibility criterion.
* [R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*][Smolensky1987]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Unbounded

private noncomputable def enumSubsets (m r : ℕ) :
    Fin ((Finset.univ : Finset (Fin m)).powersetCard r).card ≃
      ↑((Finset.univ : Finset (Fin m)).powersetCard r) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

private noncomputable def subsetAnd {m : Nat} (s : Finset (Fin m)) : Circuit extSignature m 1 :=
  Circuit.oneGate (σ := extSignature) (.ac (.and s.card)) fun i =>
    (Fintype.equivFinOfCardEq (by simp : Fintype.card ↑s = s.card)).symm i |>.val

private theorem eval_subsetAnd {m p : Nat} (s : Finset (Fin m)) (x : Fin m → Bool) :
    (subsetAnd s).eval (extInterpretation (modGate p)) x 0 = true ↔ ∀ j ∈ s, x j = true := by
  classical
  simp only [subsetAnd, Circuit.eval_oneGate, extInterpretation_ac, interpretation_and,
    decide_eq_true_eq]
  let e := Fintype.equivFinOfCardEq (by simp : Fintype.card ↑s = s.card)
  exact ⟨fun h j hj => by simpa [e] using h (e ⟨j, hj⟩), fun h i => h _ (e.symm i).property⟩

private theorem subset_count {m : Nat} (r : ℕ) (x : Fin m → Bool) :
    (Finset.univ.filter (fun i => ∀ j ∈ (enumSubsets m r i).val, x j = true)).card =
      ((Finset.univ.filter fun j => x j = true).card).choose r := by
  classical
  let e := enumSubsets m r
  let yes := Finset.univ.filter (fun i => ∀ j ∈ (e i).val, x j = true)
  let emb : Fin ((Finset.univ : Finset (Fin m)).powersetCard r).card ↪ Finset (Fin m) :=
    ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  have hmap : yes.map emb =
      (Finset.univ.filter fun j => x j = true).powersetCard r := by
    ext s
    constructor
    · intro hs
      obtain ⟨i, hi, e'⟩ := Finset.mem_map.mp hs
      change (e i).val = s at e'
      subst s
      have hall := (Finset.mem_filter.mp hi).2
      have hc := (Finset.mem_powersetCard.mp (e i).property).2
      exact Finset.mem_powersetCard.mpr
        ⟨fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j, hall j hj⟩, hc⟩
    · intro hs
      obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hs
      have he : s ∈ (Finset.univ : Finset (Fin m)).powersetCard r :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩
      refine Finset.mem_map.mpr ⟨e.symm ⟨s, he⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj =>
          (Finset.mem_filter.mp (hsub (by simpa using hj))).2⟩
      · change (e (e.symm ⟨s, he⟩)).val = s
        rw [e.apply_symm_apply]
  rw [← Finset.card_powersetCard, ← hmap, Finset.card_map]

private noncomputable def digitCircuit (m r : ℕ) : Circuit extSignature m 1 :=
  let e := enumSubsets m r
  (Circuit.oneGate (σ := extSignature) (.gate _) id).comp
    (Circuit.pi fun i => subsetAnd (e i).val)

private theorem eval_digitCircuit (m r p : ℕ) (x : Fin m → Bool) :
    (digitCircuit m r).eval (extInterpretation (modGate p)) x 0 =
      decide ((((Finset.univ.filter fun j => x j = true).card).choose r) % p ≠ 0) := by
  simp only [digitCircuit, Circuit.eval_comp, Circuit.eval_oneGate, extInterpretation_gate, id_eq,
    Circuit.eval_pi, modGate]
  have e : (Finset.univ.filter
      (fun i => (subsetAnd (enumSubsets m r i).val).eval
        (extInterpretation (modGate p)) x 0 = true)) =
      (Finset.univ.filter (fun i => ∀ j ∈ (enumSubsets m r i).val, x j = true)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_subsetAnd]
  exact congrArg (fun k => decide (k % p ≠ 0))
    ((congrArg Finset.card e).trans (subset_count r x))

/-- Three layers suffice for a single prime-power gate. Each middle-layer MOD gate reads all
conjunctions of a fixed subset size, and the final OR detects a nonzero digit. -/
noncomputable def primePowerGateCircuit (p k m : ℕ) : Circuit extSignature m 1 :=
  (Circuit.oneGate (σ := extSignature) (.ac (.or k)) id).comp
    (Circuit.pi fun j : Fin k => digitCircuit m (p ^ j.val))

/-- The depth-three circuit computes one prime-power MOD gate using prime MOD gates. -/
theorem computes_primePowerGateCircuit (p : ℕ) [Fact p.Prime] (k m : ℕ) :
    (primePowerGateCircuit p k m).Computes (extInterpretation (modGate p))
      (single (modGate (p ^ k) m)) := by
  intro x
  funext j
  rw [Subsingleton.elim j 0]
  simp only [primePowerGateCircuit, Circuit.eval_comp, Circuit.eval_oneGate,
    extInterpretation_ac, interpretation_or, id_eq, Circuit.eval_pi, eval_digitCircuit,
    single, modGate]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  have hd := (Cslib.ForMathlib.Nat.pow_dvd_iff_forall_dvd_choose (Fact.out : p.Prime) k
    (Finset.univ.filter fun j => x j = true).card).not
  simp only [Nat.dvd_iff_mod_eq_zero, not_forall] at hd
  constructor
  · rintro ⟨j, hj⟩
    exact hd.mpr ⟨j.val, j.isLt, hj⟩
  · intro h
    obtain ⟨j, hj, hn⟩ := hd.mp h
    exact ⟨⟨j, hj⟩, hn⟩

/-- The simulation uses conjunctions, MOD gates, and a final disjunction. -/
theorem depth_primePowerGateCircuit_le (p k m : ℕ) : (primePowerGateCircuit p k m).depth ≤ 3 := by
  circuit_bound [primePowerGateCircuit, digitCircuit, subsetAnd]

/-- Count one conjunction per subset at each digit, one MOD gate per digit, and the final OR. -/
theorem size_primePowerGateCircuit_le (p k m : ℕ) (hp : 0 < p) :
    (primePowerGateCircuit p k m).size ≤ k * ((m + 1) ^ (p ^ k) + 1) + 1 := by
  have h (j : Fin k) : (digitCircuit m (p ^ j.val)).size ≤ (m + 1) ^ (p ^ k) + 1 := by
    simp only [digitCircuit, Circuit.size_comp, Circuit.size_pi, Circuit.size_oneGate, subsetAnd,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    apply Nat.add_le_add_right _ 1
    change ((Finset.univ : Finset (Fin m)).powersetCard (p ^ j.val)).card ≤ _
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    refine (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans ?_)
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.pow_le_pow_right hp j.isLt.le)
  simp only [primePowerGateCircuit, Circuit.size_comp, Circuit.size_pi, Circuit.size_oneGate]
  apply Nat.add_le_add_right _ 1
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun j _ => h j)

private noncomputable def implPrimePower (p k : ℕ) :
    (op : MultOp) → Circuit extSignature (multSignature.Arity op) 1
  | .ac op => Circuit.oneGate (.ac op) id
  | .gate _ mult =>
    (primePowerGateCircuit p k (∑ i, modMult (p ^ k) (mult i))).comp
      (Circuit.wiring extSignature (expandIndex fun i => modMult (p ^ k) (mult i)))

private theorem implPrimePower_correct (p : ℕ) [Fact p.Prime] (k : ℕ) (op : MultOp) :
    (implPrimePower p k op).Computes (extInterpretation (modGate p))
      (single (multInterpretation (modCount (p ^ k)) op)) := by
  cases op with
  | ac op => intro x; funext i; rfl
  | gate m mult =>
    exact computes_comp_wiring_expandIndex_modMult (p ^ k) mult fun x =>
      (computes_primePowerGateCircuit p k _ x).trans (funext fun _ => modGate_eq_modCount _ _ x)

private def simCost (p k m : ℕ) : ℕ := k * ((m * p ^ k + 1) ^ (p ^ k) + 1) + 1

private theorem implPrimePower_size (p k : ℕ) (hp : 0 < p) (op : MultOp) :
    (implPrimePower p k op).size ≤ simCost p k (multSignature.Arity op) := by
  cases op with
  | ac op => simp [implPrimePower, simCost]
  | gate m mult =>
    simp only [implPrimePower, Circuit.size_comp, Circuit.size_wiring, zero_add]
    have hK : ∑ i : Fin m, modMult (p ^ k) (mult i) ≤ m * p ^ k := by
      simpa [max_eq_left (Nat.one_le_pow _ _ hp), mul_comm] using sum_modMult_le (p ^ k) mult
    refine (size_primePowerGateCircuit_le p k _ hp).trans ?_
    unfold simCost
    gcongr

private theorem implPrimePower_depth (p k : ℕ) (op : MultOp) :
    (implPrimePower p k op).depth ≤ 3 := by
  have := depth_primePowerGateCircuit_le p k
  cases op <;> circuit_bound [implPrimePower]

/-- **Circuit-level simulation of `MOD_{p^k}` gates by `MOD_p` gates** [Smolensky1987],
[BeigelTarui1994, Fact 2.2]: any `Unbounded.extSignature` circuit `C` of size `s` and depth `d`
over `MOD_{p^k}` gates (even with unbounded repeated-wire fan-in) is simulated over `MOD_p` gates
in depth `≤ 3 * d` and size `≤ s * (1 + k + k * (p ^ k * (n + s) + 1) ^ (p ^ k))`. -/
theorem exists_modGate_prime_simulation_primePow (p : ℕ) [Fact p.Prime] (k : ℕ) {n m : ℕ}
    (C : Circuit extSignature n m) :
    ∃ D : Circuit extSignature n m,
      D.eval (extInterpretation (modGate p)) =
        C.eval (extInterpretation (modGate (p ^ k))) ∧
      D.size ≤ C.size * (1 + k + k * (p ^ k * (n + C.size) + 1) ^ (p ^ k)) ∧
      D.depth ≤ 3 * C.depth := by
  let D := multCircuit C
  have he := eval_multCircuit (G := modCount (p ^ k)) (modGate_eq_modCount (p ^ k)) C
  obtain ⟨E, hE, hEs, hEd⟩ := D.exists_simulation_depth_le
    (fun op => simCost p k (multSignature.Arity op)) (fun _ => 3)
    (fun op => ⟨implPrimePower p k op, implPrimePower_correct p k op,
      implPrimePower_size p k (Fact.out : p.Prime).pos op, implPrimePower_depth p k op⟩)
  refine ⟨E, hE.trans he, ?_, ?_⟩
  · refine hEs.trans ?_
    rw [Program.cost_eq_sum]
    have hsum : ∑ i : Fin C.size, simCost p k (multSignature.Arity (D.program.lines i).op) ≤
        C.size * simCost p k (n + C.size) := by
      have bounds (i : Fin C.size) :
          simCost p k (multSignature.Arity (D.program.lines i).op) ≤ simCost p k (n + C.size) := by
        have hh := arity_lines_multCircuit_le C i
        unfold simCost
        gcongr
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => bounds i
    refine hsum.trans_eq (congrArg (C.size * ·) ?_)
    unfold simCost
    rw [Nat.mul_comm (n + C.size) (p ^ k), Nat.mul_add, Nat.mul_one]
    omega
  · exact hEd.trans ((D.depthWith_le_mul_depth (fun _ => le_rfl)).trans
      (Nat.mul_le_mul_left _ (depth_multCircuit_le C)))

/-- **Polylogarithmic-depth prime-power collapse (`ACⁱ[p^k] ⊆ ACⁱ[p]`)** for any prime `p`,
any `k : ℕ`, and any depth exponent `i : ℕ`. -/
theorem ACMod_primePow_subset (p : ℕ) [Fact p.Prime] (k i : ℕ) :
    ACMod (p ^ k) i ⊆ ACMod p i := by
  intro L hL
  obtain ⟨c, s, hs, hC⟩ := PolylogDepth.mem_iff.1 hL
  refine PolylogDepth.mem_iff.2
    ⟨3 * c, fun n => s n * (1 + k + k * (p ^ k * (n + s n) + 1) ^ (p ^ k)), by fun_prop,
    fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  obtain ⟨D, hDe, hDs, hDd⟩ := exists_modGate_prime_simulation_primePow p k C
  refine ⟨D, fun x => (congrFun hDe x).trans (hCc x), ?_, ?_⟩
  · calc D.depth ≤ 3 * C.depth := hDd
      _ ≤ 3 * (c * (Nat.log 2 n + 1) ^ i) := Nat.mul_le_mul_left 3 hCd
      _ = 3 * c * (Nat.log 2 n + 1) ^ i := (Nat.mul_assoc _ _ _).symm
  · refine hDs.trans (Nat.mul_le_mul hCs ?_)
    gcongr

/-- **Divisibility monotonicity for `ACⁱ[q]`**: if `q ∣ q'` and `0 < q'`, then
`ACⁱ[q] ⊆ ACⁱ[q']` for every depth exponent `i`. -/
theorem ACMod_subset_ACMod_of_dvd {q q' : ℕ} (hq' : 0 < q') (h : q ∣ q') (i : ℕ) :
    ACMod q i ⊆ ACMod q' i := by
  obtain ⟨t, rfl⟩ := h
  have ht : 0 < t := Nat.pos_of_mul_pos_left hq'
  refine DepthClass.subset_of_simulation (b := 1) (c := 1) fun op =>
    ⟨modMulCircuit t op, computes_modMulCircuit q ht op, ?_, ?_⟩
  · cases op <;> simp only [modMulCircuit, Circuit.size_oneGate, le_refl]
  · cases op <;> simp only [modMulCircuit, Circuit.depth_oneGate, le_refl]

/-- **Smolensky's prime-power collapse for all polylogarithmic depths (`ACⁱ[p^k] = ACⁱ[p]`)**
[Smolensky1987], [BeigelTarui1994, Fact 2.2]: for every prime `p`, positive exponent `k`, and
depth exponent `i`, `MOD_{p^k}` gates add no power to `ACⁱ[p]`. -/
theorem ACMod_primePow_eq (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 0 < k) (i : ℕ) :
    ACMod (p ^ k) i = ACMod p i := by
  have hp : p.Prime := Fact.out
  exact Set.Subset.antisymm (ACMod_primePow_subset p k i)
    (ACMod_subset_ACMod_of_dvd (pow_pos hp.pos k) (dvd_pow_self p hk.ne') i)

/-- A prime-power MOD basis is simulated by its prime MOD basis, including exponent zero. -/
theorem AC0Mod_prime_power_subset (p : ℕ) [Fact p.Prime] (k : ℕ) :
    AC0Mod (p ^ k) ⊆ AC0Mod p := by
  simpa only [ACMod_zero] using ACMod_primePow_subset p k 0

/-- A fixed positive power of a prime gives the same nonuniform class as that prime. -/
theorem AC0Mod_prime_power_eq (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 0 < k) :
    AC0Mod (p ^ k) = AC0Mod p := by
  simpa only [ACMod_zero] using ACMod_primePow_eq p hk 0

/-- **Wire-repetition reduction between modular counting languages**: if `q ∣ r` with `0 < r` and
`Language.ofSlices (modGate r) ∈ AC0Mod m`, then `Language.ofSlices (modGate q) ∈ AC0Mod m`. -/
theorem modGate_mem_AC0Mod_of_dvd {m q r : ℕ} (hr : 0 < r) (hqr : q ∣ r)
    (h : Language.ofSlices (modGate r) ∈ AC0Mod m) :
    Language.ofSlices (modGate q) ∈ AC0Mod m := by
  obtain ⟨t, rfl⟩ := hqr
  have ht : 0 < t := Nat.pos_of_mul_pos_left hr
  obtain ⟨d, s, hs, hC⟩ := ConstDepth.mem_iff.1 h
  refine ConstDepth.mem_iff.2 ⟨d, fun n => s (n * t), by fun_prop, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC (n * t)
  refine ⟨C.comp (Circuit.wiring extSignature fun j : Fin (n * t) =>
    (finProdFinEquiv.symm j).1), fun x => ?_, ?_, ?_⟩
  · funext o
    rw [Subsingleton.elim o 0, Circuit.eval_comp, Circuit.eval_wiring,
      congrFun (hCc _) 0, Language.slice_ofSlices, Language.slice_ofSlices]
    exact modGate_mul_right q n ht x
  · exact (Circuit.depth_comp_le _ _).trans (by rw [Circuit.depth_wiring, add_zero]; exact hCd)
  · simpa only [Circuit.size_comp, Circuit.size_wiring, zero_add] using hCs

end Cslib.Circuits.Boolean
