/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.IMM.Execution
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.IID

/-!
# On-demand sampling for IMM

Each probe draws only the additional samples needed for its prefix and runs the
test once. The law of the online algorithm agrees with the chronological run on
a complete independent tape, jointly for the selection and all three counters.
-/

public section

namespace Cslib.GameTheory.Network.IMM

open Cslib.OracleComp Cslib.Probability

variable {Q : Type*} {spec : OracleSpec Q} {V : Type*} [Fintype V] [DecidableEq V]
  (P : Schedule) (cost : Finset V → ℕ) (xs : List V) (k : ℕ)
  (draw : OracleComp spec (Finset V)) (N : ℕ) (oracle : (q : Q) → PMF (spec q))

/-- Sample one new block per probe, then complete the final prefix and select.
The capacity `N` bounds the number of calls to `draw`. The schedule's horizon
suffices for nonempty vertex sets by `Schedule.length_le`.
On a shorter tape, `Result.samples` counts only the draws that fit. -/
@[expose] noncomputable def Schedule.online : OracleComp spec (Result V) :=
  loop (rounds (Fintype.card V)) 0 0 (fun _ => ∅)
where
  /-- Append the requested number of draws starting at the current cursor. -/
  fill : ℕ → ℕ → (Fin N → Finset V) → OracleComp spec (Fin N → Finset V)
    | 0, _, ω => pure ω
    | d + 1, m, ω =>
      if h : m < N then do
        let R ← draw
        fill d (m + 1) (Function.update ω ⟨m, h⟩ R)
      else pure ω
  /-- Extend the prefix to the final target if necessary, then select seeds. -/
  finish (i : ℕ) (lower spent : ℝ) (ω : Fin N → Finset V) : OracleComp spec (Result V) := do
    let t := P.required i lower
    let tape ← fill (t - P.probe i) (P.probe i) ω
    return Schedule.run.finish P cost xs k tape i lower spent
  /-- Generate and test successive prefixes until success or exhaustion of the probes. -/
  loop : ℕ → ℕ → ℝ → (Fin N → Finset V) → OracleComp spec (Result V)
    | 0, i, spent, ω => finish i (1 / (Fintype.card V : ℝ)) spent ω
    | left + 1, i, spent, ω => do
      let tape ← fill (P.probe (i + 1) - P.probe i) (P.probe i) ω
      P.afterProbe cost xs k tape (i + 1) spent
        (fun value next => finish (i + 1) value next tape)
        (fun next => loop left (i + 1) next tape)

variable {N} (ω fresh : Fin N → Finset V)

omit [Fintype V] [DecidableEq V] in
section

private def complete (m : ℕ) (ω fresh : Fin N → Finset V) (i : Fin N) : Finset V :=
  if i.val < m then ω i else fresh i

private theorem complete_take (m t : ℕ) (ht : t ≤ N) (hm : t ≤ m) :
    Fin.take t ht (complete m ω fresh) = Fin.take t ht ω :=
  funext fun i => ite_eq_left (i.isLt.trans_le hm)

private theorem complete_scans (m : ℕ) :
    scans cost (complete m ω fresh) m = scans cost ω m := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [complete, ite_eq_left (Finset.mem_filter.mp hi).2]

private theorem complete_update {m : ℕ} (h : m < N) (R : Finset V) :
    complete (m + 1) (Function.update ω ⟨m, h⟩ R) fresh =
      complete m ω (Function.update fresh ⟨m, h⟩ R) := by
  funext i
  by_cases hi : i = ⟨m, h⟩
  · subst i
    simp [complete]
  have hne : i.val ≠ m := fun he => hi (Fin.ext he)
  simp only [complete, Function.update_of_ne hi, show i.val < m + 1 ↔ i.val < m by omega]

-- Couple the prefix already drawn with an independent completion. Each new draw
-- replaces one fresh coordinate, which preserves the law by `PMF.iid_bind_update`.
private theorem evalWith_fill {m t : ℕ} (hm : m ≤ t)
    (K : (Fin N → Finset V) → OracleComp spec (Result V))
    (F : (Fin N → Finset V) → Result V)
    (hK : ∀ τ, evalWith oracle (K τ) =
      (PMF.iid (evalWith oracle draw) N).map fun ξ => F (complete t τ ξ)) :
    evalWith oracle (Schedule.online.fill draw N (t - m) m ω >>= K) =
      (PMF.iid (evalWith oracle draw) N).map fun ξ => F (complete m ω ξ) := by
  generalize hd : t - m = d
  induction d generalizing m ω with
  | zero =>
    have he : m = t := by omega
    subst m
    rw [Schedule.online.fill, evalWith_bind, evalWith_pure, PMF.pure_bind, hK]
  | succ d ih =>
    rw [Schedule.online.fill]
    split
    · rename_i h
      rw [bind_assoc, evalWith_bind]
      simp only [ih _ (m := m + 1) (by omega) (by omega), complete_update]
      conv_rhs => rw [← PMF.iid_bind_update (evalWith oracle draw) ⟨m, h⟩]
      simp only [PMF.map_bind, PMF.pure_map]
      rw [PMF.bind_comm]
      rfl
    · rename_i h
      rw [evalWith_bind, evalWith_pure, PMF.pure_bind, hK]
      have he (a : ℕ) (ha : m ≤ a) (ξ : Fin N → Finset V) : complete a ω ξ = ω :=
        funext fun i => ite_eq_left (i.isLt.trans_le ((le_of_not_gt h).trans ha))
      simp only [he _ hm, he _ le_rfl]

end

private theorem evalWith_finish (i : ℕ) (lower spent : ℝ) :
    evalWith oracle (Schedule.online.finish P cost xs k draw N i lower spent ω) =
      (PMF.iid (evalWith oracle draw) N).map fun ξ =>
        Schedule.run.finish P cost xs k (complete (P.probe i) ω ξ) i lower spent := by
  unfold Schedule.online.finish
  refine evalWith_fill draw oracle ω (t := P.required i lower) (le_max_left _ _) _
    (fun τ => Schedule.run.finish P cost xs k τ i lower spent) ?_
  intro τ
  simp only [evalWith_pure, Schedule.run.finish, complete_scans,
    complete_take _ _ _ _ _ (min_le_left _ _)]
  exact (PMF.map_const _ _).symm

private theorem evalWith_loop (left i : ℕ) (spent : ℝ) :
    evalWith oracle (Schedule.online.loop P cost xs k draw N left i spent ω) =
      (PMF.iid (evalWith oracle draw) N).map fun ξ =>
        Schedule.run.loop P cost xs k (complete (P.probe i) ω ξ) left i spent := by
  induction left generalizing i spent ω with
  | zero =>
    simp only [Schedule.online.loop, Schedule.run.loop]
    exact evalWith_finish P cost xs k draw oracle ω _ _ _
  | succ left ih =>
    rw [Schedule.online.loop]
    refine evalWith_fill draw oracle ω (P.probe_mono (Nat.le_succ i)) _
      (fun τ => Schedule.run.loop P cost xs k τ (left + 1) i spent) ?_
    intro τ
    have he (ξ) : P.estimate xs k (complete (P.probe (i + 1)) τ ξ) (i + 1) =
        P.estimate xs k τ (i + 1) := by
      unfold Schedule.estimate
      split
      · rw [complete_take _ _ _ _ _ le_rfl]
      · rfl
    simp only [Schedule.run.loop, Schedule.afterProbe, complete_scans, he]
    split
    · exact evalWith_finish P cost xs k draw oracle τ _ _ _
    · exact ih τ _ _

variable (N)

/-- The online algorithm and the independent tape yield the same joint law for
the seed set, sample count, number of probes and accumulated charges. -/
theorem Schedule.evalWith_online :
    evalWith oracle (P.online cost xs k draw N) =
      (PMF.pi (fun _ : Fin N => evalWith oracle draw)).map (P.run cost xs k) := by
  have h := evalWith_loop P cost xs k draw oracle (fun _ : Fin N => ∅)
    (rounds (Fintype.card V)) 0 0
  have h0 (ξ : Fin N → Finset V) : complete (P.probe 0) (fun _ => ∅) ξ = ξ := by
    funext j
    simp [complete, probe]
  simp only [PMF.iid_eq_pi, h0] at h
  exact h

end Cslib.GameTheory.Network.IMM
