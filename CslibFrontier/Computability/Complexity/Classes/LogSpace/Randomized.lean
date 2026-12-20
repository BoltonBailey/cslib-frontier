/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.HaltingTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Nondeterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Deterministic

/-!
# Randomized logarithmic space

A fair-coin machine (`Turing.MultiTapePTM`) reads each coin once, in order, so its randomness is
read-once. Its nondeterministic view (`Turing.MultiTapePTM.toNTM`) takes either coin at every
step; space is measured there, exactly as for `Cslib.Complexity.NL`. Every branch must halt: on
every encoded instance some number of steps `t` bounds every computation path. No clock is part of
the definition.

The acceptance probability on `input` is `acceptCoins input t / 2 ^ t`, where
`Turing.MultiTapePTM.acceptCoins` counts the coin strings of length `t` whose replay ends halted
with output `[true]`. Once every branch halts within `t` steps, this fraction no longer depends on
`t` (`Turing.MultiTapePTM.acceptCoins_succ`), so the classes quantify over one such `t` per
instance.

* `Cslib.Complexity.RL`: members are accepted with probability at least `1/2`, non-members never.
* `Cslib.Complexity.BPL`: members with probability at least `2/3`, non-members at most `1/3`.

The threshold `1/2` for `RL` can be raised to `1 - 2 ^ (-r)` for any fixed `r` by repetition
(`Cslib.Complexity.mem_RL_iff_error_le`), which also gives `Cslib.Complexity.RL_subset_BPL`.
The acceptance probability is an entry of a power or inverse of a polynomial-size configuration
matrix (`Cslib.Complexity.exists_configMatrix_of_mem_BPL`).

The model follows the decision recorded in issue #474: one-way coins, halting on every branch with
the polynomial clock a derived lemma, acceptance by counting coin strings, and space as for `NL`
[Arora and Barak, Section 7.7][AroraBarak09].

## Main definitions

* `Turing.MultiTapePTM.acceptCoins`: the accepting coin strings of a given length.
* `Turing.MultiTapePTM.RunsInLogSpace`: on every encoded instance, every branch stays within
  logarithmic space and halts within the polynomial clock `Turing.polyClock d n`.
* `Cslib.Complexity.RL`, `Cslib.Complexity.BPL`: randomized logarithmic space with one-sided and
  bounded two-sided error.

## Main results

* `Turing.MultiTapePTM.acceptCoins_succ`: once every branch halts, one more coin doubles the count.
* `Turing.MultiTapePTM.acceptCoins_mul_two_pow`, `Turing.MultiTapePTM.two_pow_mul_le_iff`,
  `Turing.MultiTapePTM.mul_le_two_pow_iff`: the acceptance probability and its bounds do not depend
  on the halting time they are measured at.
* `Turing.MultiTapePTM.accepts_toNTM_iff`: the nondeterministic view accepts exactly when some
  coin string of a halting length is accepted.
* `Cslib.Complexity.L_subset_RL`, `Cslib.Complexity.L_subset_BPL`: deterministic logarithmic space
  is within both.
* `Cslib.Complexity.RL_subset_NL`: randomized logspace with one-sided error is within `NL`.
* `Turing.MultiTapePTM.exists_runsInLogSpace`: a logarithmic-space machine that halts on every
  branch runs within the polynomial clock.
* `Cslib.Complexity.exists_polyClock_of_mem_RL`, `Cslib.Complexity.exists_polyClock_of_mem_BPL`:
  the derived polynomial clock; an `RL` or `BPL` machine satisfies `RunsInLogSpace`, and its
  acceptance bounds hold at the clock.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 7.7][AroraBarak09]
-/

@[expose] public section

namespace Turing.MultiTapePTM

open Cslib MultiTapeMachine

variable {k : ℕ} {State : Type} (machine : MultiTapePTM k Bool State)

open scoped Classical in
/-- The number of coin strings of length `t` whose replay from an arbitrary configuration `c`
ends halted with output `[true]`. -/
noncomputable def acceptCoinsFrom {input : List Bool} (c : Cfg k Bool State input) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin t → Bool =>
    (machine.stepCoins (List.ofFn w) c).Halted ∧
      (machine.stepCoins (List.ofFn w) c).output = [true]).card

/-- At most all coin strings from `c` are accepted. -/
theorem acceptCoinsFrom_le {input : List Bool} (c : Cfg k Bool State input) (t : ℕ) :
    machine.acceptCoinsFrom c t ≤ 2 ^ t :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- From a halted configuration `c`, either every coin string of length `t` accepts (`2 ^ t`) or
none does (`0`). -/
theorem acceptCoinsFrom_of_halted {input : List Bool} {c : Cfg k Bool State input}
    (hh : c.Halted) (t : ℕ) :
    machine.acceptCoinsFrom c t = if c.output = [true] then 2 ^ t else 0 := by
  classical
  simp only [acceptCoinsFrom, stepCoins_of_halted machine hh, Finset.filter_const]
  split_ifs <;> simp_all

/-- Splitting the first fair coin from an arbitrary configuration `c`. -/
theorem acceptCoinsFrom_succ {input : List Bool} (c : Cfg k Bool State input) (t : ℕ) :
    machine.acceptCoinsFrom c (t + 1) =
      machine.acceptCoinsFrom ((machine.withCoin false).toTM.step c) t +
        machine.acceptCoinsFrom ((machine.withCoin true).toTM.step c) t := by
  classical
  simp only [acceptCoinsFrom, Finset.card_filter]
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp [Fin.consEquiv_apply, List.ofFn_succ, stepCoins_cons]

/-- Once every coin replay of length `≥ t` from `c` halts, appending one more coin doubles
`acceptCoinsFrom`. -/
theorem acceptCoinsFrom_succ_of_halted {input : List Bool} {c : Cfg k Bool State input} {t : ℕ}
    (ht : ∀ coins : List Bool, t ≤ coins.length → (machine.stepCoins coins c).Halted) :
    machine.acceptCoinsFrom c (t + 1) = 2 * machine.acceptCoinsFrom c t := by
  classical
  have hstep (b : Bool) (w : Fin t → Bool) :
      machine.stepCoins (List.ofFn (Fin.snoc w b : Fin (t + 1) → Bool)) c =
        machine.stepCoins (List.ofFn w) c := by
    rw [List.ofFn_succ', List.concat_eq_append, stepCoins_append,
      stepCoins_of_halted machine (ht _ (by simp))]
    simp [Fin.snoc_castSucc]
  simp only [acceptCoinsFrom, Finset.card_filter]
  rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, two_mul]
  simp only [Fin.snocEquiv_apply, hstep]

/-- Scaling `acceptCoinsFrom` across `m` additional coins once every replay of length `≥ t` from
`c` halts. -/
theorem acceptCoinsFrom_add_of_halted {input : List Bool} {c : Cfg k Bool State input} {t : ℕ}
    (ht : ∀ coins : List Bool, t ≤ coins.length → (machine.stepCoins coins c).Halted) (m : ℕ) :
    machine.acceptCoinsFrom c (t + m) = 2 ^ m * machine.acceptCoinsFrom c t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, acceptCoinsFrom_succ_of_halted machine fun coins h => ht coins (by omega),
      ih, pow_succ]
    ring

/-- Cross-multiplication invariance of `acceptCoinsFrom` between any two halting times `t` and
`t'` from `c`. -/
theorem acceptCoinsFrom_mul_two_pow {input : List Bool} {c : Cfg k Bool State input} {t t' : ℕ}
    (ht : ∀ coins : List Bool, t ≤ coins.length → (machine.stepCoins coins c).Halted)
    (ht' : ∀ coins : List Bool, t' ≤ coins.length → (machine.stepCoins coins c).Halted) :
    machine.acceptCoinsFrom c t' * 2 ^ t = machine.acceptCoinsFrom c t * 2 ^ t' := by
  wlog h : t ≤ t' generalizing t t'
  · exact (this ht' ht (le_of_not_ge h)).symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [acceptCoinsFrom_add_of_halted machine ht m, pow_add]
  ring

open scoped Classical in
/-- The number of coin strings of length `t` whose replay from the initial configuration on
`input` ends halted with output `[true]`. -/
noncomputable def acceptCoins (input : List Bool) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin t → Bool =>
    (machine.stepCoins (List.ofFn w) (machine.toNTM.initCfg input)).Halted ∧
      (machine.stepCoins (List.ofFn w) (machine.toNTM.initCfg input)).output = [true]).card

/-- At most all coin strings are accepted. -/
theorem acceptCoins_le (input : List Bool) (t : ℕ) : machine.acceptCoins input t ≤ 2 ^ t :=
  machine.acceptCoinsFrom_le (machine.toNTM.initCfg input) t

/-- **One more coin doubles the count** once every branch halts within `t` steps: the last coin
of a string of length `t + 1` is read by a halted configuration and ignored. -/
theorem acceptCoins_succ {input : List Bool} {t : ℕ} (ht : machine.toNTM.RunsInTime input t) :
    machine.acceptCoins input (t + 1) = 2 * machine.acceptCoins input t :=
  machine.acceptCoinsFrom_succ_of_halted fun _ hlen => halted_stepCoins machine ht hlen

/-- Once every branch halts within `t` steps, the count scales with the number of extra coins. -/
theorem acceptCoins_add {input : List Bool} {t : ℕ} (ht : machine.toNTM.RunsInTime input t)
    (m : ℕ) : machine.acceptCoins input (t + m) = 2 ^ m * machine.acceptCoins input t :=
  machine.acceptCoinsFrom_add_of_halted (fun _ hlen => halted_stepCoins machine ht hlen) m

/-- **The acceptance probability does not depend on the clock**: for two halting times `t` and
`t'`, `acceptCoins input t / 2 ^ t = acceptCoins input t' / 2 ^ t'`. -/
theorem acceptCoins_mul_two_pow {input : List Bool} {t t' : ℕ}
    (ht : machine.toNTM.RunsInTime input t) (ht' : machine.toNTM.RunsInTime input t') :
    machine.acceptCoins input t' * 2 ^ t = machine.acceptCoins input t * 2 ^ t' :=
  machine.acceptCoinsFrom_mul_two_pow
    (fun _ hlen => halted_stepCoins machine ht hlen)
    (fun _ hlen => halted_stepCoins machine ht' hlen)

/-- A lower bound `x / y` on the acceptance probability holds at one halting time exactly when it
holds at another. -/
theorem two_pow_mul_le_iff {input : List Bool} {t t' : ℕ}
    (ht : machine.toNTM.RunsInTime input t) (ht' : machine.toNTM.RunsInTime input t')
    (x y : ℕ) : x * 2 ^ t ≤ y * machine.acceptCoins input t ↔
      x * 2 ^ t' ≤ y * machine.acceptCoins input t' := by
  rw [← mul_le_mul_iff_left₀ (Nat.two_pow_pos t'), mul_right_comm x, mul_assoc y,
    ← machine.acceptCoins_mul_two_pow ht ht', ← mul_assoc y,
    mul_le_mul_iff_left₀ (Nat.two_pow_pos t)]

/-- An upper bound `x / y` on the acceptance probability holds at one halting time exactly when it
holds at another. -/
theorem mul_le_two_pow_iff {input : List Bool} {t t' : ℕ}
    (ht : machine.toNTM.RunsInTime input t) (ht' : machine.toNTM.RunsInTime input t')
    (x y : ℕ) : y * machine.acceptCoins input t ≤ x * 2 ^ t ↔
      y * machine.acceptCoins input t' ≤ x * 2 ^ t' := by
  rw [← mul_le_mul_iff_left₀ (Nat.two_pow_pos t'), mul_assoc y,
    ← machine.acceptCoins_mul_two_pow ht ht', ← mul_assoc y, mul_right_comm x,
    mul_le_mul_iff_left₀ (Nat.two_pow_pos t)]

/-- **Acceptance of the nondeterministic view** is acceptance by some coin string of a halting
length. -/
theorem accepts_toNTM_iff {input : List Bool} {t : ℕ} (ht : machine.toNTM.RunsInTime input t) :
    machine.toNTM.Accepts input ↔ 0 < machine.acceptCoins input t := by
  classical
  constructor
  · rintro ⟨p, hhalt, hout⟩
    obtain ⟨coins, -, hcoins⟩ := (machine.exists_runPath_toNTM_iff
      (c := machine.toNTM.initCfg input)).mp ⟨p.toRunPath, p.head_eq, rfl, rfl⟩
    let l := (coins ++ List.replicate t false).take t
    have hl : l.length = t := by simp [l]
    have hh := halted_stepCoins machine ht (coins := l) hl.ge
    have htake : machine.stepCoins l (machine.toNTM.initCfg input) = p.last := by
      rw [← stepCoins_of_halted machine hh ((coins ++ List.replicate t false).drop t),
        ← stepCoins_append, List.take_append_drop, stepCoins_append, hcoins,
        stepCoins_of_halted machine hhalt]
    let w : Fin t → Bool := fun i => l[i.val]'(by omega)
    refine Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hof : List.ofFn w = l :=
      List.ext_getElem (by simp [hl]) fun _ _ _ => by simp [w]
    rw [hof, htake]
    exact ⟨hhalt, hout⟩
  · intro hpos
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    obtain ⟨hhalt, hout⟩ := (Finset.mem_filter.mp hw).2
    obtain ⟨p, hhead, -, hlast⟩ := (machine.exists_runPath_toNTM_iff
      (c := machine.toNTM.initCfg input)).mpr ⟨List.ofFn w, rfl, rfl⟩
    exact ⟨⟨p, hhead⟩, hlast ▸ hhalt, hlast ▸ hout⟩

/-! ### Deterministic machines -/

/-- A deterministic machine ignores its coins: every replay of `n` coins is its run of `n`
steps. -/
theorem stepCoins_ofDeterministic (tm : MultiTapeTM k Bool State) (input : List Bool)
    (coins : List Bool) :
    (ofDeterministic tm : MultiTapePTM k Bool State).stepCoins coins
      ((ofDeterministic tm : MultiTapePTM k Bool State).toNTM.initCfg input) =
      tm.runFrom (tm.initCfg input) coins.length := by
  obtain ⟨p, hhead, hlen, hlast⟩ := ((ofDeterministic tm : MultiTapePTM k Bool State)
    |>.exists_runPath_toNTM_iff
      (c := (ofDeterministic tm : MultiTapePTM k Bool State).toNTM.initCfg input)).mpr
    ⟨coins, rfl, rfl⟩
  rw [← hlast, ← hlen]
  clear hlen hlast
  revert p hhead
  rw [toNTM_ofDeterministic]
  exact fun p hp => MultiTapeTM.computationPath_last_eq_runFrom (tm := tm) ⟨p, hp⟩

open scoped Classical in
/-- A deterministic machine accepts all coin strings of length `t` or none. -/
theorem acceptCoins_ofDeterministic (tm : MultiTapeTM k Bool State) (input : List Bool)
    (t : ℕ) : (ofDeterministic tm : MultiTapePTM k Bool State).acceptCoins input t =
      if (tm.runFrom (tm.initCfg input) t).Halted ∧
        (tm.runFrom (tm.initCfg input) t).output = [true] then 2 ^ t else 0 := by
  simp only [acceptCoins, stepCoins_ofDeterministic, List.length_ofFn, Finset.filter_const]
  split_ifs <;> simp

/-! ### The polynomial clock -/

/-- **A logarithmic-space fair-coin machine with a polynomial clock**: on every encoded instance
`enc a` of length `n`, every branch visits at most `c * (Nat.log2 n + 1)` work-tape cells and halts
within `Turing.polyClock d n` steps. -/
structure RunsInLogSpace {α : Type} (enc : α ↪ List Bool) (c d : ℕ) : Prop where
  /-- Every branch stays within logarithmic space. -/
  runsInSpace (a : α) : machine.toNTM.RunsInSpace (enc a) (c * (Nat.log2 (enc a).length + 1))
  /-- Every branch halts within the polynomial clock. -/
  runsInTime (a : α) : machine.toNTM.RunsInTime (enc a) (polyClock d (enc a).length)

/-- **Halting on every branch gives the polynomial clock**: a machine that stays within
logarithmic space and halts on every branch of every encoded instance halts within
`Turing.polyClock d n` steps, for one exponent `d`. -/
theorem exists_runsInLogSpace [Finite State] {α : Type} {enc : α ↪ List Bool} {c : ℕ}
    (hs : ∀ a, machine.toNTM.RunsInSpace (enc a) (c * (Nat.log2 (enc a).length + 1)))
    (ht : ∀ a, ∃ t, machine.toNTM.RunsInTime (enc a) t) : ∃ d, machine.RunsInLogSpace enc c d :=
  have ⟨d, hd⟩ := MultiTapeNTM.exists_runsInTime_polynomial_of_runsInSpace_log machine.toNTM c
  ⟨d, hs, fun a => have ⟨_, hta⟩ := ht a; hd (hs a) hta⟩

end Turing.MultiTapePTM

namespace Cslib.Complexity

open _root_.Turing

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

/-- **Randomized logarithmic space with one-sided error**
[Arora and Barak, Section 7.7][AroraBarak09]: some fair-coin machine with finitely many states, on
every encoded instance `enc a` of length `n`, visits at most `c * (Nat.log2 n + 1)` work-tape cells
on every branch, halts on every branch within some number of steps `t`, accepts members on at least
half of the coin strings of length `t`, and accepts non-members on none. -/
def RL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c : ℕ),
    ∀ a, M.toNTM.RunsInSpace (enc a) (c * (Nat.log2 (enc a).length + 1)) ∧
      ∃ t, M.toNTM.RunsInTime (enc a) t ∧
        (a ∈ A → 2 ^ t ≤ 2 * M.acceptCoins (enc a) t) ∧ (a ∉ A → M.acceptCoins (enc a) t = 0)}

/-- **Randomized logarithmic space with bounded two-sided error**
[Arora and Barak, Section 7.7][AroraBarak09]: as for `Cslib.Complexity.RL`, but members are accepted
on at least two thirds of the coin strings and non-members on at most one third. -/
def BPL (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c : ℕ),
    ∀ a, M.toNTM.RunsInSpace (enc a) (c * (Nat.log2 (enc a).length + 1)) ∧
      ∃ t, M.toNTM.RunsInTime (enc a) t ∧
        (a ∈ A → 2 * 2 ^ t ≤ 3 * M.acceptCoins (enc a) t) ∧
        (a ∉ A → 3 * M.acceptCoins (enc a) t ≤ 2 ^ t)}

/-- **Randomized logspace with one-sided error is within `NL`**: the nondeterministic view of an
`RL` machine accepts exactly the members, since members have an accepting coin string and
non-members none. -/
theorem RL_subset_NL : RL enc ⊆ NL enc := by
  rintro A ⟨k, State, hfin, M, c, h⟩
  refine ⟨k, State, hfin, M.toNTM, c, fun a => ⟨(h a).1, ?_⟩, fun a => (h a).2.imp fun _ ht => ht.1⟩
  obtain ⟨t, ht, hmem, hnot⟩ := (h a).2
  rw [M.accepts_toNTM_iff ht]
  refine ⟨fun ha => ?_, fun hpos => by_contra fun ha => Nat.lt_irrefl 0 (hnot ha ▸ hpos)⟩
  have := hmem ha
  have := Nat.two_pow_pos t
  omega

/-- **`RL` has a polynomial clock**: an `RL` machine, which only promises to halt on every branch,
halts within `polyClock d n` steps (`Turing.MultiTapePTM.RunsInLogSpace`), and the acceptance
bounds hold at that clock. -/
theorem exists_polyClock_of_mem_RL (h : A ∈ RL enc) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c d : ℕ),
      M.RunsInLogSpace enc c d ∧ ∀ a,
        (a ∈ A → 2 ^ polyClock d (enc a).length ≤
          2 * M.acceptCoins (enc a) (polyClock d (enc a).length)) ∧
        (a ∉ A → M.acceptCoins (enc a) (polyClock d (enc a).length) = 0) := by
  obtain ⟨k, State, hfin, M, c, hM⟩ := h
  obtain ⟨d, hd⟩ := M.exists_runsInLogSpace (fun a => (hM a).1) fun a =>
    (hM a).2.imp fun _ ht => ht.1
  refine ⟨k, State, hfin, M, c, d, hd, fun a => ?_⟩
  obtain ⟨-, t, ht, hmem, hnot⟩ := hM a
  exact ⟨fun ha => by
      simpa using (M.two_pow_mul_le_iff ht (hd.runsInTime a) 1 2).mp (by simpa using hmem ha),
    fun ha => Nat.le_zero.mp (by
      simpa using (M.mul_le_two_pow_iff ht (hd.runsInTime a) 0 1).mp (by simp [hnot ha]))⟩

/-- **`BPL` has a polynomial clock**: a `BPL` machine, which only promises to halt on every
branch, halts within `polyClock d n` steps (`Turing.MultiTapePTM.RunsInLogSpace`), and the
acceptance bounds hold at that clock. -/
theorem exists_polyClock_of_mem_BPL (h : A ∈ BPL enc) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c d : ℕ),
      M.RunsInLogSpace enc c d ∧ ∀ a,
        (a ∈ A → 2 * 2 ^ polyClock d (enc a).length ≤
          3 * M.acceptCoins (enc a) (polyClock d (enc a).length)) ∧
        (a ∉ A → 3 * M.acceptCoins (enc a) (polyClock d (enc a).length) ≤
          2 ^ polyClock d (enc a).length) := by
  obtain ⟨k, State, hfin, M, c, hM⟩ := h
  obtain ⟨d, hd⟩ := M.exists_runsInLogSpace (fun a => (hM a).1) fun a =>
    (hM a).2.imp fun _ ht => ht.1
  refine ⟨k, State, hfin, M, c, d, hd, fun a => ?_⟩
  obtain ⟨-, t, ht, hmem, hnot⟩ := hM a
  exact ⟨fun ha => (M.two_pow_mul_le_iff ht (hd.runsInTime a) 2 3).mp (hmem ha),
    fun ha => (M.mul_le_two_pow_iff ht (hd.runsInTime a) 1 3).mp (by simpa using hnot ha)
      |>.trans_eq (by simp)⟩

/-- A deterministic machine embedded into `MultiTapePTM` accepts on all `2 ^ u` coin strings when
it halts with `encBool true` in `u` steps, and on `0` coin strings when it halts with
`encBool false`. -/
theorem acceptCoins_ofDeterministic_of_halted {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) {w : List Bool} {u : ℕ} {b : Bool}
    (hhalt : (tm.runFrom (tm.initCfg w) u).Halted)
    (hout : (tm.runFrom (tm.initCfg w) u).output = MultiTapeTM.encBool b) :
    MultiTapePTM.acceptCoins (MultiTapePTM.ofDeterministic tm) w u =
      if b = true then 2 ^ u else 0 := by
  simp only [MultiTapePTM.acceptCoins_ofDeterministic, hout, MultiTapeTM.encBool_apply,
    List.cons.injEq, and_true]
  exact if_congr (and_iff_right hhalt) rfl rfl

/-- A logspace decider, run as a fair-coin machine that ignores its coins, accepts members on all
coin strings and non-members on none. -/
private theorem exists_ofDeterministic_of_mem_L (h : A ∈ L enc) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c : ℕ),
      ∀ a, M.toNTM.RunsInSpace (enc a) (c * (Nat.log2 (enc a).length + 1)) ∧
        ∃ t, M.toNTM.RunsInTime (enc a) t ∧
          (a ∈ A → M.acceptCoins (enc a) t = 2 ^ t) ∧ (a ∉ A → M.acceptCoins (enc a) t = 0) := by
  obtain ⟨f, ⟨t, c, k, State, hfin, tm, htm⟩, hA⟩ := h
  refine ⟨k, State, hfin, MultiTapePTM.ofDeterministic tm, c, fun a => ?_⟩
  obtain ⟨⟨u, hhalt, hout⟩, -, hspace⟩ := htm a
  rw [MultiTapePTM.toNTM_ofDeterministic]
  have hacc := acceptCoins_ofDeterministic_of_halted tm hhalt hout
  refine ⟨hspace, u, MultiTapeTM.runsInTime_of_halted hhalt,
    fun ha => by simp [hacc, (hA a).mp ha],
    fun ha => by simp [hacc, mt (hA a).mpr ha]⟩

/-- **Deterministic logarithmic space is within `RL`**: a logspace decider ignores its coins. -/
theorem L_subset_RL : L enc ⊆ RL enc := by
  intro A h
  obtain ⟨k, State, hfin, M, c, hM⟩ := exists_ofDeterministic_of_mem_L h
  refine ⟨k, State, hfin, M, c, fun a => ⟨(hM a).1, ?_⟩⟩
  obtain ⟨t, ht, hmem, hnot⟩ := (hM a).2
  exact ⟨t, ht, fun ha => (hmem ha).symm ▸ Nat.le_mul_of_pos_left _ two_pos, hnot⟩

/-- **Deterministic logarithmic space is within `BPL`**: a logspace decider ignores its coins. -/
theorem L_subset_BPL : L enc ⊆ BPL enc := by
  intro A h
  obtain ⟨k, State, hfin, M, c, hM⟩ := exists_ofDeterministic_of_mem_L h
  refine ⟨k, State, hfin, M, c, fun a => ⟨(hM a).1, ?_⟩⟩
  obtain ⟨t, ht, hmem, hnot⟩ := (hM a).2
  exact ⟨t, ht, fun ha => (hmem ha).symm ▸ Nat.mul_le_mul_right _ (by decide),
    fun ha => (hnot ha).symm ▸ Nat.zero_le _⟩

end Cslib.Complexity
