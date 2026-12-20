/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Weighted.Loop
public import CslibFrontier.Foundations.Data.List.WordsLe
import CslibFrontier.Tactic.FinIndex
import Mathlib.Data.List.ReduceOption

/-!
# Tape tasks, matched automaton runs, certificates, and input renaming

Channels (`Tape.Ch`), program values over bounded tape contents (`Tape.val`), automaton runs on
tapes and inputs (`Tape.emit`, `Tape.Matched`, `Tape.runVal`), compilation of rational programs to
automata (`Tape.exists_run`, `Tape.exists_run_val`), emission indexing and separator-delimited
input codes (`Tape.wordOf`, `Tape.base`, `Tape.code`), local run certificates (`Tape.Good`,
`Tape.exists_good`), and invariance of `Tape.runVal` under input renaming and ring homomorphisms
(`Tape.runVal_congr`, `Tape.runVal_map`).

## Main definitions

* `Tape.Ch`, `Tape.chSumEquiv`, `Tape.tup`, `Tape.contents`, `Tape.val`, `Tape.Bdd`: channels and
  program values.
* `Tape.Letter`, `Tape.emit`, `Tape.Matched`, `Tape.runVal`: runs and automaton values.
* `Tape.wordOf`, `Tape.base`, `Tape.code`: separator-delimited input words and encodings.
* `Tape.Ch.start`, `Tape.Good`, `Tape.place0`: matched-run certificates.
* `Tape.Ch.congr`, `Tape.Letter.congr`: input-channel renamings.

## Main results

* `Tape.mem_contents`, `Tape.val_eq_of_bdd`: bounded tape-content sets and values.
* `Tape.exists_run`, `Tape.exists_run_val`: realization of bounded programs by automata.
* `Tape.emit_getElem`, `Tape.exists_emit`, `Tape.eq_of_read`: emission indexing and input decoding.
* `Tape.Good.place`, `Tape.Good.place_last`, `Tape.Good.place_zero`, `Tape.Good.contents`,
  `Tape.Good.matched`, `Tape.exists_good`: certificate soundness and existence.
* `Tape.emit_congr`, `Tape.runVal_congr`, `Tape.runVal_map`: renaming and change-of-rings
  invariance.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  modules `Nc.Tape.Task`, `Nc.Tape.Run`, `Nc.Tape.ProgRun`, `Nc.RunWord`, `Nc.RunGood`, and
  `Nc.RunSum`
-/

/-! ## Tasks on tape and input channels -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Tape

open Finset Cslib.Automata.Weighted

/-- Channels: the two sides of each tape `s : S`, and the inputs `j : J`. -/
inductive Ch (S J : Type*) where
  /-- a side (`false`/`true`) of a tape `s` -/
  | tp (s : S) (b : Bool)
  /-- an input channel `j` -/
  | inp (j : J)
  deriving DecidableEq

/-- Channels as a disjoint sum `(S × Bool) ⊕ J`. -/
@[expose] def chSumEquiv (S J : Type*) : Ch S J ≃ (S × Bool) ⊕ J where
  toFun
    | .tp s b => Sum.inl (s, b)
    | .inp j => Sum.inr j
  invFun
    | Sum.inl (s, b) => .tp s b
    | Sum.inr j => .inp j
  left_inv z := by cases z <;> rfl
  right_inv x := by rcases x with ⟨s, b⟩ | j <;> rfl

instance instFintypeCh {S J : Type*} [Fintype S] [Fintype J] : Fintype (Ch S J) :=
  Fintype.ofEquiv ((S × Bool) ⊕ J) (chSumEquiv S J).symm

/-- The words on the channels for given tape contents `W` and inputs `u`. -/
@[expose] def tup {Γ S J : Type*} (W : S → List Γ) (u : J → List Γ) : Ch S J → List Γ
  | .tp s _ => W s
  | .inp j => u j

/-- The finite set of tape contents of total length at most `t`. -/
@[expose] noncomputable def contents (S Γ : Type*) [Fintype S] [DecidableEq S] [Finite Γ]
    (t : ℕ) : Finset (S → List Γ) :=
  open Classical in
  (Fintype.piFinset fun _ => List.wordsLe Γ t).filter
    fun W => ∑ s, (W s).length ≤ t

theorem mem_contents {S Γ : Type*} [Fintype S] [DecidableEq S] [Finite Γ]
    {t : ℕ} {W : S → List Γ} :
    W ∈ contents S Γ t ↔ ∑ s, (W s).length ≤ t := by
  classical
  simp only [contents, Finset.mem_filter, Fintype.mem_piFinset, List.mem_wordsLe,
    and_iff_right_iff_imp]
  exact fun h s => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ s)).trans h

section Val

variable {F : Type*} [CommRing F] {Γ : Type*} [Finite Γ]
variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]

/-- The value of a program, summed over tape contents of total length at most `t`. -/
@[expose] noncomputable def val (t : ℕ) (P : Series F (Ch S J × Γ)) (u : J → List Γ) : F :=
  ∑ W ∈ contents S Γ t, hat P (tup W u)

/-- All tape contents that contribute have total length at most `t`. -/
@[expose] def Bdd (t : ℕ) (P : Series F (Ch S J × Γ)) (u : J → List Γ) : Prop :=
  ∀ W, hat P (tup W u) ≠ 0 → ∑ s, (W s).length ≤ t

theorem val_eq_of_bdd {t t' : ℕ} {P : Series F (Ch S J × Γ)} {u : J → List Γ}
    (h : Bdd t P u) (ht : t ≤ t') : val t' P u = val t P u := by
  classical
  exact (sum_subset (fun W hW => mem_contents.2 ((mem_contents.1 hW).trans ht)) fun W _ hW =>
    Decidable.byContradiction fun hne => hW (mem_contents.2 (h W hne))).symm

end Val

end Cslib.Circuits.Arithmetic.Separation.Tape

end

/-! ## Runs of automata on tapes and inputs -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Tape

open Cslib.Automata.Weighted

/-- A letter emitted at one step of an automaton run (`none` is idle). -/
abbrev Letter (S J Γ : Type*) := Option (Ch S J × Γ)

/-- The words emitted on each channel by a run. -/
@[expose] def emit {Γ S J : Type*} [DecidableEq S] [DecidableEq J]
    (o : List (Letter S J Γ)) : Ch S J → List Γ :=
  proj o.reduceOption

/-- The run is matched at input `u`: both sides of every tape agree, and the input channels emit
`u`. -/
@[expose] def Matched {Γ S J : Type*} [DecidableEq S] [DecidableEq J]
    (o : List (Letter S J Γ)) (u : J → List Γ) : Prop :=
  (∀ s, emit o (.tp s false) = emit o (.tp s true)) ∧ ∀ j, emit o (.inp j) = u j

instance instDecidableMatched {Γ S J : Type*} [DecidableEq Γ] [Fintype S] [DecidableEq S]
    [Fintype J] [DecidableEq J] (o : List (Letter S J Γ)) (u : J → List Γ) :
    Decidable (Matched o u) := by
  unfold Matched; infer_instance

/-- The value of an automaton with transition matrices `mu`, initial state `i`, and final state `e`
at input `u`: the sum of run weights over matched runs of length `t`. -/
@[expose] def runVal {F Γ S J Q : Type*} [CommRing F] [Fintype Γ] [DecidableEq Γ]
    [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] [Fintype Q] [DecidableEq Q]
    (mu : Letter S J Γ → Matrix Q Q F) (i e : Q) (t : ℕ) (u : J → List Γ) : F :=
  ∑ o : Fin t → Letter S J Γ,
    if Matched (List.ofFn o) u then ((List.ofFn o).map mu).prod i e else 0

end Cslib.Circuits.Arithmetic.Separation.Tape

end

/-! ## From programs to runs -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Tape

open Finset Cslib.Automata.Weighted

theorem sum_length_tup {Γ S J : Type*} [Fintype S] [Fintype J]
    (W : S → List Γ) (u : J → List Γ) :
    ∑ z, (tup W u z).length = 2 * ∑ s, (W s).length + ∑ j, (u j).length := by
  rw [Fintype.sum_equiv (chSumEquiv S J) _
    (Sum.elim (fun x : S × Bool => (W x.1).length) fun j => (u j).length)
    fun z => by cases z <;> rfl]
  simp [Fintype.sum_prod_type, two_mul, mul_sum]

private theorem ofFn_getElem? {Ω : Type*} (w : List Ω) (t : ℕ) (h : w.length ≤ t) :
    List.ofFn (fun k : Fin t => w[(k : ℕ)]?) =
      w.map some ++ List.replicate (t - w.length) none := by
  refine List.ext_getElem (by simp; omega) fun k h1 h2 => ?_
  rw [List.getElem_ofFn, List.getElem_append]
  split_ifs with hk
  · simp [show k < w.length by simpa using hk]
  · simp [List.getElem?_eq_none (show w.length ≤ k by simp at hk; omega)]

theorem emit_idle {Γ S J : Type*} [DecidableEq S] [DecidableEq J]
    (w : List (Ch S J × Γ)) (j : ℕ) :
    emit (w.map some ++ List.replicate j none) = proj w := by
  simp [emit, List.reduceOption]

section Runs

variable {F Γ S J : Type*} [CommRing F] [Fintype Γ] [DecidableEq Γ]
  [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]

/-- **From programs to runs.** A rational series of dimension at most `n` gives an automaton of
dimension at most `n + 3` whose value on runs of length `t ≥ 1` matches `hat P` summed over
tape contents fitting inside `t` steps. -/
theorem exists_run {n : ℕ} {P : Series F (Ch S J × Γ)} (hP : RatLe n P) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (mu : Letter S J Γ → Matrix Q Q F)
      (i e : Q), Fintype.card Q ≤ n + 3 ∧ ∀ t, 1 ≤ t → ∀ u : J → List Γ,
        runVal mu i e t u =
          ∑ W ∈ (contents S Γ t).filter
              (fun W => 2 * ∑ s, (W s).length + ∑ j, (u j).length ≤ t),
            hat P (tup W u) := by
  obtain ⟨Q, i1, i2, mu, i, e, hcard, hmu⟩ := hP.idle.normal
  refine ⟨Q, i1, i2, mu, i, e, hcard, fun t ht u => ?_⟩
  rw [runVal, Finset.sum_congr rfl fun o _ => by rw [hmu _ (by simp; omega)]]
  simp only [hat]
  rw [Finset.sum_sigma']
  have hlen (W : S → List Γ) (w : List (Ch S J × Γ)) (hp : proj w = tup W u)
      (hb : 2 * ∑ s, (W s).length + ∑ j, (u j).length ≤ t) : w.length ≤ t :=
    ((sum_length_proj w).symm.trans (by rw [hp, sum_length_tup])).trans_le hb
  refine (Finset.sum_of_injOn (fun x (k : Fin t) => x.2[(k : ℕ)]?) ?_ (by simp) ?_ ?_).symm
  · rintro ⟨W, w⟩ hx ⟨W', w'⟩ hx' h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_fib] at hx hx'
    have l1 := hlen W w hx.2 hx.1.2
    have l2 := hlen W' w' hx'.2 hx'.1.2
    obtain rfl : w = w' := List.ext_getElem? fun k =>
      if hk : k < t then congrFun h ⟨k, hk⟩
      else by rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    exact Sigma.ext (funext fun s => congrFun (hx.2.symm.trans hx'.2) (.tp s false)) HEq.rfl
  · intro o _ ho
    by_contra hcon
    have hm : Matched (List.ofFn o) u := of_not_not fun hm => hcon (ite_eq_right hm)
    obtain ⟨w, j, hw⟩ := idle_ne_zero P _ (ite_eq_left hm ▸ hcon)
    have hlen1 : w.length + j = t := by simpa using (congrArg List.length hw).symm
    rw [Matched, hw, emit_idle] at hm
    have hproj : proj w = tup (fun s => proj w (.tp s false)) u :=
      funext fun | .tp _ false => rfl | .tp s true => (hm.1 s).symm | .inp j => hm.2 j
    have hlen2 : 2 * ∑ s, (proj w (.tp s false)).length + ∑ j, (u j).length = w.length := by
      rw [← sum_length_tup, ← hproj, sum_length_proj]
    exact ho ⟨⟨fun s => proj w (.tp s false), w⟩,
      mem_coe.2 (mem_sigma.2 ⟨mem_filter.2 ⟨mem_contents.2 (by dsimp only; omega),
        by dsimp only; omega⟩, mem_fib.2 hproj⟩),
      List.ofFn_injective (by
        rw [hw, ofFn_getElem? w t (by omega), show t - w.length = j by omega])⟩
  · rintro ⟨W, w⟩ hx
    simp only [mem_sigma, mem_filter, mem_fib] at hx
    rw [ofFn_getElem? w t (hlen W w hx.2 hx.1.2), ite_eq_left _, idle_apply]
    rw [Matched, emit_idle, hx.2]
    exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- A bounded rational program is realized by a weighted automaton of dimension at most `n + 3`. -/
theorem exists_run_val {n : ℕ} {P : Series F (Ch S J × Γ)} (hP : RatLe n P) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (mu : Letter S J Γ → Matrix Q Q F)
      (i e : Q), Fintype.card Q ≤ n + 3 ∧ ∀ (t₀ t : ℕ) (u : J → List Γ), Bdd t₀ P u →
        2 * t₀ + ∑ j, (u j).length + 1 ≤ t → runVal mu i e t u = val t₀ P u := by
  obtain ⟨Q, i1, i2, mu, i, e, hcard, H⟩ := exists_run hP
  refine ⟨Q, i1, i2, mu, i, e, hcard, fun t₀ t u hb ht => ?_⟩
  rw [H t (by omega) u, val]
  refine (Finset.sum_subset (fun W hW => by simp only [mem_filter, mem_contents] at hW ⊢; omega)
    fun W _ hW => by
      by_contra hne
      exact hW (mem_contents.2 (hb W hne))).symm

end Runs

end Cslib.Circuits.Arithmetic.Separation.Tape

end

/-! ## Emission positions and input word codes -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Tape

open Cslib.Automata.Weighted

section Emit

variable {Γ S J : Type*} [DecidableEq S] [DecidableEq J]

theorem emit_appendR (o o' : List (Letter S J Γ)) (z : Ch S J) :
    emit (o ++ o') z = emit o z ++ emit o' z := by
  rw [emit, emit, emit, List.reduceOption_append, proj_append]

@[simp] theorem emit_nil (z : Ch S J) : emit ([] : List (Letter S J Γ)) z = [] := rfl

@[simp] theorem emit_none (z : Ch S J) : emit ([none] : List (Letter S J Γ)) z = [] := rfl

theorem emit_some (z z' : Ch S J) (γ : Γ) :
    emit ([some (z', γ)] : List (Letter S J Γ)) z = if z' = z then [γ] else [] := by
  rw [emit, List.reduceOption_cons_of_some, List.reduceOption_nil, proj_cons, proj_nil]

theorem emit_length_le (o : List (Letter S J Γ)) (z : Ch S J) :
    (emit o z).length ≤ o.length :=
  (List.length_map _).trans_le ((List.length_filter_le _ _).trans (List.reduceOption_length_le o))

/-- The letter emitted at a step sits at the position counted before that step. -/
theorem emit_getElem (o : List (Letter S J Γ)) (z : Ch S J) (τ : ℕ) (γ : Γ)
    (h : o[τ]? = some (some (z, γ))) :
    (emit o z)[(emit (o.take τ) z).length]? = some γ := by
  obtain ⟨hτ, hget⟩ := List.getElem?_eq_some_iff.1 h
  conv_lhs =>
    arg 1
    rw [← List.take_append_drop τ o, List.drop_eq_getElem_cons hτ, hget]
  rw [← List.singleton_append, emit_appendR, emit_appendR, emit_some, ite_eq_left rfl,
    List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

/-- Every letter of a channel is emitted at some step. -/
theorem exists_emit (o : List (Letter S J Γ)) (z : Ch S J) (p : ℕ)
    (hp : p < (emit o z).length) :
    ∃ τ γ, τ < o.length ∧ o[τ]? = some (some (z, γ)) ∧ (emit (o.take τ) z).length = p := by
  induction o using List.reverseRecOn with
  | nil => simp at hp
  | append_singleton o a ih =>
    by_cases h : p < (emit o z).length
    · obtain ⟨τ, γ, h1, h2, h3⟩ := ih h
      exact ⟨τ, γ, by simp; omega, by rwa [List.getElem?_append_left h1],
        by rwa [List.take_append_of_le_length h1.le]⟩
    · rcases a with _ | ⟨z', γ⟩
      · simp [emit_appendR] at hp; omega
      · rw [emit_appendR, emit_some] at hp
        split_ifs at hp with hz
        · exact ⟨o.length, γ, by simp, by simp [hz], by simp at hp ⊢; omega⟩
        · simp at hp; omega

end Emit

section Code

variable {Γ : Type*}

/-- Concatenate words one after another, each followed by a `none` separator. -/
@[expose] def wordOf (v : List (List Γ)) : List (Option Γ) :=
  v.flatMap fun l => l.map some ++ [none]

theorem wordOf_cons (l : List Γ) (v : List (List Γ)) :
    wordOf (l :: v) = l.map some ++ none :: wordOf v := by
  simp [wordOf]

theorem wordOf_append (v v' : List (List Γ)) : wordOf (v ++ v') = wordOf v ++ wordOf v' := by
  simp [wordOf]

theorem length_wordOf (v : List (List Γ)) :
    (wordOf v).length = (v.map List.length).sum + v.length := by
  induction v with
  | nil => rfl
  | cons l v ih => simp [wordOf_cons, ih]; omega

variable {n : ℕ}

/-- The starting offset of the `k`-th input word in `wordOf (List.ofFn u)`. -/
@[expose] def base (u : Fin n → List Γ) (k : ℕ) : ℕ :=
  (wordOf ((List.ofFn u).take k)).length

@[simp] theorem base_zero (u : Fin n → List Γ) : base u 0 = 0 := by simp [base, wordOf]

theorem base_succ (u : Fin n → List Γ) (k : Fin n) :
    base u (k + 1) = base u k + (u k).length + 1 := by
  simp [base, List.take_add_one, wordOf]
  omega

private theorem ofFn_split (u : Fin n → List Γ) (k : Fin n) :
    List.ofFn u = (List.ofFn u).take k ++ u k :: (List.ofFn u).drop (k + 1) := by
  conv_lhs => rw [← List.take_append_drop k (List.ofFn u), List.drop_eq_getElem_cons (by simp)]
  simp

theorem wordOf_getElem (u : Fin n → List Γ) (k : Fin n) (p : ℕ) :
    (wordOf (List.ofFn u))[base u k + p]? =
      ((u k).map some ++ none :: wordOf ((List.ofFn u).drop (k + 1)))[p]? := by
  conv_lhs => rw [ofFn_split u k]
  rw [wordOf_append, wordOf_cons, List.getElem?_append_right (by simp [base])]
  simp [base]

theorem base_add_lt (u : Fin n → List Γ) (k : Fin n) :
    base u k + (u k).length < (wordOf (List.ofFn u)).length := by
  conv_rhs => rw [ofFn_split u k]
  simp [wordOf_append, wordOf_cons, base]

private theorem eq_of_prefix (l m : List Γ) (r : List (Option Γ))
    (h : ∀ p ≤ m.length, (l.map some ++ none :: r)[p]? = (m.map some ++ [none])[p]?) :
    l = m := by
  induction m generalizing l with
  | nil => cases l with | nil => rfl | cons _ _ => simpa using h 0 (by simp)
  | cons b m ih =>
    cases l with
    | nil => simpa using h 0 (by simp)
    | cons a l =>
      obtain rfl : a = b := by simpa using h 0 (by simp)
      exact congrArg (a :: ·) (ih l fun p hp => by simpa using h (p + 1) (by simpa using hp))

/-- A code that agrees with `v` at all positions of `v` represents `v`. -/
theorem eq_of_read (u v : Fin n → List Γ)
    (h : ∀ k : Fin n, ∀ p ≤ (v k).length,
      (wordOf (List.ofFn u))[base v k + p]? = ((v k).map some ++ [none])[p]?) :
    u = v := by
  funext k
  induction k using (measure (Fin.val : Fin n → ℕ)).wf.induction with
  | h k ih =>
    have hb : base u k = base v k := by
      refine congrArg (List.length ∘ wordOf) (List.ext_getElem (by simp) fun i h1 _ => ?_)
      simp only [List.length_take, List.length_ofFn, lt_min_iff] at h1
      simpa using ih ⟨i, h1.2⟩ h1.1
    exact eq_of_prefix (u k) (v k) _ fun p hp => by rw [← wordOf_getElem, hb, h k p hp]

/-- The one-hot Boolean encoding of the separator-delimited input words. -/
@[expose] def code [DecidableEq Γ] (N : ℕ) (u : Fin n → List Γ) :
    Fin N × Option Γ → Bool
  | (pos, sym) => decide ((wordOf (List.ofFn u))[pos.val]? = some sym)

end Code

end Cslib.Circuits.Arithmetic.Separation.Tape

end

/-! ## Certificates of matched runs -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Tape

/-- The channels whose head positions start at `0` (all tape sides, and input `0`). -/
@[expose] def Ch.start {S : Type*} {n : ℕ} : Ch S (Fin n) → Bool
  | .tp _ _ => true
  | .inp j => j.val = 0

/-- Local certificate conditions for a matched run: emitted letters `o`, states `q`, head
positions `P`, tape contents `c`, and one-hot input code `x`. -/
structure Good {Γ S Q : Type*} [DecidableEq S] {n t M N : ℕ}
    (i e : Q) (x : Fin N × Option Γ → Bool)
    (o : Fin t → Letter S (Fin n) Γ) (q : Fin (t + 1) → Q)
    (P : Ch S (Fin n) → Fin (t + 1) → Fin M) (c : S → Fin M → Option Γ) : Prop where
  /-- The run begins at state `i`. -/
  first : q 0 = i
  /-- The run ends at state `e`. -/
  last : q (Fin.last t) = e
  /-- Starting channels begin at position `0`. -/
  zero : ∀ z, z.start = true → (P z 0).val = 0
  /-- At step `τ`, channel `z`'s head advances if and only if `o τ` emits on `z`. -/
  step : ∀ z τ, (P z (Fin.succ τ)).val = (P z (Fin.castSucc τ)).val + (emit [o τ] z).length
  /-- Consecutive input channels are linked by `1` for the separator marker. -/
  link : ∀ j j' : Fin n, j'.val = j.val + 1 →
    (P (.inp j') 0).val = (P (.inp j) (Fin.last t)).val + 1
  /-- Each write/read on tape `s` agrees with `c s`. -/
  write : ∀ s b τ γ, o τ = some (.tp s b, γ) →
    c s (P (.tp s b) (Fin.castSucc τ)) = some γ
  /-- Tape cells beyond the final head position of side `(s, b)` are blank (`none`). -/
  blank : ∀ s b p, P (.tp s b) (Fin.last t) ≤ p → c s p = none
  /-- Each input emission agrees with the one-hot code `x`. -/
  read : ∀ j τ γ, o τ = some (.inp j, γ) →
    ∃ h : (P (.inp j) (Fin.castSucc τ)).val < N, x (⟨_, h⟩, some γ) = true
  /-- At the end of input `j`, `x` holds the `none` separator. -/
  sep : ∀ j, ∃ h : (P (.inp j) (Fin.last t)).val < N, x (⟨_, h⟩, none) = true

section Forward

variable {Γ S Q : Type*} [DecidableEq S] {n t M N : ℕ}
variable {i e : Q} {u : Fin n → List Γ} {o : Fin t → Letter S (Fin n) Γ} {q : Fin (t + 1) → Q}
  {P : Ch S (Fin n) → Fin (t + 1) → Fin M} {c : S → Fin M → Option Γ}

theorem emit_take_succ (o : Fin t → Letter S (Fin n) Γ) (z : Ch S (Fin n)) (τ : Fin t) :
    (emit ((List.ofFn o).take (τ + 1)) z).length =
      (emit ((List.ofFn o).take τ) z).length + (emit [o τ] z).length := by
  simp [List.take_add_one, emit_appendR]

/-- The starting position of each channel in a run `o`. -/
@[expose] def place0 (o : Fin t → Letter S (Fin n) Γ) : Ch S (Fin n) → ℕ
  | .tp _ _ => 0
  | .inp j => base (fun j => emit (List.ofFn o) (.inp j)) j

theorem Good.place {x : Fin N × Option Γ → Bool} (h : Good i e x o q P c)
    (z : Ch S (Fin n)) (τ : Fin (t + 1)) :
    (P z τ).val = (P z 0).val + (emit ((List.ofFn o).take τ) z).length := by
  induction τ using Fin.induction with
  | zero => simp
  | succ τ ih => fin_index [h.step, ih, emit_take_succ]

theorem Good.place_last {x : Fin N × Option Γ → Bool} (h : Good i e x o q P c)
    (z : Ch S (Fin n)) :
    (P z (Fin.last t)).val = (P z 0).val + (emit (List.ofFn o) z).length := by
  rw [h.place, Fin.val_last, List.take_of_length_le (by simp)]

theorem Good.place_zero {x : Fin N × Option Γ → Bool} (h : Good i e x o q P c)
    (z : Ch S (Fin n)) :
    (P z 0).val = place0 o z := by
  rcases z with ⟨s, b⟩ | ⟨m, hm⟩
  · exact h.zero _ rfl
  · induction m with
    | zero => simp [h.zero (.inp ⟨0, hm⟩) rfl, place0]
    | succ m ih =>
      rw [h.link ⟨m, Nat.lt_of_succ_lt hm⟩ ⟨m + 1, hm⟩ rfl, h.place_last, ih (Nat.lt_of_succ_lt hm)]
      simpa [place0] using (base_succ (fun j => emit (List.ofFn o) (.inp j)) ⟨m, _⟩).symm

theorem Good.contents {x : Fin N × Option Γ → Bool} (h : Good i e x o q P c)
    (s : S) (b : Bool) (p : Fin M) :
    c s p = (emit (List.ofFn o) (.tp s b))[p.val]? := by
  by_cases hp : p.val < (emit (List.ofFn o) (.tp s b)).length
  · obtain ⟨τ, γ, h1, h2, h3⟩ := exists_emit _ _ _ hp
    have h1' : τ < t := by simpa using h1
    have hP : P (.tp s b) (Fin.castSucc ⟨τ, h1'⟩) = p :=
      Fin.ext (by rw [h.place, h.zero (.tp s b) rfl, Fin.val_castSucc, zero_add, h3])
    rw [← hP, h.write s b ⟨τ, h1'⟩ γ (by simpa [List.getElem?_ofFn, h1'] using h2), hP,
      ← h3, emit_getElem _ _ _ _ h2]
  · rw [List.getElem?_eq_none (by omega), h.blank s b p (by
      simp only [Fin.le_def, h.place_last, h.zero (.tp s b) rfl]; omega)]

theorem Good.matched [DecidableEq Γ] (hM : t < M) (h : Good i e (code N u) o q P c) :
    Matched (List.ofFn o) u := by
  refine ⟨fun s => List.ext_getElem? fun p => ?_, fun j =>
    (congrFun (eq_of_read u (fun j => emit (List.ofFn o) (.inp j)) fun k p hp => ?_) j).symm⟩
  · by_cases hp : p < M
    · rw [← h.contents s false ⟨p, hp⟩, ← h.contents s true ⟨p, hp⟩]
    · rw [List.getElem?_eq_none (((emit_length_le _ _).trans_eq (List.length_ofFn ..)).trans
          (by omega)), List.getElem?_eq_none (((emit_length_le _ _).trans_eq
          (List.length_ofFn ..)).trans (by omega))]
  · rcases hp.lt_or_eq with hp | rfl
    · obtain ⟨τ, γ, h1, h2, h3⟩ := exists_emit _ _ _ hp
      have h1' : τ < t := by simpa using h1
      obtain ⟨_, hx⟩ := h.read k ⟨τ, h1'⟩ γ (by simpa [List.getElem?_ofFn, h1'] using h2)
      rw [List.getElem?_append_left (by simpa using hp), List.getElem?_map, ← h3,
        emit_getElem _ _ _ _ h2]
      have hx' := of_decide_eq_true hx
      rw [h.place, h.place_zero, Fin.val_castSucc] at hx'
      exact hx'
    · obtain ⟨_, hx⟩ := h.sep k
      simpa [h.place_last, h.place_zero, place0] using of_decide_eq_true hx

end Forward

section Backward

variable {Γ S Q : Type*} [DecidableEq S] {n t M N : ℕ}
variable {i e : Q} {u : Fin n → List Γ} {o : Fin t → Letter S (Fin n) Γ} {q : Fin (t + 1) → Q}

private theorem place_lt (hM : N + t < M) (hN : (wordOf (List.ofFn u)).length ≤ N)
    (hu : ∀ j, emit (List.ofFn o) (.inp j) = u j) (z : Ch S (Fin n)) (τ : ℕ) :
    place0 o z + (emit ((List.ofFn o).take τ) z).length < M := by
  have h1 : (emit ((List.ofFn o).take τ) z).length ≤ (emit (List.ofFn o) z).length := by
    conv_rhs => rw [← List.take_append_drop τ (List.ofFn o), emit_appendR, List.length_append]
    omega
  rcases z with ⟨s, b⟩ | j
  · have := (emit_length_le (List.ofFn o) (.tp s b)).trans_eq (List.length_ofFn ..)
    simp only [place0]; omega
  · have := base_add_lt u j
    rw [hu] at h1
    simp only [place0, funext hu]; omega

theorem exists_good [DecidableEq Γ] (hM : N + t < M) (hN : (wordOf (List.ofFn u)).length ≤ N)
    (h : Matched (List.ofFn o) u) (hi : q 0 = i) (he : q (Fin.last t) = e) :
    ∃ (P : Ch S (Fin n) → Fin (t + 1) → Fin M) (c : S → Fin M → Option Γ),
      Good i e (code N u) o q P c := by
  have h3 : (fun j => emit (List.ofFn o) (.inp j)) = u := funext h.2
  refine ⟨fun z τ => ⟨_, place_lt hM hN h.2 z τ⟩,
    fun s p => (emit (List.ofFn o) (.tp s false))[p.val]?, hi, he,
    by rintro (⟨s, b⟩ | j) hz <;> simp_all [Ch.start, place0],
    fun z τ => by fin_index [emit_take_succ],
    fun j j' hj => by simp [place0, List.take_of_length_le, h.2, hj, base_succ],
    fun s b τ γ ho => by
      have hg := emit_getElem (List.ofFn o) (.tp s b) τ γ (by simp [ho])
      cases b <;> simpa [place0, h.1 s] using hg,
    fun s b p hp => by
      cases b <;> exact List.getElem?_eq_none (by
        simpa [Fin.le_def, place0, List.take_of_length_le, h.1 s] using hp),
    ?_, ?_⟩
  · intro j τ γ ho
    have hg := h.2 j ▸ emit_getElem (List.ofFn o) (.inp j) τ γ (by simp [ho])
    have hb := base_add_lt u j
    have hlt := (List.getElem?_eq_some_iff.1 hg).1
    simp only [place0, h3, Fin.val_castSucc]
    refine ⟨by omega, decide_eq_true ?_⟩
    rw [wordOf_getElem, List.getElem?_append_left (by simpa using hlt), List.getElem?_map, hg]
    rfl
  · intro j
    have hb := base_add_lt u j
    exact ⟨by simp only [place0, h3, Fin.val_last,
        List.take_of_length_le (by simp : (List.ofFn o).length ≤ t), h.2 j]; omega,
      decide_eq_true (by simp [place0, h3, List.take_of_length_le, h.2 j, wordOf_getElem])⟩

end Backward

end Cslib.Circuits.Arithmetic.Separation.Tape

end

/-! ## Input renaming and change of rings -/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Tape

variable {S J J' Γ : Type}

/-- Renaming the input channels along `φ`. -/
@[expose] def Ch.congr (S : Type) (φ : J ≃ J') : Ch S J ≃ Ch S J' where
  toFun
    | .tp s b => .tp s b
    | .inp j => .inp (φ j)
  invFun
    | .tp s b => .tp s b
    | .inp j => .inp (φ.symm j)
  left_inv z := by cases z <;> simp
  right_inv z := by cases z <;> simp

@[simp] theorem Ch.congr_tp (φ : J ≃ J') (s : S) (b : Bool) :
    Ch.congr S φ (.tp s b) = .tp s b := rfl

@[simp] theorem Ch.congr_inp (φ : J ≃ J') (j : J) : Ch.congr S φ (.inp j) = .inp (φ j) := rfl

/-- Renaming the input channels in letters. -/
@[expose] def Letter.congr (S Γ : Type) (φ : J ≃ J') : Letter S J Γ ≃ Letter S J' Γ :=
  Equiv.optionCongr (Equiv.prodCongr (Ch.congr S φ) (Equiv.refl Γ))

variable [DecidableEq S] [DecidableEq J] [DecidableEq J']

/-- Renaming keeps what a run emits on each channel. -/
theorem emit_congr (φ : J ≃ J') (o : List (Letter S J Γ)) (z : Ch S J) :
    emit (o.map (Letter.congr S Γ φ)) (Ch.congr S φ z) = emit o z := by
  induction o with
  | nil => rfl
  | cons a o ih =>
    rw [List.map_cons, ← List.singleton_append, emit_appendR, ih,
      ← List.singleton_append (l := o), emit_appendR]
    rcases a with _ | ⟨z', γ⟩ <;> simp [Letter.congr, emit_some]

variable {F : Type*} [CommRing F] {Q : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ]
  [DecidableEq Γ] [Fintype S] [Fintype J] [Fintype J']

/-- **Renaming the inputs does not change the value** of an automaton. -/
theorem runVal_congr (φ : J ≃ J') (mu : Letter S J' Γ → Matrix Q Q F) (i e : Q) (t : ℕ)
    (u : J' → List Γ) :
    runVal (fun a => mu (Letter.congr S Γ φ a)) i e t (fun j => u (φ j)) = runVal mu i e t u := by
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) (Letter.congr S Γ φ)) _ _ fun o => ?_
  have hl : List.ofFn (Equiv.arrowCongr (Equiv.refl (Fin t)) (Letter.congr S Γ φ) o) =
      (List.ofFn o).map (Letter.congr S Γ φ) :=
    (List.map_ofFn : List.map (Letter.congr S Γ φ) (List.ofFn o) = _).symm
  simp only [hl, List.map_map]
  exact if_congr (and_congr
    (forall_congr' fun s => by
      simp only [← emit_congr φ _ (.tp s false), ← emit_congr φ _ (.tp s true), Ch.congr_tp])
    (φ.forall_congr fun j => by rw [← emit_congr φ _ (.inp j), Ch.congr_inp])) rfl rfl

/-- **Change of rings**: the value of an automaton with the matrices mapped by a ring
homomorphism is the image of its value. -/
theorem runVal_map {K : Type*} [CommRing K] (f : F →+* K) (mu : Letter S J Γ → Matrix Q Q F)
    (i e : Q) (t : ℕ) (u : J → List Γ) :
    runVal (fun a => (mu a).map f) i e t u = f (runVal mu i e t u) := by
  rw [runVal, runVal, map_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [apply_ite f, map_zero, ← Matrix.map_apply (f := f), ← RingHom.mapMatrix_apply, map_list_prod,
    List.map_map]
  rfl

end Cslib.Circuits.Arithmetic.Separation.Tape

end
