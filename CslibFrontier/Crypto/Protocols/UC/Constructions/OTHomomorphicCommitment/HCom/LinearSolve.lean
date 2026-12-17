/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SetupCheck
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time GF(2) consistency check and uniform sampler for `HCom.linSol`

Reduces word-level consistency checking and exact uniform affine-subspace sampling for
`Cslib.Crypto.Protocols.UC.HCom.linSol` to `Cslib.Complexity.XORSAT.Dense.decide` via
coordinatewise self-reduction on `c` independent fair coins, giving uniform
`ComputableInPolyTime` and `IsPPTOn` certificates with unary unknown width `c` for the word-level
definitions alongside a `BitString c` consistency wrapper. Both deciders
and the `noncomputable` `ProbComp` sampler pad short rows with `false` or truncate long rows to
width `c` (matching `Cslib.BitString.ofList c`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.HCom.encGF2AffineEqs`: encoding of word-level `𝔽₂` linear equation
  lists `(row, rhs)` (`encList (encProd encBits encBool)`).
* `Cslib.Crypto.Protocols.UC.HCom.gf2Consistent`: word-level consistency decider for `linSol`
  wrapping `Cslib.Complexity.XORSAT.Dense.decide` (`ComputableInPolyTime` for unary `c`).
* `Cslib.Crypto.Protocols.UC.HCom.gf2ConsistentBitString`: `BitString c` consistency wrapper
  reducing `linSol c eqs` nonemptiness to `gf2Consistent`.
* `Cslib.Crypto.Protocols.UC.HCom.sampleGF2Affine`: `noncomputable` `ProbComp` uniform sampler
  for word-level `linSol` (`IsPPTOn` for unary `c`, returning `none` iff empty).

## Main results

* `Cslib.Crypto.Protocols.UC.HCom.gf2Consistent_eq_true_iff`,
  `Cslib.Crypto.Protocols.UC.HCom.gf2ConsistentBitString_eq_true_iff`: solver consistency matches
  `(linSol c ...).Nonempty`.
* `Cslib.Crypto.Protocols.UC.HCom.eval_sampleGF2Affine_of_nonempty`,
  `Cslib.Crypto.Protocols.UC.HCom.eval_sampleGF2Affine_eq_pure_none`: exact equality with
  `PMF.uniformOfFinset (linSol ...) hne` mapped by `fun x => some (List.ofFn x)` (and
  `PMF.pure none` on inconsistent systems).
* `Cslib.Crypto.Protocols.UC.HCom.computableInPolyTime_gf2Consistent`,
  `Cslib.Crypto.Protocols.UC.HCom.isPPTOn_sampleGF2Affine`: uniform polynomial-time and strict
  PPT certificates when `c` is encoded in unary.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HCom

open Cslib.BitString Cslib.Probability Turing.MultiTapeTM

/-- Encoding of word-level `𝔽₂` linear equation lists as a framed list (`encList`) of pairs,
each pairing a framed raw-bit coefficient row (`encBits`) with an unframed Boolean right-hand
side (`encBool`). -/
abbrev encGF2AffineEqs : List (List Bool × Bool) ↪ List Bool :=
  encList (encProd encBits encBool)

private def toDenseInput (c : ℕ) (eqs : List (List Bool × Bool)) :
    Cslib.Complexity.XORSAT.Dense.Input :=
  ⟨c, eqs.map fun p => ⟨listRow c 0 p.1, p.2⟩⟩

/-- Decide whether the normalized word-level `𝔽₂` linear system over `c` variables is
consistent, via `Cslib.Complexity.XORSAT.Dense.decide`. Off-length rows are `false`-padded or
truncated to width `c` (matching `ofList c`), unlike `Cslib.Complexity.XORSAT.Dense.decide`. -/
def gf2Consistent (c : ℕ) (eqs : List (List Bool × Bool)) : Bool :=
  Cslib.Complexity.XORSAT.Dense.decide (toDenseInput c eqs)

/-- Decide whether the `BitString c × Bool` linear system `linSol c eqs` is nonempty. -/
def gf2ConsistentBitString (c : ℕ) (eqs : List (BitString c × Bool)) : Bool :=
  gf2Consistent c (eqs.map fun p => (List.ofFn p.1, p.2))

private def withPrefixEqs (c : ℕ) (eqs : List (List Bool × Bool)) (acc : List Bool) :
    List (List Bool × Bool) :=
  (List.range acc.length).map (fun idx => (listSingle c idx, acc.getD idx false)) ++ eqs

private def sampleStepBool (c : ℕ) (eqs : List (List Bool × Bool)) (acc : List Bool) (idx : ℕ)
    (coin : Bool) : List Bool :=
  let baseEqs := withPrefixEqs c eqs acc
  let h0 := gf2Consistent c ((listSingle c idx, false) :: baseEqs)
  let h1 := gf2Consistent c ((listSingle c idx, true) :: baseEqs)
  let bit := if h0 then (if h1 then coin else false) else true
  acc ++ [bit]

private def sampleGF2WordWithSeed (c : ℕ) (eqs : List (List Bool × Bool)) (seed : List Bool) :
    List Bool :=
  (List.range c).foldl (fun acc idx => sampleStepBool c eqs acc idx (seed.getD idx false)) []

private def sampleGF2AffineWithSeed (c : ℕ) (eqs : List (List Bool × Bool)) (seed : List Bool) :
    Option (List Bool) :=
  if gf2Consistent c eqs then some (sampleGF2WordWithSeed c eqs seed) else none

/-- Sample uniformly from the affine solution space of `eqs` in word form (`none` iff empty).
Off-length coefficient rows are `false`-padded or truncated to width `c` (matching `ofList c`),
unlike `Cslib.Complexity.XORSAT.Dense.decide`. -/
noncomputable def sampleGF2Affine (c : ℕ) (eqs : List (List Bool × Bool)) :
    ProbComp (Option (List Bool)) :=
  sampleGF2AffineWithSeed c eqs <$> BitString.sampleList c

/-! ### Consistency and distribution equivalence proofs -/

section Correctness

private lemma toDenseInput_width (c : ℕ) (eqs : List (List Bool × Bool)) :
    Cslib.Complexity.XORSAT.Dense.Width c (toDenseInput c eqs).rows := by
  intro e he
  rcases List.mem_map.mp he with ⟨p, _, rfl⟩
  exact length_listRow c 0 p.1

/-- `gf2Consistent c eqs` returns `true` if and only if the normalized `linSol` set is nonempty. -/
theorem gf2Consistent_eq_true_iff (c : ℕ) (eqs : List (List Bool × Bool)) :
    gf2Consistent c eqs = true ↔
      (linSol c (eqs.map fun p => (ofList c p.1, p.2))).Nonempty := by
  rw [gf2Consistent, Cslib.Complexity.XORSAT.Dense.decide_eq_true_iff]
  refine ⟨fun ⟨_, a, ha, hh⟩ => ⟨ofList c a, ?_⟩, fun ⟨x, hx⟩ => ⟨toDenseInput_width c eqs, ?_⟩⟩
  · rw [mem_linSol_iff]
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    have he := hh ⟨listRow c 0 q.1, q.2⟩ (List.mem_map.mpr ⟨q, hq, rfl⟩)
    dsimp only [toDenseInput] at ha he
    rwa [← ofFn_ofList ha, listRow_zero, listDot_ofFn] at he
  · refine ⟨List.ofFn x, List.length_ofFn, fun e he => ?_⟩
    rcases List.mem_map.mp he with ⟨q, hq, rfl⟩
    rw [mem_linSol_iff] at hx
    simpa only [listRow_zero, listDot_ofFn] using hx (ofList c q.1, q.2)
      (List.mem_map.mpr ⟨q, hq, rfl⟩)

/-- `gf2ConsistentBitString c eqs` returns `true` if and only if `linSol c eqs` is nonempty. -/
theorem gf2ConsistentBitString_eq_true_iff (c : ℕ) (eqs : List (BitString c × Bool)) :
    gf2ConsistentBitString c eqs = true ↔ (linSol c eqs).Nonempty := by
  have heqs : (eqs.map fun p => (List.ofFn p.1, p.2)).map (fun p => (ofList c p.1, p.2)) = eqs := by
    simp [List.map_map, Function.comp_def]
  rw [gf2ConsistentBitString, gf2Consistent_eq_true_iff, heqs]

private def prefixLinSol (c : ℕ) (eqs : List (List Bool × Bool)) (acc : List Bool) :
    Finset (BitString c) :=
  linSol c ((withPrefixEqs c eqs acc).map fun p => (ofList c p.1, p.2))

private lemma mem_prefixLinSol_iff {c : ℕ} {eqs : List (List Bool × Bool)} {acc : List Bool}
    {x : BitString c} :
    x ∈ prefixLinSol c eqs acc ↔
      (∀ p ∈ eqs, ofList c p.1 ⬝ᵥ x = p.2) ∧
        ∀ i < acc.length, ofList c (listSingle c i) ⬝ᵥ x = acc.getD i false := by
  simp only [prefixLinSol, withPrefixEqs, mem_linSol_iff, List.mem_map, List.mem_append,
    List.mem_range, Prod.exists]
  constructor
  · intro h
    refine ⟨fun p hp => h _ ⟨p.1, p.2, Or.inr hp, rfl⟩, fun i hi => ?_⟩
    exact h _ ⟨listSingle c i, acc.getD i false, Or.inl ⟨i, hi, rfl⟩, rfl⟩
  · rintro ⟨heqs, hacc⟩ _ ⟨w, b, (⟨i, hi, hwb⟩ | hw), rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hwb
      exact hacc i hi
    · exact heqs _ hw

private lemma prefixLinSol_cons {c : ℕ} {eqs : List (List Bool × Bool)} {acc : List Bool}
    (b : Bool) :
    prefixLinSol c eqs (acc ++ [b]) =
      linSol c ((ofList c (listSingle c acc.length), b) ::
        (withPrefixEqs c eqs acc).map fun p => (ofList c p.1, p.2)) := by
  ext x
  simp only [linSol_cons, Finset.mem_filter]
  change x ∈ prefixLinSol c eqs (acc ++ [b]) ↔
    x ∈ prefixLinSol c eqs acc ∧ ofList c (listSingle c acc.length) ⬝ᵥ x = b
  simp only [mem_prefixLinSol_iff, List.length_append, List.length_singleton,
    Nat.lt_succ_iff_lt_or_eq]
  constructor
  · rintro ⟨heqs, hall⟩
    refine ⟨⟨heqs, fun i hi => ?_⟩, ?_⟩
    · have h := hall i (Or.inl hi)
      rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
        ← List.getD_eq_getElem?_getD] at h
    · have h := hall acc.length (Or.inr rfl)
      rwa [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero] at h
  · rintro ⟨⟨heqs, hacc⟩, hb⟩
    refine ⟨heqs, fun i hi => ?_⟩
    rcases hi with hlt | rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
        ← List.getD_eq_getElem?_getD]
      exact hacc i hlt
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.getElem?_cons_zero]
      exact hb

private lemma prefixLinSol_eq_singleton {c : ℕ} {eqs : List (List Bool × Bool)} {acc : List Bool}
    (hlen : acc.length = c) (hne : (prefixLinSol c eqs acc).Nonempty) :
    prefixLinSol c eqs acc = {ofList c acc} := by
  have huniq (x : BitString c) (hx : x ∈ prefixLinSol c eqs acc) : x = ofList c acc := by
    funext i
    have hi : i.val < acc.length := hlen ▸ i.isLt
    have heq := (mem_prefixLinSol_iff.mp hx).2 i.val hi
    rwa [listSingle_eq_ofFn_single i, ofList_ofFn, single_dotProduct, Bool.mul_eq_and,
      Bool.true_and] at heq
  obtain ⟨x, hx⟩ := hne
  exact Finset.eq_singleton_iff_unique_mem.mpr ⟨huniq x hx ▸ hx, huniq⟩

private noncomputable def sampleTail (c : ℕ) (eqs : List (List Bool × Bool)) :
    ℕ → List Bool → ProbComp (List Bool)
  | 0, acc => pure acc
  | m + 1, acc => do
    let coin ← ProbComp.uniform Bool
    sampleTail c eqs m (sampleStepBool c eqs acc acc.length coin)

private lemma eval_sampleTail (c : ℕ) (eqs : List (List Bool × Bool)) :
    ∀ (m : ℕ) (acc : List Bool),
      ProbComp.eval (sampleTail c eqs m acc) =
        (BitString.uniformList m).map fun tail =>
          (List.range m).foldl
            (fun a j => sampleStepBool c eqs a (acc.length + j) (tail.getD j false)) acc
  | 0, acc => by
    simp [sampleTail]
  | m + 1, acc => by
    dsimp only [sampleTail]
    rw [ProbComp.eval_bind, ProbComp.eval_uniform, BitString.uniformList_succ, PMF.map_bind]
    simp_rw [PMF.map_comp]
    congr 1
    funext coin
    rw [eval_sampleTail c eqs m (sampleStepBool c eqs acc acc.length coin)]
    congr 1
    funext tail
    have hlen : (sampleStepBool c eqs acc acc.length coin).length = acc.length + 1 := by
      simp [sampleStepBool]
    dsimp only [Function.comp_def]
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    simp only [Nat.add_zero, List.getD_cons_zero, hlen]
    congr 1
    funext a j
    have hidx : acc.length + 1 + j = acc.length + j.succ := by omega
    rw [hidx, List.getD_cons_succ]

private lemma eval_sampleTail_single {c : ℕ} {eqs : List (List Bool × Bool)} {m : ℕ}
    {acc : List Bool} {b : Bool}
    (hstep : ∀ coin, sampleStepBool c eqs acc acc.length coin = acc ++ [b])
    (hnext : (prefixLinSol c eqs (acc ++ [b])).Nonempty)
    (hsub : prefixLinSol c eqs (acc ++ [b]) = prefixLinSol c eqs acc)
    (hrec : ∀ hne', ProbComp.eval (sampleTail c eqs m (acc ++ [b])) =
      (Probability.PMF.uniformOfFinset (prefixLinSol c eqs (acc ++ [b])) hne').map List.ofFn)
    (hne : (prefixLinSol c eqs acc).Nonempty) :
    ((Probability.PMF.uniformOfFintype Bool).bind fun coin =>
      ProbComp.eval (sampleTail c eqs m (sampleStepBool c eqs acc acc.length coin))) =
      (Probability.PMF.uniformOfFinset (prefixLinSol c eqs acc) hne).map List.ofFn := by
  have heq : ∀ coin : Bool,
      ProbComp.eval (sampleTail c eqs m (sampleStepBool c eqs acc acc.length coin)) =
        (Probability.PMF.uniformOfFinset (prefixLinSol c eqs acc) hne).map List.ofFn := by
    intro coin
    rw [hstep coin, hrec hnext]
    congr 2
  simp only [heq, PMF.bind_const]

private lemma eval_sampleTail_eq_uniformOfFinset (c : ℕ) (eqs : List (List Bool × Bool)) :
    ∀ (m : ℕ) (acc : List Bool), acc.length + m = c →
      ∀ (hne : (prefixLinSol c eqs acc).Nonempty),
      ProbComp.eval (sampleTail c eqs m acc) =
        (Probability.PMF.uniformOfFinset (prefixLinSol c eqs acc) hne).map List.ofFn
  | 0, acc, hm, hne => by
    have hlen : acc.length = c := by omega
    have hpure : Probability.PMF.uniformOfFinset (prefixLinSol c eqs acc) hne =
        PMF.pure (ofList c acc) := by
      ext z
      simp [Probability.PMF.uniformOfFinset_apply, prefixLinSol_eq_singleton hlen hne]
    rw [sampleTail, ProbComp.eval_pure, hpure, PMF.pure_map, ofFn_ofList hlen]
  | m + 1, acc, _hm, hne => by
    let baseEqs := withPrefixEqs c eqs acc
    let a : BitString c := ofList c (listSingle c acc.length)
    let fEqs := baseEqs.map fun p => (ofList c p.1, p.2)
    have hcon_iff (b : Bool) : gf2Consistent c ((listSingle c acc.length, b) :: baseEqs) = true ↔
        (linSol c ((a, b) :: fEqs)).Nonempty :=
      gf2Consistent_eq_true_iff c _
    have hm' (b : Bool) : (acc ++ [b]).length + m = c := by
      simpa only [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 m] using
        _hm
    have hmem (b : Bool) (x : BitString c) (hx : x ∈ prefixLinSol c eqs acc)
        (hax : a ⬝ᵥ x = b) : x ∈ linSol c ((a, b) :: fEqs) :=
      (linSol_cons _ _ _).symm ▸ Finset.mem_filter.mpr ⟨hx, hax⟩
    have hdisj : (linSol c ((a, false) :: fEqs)).Nonempty ∨
        (linSol c ((a, true) :: fEqs)).Nonempty := by
      obtain ⟨x, hx⟩ := hne
      cases hax : a ⬝ᵥ x
      · exact Or.inl ⟨x, hmem false x hx hax⟩
      · exact Or.inr ⟨x, hmem true x hx hax⟩
    dsimp only [sampleTail]
    rw [ProbComp.eval_bind, ProbComp.eval_uniform]
    by_cases h0 : gf2Consistent c ((listSingle c acc.length, false) :: baseEqs) = true
    · by_cases h1 : gf2Consistent c ((listSingle c acc.length, true) :: baseEqs) = true
      · have hne' : (linSol c fEqs).Nonempty := hne
        change _ = PMF.map List.ofFn (Probability.PMF.uniformOfFinset (linSol c fEqs) hne')
        rw [uniform_linSol_disintegrate hne' a ((hcon_iff false).mp h0) ((hcon_iff true).mp h1),
          PMF.map_bind]
        congr 1
        funext coin
        have hstep : sampleStepBool c eqs acc acc.length coin = acc ++ [coin] := by
          simp [sampleStepBool, baseEqs, h0, h1]
        have hneR : (linSol c ((a, coin) :: fEqs)).Nonempty := by
          cases coin <;> exact (hcon_iff _).mp (by assumption)
        have hneC : (prefixLinSol c eqs (acc ++ [coin])).Nonempty :=
          (prefixLinSol_cons coin).symm ▸ hneR
        rw [hstep, eval_sampleTail_eq_uniformOfFinset c eqs m (acc ++ [coin]) (hm' coin) hneC]
        congr 2
        exact prefixLinSol_cons coin
      · refine eval_sampleTail_single (b := false)
          (fun _ => by simp [sampleStepBool, baseEqs, h0, h1])
          ((prefixLinSol_cons false).symm ▸ (hcon_iff false).mp h0)
          ((prefixLinSol_cons false).trans
            (linSol_cons_eq_self_of_empty (b := false) fun h => h1 ((hcon_iff true).mpr h)))
          (fun hne' => eval_sampleTail_eq_uniformOfFinset c eqs m (acc ++ [false])
            (hm' false) hne') hne
    · have hnot0 : ¬(linSol c ((a, false) :: fEqs)).Nonempty := fun h => h0 ((hcon_iff false).mpr h)
      refine eval_sampleTail_single (b := true) (fun _ => by simp [sampleStepBool, baseEqs, h0])
        ((prefixLinSol_cons true).symm ▸ hdisj.resolve_left hnot0)
        ((prefixLinSol_cons true).trans
          (linSol_cons_eq_self_of_empty (b := true) (by simpa using hnot0)))
        (fun hne' => eval_sampleTail_eq_uniformOfFinset c eqs m (acc ++ [true])
          (hm' true) hne') hne

/-- On a consistent word system, `sampleGF2Affine c eqs` returns `some (List.ofFn x)` with `x`
distributed uniformly on `linSol`. -/
theorem eval_sampleGF2Affine_of_nonempty {c : ℕ} {eqs : List (List Bool × Bool)}
    (hne : (linSol c (eqs.map fun p => (ofList c p.1, p.2))).Nonempty) :
    ProbComp.eval (sampleGF2Affine c eqs) =
      (Probability.PMF.uniformOfFinset
        (linSol c (eqs.map fun p => (ofList c p.1, p.2))) hne).map
          fun x => some (List.ofFn x) := by
  have hcon : gf2Consistent c eqs = true := (gf2Consistent_eq_true_iff c eqs).mpr hne
  have htail : ProbComp.eval (sampleTail c eqs c []) =
      (BitString.uniformList c).map (sampleGF2WordWithSeed c eqs) := by
    have h := eval_sampleTail c eqs c []
    simp only [List.length_nil, Nat.zero_add] at h
    exact h
  have hnil : prefixLinSol c eqs [] = linSol c (eqs.map fun p => (ofList c p.1, p.2)) := by
    simp [prefixLinSol, withPrefixEqs]
  have hne0 : (prefixLinSol c eqs []).Nonempty := by simpa [hnil] using hne
  have hfin := eval_sampleTail_eq_uniformOfFinset c eqs c [] (by simp) hne0
  rw [sampleGF2Affine, ProbComp.eval_map, BitString.eval_sampleList]
  have hseed : (BitString.uniformList c).map (sampleGF2AffineWithSeed c eqs) =
      ((BitString.uniformList c).map (sampleGF2WordWithSeed c eqs)).map some := by
    rw [PMF.map_comp]
    congr 1
    funext seed
    simp [sampleGF2AffineWithSeed, hcon]
  rw [hseed, ← htail, hfin, PMF.map_comp]
  congr 2

/-- On an inconsistent word system, `sampleGF2Affine c eqs` equals `PMF.pure none`. -/
theorem eval_sampleGF2Affine_eq_pure_none {c : ℕ} {eqs : List (List Bool × Bool)}
    (he : linSol c (eqs.map fun p => (ofList c p.1, p.2)) = ∅) :
    ProbComp.eval (sampleGF2Affine c eqs) = PMF.pure none := by
  have hfalse : gf2Consistent c eqs = false := by
    rw [Bool.eq_false_iff, ne_eq, gf2Consistent_eq_true_iff, he]
    exact Finset.not_nonempty_empty
  rw [sampleGF2Affine, ProbComp.eval_map, BitString.eval_sampleList]
  trans (BitString.uniformList c).map (fun _ => (none : Option (List Bool)))
  · congr 1
    funext seed
    simp [sampleGF2AffineWithSeed, hfalse]
  · exact PMF.map_const _ _

end Correctness

/-! ### Uniform polynomial-time and strict-PPT certificates -/

section Complexity

open Turing.MultiTapeTM.ComputableInPolyTime

private lemma computableInPolyTime_gf2Consistent_raw :
    ComputableInPolyTime (fun p : ℕ × List (List Bool × Bool) => gf2Consistent p.1 p.2)
      (encProd encUnary encGF2AffineEqs) encBool := by
  let encPair : (ℕ × List (List Bool × Bool)) × (List Bool × Bool) ↪ List Bool :=
    encProd (encProd encUnary encGF2AffineEqs) (encProd encBits encBool)
  have hrow : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool × Bool)) × (List Bool × Bool) =>
        (⟨listRow q.1.1 0 q.2.1, q.2.2⟩ : Cslib.Complexity.XORSAT.Dense.Row))
      encPair Cslib.Complexity.XORSAT.Dense.encRow :=
    Cslib.Complexity.XORSAT.Dense.encRow_mk_polyTime
      (bitsRowWithInput (by fun_prop) (const 0) (by fun_prop)) (by fun_prop)
  have hlst : ComputableInPolyTime (fun p : ℕ × List (List Bool × Bool) => p.2)
      (encProd encUnary encGF2AffineEqs) encGF2AffineEqs := by
    fun_prop
  have hrows : ComputableInPolyTime
      (fun p : ℕ × List (List Bool × Bool) => (toDenseInput p.1 p.2).rows)
      (encProd encUnary encGF2AffineEqs) Cslib.Complexity.XORSAT.Dense.encSystem :=
    mapWithInput hlst hrow
  have hwid : ComputableInPolyTime (fun p : ℕ × List (List Bool × Bool) => p.1)
      (encProd encUnary encGF2AffineEqs) encUnary := by
    polytime
  exact Cslib.Complexity.XORSAT.Dense.computableInPolyTime_decide.comp
    (Cslib.Complexity.XORSAT.Dense.encInput_mk_polyTime hwid hrows)

/-- Decide `gf2Consistent` in uniform polynomial time with unary variable count `c`. -/
@[fun_prop]
theorem computableInPolyTime_gf2Consistent {α : Type} {encode : α ↪ List Bool}
    {c : α → ℕ} {eqs : α → List (List Bool × Bool)}
    (hc : ComputableInPolyTime c encode encUnary)
    (heqs : ComputableInPolyTime eqs encode encGF2AffineEqs) :
    ComputableInPolyTime (fun a => gf2Consistent (c a) (eqs a)) encode encBool :=
  computableInPolyTime_gf2Consistent_raw.comp (hc.prod heqs)

private lemma computableInPolyTime_withPrefixEqs :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool × Bool)) × List Bool => withPrefixEqs p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encGF2AffineEqs) encBits) encGF2AffineEqs := by
  polytime [withPrefixEqs]

private lemma computableInPolyTime_sampleStepBool :
    ComputableInPolyTime
      (fun p : (((ℕ × List (List Bool × Bool)) × List Bool) × List Bool) × ℕ =>
        sampleStepBool p.1.1.1.1 p.1.1.1.2 p.1.2 p.2 (p.1.1.2.getD p.2 false))
      (encProd (encProd (encProd (encProd encUnary encGF2AffineEqs) encBits) encBits) encUnary)
      encBits := by
  unfold sampleStepBool
  let encIn :=
    encProd (encProd (encProd (encProd encUnary encGF2AffineEqs) encBits) encBits) encUnary
  have hc : ComputableInPolyTime
      (fun p : (((ℕ × List (List Bool × Bool)) × List Bool) × List Bool) × ℕ => p.1.1.1.1)
      encIn encUnary := by
    fun_prop
  have huIn : ComputableInPolyTime
      (fun p : (((ℕ × List (List Bool × Bool)) × List Bool) × List Bool) × ℕ => (p.1.1.1.1, p.2))
      encIn (encProd encUnary encUnary) := by
    fun_prop
  have hbaseIn : ComputableInPolyTime
      (fun p : (((ℕ × List (List Bool × Bool)) × List Bool) × List Bool) × ℕ =>
        (p.1.1.1, p.1.2))
      encIn (encProd (encProd encUnary encGF2AffineEqs) encBits) := by
    fun_prop
  have hacc : ComputableInPolyTime
      (fun p : (((ℕ × List (List Bool × Bool)) × List Bool) × List Bool) × ℕ => p.1.2)
      encIn encBits := by
    fun_prop
  have hcons (b : Bool) : ComputableInPolyTime
      (fun p => gf2Consistent p.1.1.1.1 ((listSingle p.1.1.1.1 p.2, b) ::
        withPrefixEqs p.1.1.1.1 p.1.1.1.2 p.1.2)) encIn encBool :=
    computableInPolyTime_gf2Consistent hc ((cons (encProd encBits encBool)).comp
      (((bitsSingle.comp huIn).prod (const b)).prod
        (computableInPolyTime_withPrefixEqs.comp hbaseIn)))
  have hcoin : ComputableInPolyTime (fun p => p.1.1.2.getD p.2 false) encIn encBool := by
    polytime
  have hbit := ite' (hcons false) (ite' (hcons true) hcoin (const false)) (const true)
  exact bitsAppend hacc (listToBits.comp ((cons encBool).comp (hbit.prod (const []))))

private lemma computableInPolyTime_sampleGF2WordWithSeed :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool × Bool)) × List Bool =>
        sampleGF2WordWithSeed p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encGF2AffineEqs) encBits) encBits := by
  unfold sampleGF2WordWithSeed
  have hrng : ComputableInPolyTime
      (fun p : (ℕ × List (List Bool × Bool)) × List Bool => List.range p.1.1)
      (encProd (encProd encUnary encGF2AffineEqs) encBits) (encList encUnary) := by
    polytime
  refine foldlWith_of_bounded_growth id' hrng (const [])
    computableInPolyTime_sampleStepBool (growth := fun _ => 1) (PolyBounded.const 1)
    fun p acc idx _ => ?_
  simp only [sampleStepBool, encBits_apply, List.length_append, List.length_singleton, Nat.le_refl]

private lemma computableInPolyTime_sampleGF2AffineWithSeed :
    ComputableInPolyTime
      (fun p : (ℕ × List (List Bool × Bool)) × List Bool =>
        sampleGF2AffineWithSeed p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encGF2AffineEqs) encBits) (encSilentOption encBits) := by
  have _ := computableInPolyTime_sampleGF2WordWithSeed
  polytime [sampleGF2AffineWithSeed]

/-- `sampleGF2Affine` runs in uniform strict probabilistic polynomial time when `c` is unary. -/
@[fun_prop]
theorem isPPTOn_sampleGF2Affine {α : Type} {encode : α ↪ List Bool}
    {c : α → ℕ} {eqs : α → List (List Bool × Bool)}
    (hc : ComputableInPolyTime c encode encUnary)
    (heqs : ComputableInPolyTime eqs encode encGF2AffineEqs) :
    IsPPTOn encode (encSilentOption encBits) (fun a => sampleGF2Affine (c a) (eqs a)) :=
  IsPPTOn.of_seeded hc
    (computableInPolyTime_sampleGF2AffineWithSeed.comp
      (((hc.comp (fst encode encBits)).prod (heqs.comp (fst encode encBits))).prod
        (snd encode encBits)))

end Complexity

end Cslib.Crypto.Protocols.UC.HCom
