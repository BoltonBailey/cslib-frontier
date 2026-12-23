/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Reduction.LocalSelfReducibility
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Tabulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.UnaryHeader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderWordMachines
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.VariableBase
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Tactic.LogSpace

/-!
# Transfer of local logspace self-reducibility to autoreducibility

This module proves Lemma 3.3 of [GlasserNguyenReitwiessnerSelmanWitek2013], expanded ECCC
TR13-047 (18 March 2013), printed pages 6–7: transferring local logspace self-reducibility of a
bitstring language `B` along reductions `A ≤_m^L B ≤_r^L A` yields logspace autoreducibility of
`A`, for all four reduction families of Lemma 3.3 (with the bounded clauses stated at their natural
`k`-query generality, specializing at `k = 2`) and the conjunctive duals of clauses 3 and 4.

## Main results

* `Cslib.Complexity.LogSpaceTruthTableSelfReducible.logSpaceTruthTableAutoreducible_of_reducible`:
  Lemma 3.3(1): `A ≤_m^L B ≤_tt^L A` and `B` locally `tt`-self-reducible implies `A` is
  `tt`-autoreducible in logarithmic space.
* `Cslib.Complexity.LogSpaceKTruthTableSelfReducible.logSpaceKTruthTableAutoreducible_of_reducible`:
  Lemma 3.3(2) (for arbitrary `k : ℕ`, specializing at `k = 2`): `A ≤_m^L B ≤_{1-tt}^L A` and
  `B` locally `k-tt`-self-reducible implies `A` is `k-tt`-autoreducible in logarithmic space.
* `Cslib.Complexity.LogSpaceDTTSelfReducible.logSpaceDTTAutoreducible_of_reducible` and
  `Cslib.Complexity.LogSpaceCTTSelfReducible.logSpaceCTTAutoreducible_of_reducible`:
  Lemma 3.3(3) and its conjunctive dual.
* `Cslib.Complexity.LogSpaceKDTTSelfReducible.logSpaceKDTTAutoreducible_of_reducible` and
  `Cslib.Complexity.LogSpaceKCTTSelfReducible.logSpaceKCTTAutoreducible_of_reducible`:
  Lemma 3.3(4) (for `1 ≤ k` and arbitrary `l : ℕ`, specializing at `k = 2`) and its conjunctive
  dual.

## Source mapping

Source: [GlasserNguyenReitwiessnerSelmanWitek2013], expanded ECCC TR13-047 (18 March 2013),
Lemma 3.3, printed pages 6–7.

* `A : Set α` carries an arbitrary injective encoding `encA : α ↪ List Bool`, while the
  intermediate locally self-reducible language `B : Set (List Bool)` is on bit strings `encBits`
  (matching the paper's word-language setting, so every prefix-preserving suffix word lies in `B`'s
  domain).
* In clause (1), rather than building a general adaptive logspace oracle machine and applying
  Proposition 2.1, the autoreduction pre-queries the polynomial rectangular grid of all
  `2 ^ ⌈log₂ |f a|⌉ ≤ 2 |f a| + 1` suffixes in the local suffix window (filtering out self-queries)
  and executes the lexicographically decreasing suffix loop in logarithmic space via
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.exists_loopWith_of_invariant`.
* Clauses (2) and (4) are stated at their natural `k`-query generality (`k : ℕ` for `k-tt`, and
  `1 ≤ k` with arbitrary `l : ℕ` for `k * l`-bounded `dtt`/`ctt`), specializing directly to the
  paper's `k = 2` clauses.
* Clauses (3) and (4) use the library's pure-OR `LogSpaceDTTAutoreducible` /
  `LogSpaceKDTTAutoreducible` (where an empty disjunction is `false`, unlike the paper's tagged
  `0`/`1` constant output), so they require the sharp non-singleton hypothesis
  `∀ a ∈ A, ∃ y ∈ A, y ≠ a` (cf. `not_logSpaceDTTAutoreducible_singleton`); the conjunctive duals
  require the sharp non-co-singleton hypothesis `∀ a ∉ A, ∃ n ∉ A, n ≠ a`.
* Concrete complete self-reducible languages for `NL`, `P`, and circuit classes (Lemma 3.4,
  Theorem 3.5) and Sections 4–5 remain open.

## References

* [C. Glaßer, D. T. Nguyen, C. Reitwießner, A. L. Selman and M. Witek,
  *Autoreducibility of Complete Sets for Log-Space and Polynomial-Time Reductions*]
  [GlasserNguyenReitwiessnerSelmanWitek2013]
-/

public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Cslib.BitString

/-! ### Ceiling-logarithm, binary-word, and selection helpers -/

@[local fun_prop]
private theorem computableInLogSpace_clogTwo {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInLogSpace f encIn encUnary) :
    ComputableInLogSpace (fun a => Nat.clog 2 (f a)) encIn encUnary :=
  (ComputableInLogSpace.unarySize (ComputableInLogSpace.unarySub hf (.const 1))).congr_fun
    fun a => Nat.clog_two_eq_size_pred (f a)

private def localCut (w : List Bool) : ℕ :=
  w.length - Nat.clog 2 w.length

private theorem length_drop_localCut {u w : List Bool} (hlen : u.length = w.length) :
    (u.drop (localCut w)).length = Nat.clog 2 w.length := by
  have := Nat.clog_le_self 2 w.length
  simp only [List.length_drop, hlen, localCut]
  omega

private theorem localCut_take_child {base w child : List Bool}
    (hwlen : w.length = base.length) (hwtake : w.take (localCut base) = base.take (localCut base))
    (hloc : LocalSelfReductionQuery w child) :
    child.take (localCut base) = base.take (localCut base) := by
  have h := hloc.2.2
  rw [hwlen] at h
  exact h.trans hwtake

private theorem dep_update_spec {α : Type} {A : Set α} {B : Set (List Bool)} {f : α → List Bool}
    (hA_f : ∀ a, a ∈ A ↔ f a ∈ B) {a : α} {w : List Bool} {mv val : Bool} (dep : Bool → Bool)
    [Decidable (a ∈ A)] [Decidable (w ∈ B)]
    (hval : val = decide (w ∈ B)) (hfalse : mv = false → w = f a)
    (htrue : mv = true → dep false ≠ dep true ∧ decide (w ∈ B) = dep (decide (a ∈ A))) :
    (if mv then dep val else val) = decide (a ∈ A) := by
  rw [hval]
  cases mv
  · obtain rfl := hfalse rfl
    exact Bool.eq_iff_iff.mpr (by simpa using (hA_f a).symm)
  · obtain ⟨hne, hspec⟩ := htrue rfl
    exact (unary_bool_dependency_update dep hne hspec).symm

@[local fun_prop]
private theorem computableInLogSpace_localCut {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → List Bool} (hw : ComputableInLogSpace w encIn encBits) :
    ComputableInLogSpace (fun a => localCut (w a)) encIn encUnary := by
  logspace [localCut]

@[local fun_prop]
private theorem computableInLogSpace_boolNe {γ : Type} {encIn : γ ↪ List Bool}
    {c₁ c₂ : γ → Bool}
    (h₁ : ComputableInLogSpace c₁ encIn encBool) (h₂ : ComputableInLogSpace c₂ encIn encBool) :
    ComputableInLogSpace (fun a => c₁ a != c₂ a) encIn encBool :=
  (ComputableInLogSpace.of_finite (encIn := encProd encBool encBool)
    fun x : Bool × Bool => x.1 != x.2).comp' (.pair h₁ h₂)

@[local fun_prop]
private theorem computableInLogSpace_singletonBits {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → Bool} (hc : ComputableInLogSpace c encIn encBool) :
    ComputableInLogSpace (fun a => [c a]) encIn encBits :=
  (ComputableInLogSpace.of_finite (encIn := encBool) (encMid := encBits)
    fun b : Bool => [b]).comp' hc

@[local fun_prop]
private theorem computableInLogSpace_bitsGetD_unary {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → List Bool} {i : γ → ℕ}
    (hw : ComputableInLogSpace w encIn encBits) (hi : ComputableInLogSpace i encIn encUnary) :
    ComputableInLogSpace (fun a => ((w a)[i a]?).getD false) encIn encBool :=
  (ComputableInLogSpace.optionGetD false).comp'
    (computableInLogSpace_bitsGetElem?.comp' (.pair hw (ComputableInLogSpace.unaryToBinary hi)))

@[local fun_prop]
private theorem computableInLogSpace_mapToBits_range {γ : Type} {encIn : γ ↪ List Bool}
    {count : γ → ℕ} {f : γ → ℕ → Bool}
    (hcount : ComputableInLogSpace count encIn encUnary)
    (hf : ComputableInLogSpace (fun p : γ × ℕ => f p.1 p.2) (encProd encIn encUnary) encBool) :
    ComputableInLogSpace (fun a => (List.range (count a)).map (f a)) encIn encBits :=
  ComputableInLogSpace.mapToBits_range hcount hf

private def altPair {α : Type} [DecidableEq α] (x₀ x₁ a : α) : α :=
  if a = x₀ then x₁ else x₀

@[local fun_prop]
private theorem computableInLogSpace_altPair {α : Type} [DecidableEq α] (encA : α ↪ List Bool)
    (x₀ x₁ : α) : ComputableInLogSpace (altPair x₀ x₁) encA encA := by
  logspace [altPair]

private theorem altPair_ne {α : Type} [DecidableEq α] {x₀ x₁ : α} (hne : x₀ ≠ x₁) (a : α) :
    altPair x₀ x₁ a ≠ a := by
  dsimp only [altPair]
  split_ifs with h
  · exact fun heq => hne (heq.trans h).symm
  · exact fun heq => h heq.symm

private theorem altPair_mem {α : Type} [DecidableEq α] {A : Set α} {x₀ x₁ : α}
    (h₀ : x₀ ∈ A) (h₁ : x₁ ∈ A) (a : α) : altPair x₀ x₁ a ∈ A := by
  dsimp only [altPair]
  split_ifs <;> assumption

private theorem div_mod_stride (u : ℕ) {M i : ℕ} (hM : 0 < M) (hi : i < M) :
    (u * M + i) / M = u ∧ (u * M + i) % M = i :=
  ⟨by rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hi, add_zero],
   by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]⟩

private theorem polyStride_gt {rB : List Bool → ℕ} {C D m : ℕ}
    (hCD : ∀ w, (encUnary (rB w)).length ≤ C * ((encBits w).length + 1) ^ D)
    {w : List Bool} (hw : w.length = m) :
    rB w < C * (m + 1) ^ D + 1 := by
  have hle : rB w ≤ C * (w.length + 1) ^ D := by
    simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hCD w
  rw [hw] at hle
  omega

@[local fun_prop]
private theorem computableInLogSpace_twoPowClogTwo {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ℕ} (hf : ComputableInLogSpace f encIn encUnary) :
    ComputableInLogSpace (fun a => 2 ^ Nat.clog 2 (f a)) encIn encUnary := by
  have hbin : ComputableInLogSpace (fun a => 2 ^ Nat.clog 2 (f a)) encIn encNat :=
    (show ComputableInLogSpace
        (fun a => List.replicate (Nat.clog 2 (f a)) false ++ [true]) encIn encBits by
      logspace).congr fun a => by rw [encNat_two_pow, encBits_apply]
  exact hbin.toUnary_of_polyBounded
    (by simpa only [encUnary_apply, List.length_replicate] using hf.polyBounded_length.two_pow_clog)

@[local fun_prop]
private theorem computableInLogSpace_bitsReverse :
    ComputableInLogSpace (List.reverse : List Bool → List Bool) encBits encBits := by
  refine (ComputableInLogSpace.mapToBits_range ComputableInLogSpace.bitsLength
    (f := fun p : List Bool × ℕ => (p.1[p.1.length - 1 - p.2]?).getD false)
    (by logspace)).congr_fun fun w => List.ext_getElem (by simp) fun i h₁ _ => ?_
  rw [List.length_reverse] at h₁
  have hlt : w.length - 1 - i < w.length := by omega
  simp [List.getElem_reverse, List.getElem?_eq_getElem hlt]

private theorem bits_binaryValue_cons_true (t : List Bool) :
    (binaryValue (true :: t)).bits = (true :: t).reverse := by
  induction t using List.reverseRecOn with
  | nil => rfl
  | append_singleton t b ih =>
    have hpos : 0 < binaryValue (true :: t) := by
      have hne : (binaryValue (true :: t)).bits ≠ [] := by simp [ih]
      rcases Nat.eq_zero_or_pos (binaryValue (true :: t)) with h0 | hpos
      · simp [h0] at hne
      · exact hpos
    rw [show true :: (t ++ [b]) = (true :: t) ++ [b] from rfl, binaryValue_snoc,
      List.reverse_append, List.reverse_singleton, List.singleton_append]
    cases b
    · simpa only [Bool.toNat_false, Nat.add_zero, Nat.bit0_bits _ hpos.ne'] using
        congrArg (false :: ·) ih
    · simpa only [Bool.toNat_true, Nat.bit1_bits] using congrArg (true :: ·) ih

private theorem bits_binaryValue (w : List Bool) :
    (binaryValue w).bits = (w.dropWhile (!·)).reverse := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    cases b
    · have h0 : binaryValue (false :: t) = binaryValue t :=
        binaryValue_replicate_false_append 1 t
      simpa [h0] using ih
    · simpa using bits_binaryValue_cons_true t

private theorem computableInLogSpace_binaryValue :
    ComputableInLogSpace binaryValue encBits encNat := by
  have hdrop : ComputableInLogSpace (fun w : List Bool => w.dropWhile (!·)) encBits encBits :=
    dropFalsesT.computableInLogSpace fun w => (dropFalsesT_run w).symm
  exact (computableInLogSpace_bitsReverse.comp' hdrop).congr fun w => by
    rw [encNat_apply, encBits_apply, bits_binaryValue]

@[local fun_prop]
private theorem computableInLogSpace_binaryWord {γ : Type} {encIn : γ ↪ List Bool}
    {width value : γ → ℕ}
    (hw : ComputableInLogSpace width encIn encUnary)
    (hv : ComputableInLogSpace value encIn encUnary) :
    ComputableInLogSpace (fun a => binaryWord (width a) (value a)) encIn encBits := by
  have hbits : ComputableInLogSpace (fun a => (value a).bits) encIn encBits :=
    (ComputableInLogSpace.unaryToBinary hv).encoding_comp
  change ComputableInLogSpace
    (fun a => List.replicate (width a - (value a).bits.length) false ++ (value a).bits.reverse)
    encIn encBits
  logspace

private def selectNthTrue (p : List Bool × ℕ) : ℕ :=
  ((List.range p.1.length).map fun t => decide (p.2 < (p.1.take (t + 1)).count true)).findIdx id

@[local fun_prop]
private theorem computableInLogSpace_selectNthTrue :
    ComputableInLogSpace selectNthTrue (encProd encBits encUnary) encUnary := by
  logspace [selectNthTrue]

private theorem count_take_succ (w : List Bool) {t : ℕ} (ht : t < w.length) :
    (w.take (t + 1)).count true = (w.take t).count true + (w[t]).toNat := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, List.count_append]
  cases w[t] <;> simp

private theorem selectNthTrue_lt {w : List Bool} {k : ℕ} (hk : k < w.count true) :
    selectNthTrue (w, k) < w.length := by
  rcases w with _ | ⟨b, ws⟩
  · simp at hk
  · have hmem : true ∈ (List.range (b :: ws).length).map
        fun t => decide (k < ((b :: ws).take (t + 1)).count true) :=
      List.mem_map.mpr ⟨ws.length, List.mem_range.mpr (Nat.lt_succ_self _), by
        simpa [List.take_of_length_le (by simp : (b :: ws).length ≤ ws.length + 1)] using hk⟩
    simpa [selectNthTrue] using List.findIdx_lt_length (p := id) |>.mpr ⟨true, hmem, rfl⟩

private theorem selectNthTrue_getElem {w : List Bool} {k : ℕ} (hk : k < w.count true) :
    w[selectNthTrue (w, k)]'(selectNthTrue_lt hk) = true := by
  set bits := (List.range w.length).map fun t => decide (k < (w.take (t + 1)).count true)
  have ht_lt : bits.findIdx id < w.length := selectNthTrue_lt hk
  have hbits_lt : bits.findIdx id < bits.length := by simpa [bits] using ht_lt
  have hcur : k < (w.take (bits.findIdx id + 1)).count true := by
    have h := List.findIdx_getElem (p := id) (xs := bits) (w := hbits_lt)
    simpa [bits] using h
  have hprev_le : (w.take (bits.findIdx id)).count true ≤ k := by
    rcases hft : bits.findIdx id with _ | m
    · simp
    · have hm := List.not_of_lt_findIdx (p := id) (xs := bits) (i := m) (by omega)
      simpa [bits] using hm
  have hstep := count_take_succ w ht_lt
  cases hw : w[bits.findIdx id]'ht_lt
  · simp only [hw, Bool.toNat_false, Nat.add_zero] at hstep
    omega
  · exact hw

private theorem selectNthTrue_count_take {w : List Bool} {t : ℕ} (ht : t < w.length)
    (hwt : w[t] = true) :
    (w.take t).count true < w.count true ∧ selectNthTrue (w, (w.take t).count true) = t := by
  set k := (w.take t).count true
  have hstep := count_take_succ w ht
  rw [hwt, Bool.toNat_true] at hstep
  have hk_lt : k < w.count true :=
    Nat.lt_of_lt_of_le (by omega : k < (w.take (t + 1)).count true)
      (List.Sublist.count_le true (List.take_sublist (t + 1) w))
  refine ⟨hk_lt, ?_⟩
  set bits := (List.range w.length).map fun j => decide (k < (w.take (j + 1)).count true)
  have hlt : bits.findIdx id < bits.length := by
    simpa [selectNthTrue, bits] using selectNthTrue_lt hk_lt
  have hft_le : bits.findIdx id ≤ t := by
    by_contra hgt
    have ht_prev := List.not_of_lt_findIdx (p := id) (xs := bits) (i := t) (by omega)
    simp only [bits, List.getElem_map, List.getElem_range, id_eq, decide_eq_false_iff_not, not_lt]
      at ht_prev
    omega
  have ht_le : t ≤ bits.findIdx id := by
    by_contra hgt
    have hmono : (w.take (bits.findIdx id + 1)).count true ≤ (w.take t).count true :=
      List.Sublist.count_le true (List.take_sublist_take_left (l := w) (by omega))
    have hcur : k < (w.take (bits.findIdx id + 1)).count true := by
      simpa [bits] using List.findIdx_getElem (p := id) (xs := bits) (w := hlt)
    omega
  exact Nat.le_antisymm hft_le ht_le

private theorem count_map_range_lt (n c : ℕ) (hc : c ≤ n) :
    ((List.range n).map fun i => decide (i < c)).count true = c := by
  induction n generalizing c with
  | zero => simp [Nat.le_zero.mp hc]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.count_append, List.map_singleton]
    by_cases hcn : c ≤ n
    · simp [ih c hcn, show ¬ n < c by omega]
    · obtain rfl : c = n + 1 := by omega
      have hmap : ((List.range n).map fun i => decide (i < n + 1)) =
          (List.range n).map fun i => decide (i < n) :=
        List.map_congr_left fun i hi => by
          have := List.mem_range.mp hi
          simp [this, Nat.lt_succ_of_lt this]
      rw [hmap, ih n le_rfl]
      simp

private theorem count_mask_blocks (N M : ℕ) (hM : 0 < M) (g : ℕ → ℕ)
    (hg : ∀ j < N, g j ≤ M) :
    ((List.range (N * M)).map fun t => decide (t % M < g (t / M))).count true =
      ∑ j ∈ Finset.range N, g j := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append, List.count_append,
      ih fun j hj => hg j (Nat.lt_succ_of_lt hj), Finset.sum_range_succ, List.map_map]
    congr 1
    have hmap : ((List.range M).map fun i =>
        decide ((n * M + i) % M < g ((n * M + i) / M))) =
        (List.range M).map fun i => decide (i < g n) :=
      List.map_congr_left fun i hi => by
        obtain ⟨hdiv, hmod⟩ := div_mod_stride n hM (List.mem_range.mp hi)
        rw [hdiv, hmod]
    simpa only [Function.comp_def, hmap] using
      count_map_range_lt M (g n) (hg n (Nat.lt_succ_self n))

private theorem mask_select_spec {N M : ℕ} (hM : 0 < M) {g : ℕ → ℕ} {k : ℕ}
    (hk : k < ((List.range (N * M)).map fun t => decide (t % M < g (t / M))).count true) :
    let t := selectNthTrue ((List.range (N * M)).map fun t => decide (t % M < g (t / M)), k)
    t / M < N ∧ t % M < g (t / M) := by
  set mask := (List.range (N * M)).map fun t => decide (t % M < g (t / M))
  have ht : selectNthTrue (mask, k) < N * M := by simpa [mask] using selectNthTrue_lt hk
  exact ⟨(Nat.div_lt_iff_lt_mul hM).mpr ht, by simpa [mask] using selectNthTrue_getElem hk⟩

private theorem lex_drop_of_take_eq {u v : List Bool} {c : ℕ}
    (htake : u.take c = v.take c) (hlex : List.Lex (· < ·) u v) :
    List.Lex (· < ·) (u.drop c) (v.drop c) := by
  induction c generalizing u v with
  | zero => simpa using hlex
  | succ c ih =>
    cases hlex with
    | nil => simp at htake
    | rel hab =>
      simp only [List.take_succ_cons, List.cons.injEq] at htake
      exact absurd htake.1 (ne_of_lt hab)
    | cons hrest =>
      simp only [List.take_succ_cons, List.cons.injEq] at htake
      exact ih htake.2 hrest

/-! ### Generic logspace local self-reduction descent -/

private structure DescentState where
  suffix : List Bool
  moved : Bool

private enc_structure encDescentState : DescentState logspace where
  suffix : encBits,
  moved : encBool

@[local fun_prop]
private theorem encDescentState_mk_logSpace {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → List Bool} {m : γ → Bool}
    (hs : ComputableInLogSpace s encIn encBits) (hm : ComputableInLogSpace m encIn encBool) :
    ComputableInLogSpace (fun a => DescentState.mk (s a) (m a)) encIn encDescentState :=
  (hs.pair hm).congr fun _ => rfl

private theorem length_encDescentState (s : DescentState) :
    (encDescentState s).length = 2 * s.suffix.length + 2 := by
  simp [encDescentState_apply, encDescentStateFields]

private theorem clogTwo_poly_le_log {γ : Type} {encC : γ ↪ List Bool} {base : γ → List Bool}
    (hbase : ComputableInLogSpace base encC encBits) :
    ∃ K : ℕ, ∀ c : γ, Nat.clog 2 (base c).length ≤ K * (Nat.log2 (encC c).length + 1) := by
  obtain ⟨A, D, hA⟩ := hbase.polyBounded_length.exists_le
  refine ⟨Nat.size A + 2 * D + 1, fun c => ?_⟩
  have hlen : (base c).length ≤ A * ((encC c).length + 1) ^ D := by
    simpa only [encBits_apply] using hA c
  have hclog_le : Nat.clog 2 (base c).length ≤ (encNat (base c).length).length := by
    rw [Nat.clog_two_eq_size_pred, encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le_size (Nat.sub_le _ 1)
  exact hclog_le.trans (length_encNat_le_of_le_mul_pow hlen)

private theorem word_take_drop_of_suffix_length (w s : List Bool)
    (hs : s.length = Nat.clog 2 w.length) :
    let v := w.take (localCut w) ++ s.take (Nat.clog 2 w.length)
    v.length = w.length ∧ v.take (localCut w) = w.take (localCut w) ∧ v.drop (localCut w) = s := by
  have hclog := Nat.clog_le_self 2 w.length
  have hpre : (w.take (localCut w)).length = localCut w := List.length_take_of_le (Nat.sub_le _ _)
  have hst : s.take (Nat.clog 2 w.length) = s := List.take_of_length_le hs.le
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_append, hpre, hst, hs]
    dsimp only [localCut]
    omega
  · simp only [hst, List.take_append_of_le_length hpre.ge, List.take_take, Nat.min_self]
  · simp only [hst, List.drop_append_of_le_length hpre.ge, List.drop_eq_nil_of_le hpre.le,
      List.nil_append]

/-- Generic logspace descent along a local self-reduction `(rS, qS)` from `base c`: repeatedly
moves to the first active local child satisfying `cond (c, child)` until no active child satisfies
`cond`. Because only the `⌈log₂ |base c|⌉`-bit suffix changes and strictly decreases in
lexicographic order, `ComputableInSpaceWithOutput.exists_loopWith_of_invariant` executes the loop in
logarithmic space. -/
private theorem localDescent_exists_logSpace {γ : Type} {encC : γ ↪ List Bool}
    {base : γ → List Bool} {rS : List Bool → ℕ} {qS : List Bool × ℕ → List Bool}
    {cond : γ × List Bool → Bool}
    (hbase : ComputableInLogSpace base encC encBits)
    (hrS : ComputableInLogSpace rS encBits encUnary)
    (hqS : ComputableInLogSpace qS (encProd encBits encUnary) encBits)
    (hlocal : ∀ w j, j < rS w → LocalSelfReductionQuery w (qS (w, j)))
    (hcond : ComputableInLogSpace cond (encProd encC encBits) encBool) :
    ∃ (finalWord : γ → List Bool) (moved : γ → Bool),
      ComputableInLogSpace finalWord encC encBits ∧
      ComputableInLogSpace moved encC encBool ∧
      (∀ c, Relation.ReflTransGen
        (fun u v => ∃ j < rS u, v = qS (u, j) ∧ cond (c, v) = true) (base c) (finalWord c)) ∧
      (∀ c, moved c = false → finalWord c = base c) ∧
      (∀ c, moved c = true → cond (c, finalWord c) = true) ∧
      (∀ c, ∀ j < rS (finalWord c), cond (c, qS (finalWord c, j)) = false) ∧
      (∀ c, (finalWord c).length = (base c).length ∧
        (finalWord c).take (localCut (base c)) = (base c).take (localCut (base c))) := by
  classical
  let k (c : γ) : ℕ := Nat.clog 2 (base c).length
  let cut (c : γ) : ℕ := localCut (base c)
  let wordOf (p : DescentState × γ) : List Bool :=
    (base p.2).take (cut p.2) ++ p.1.suffix.take (k p.2)
  let firstMatch (p : DescentState × γ) : ℕ :=
    ((List.range (rS (wordOf p))).map fun j => cond (p.2, qS (wordOf p, j))).findIdx id
  let step (p : DescentState × γ) : Option DescentState :=
    if firstMatch p < rS (wordOf p) then
      some ⟨((qS (wordOf p, firstMatch p)).drop (cut p.2)).take (k p.2), true⟩
    else none
  let init (c : γ) : DescentState := ⟨(base c).drop (cut c), false⟩
  obtain ⟨K, hK⟩ := clogTwo_poly_le_log hbase
  have hword_log : ComputableInLogSpace wordOf (encProd encDescentState encC) encBits := by
    logspace [wordOf, cut, k]
  have hstep_sp := (by logspace [step, firstMatch, cut, k] :
      ComputableInLogSpace step (encProd encDescentState encC)
        (encSilentOption encDescentState)).inSpace_context
    ⟨2 * K + 3, fun p => by
      dsimp only [step]
      split_ifs
      · simp only [encSilentOption_some, List.length_cons, length_encDescentState]
        nlinarith [hK p.2,
          List.length_take_le (k p.2) ((qS (wordOf p, firstMatch p)).drop (cut p.2))]
      · simp⟩
  have hinit_sp := (by logspace [init, cut] :
      ComputableInLogSpace init encC encDescentState).inSpace_of_length_log
    ⟨2 * K + 2, fun c => by
      rw [length_encDescentState, show (init c).suffix.length = k c from length_drop_localCut rfl]
      nlinarith [hK c]⟩
  let Inv₀ (c : γ) (s : DescentState) : Prop :=
    s.suffix.length = k c ∧
    Relation.ReflTransGen
      (fun u v => ∃ j < rS u, v = qS (u, j) ∧ cond (c, v) = true) (base c) (wordOf (s, c)) ∧
    (s.moved = false → wordOf (s, c) = base c) ∧
    (s.moved = true → cond (c, wordOf (s, c)) = true)
  have hstep_inv (c : γ) (s s' : DescentState) (hI : Inv₀ c s) (hstep_eq : step (s, c) = some s') :
      Inv₀ c s' ∧ binaryValue s'.suffix < binaryValue s.suffix := by
    obtain ⟨hslen, hpath, -, -⟩ := hI
    have hwd := word_take_drop_of_suffix_length (base c) s.suffix hslen
    have hwlen : (wordOf (s, c)).length = (base c).length := hwd.1
    dsimp only [step] at hstep_eq
    split_ifs at hstep_eq with hlt
    obtain rfl := (Option.some.inj hstep_eq).symm
    set j := firstMatch (s, c)
    set child := qS (wordOf (s, c), j)
    have hloc := hlocal (wordOf (s, c)) j hlt
    have hloc_take : child.take (cut c) = (wordOf (s, c)).take (cut c) :=
      (localCut_take_child hwlen hwd.2.1 hloc).trans hwd.2.1.symm
    have hdrop_len : (child.drop (cut c)).length = k c := length_drop_localCut (hloc.1.trans hwlen)
    have htake_drop : (child.drop (cut c)).take (k c) = child.drop (cut c) :=
      List.take_of_length_le hdrop_len.le
    have hword' : wordOf (⟨(child.drop (cut c)).take (k c), true⟩, c) = child := by
      have hpre : child.take (cut c) = (base c).take (cut c) :=
        localCut_take_child hwlen hwd.2.1 hloc
      simp only [wordOf, htake_drop, ← hpre, List.take_append_drop]
    have hcond_true : cond (c, child) = true := by
      have hlt' : firstMatch (s, c) <
          ((List.range (rS (wordOf (s, c)))).map fun i => cond (c, qS (wordOf (s, c), i))).length :=
        by simpa using hlt
      simpa [firstMatch, child, j] using List.findIdx_getElem (p := id) (w := hlt')
    refine ⟨⟨by simpa [htake_drop] using hdrop_len,
      hword'.symm ▸ hpath.tail ⟨j, hlt, rfl, hcond_true⟩, by simp,
      fun _ => by rwa [hword']⟩, ?_⟩
    simpa [htake_drop] using (binaryValue_lt_iff_lt (hdrop_len.trans hslen.symm)).mpr
      (hwd.2.2 ▸ lex_drop_of_take_eq hloc_take hloc.2.1)
  obtain ⟨finalState, hfinal_sp, hfinal_inv, hfinal_stop⟩ :=
    ComputableInSpaceWithOutput.exists_loopWith_of_invariant
      (Inv := fun c m s => Inv₀ c s ∧ m = binaryValue s.suffix)
      (B := fun c => (2 * K + 3) * (Nat.log2 (encC c).length + 1))
      hinit_sp hstep_sp
      (fun c => by
        have hdrop : ((base c).drop (cut c)).length = k c := length_drop_localCut rfl
        have hw : wordOf (init c, c) = base c := by
          simp only [wordOf, init, List.take_of_length_le hdrop.le, List.take_append_drop]
        exact ⟨binaryValue (init c).suffix, ⟨hdrop, hw ▸ .refl, fun _ => hw, by simp [init]⟩, rfl⟩)
      (fun c _ s s' h hs =>
        ⟨_, h.2 ▸ (hstep_inv c s s' h.1 hs).2, (hstep_inv c s s' h.1 hs).1, rfl⟩)
      (fun c _ s ⟨hI, _⟩ => by
        dsimp only
        rw [length_encDescentState, hI.1]
        nlinarith [hK c])
  have hfinal_log : ComputableInLogSpace finalState encC encDescentState :=
    (hfinal_sp.weaken ⟨2 * K + 6, fun c => by
      nlinarith [Nat.le_add_left 1 (Nat.log2 (encC c).length)]⟩).computableInLogSpace
  let finalWord (c : γ) : List Bool := wordOf (finalState c, c)
  refine ⟨finalWord, fun c => (finalState c).moved,
    hword_log.comp' (.pair hfinal_log .id), by logspace,
    fun c => (hfinal_inv c).choose_spec.1.2.1, fun c => (hfinal_inv c).choose_spec.1.2.2.1,
    fun c => (hfinal_inv c).choose_spec.1.2.2.2, fun c j hj => ?_,
    fun c => let h := word_take_drop_of_suffix_length (base c) _ (hfinal_inv c).choose_spec.1.1
      ⟨h.1, h.2.1⟩⟩
  have hge : rS (finalWord c) ≤ firstMatch (finalState c, c) := by
    by_contra hlt
    simpa [step, finalWord, Nat.lt_of_not_ge hlt] using hfinal_stop c
  simpa using List.not_of_lt_findIdx (p := id)
    (xs := (List.range (rS (finalWord c))).map fun i => cond (c, qS (finalWord c, i)))
    (i := j) (hj.trans_le hge)

/-! ### Lemma 3.3(1): general logspace truth-table transfer -/

/-- Named bundle for answer-vector-backed unary dependency evaluation in Lemma 3.3(1). -/
private structure DepEvalInput (α : Type) where
  inst : α
  answers : List Bool
  word : List Bool
  bit : Bool

private enc_structure encDepEvalInput (α : Type) (encA : α ↪ List Bool) :
    DepEvalInput α logspace where
  inst : encA,
  answers : encBits,
  word : encBits,
  bit : encBool

@[local fun_prop]
private theorem encDepEvalInput_mk_logSpace {α γ : Type} {encA : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {a : γ → α} {ans w : γ → List Bool} {b : γ → Bool}
    (ha : ComputableInLogSpace a encIn encA) (hans : ComputableInLogSpace ans encIn encBits)
    (hw : ComputableInLogSpace w encIn encBits) (hb : ComputableInLogSpace b encIn encBool) :
    ComputableInLogSpace (fun x => DepEvalInput.mk (a x) (ans x) (w x) (b x)) encIn
      (encDepEvalInput α encA) :=
  (ha.pair (hans.pair (hw.pair hb))).congr fun _ => rfl

/-- **Lemma 3.3(1)** of [GlasserNguyenReitwiessnerSelmanWitek2013], expanded ECCC TR13-047
(18 March 2013), printed pages 6–7: if `A ≤_m^L B ≤_tt^L A` and `B` is locally `tt`-self-reducible
on bit strings, then `A` is `tt`-autoreducible in logarithmic space. -/
theorem LogSpaceTruthTableSelfReducible.logSpaceTruthTableAutoreducible_of_reducible
    {α : Type} {encA : α ↪ List Bool} {A : Set α} {B : Set (List Bool)}
    (hAB : LogSpaceReducible encA encBits A B)
    (hBA : LogSpaceTruthTableReducible encBits encA B A)
    (hB : LogSpaceTruthTableSelfReducible encBits B) :
    LogSpaceTruthTableAutoreducible encA A := by
  classical
  by_cases htwo : ∃ a₀ a₁ : α, a₀ ≠ a₁
  · obtain ⟨a₀, a₁, ha₀₁⟩ := htwo
    obtain ⟨f, hf, hA_f⟩ := hAB
    obtain ⟨rB, qB, dB, ⟨hrB, hqB, hdB⟩, hB_red⟩ := hBA
    obtain ⟨rS, qS, dS, ⟨⟨hrS, hqS, hdS⟩, hlocal⟩, hB_self⟩ := hB
    obtain ⟨C, D, hCD⟩ := hrB.polyBounded_length.exists_le
    let k (a : α) : ℕ := Nat.clog 2 (f a).length
    let cut (a : α) : ℕ := localCut (f a)
    let M (a : α) : ℕ := C * ((f a).length + 1) ^ D + 1
    let r (a : α) : ℕ := 2 ^ k a * M a
    let wordAt (p : α × ℕ) : List Bool := (f p.1).take (cut p.1) ++ binaryWord (k p.1) p.2
    let q (p : α × ℕ) : α :=
      let w := wordAt (p.1, p.2 / M p.1)
      let i := p.2 % M p.1
      if decide (i < rB w) && !decide (qB (w, i) = p.1) then qB (w, i) else altPair a₀ a₁ p.1
    have hM_log : ComputableInLogSpace M encA encUnary := by logspace [M]
    let sufVal (p : DepEvalInput α) : ℕ := binaryValue ((p.word.drop (cut p.inst)).take (k p.inst))
    have hsufVal_log : ComputableInLogSpace sufVal (encDepEvalInput α encA) encUnary :=
      (computableInLogSpace_binaryValue.comp' (by logspace [cut, k])).toUnary_of_polyBounded
        ((hf.comp' (encDepEvalInput_inst_logSpace α encA)).polyBounded_length.two_pow_clog.mono
          fun _ => (binaryValue_lt_two_pow _).le.trans
            (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _)))
    let hDep (p : DepEvalInput α) : Bool :=
      dB (p.word, (List.range (rB p.word)).map fun i =>
        if qB (p.word, i) = p.inst then p.bit else (p.answers[sufVal p * M p.inst + i]?).getD false)
    have hhDep_log : ComputableInLogSpace hDep (encDepEvalInput α encA) encBool := by
      have := encDepEvalInput_inst_logSpace α encA
      have := encDepEvalInput_answers_logSpace α encA
      have := encDepEvalInput_word_logSpace α encA
      have := encDepEvalInput_bit_logSpace α encA
      dsimp only [hDep]
      fun_prop
    obtain ⟨finalWord, moved, hfw_log, hmv_log, -, hmv_false, hmv_true, hstop, hfw_loc⟩ :=
      localDescent_exists_logSpace (encC := encProd encA encBits)
        (base := fun p : α × List Bool => f p.1)
        (cond := fun p : (α × List Bool) × List Bool =>
          hDep ⟨p.1.1, p.1.2, p.2, false⟩ != hDep ⟨p.1.1, p.1.2, p.2, true⟩)
        (by logspace) hrS hqS hlocal (by fun_prop)
    let evalD (p : α × List Bool) : Bool :=
      dS (finalWord p, (List.range (rS (finalWord p))).map fun j =>
        hDep ⟨p.1, p.2, qS (finalWord p, j), false⟩)
    have hevalD_log : ComputableInLogSpace evalD (encProd encA encBits) encBool := by
      dsimp only [evalD]
      fun_prop
    refine ⟨r, q, fun p => if moved p then hDep ⟨p.1, p.2, finalWord p, evalD p⟩ else evalD p,
      ⟨⟨by logspace [r, k], by logspace [q, wordAt, cut, k], by fun_prop⟩, fun a t _ => ?_⟩,
      fun a => ?_⟩
    · dsimp only [q]
      split_ifs with h
      · exact (by simpa using h : _ ∧ _).2
      · exact altPair_ne ha₀₁ a
    · set ans := truthTableAnswers (q ⁻¹' A) r a
      have hhDep_eq (w : List Bool) (hwlen : w.length = (f a).length)
          (hwtake : w.take (cut a) = (f a).take (cut a)) (b : Bool) :
          hDep ⟨a, ans, w, b⟩ = truthTableUnaryDependency A a rB qB dB w b := by
        have hdrop_len : (w.drop (cut a)).length = k a := length_drop_localCut hwlen
        set u := binaryValue (w.drop (cut a)) with hu
        have hu_lt : u < 2 ^ k a := hdrop_len ▸ binaryValue_lt_two_pow (w.drop (cut a))
        have hword_eq : wordAt (a, u) = w := by
          simp [wordAt, hu, ← hdrop_len, ← hwtake, -List.length_drop]
        dsimp only [hDep, sufVal, truthTableUnaryDependency]
        rw [List.take_of_length_le hdrop_len.le, ← hu]
        congr 2
        refine List.map_congr_left fun i hi => ?_
        have hi_lt := List.mem_range.mp hi
        have hi_M : i < M a := hi_lt.trans (polyStride_gt hCD hwlen)
        by_cases heq : qB (w, i) = a
        · simp [heq]
        · have hidx_lt : u * M a + i < ans.length :=
            (length_truthTableAnswers (q ⁻¹' A) r a).symm ▸ show u * M a + i < 2 ^ k a * M a by
              nlinarith
          obtain ⟨hdiv, hmod⟩ := div_mod_stride u (show 0 < M a from Nat.succ_pos _) hi_M
          simp only [heq, ↓reduceIte]
          rw [List.getElem?_eq_getElem hidx_lt, Option.getD_some]
          simp [ans, truthTableAnswers, q, hdiv, hmod, hword_eq, hi_lt, heq]
      set w := finalWord (a, ans)
      obtain ⟨hwlen, hwtake⟩ := hfw_loc (a, ans)
      have hmap : ((List.range (rS w)).map fun j => hDep ⟨a, ans, qS (w, j), false⟩) =
          truthTableAnswers (qS ⁻¹' B) rS w := by
        rw [truthTableAnswers_eq_map_range]
        refine List.map_congr_left fun j hj => ?_
        have hj_lt := List.mem_range.mp hj
        have hloc := hlocal w j hj_lt
        simp only [Set.mem_preimage,
          (truthTableUnaryDependency_spec a rB qB dB hB_red (qS (w, j))).trans
            (hhDep_eq _ (hloc.1.trans hwlen) (localCut_take_child hwlen hwtake hloc) _).symm]
        cases decide (a ∈ A)
        · rfl
        · simpa using hstop (a, ans) j hj_lt
      simpa using (Bool.eq_iff_iff.mp (dep_update_spec hA_f (fun b => hDep ⟨a, ans, w, b⟩)
        ((congrArg (fun l => dS (w, l)) hmap).trans
          (Bool.eq_iff_iff.mpr (by simpa using hB_self w)).symm)
        (hmv_false (a, ans)) fun hmv => ⟨by simpa using hmv_true (a, ans) hmv,
          (truthTableUnaryDependency_spec a rB qB dB hB_red w).trans
            (hhDep_eq w hwlen hwtake _).symm⟩)).symm
  · have : Subsingleton α := ⟨fun x y => by_contra fun hne => htwo ⟨x, y, hne⟩⟩
    rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · exact .of_mem_L ⟨fun _ => false, .const false, fun _ => by simp⟩
    · exact .of_mem_L ⟨fun _ => true, .const true, fun a => by simp [Subsingleton.elim a a₀, ha₀]⟩

/-! ### Lemma 3.3(2): `1-tt` + `k-tt`-self-reducible gives `k-tt`-autoreducible -/

/-- **Lemma 3.3(2)** of [GlasserNguyenReitwiessnerSelmanWitek2013], expanded ECCC TR13-047
(18 March 2013), printed pages 6–7 (generalized to arbitrary `k : ℕ`; `k = 2` is the paper's
clause): if `A ≤_m^L B ≤_{1-tt}^L A` and `B` is locally `k-tt`-self-reducible on bit strings, then
`A` is `k-tt`-autoreducible in logarithmic space. -/
theorem LogSpaceKTruthTableSelfReducible.logSpaceKTruthTableAutoreducible_of_reducible
    {α : Type} {encA : α ↪ List Bool} {A : Set α} {B : Set (List Bool)} {k : ℕ}
    (hAB : LogSpaceReducible encA encBits A B)
    (hBA : LogSpaceKTruthTableReducible 1 encBits encA B A)
    (hB : LogSpaceKTruthTableSelfReducible k encBits B) :
    LogSpaceKTruthTableAutoreducible k encA A := by
  classical
  obtain ⟨f, hf, hA_f⟩ := hAB
  obtain ⟨rB, qB, dB, ⟨hrB, hqB, hdB, hrB1⟩, hB_red⟩ := hBA
  obtain ⟨rS, qS, dS, ⟨⟨hrS, hqS, hdS, hrSk⟩, hlocal⟩, hB_self⟩ := hB
  let isDep (p : α × List Bool) : Bool :=
    decide (rB p.2 = 1) && decide (qB (p.2, 0) = p.1) && (dB (p.2, [false]) != dB (p.2, [true]))
  obtain ⟨finalWord, moved, hfw_log, hmv_log, -, hmv_false, hmv_true, hstop, -⟩ :=
    localDescent_exists_logSpace (cond := isDep) hf hrS hqS hlocal (by logspace [isDep])
  let mask (a : α) : List Bool :=
    (List.range (rS (finalWord a))).map fun j =>
      decide (rB (qS (finalWord a, j)) = 1) && !decide (qB (qS (finalWord a, j), 0) = a)
  have hmask_log : ComputableInLogSpace mask encA encBits := by logspace [mask]
  let r (a : α) : ℕ := (mask a).count true
  let q (p : α × ℕ) : α := qB (qS (finalWord p.1, selectNthTrue (mask p.1, p.2)), 0)
  let evalChild (p : (α × List Bool) × ℕ) : Bool :=
    let child := qS (finalWord p.1.1, p.2)
    if rB child = 0 then dB (child, [])
    else if qB (child, 0) = p.1.1 then dB (child, [false])
    else dB (child, [(p.1.2[((mask p.1.1).take p.2).count true]?).getD false])
  have hevalChild_log :
      ComputableInLogSpace evalChild (encProd (encProd encA encBits) encUnary) encBool := by
    logspace [evalChild]
  let d (p : α × List Bool) : Bool :=
    let w := finalWord p.1
    let val := dS (w, (List.range (rS w)).map fun j => evalChild (p, j))
    if moved p.1 then dB (w, [val]) else val
  refine ⟨r, q, d, ⟨⟨by logspace [r], by logspace [q], by logspace [d], fun a =>
    List.count_le_length.trans (by simpa [mask] using hrSk (finalWord a))⟩, fun a i hi => ?_⟩,
    fun a => ?_⟩
  · have htrue := selectNthTrue_getElem (w := mask a) hi
    simp only [mask, List.getElem_map, List.getElem_range, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at htrue
    exact htrue.2
  · set ans := truthTableAnswers (q ⁻¹' A) r a
    set w := finalWord a with hw_def
    have hB_one (u : List Bool) (hu : rB u = 1) :
        decide (u ∈ B) = dB (u, [decide (qB (u, 0) ∈ A)]) := by
      have hB1 := hB_red u
      rw [truthTableAnswers_eq_map_range, hu] at hB1
      exact Bool.eq_iff_iff.mpr (by simpa using hB1)
    have hchild_val (j : ℕ) (hj : j < rS w) : evalChild ((a, ans), j) = decide (qS (w, j) ∈ B) := by
      have hrB_le := hrB1 (qS (w, j))
      have hnotDep : isDep (a, qS (w, j)) = false := hstop a j hj
      dsimp only [evalChild]
      rw [← hw_def]
      by_cases h0 : rB (qS (w, j)) = 0
      · simp only [h0, ↓reduceIte]
        have hB0 := hB_red (qS (w, j))
        rw [truthTableAnswers_eq_map_range, h0] at hB0
        exact (Bool.eq_iff_iff.mpr (by simpa using hB0)).symm
      · simp only [h0, ↓reduceIte]
        have hr1 : rB (qS (w, j)) = 1 := by omega
        by_cases heq : qB (qS (w, j), 0) = a
        · simp only [heq, ↓reduceIte]
          have hconst : dB (qS (w, j), [false]) = dB (qS (w, j), [true]) := by
            simpa [isDep, hr1, heq] using hnotDep
          rw [hB_one _ hr1, heq]
          cases decide (a ∈ A)
          · rfl
          · exact hconst
        · simp only [heq, ↓reduceIte]
          have hj_len : j < (mask a).length := by simpa [mask, ← hw_def] using hj
          have hmj : (mask a)[j]'hj_len = true := by simp [mask, ← hw_def, hr1, heq]
          obtain ⟨hpos_lt, hsel⟩ := selectNthTrue_count_take hj_len hmj
          have hans_len : ans.length = r a := length_truthTableAnswers _ _ _
          rw [List.getElem?_eq_getElem (hans_len ▸ hpos_lt), Option.getD_some, hB_one _ hr1]
          simp [ans, truthTableAnswers, q, hsel, ← hw_def]
    have hval_eq : dS (w, (List.range (rS w)).map fun j => evalChild ((a, ans), j)) =
        decide (w ∈ B) := by
      have hmap : ((List.range (rS w)).map fun j => evalChild ((a, ans), j)) =
          truthTableAnswers (qS ⁻¹' B) rS w := by
        rw [truthTableAnswers_eq_map_range]
        exact List.map_congr_left fun j hj => by
          simpa using hchild_val j (List.mem_range.mp hj)
      rw [hmap]
      exact (Bool.eq_iff_iff.mpr (by simpa using hB_self w)).symm
    suffices d (a, ans) = decide (a ∈ A) by simp [this]
    exact dep_update_spec hA_f (fun b => dB (w, [b])) hval_eq (hmv_false a) fun hmv => by
      have hdep := hmv_true a hmv
      simp only [isDep, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hdep
      obtain ⟨⟨hr1, heq⟩, hne⟩ := hdep
      exact ⟨hne, by rw [hB_one w hr1, heq]⟩

/-! ### Lemma 3.3(3) & (4): disjunctive and conjunctive transfer -/

/-- Shared disjunctive transfer kernel behind Lemma 3.3(3) and Lemma 3.3(4): descends to a local
word `w` whose children avoid self-queries in `qB`, flattens their active queries via
`selectNthTrue`, and gives the exact query count at every input (either `0`, `1` on a
base-accepting leaf when `A` is nonempty, or the sum of `rB` across the active children). -/
private theorem dttTransfer_exists {α : Type} {encA : α ↪ List Bool} {A : Set α}
    {B : Set (List Bool)}
    {f : α → List Bool} {rB : List Bool → ℕ} {qB : List Bool × ℕ → α}
    {rS : List Bool → ℕ} {qS : List Bool × ℕ → List Bool} {baseS : List Bool → Bool}
    (hf : ComputableInLogSpace f encA encBits) (hA_f : ∀ a, a ∈ A ↔ f a ∈ B)
    (hrB : ComputableInLogSpace rB encBits encUnary)
    (hqB : ComputableInLogSpace qB (encProd encBits encUnary) encA)
    (hB_red : ∀ w, w ∈ B ↔ ∃ i < rB w, qB (w, i) ∈ A)
    (hrS : ComputableInLogSpace rS encBits encUnary)
    (hqS : ComputableInLogSpace qS (encProd encBits encUnary) encBits)
    (hbaseS : ComputableInLogSpace baseS encBits encBool)
    (hlocal : ∀ w j, j < rS w → LocalSelfReductionQuery w (qS (w, j)))
    (hB_self : ∀ w, w ∈ B ↔ if rS w = 0 then baseS w = true else ∃ j < rS w, qS (w, j) ∈ B)
    (hmem : ∀ a ∈ A, ∃ y ∈ A, y ≠ a) :
    ∃ (r : α → ℕ) (q : α × ℕ → α),
      ComputableInLogSpace r encA encUnary ∧
      ComputableInLogSpace q (encProd encA encUnary) encA ∧
      (∀ a k, k < r a → q (a, k) ≠ a) ∧
      (∀ a, a ∈ A ↔ ∃ k < r a, q (a, k) ∈ A) ∧
      ∀ a, r a = 0 ∨ (A.Nonempty ∧ r a = 1) ∨
        ∃ w, rS w ≠ 0 ∧ r a = ∑ j ∈ Finset.range (rS w), rB (qS (w, j)) := by
  classical
  by_cases hAne : A.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hAne
    obtain ⟨y₁, hy₁, hyne⟩ := hmem y₀ hy₀
    let hasSelf (p : α × List Bool) : Bool :=
      ((List.range (rB p.2)).map fun i => decide (qB (p.2, i) = p.1)).any id
    obtain ⟨finalWord, -, hfw_log, -, hpath, -, -, hstop, hfw_loc⟩ :=
      localDescent_exists_logSpace (cond := hasSelf) hf hrS hqS hlocal (by logspace [hasSelf])
    have hfw_iff (a : α) : a ∈ A ↔ finalWord a ∈ B := by
      have himp : ∀ u v, Relation.ReflTransGen
          (fun x y => ∃ j < rS x, y = qS (x, j) ∧ hasSelf (a, y) = true) u v →
          (v ∈ B → u ∈ B) ∧ (u = f a → a ∈ A → v ∈ B) := by
        intro u v hp
        induction hp with
        | refl => exact ⟨id, fun hu ha => hu ▸ (hA_f a).mp ha⟩
        | tail _ hstep ih =>
          obtain ⟨j, hj, rfl, hself⟩ := hstep
          refine ⟨fun hv => ih.1 ((hB_self _).mpr ?_), fun _ ha => ?_⟩
          · simp only [Nat.ne_of_gt (Nat.zero_lt_of_lt hj), ↓reduceIte]
            exact ⟨j, hj, hv⟩
          · simp only [hasSelf, List.any_eq_true, List.mem_map, List.mem_range, id_eq] at hself
            obtain ⟨_, ⟨i, hi, heq⟩, rfl⟩ := hself
            exact (hB_red _).mpr ⟨i, hi, (of_decide_eq_true heq).symm ▸ ha⟩
      obtain ⟨hback, hfwd⟩ := himp (f a) (finalWord a) (hpath a)
      exact ⟨hfwd rfl, fun hv => (hA_f a).mpr (hback hv)⟩
    obtain ⟨C, D, hCD⟩ := hrB.polyBounded_length.exists_le
    let M (a : α) : ℕ := C * ((f a).length + 1) ^ D + 1
    let mask (a : α) : List Bool :=
      (List.range (rS (finalWord a) * M a)).map fun t =>
        decide (t % M a < rB (qS (finalWord a, t / M a)))
    have hM_log : ComputableInLogSpace M encA encUnary := by logspace [M]
    have hmask_log : ComputableInLogSpace mask encA encBits := by logspace [mask]
    let r (a : α) : ℕ :=
      if rS (finalWord a) = 0 then if baseS (finalWord a) then 1 else 0
      else (mask a).count true
    let q (p : α × ℕ) : α :=
      if rS (finalWord p.1) = 0 then altPair y₀ y₁ p.1
      else
        let t := selectNthTrue (mask p.1, p.2)
        qB (qS (finalWord p.1, t / M p.1), t % M p.1)
    have hrB_child_lt (a : α) (j : ℕ) (hj : j < rS (finalWord a)) :
        rB (qS (finalWord a, j)) < M a :=
      polyStride_gt hCD ((hlocal (finalWord a) j hj).1.trans (hfw_loc a).1)
    refine ⟨r, q, by logspace [r], by logspace [q], fun a k hk => ?_, fun a => ?_, fun a => ?_⟩
    · dsimp only [r, q] at hk ⊢
      by_cases hz : rS (finalWord a) = 0
      · simp only [hz, ↓reduceIte]
        exact altPair_ne hyne.symm a
      · simp only [hz, ↓reduceIte] at hk ⊢
        dsimp only [mask] at hk
        obtain ⟨hj_lt, hi_lt⟩ := mask_select_spec (g := fun j => rB (qS (finalWord a, j)))
          (show 0 < M a from Nat.succ_pos _) hk
        intro heq
        have htrue : hasSelf (a, qS (finalWord a, selectNthTrue (mask a, k) / M a)) = true := by
          simp only [hasSelf, List.any_eq_true, List.mem_map, List.mem_range, id_eq]
          exact ⟨true, ⟨_, hi_lt, by simp [mask, heq]⟩, rfl⟩
        exact Bool.false_ne_true ((hstop a _ hj_lt).symm.trans htrue)
    · rw [hfw_iff a, hB_self (finalWord a)]
      dsimp only [r, q]
      by_cases hz : rS (finalWord a) = 0
      · simp only [hz, ↓reduceIte]
        cases baseS (finalWord a)
        · simp
        · exact iff_of_true rfl ⟨0, Nat.zero_lt_one, altPair_mem hy₀ hy₁ a⟩
      · simp only [hz, ↓reduceIte]
        constructor
        · rintro ⟨j, hj, hjB⟩
          obtain ⟨i, hi, hiA⟩ := (hB_red (qS (finalWord a, j))).mp hjB
          have hi_M : i < M a := hi.trans (hrB_child_lt a j hj)
          have ht_lt : j * M a + i < (mask a).length := by
            have h1 : (j + 1) * M a ≤ rS (finalWord a) * M a := Nat.mul_le_mul_right _ hj
            rw [Nat.succ_mul] at h1
            simp only [mask, List.length_map, List.length_range]
            omega
          obtain ⟨hdiv, hmod⟩ := div_mod_stride j (show 0 < M a from Nat.succ_pos _) hi_M
          have hwt : (mask a)[j * M a + i]'ht_lt = true := by simp [mask, hdiv, hmod, hi]
          obtain ⟨hk, hsel⟩ := selectNthTrue_count_take ht_lt hwt
          exact ⟨_, hk, by simpa only [hsel, hdiv, hmod] using hiA⟩
        · rintro ⟨k, hk, hkA⟩
          dsimp only [mask] at hk
          obtain ⟨hj_lt, hi_lt⟩ := mask_select_spec (g := fun j => rB (qS (finalWord a, j)))
            (show 0 < M a from Nat.succ_pos _) hk
          exact ⟨_, hj_lt, (hB_red _).mpr ⟨_, hi_lt, hkA⟩⟩
    · dsimp only [r]
      split_ifs with hz hb
      · exact .inr (.inl ⟨⟨y₀, hy₀⟩, rfl⟩)
      · exact .inl rfl
      · exact .inr (.inr ⟨finalWord a, hz, count_mask_blocks (rS (finalWord a)) (M a)
          (Nat.succ_pos _) (fun j => rB (qS (finalWord a, j)))
          fun j hj => (hrB_child_lt a j hj).le⟩)
  · have hAempty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hAne
    subst hAempty
    exact ⟨fun _ => 0, Prod.fst, .const 0, .fst encA encUnary,
      fun _ _ hi => (Nat.not_lt_zero _ hi).elim, fun _ => by simp, fun _ => .inl rfl⟩

/-- **Lemma 3.3(3)** of [GlasserNguyenReitwiessnerSelmanWitek2013], expanded ECCC TR13-047
(18 March 2013), printed pages 6–7: if `A ≤_m^L B ≤_dtt^L A` and `B` is locally
`dtt`-self-reducible on bit strings, then `A` is `dtt`-autoreducible in logarithmic space,
provided `A` is not a singleton (`∀ a ∈ A, ∃ y ∈ A, y ≠ a`; sharp for pure-OR autoreductions by
`not_logSpaceDTTAutoreducible_singleton`). -/
theorem LogSpaceDTTSelfReducible.logSpaceDTTAutoreducible_of_reducible
    {α : Type} {encA : α ↪ List Bool} {A : Set α} {B : Set (List Bool)}
    (hAB : LogSpaceReducible encA encBits A B)
    (hBA : LogSpaceDTTReducible encBits encA B A)
    (hB : LogSpaceDTTSelfReducible encBits B)
    (hmem : ∀ a ∈ A, ∃ y ∈ A, y ≠ a) :
    LogSpaceDTTAutoreducible encA A := by
  obtain ⟨f, hf, hA_f⟩ := hAB
  obtain ⟨rB, qB, ⟨hrB, hqB⟩, hB_red⟩ := hBA
  obtain ⟨rS, qS, baseS, hrS, hqS, hbaseS, hlocal, hB_self⟩ := hB
  obtain ⟨r, q, hr, hq, hne, hiff, -⟩ :=
    dttTransfer_exists hf hA_f hrB hqB hB_red hrS hqS hbaseS hlocal hB_self hmem
  exact ⟨r, q, ⟨⟨hr, hq⟩, hne⟩, hiff⟩

/-- **Lemma 3.3(4)** of [GlasserNguyenReitwiessnerSelmanWitek2013], expanded ECCC TR13-047
(18 March 2013), printed pages 6–7 (generalized to `1 ≤ k` and arbitrary `l : ℕ`; `k = 2` is the
paper's clause): if `A ≤_m^L B ≤_{l-dtt}^L A` and `B` is locally `k-dtt`-self-reducible on bit
strings, then `A` is `kl-dtt`-autoreducible in logarithmic space, provided `A` is not a singleton.
Both `1 ≤ k` (consider `k = 0, l = 1, A = B = Set.univ` on `Bool`) and `hmem` are sharp. -/
theorem LogSpaceKDTTSelfReducible.logSpaceKDTTAutoreducible_of_reducible
    {α : Type} {encA : α ↪ List Bool} {A : Set α} {B : Set (List Bool)} {k l : ℕ} (hk : 1 ≤ k)
    (hAB : LogSpaceReducible encA encBits A B)
    (hBA : LogSpaceKDTTReducible l encBits encA B A)
    (hB : LogSpaceKDTTSelfReducible k encBits B)
    (hmem : ∀ a ∈ A, ∃ y ∈ A, y ≠ a) :
    LogSpaceKDTTAutoreducible (k * l) encA A := by
  obtain ⟨f, hf, hA_f⟩ := hAB
  obtain ⟨rB, qB, ⟨hrB, hqB, hrBl⟩, hB_red⟩ := hBA
  obtain ⟨rS, qS, baseS, hrS, hqS, hbaseS, hrSk, hlocal, hB_self⟩ := hB
  obtain ⟨r, q, hr, hq, hne, hiff, hcnt⟩ :=
    dttTransfer_exists hf hA_f hrB hqB hB_red hrS hqS hbaseS hlocal hB_self hmem
  refine ⟨r, q, ⟨⟨hr, hq, fun a => ?_⟩, hne⟩, hiff⟩
  rcases hcnt a with h0 | ⟨⟨a₀, ha₀⟩, h1⟩ | ⟨w, -, hsum⟩
  · omega
  · obtain ⟨i, hi, -⟩ := (hB_red (f a₀)).mp ((hA_f a₀).mp ha₀)
    have hle := hrBl (f a₀)
    have hl : 1 ≤ l := by omega
    have hmul : 1 * 1 ≤ k * l := Nat.mul_le_mul hk hl
    omega
  · rw [hsum]
    exact (Finset.sum_le_sum fun j _ => hrBl (qS (w, j))).trans (by
      simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul] using
        Nat.mul_le_mul_right l (hrSk w))

/-- Conjunctive dual of Lemma 3.3(3): `A ≤_m^L B ≤_ctt^L A` and `B` locally `ctt`-self-reducible
on bit strings implies `A` is `ctt`-autoreducible in logarithmic space, provided `Aᶜ` is not a
singleton. -/
theorem LogSpaceCTTSelfReducible.logSpaceCTTAutoreducible_of_reducible
    {α : Type} {encA : α ↪ List Bool} {A : Set α} {B : Set (List Bool)}
    (hAB : LogSpaceReducible encA encBits A B)
    (hBA : LogSpaceCTTReducible encBits encA B A)
    (hB : LogSpaceCTTSelfReducible encBits B)
    (hnotMem : ∀ a ∉ A, ∃ n ∉ A, n ≠ a) :
    LogSpaceCTTAutoreducible encA A := by
  have hdtt : LogSpaceDTTAutoreducible encA Aᶜ :=
    (logSpaceDTTSelfReducible_iff_logSpaceCTTSelfReducible_compl.mpr
      (by simpa only [compl_compl] using hB)).logSpaceDTTAutoreducible_of_reducible
      hAB.compl
      (logSpaceDTTReducible_iff_logSpaceCTTReducible_compl.mpr
        (by simpa only [compl_compl] using hBA))
      hnotMem
  simpa only [compl_compl] using logSpaceDTTAutoreducible_iff_logSpaceCTTAutoreducible_compl.mp hdtt

/-- Conjunctive dual of Lemma 3.3(4) (for `1 ≤ k` and arbitrary `l : ℕ`; `k = 2` is the paper's
clause): `A ≤_m^L B ≤_{l-ctt}^L A` and `B` locally `k-ctt`-self-reducible on bit strings implies
`A` is `kl-ctt`-autoreducible in logarithmic space, provided `Aᶜ` is not a singleton. -/
theorem LogSpaceKCTTSelfReducible.logSpaceKCTTAutoreducible_of_reducible
    {α : Type} {encA : α ↪ List Bool} {A : Set α} {B : Set (List Bool)} {k l : ℕ} (hk : 1 ≤ k)
    (hAB : LogSpaceReducible encA encBits A B)
    (hBA : LogSpaceKCTTReducible l encBits encA B A)
    (hB : LogSpaceKCTTSelfReducible k encBits B)
    (hnotMem : ∀ a ∉ A, ∃ n ∉ A, n ≠ a) :
    LogSpaceKCTTAutoreducible (k * l) encA A := by
  have hdtt : LogSpaceKDTTAutoreducible (k * l) encA Aᶜ :=
    (logSpaceKDTTSelfReducible_iff_logSpaceKCTTSelfReducible_compl.mpr
      (by simpa only [compl_compl] using hB)).logSpaceKDTTAutoreducible_of_reducible hk
      hAB.compl
      (dttReducibleBy_iff_cttReducibleBy_compl.mpr
        (show CTTReducibleBy _ Bᶜᶜ Aᶜᶜ by rw [compl_compl, compl_compl]; exact hBA))
      hnotMem
  simpa only [compl_compl] using
    logSpaceKDTTAutoreducible_iff_logSpaceKCTTAutoreducible_compl.mp hdtt

end Cslib.Complexity
