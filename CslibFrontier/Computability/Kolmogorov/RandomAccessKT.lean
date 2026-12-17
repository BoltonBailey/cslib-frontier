/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Set.Card
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.BitString.ShortWords
import Mathlib.Data.ENat.Lattice

/-!
# Additive random-access `KT` complexity on `Turing.MultiTapeMachine`

Defines Allender–Buhrman–Koucký–van Melkebeek–Ronneburger additive random-access time-bounded
Kolmogorov complexity `KT_U` (`ktComplexity`), its arbitrary side-oracle extension
`ktComplexityWithSideOracle`, and the decision problem `MKTP.language` directly on the
repository's canonical `Turing.MultiTapeMachine` over the binary alphabet `Bool` — with **no** new
Turing machine type
([Allender et al., Section 2][AllenderBuhrmanKouckyVanMelkebeekRonneburger2006]).

## Conventions

* Single-oracle machines have type `Turing.MultiTapeMachine k Bool State Unit Id`: deterministic,
  binary alphabet, with one erasing append-only oracle channel `Unit` (`Config.step` appends at
  most one bit per step; `Config.receive` clears `queryBuffer` and resets `answerPos := 0`).
* Side-oracle machines have type `Turing.MultiTapeMachine k Bool State Bool Id`: channel `false`
  queries the description `d`, and channel `true` queries an arbitrary external oracle
  `O : List Bool → List Bool` without touching or clearing channel `false`.
* Inputs are encoded in canonical little-endian binary via `Turing.MultiTapeTM.encNat`
  (`Nat.bits`). Query buffers are decoded in little-endian binary via the canonical
  `Turing.MultiTapeTM.ofBits` (`descOracle d q` returns `[d[p]]` for `p = ofBits q < d.length`,
  and `[]` representing `⊥` out of range).
* Target outputs for `x : List Bool` are `(x[i]?).toList` for every `0 ≤ i ≤ x.length` (`[x[i]]`
  on `i < x.length`, and `[]` representing `⊥` at `i = x.length`).
* `MKTP.enc` pairs `word : List Bool` (`encBits`) with `threshold : ℕ` encoded in **unary**
  (`encUnary`), matching
  [Allender et al., Section 2][AllenderBuhrmanKouckyVanMelkebeekRonneburger2006] (`(x, 1^s)`) and
  `MKtP` / `MINKT`, and `MKTP.language U` for a finite control is the uncapped set
  `{inst | ktComplexity U.machine inst.word ≤ inst.threshold}`. Finite-state shifted universality
  remains tracked under `#798`.

## Main definitions

* `Cslib.Kolmogorov.MKTP.stepOracle`, `Cslib.Kolmogorov.MKTP.runOracle`: deterministic execution of
  `Turing.MultiTapeMachine` against a pure oracle handler.
* `Cslib.Kolmogorov.MKTP.descOracle`, `Cslib.Kolmogorov.MKTP.sideHandler`: random-access
  description oracle and two-channel side-oracle handler.
* `Cslib.Kolmogorov.MKTP.ktComplexity`, `Cslib.Kolmogorov.MKTP.ktComplexityWithSideOracle`:
  additive random-access time-bounded Kolmogorov complexity in `ℕ∞`.
* `Cslib.Kolmogorov.MKTP.directCopyMachine`: `0`-work-tape machine forwarding `encNat i` directly
  to `descOracle`.
* `Cslib.Kolmogorov.MKTP.Instance`, `Cslib.Kolmogorov.MKTP.enc`, `Cslib.Kolmogorov.MKTP.language`:
  instances, unary-threshold encoding, and decision language for `MKTP_U` with
  `Cslib.Kolmogorov.MKTP.FiniteControl`.

## Main results

* `Cslib.Kolmogorov.MKTP.ktComplexity_le_natCast_iff`,
  `Cslib.Kolmogorov.MKTP.ktComplexityWithSideOracle_le_natCast_iff`: witness characterizations of
  finite `KT` bounds.
* `Cslib.Kolmogorov.MKTP.encard_setOf_length_eq_ktComplexity_le_le`,
  `Cslib.Kolmogorov.MKTP.exists_length_eq_le_ktComplexity`,
  `Cslib.Kolmogorov.MKTP.encard_setOf_length_eq_ktComplexityWithSideOracle_le_le`,
  `Cslib.Kolmogorov.MKTP.exists_length_eq_le_ktComplexityWithSideOracle`: sharp counting
  (`≤ 2 ^ s - 1`) and incompressibility (`≥ n + 1`) bounds for both `KT_U` and side-oracle
  `KT_U^O`.
* `Cslib.Kolmogorov.MKTP.ktComplexity_directCopyMachine`: exact complexity
  `KT_{directCopyMachine}(x) = |x| + |x|.size + 2` for every binary string `x`.
* `Cslib.Kolmogorov.MKTP.mem_language_mono`,
  `Cslib.Kolmogorov.MKTP.encard_setOf_length_eq_mem_language_le`,
  `Cslib.Kolmogorov.MKTP.exists_not_mem_language`: monotonicity, counting, and incompressibility
  theorems for `MKTP.language`.

## References

* [E. Allender, H. Buhrman, M. Koucký, D. van Melkebeek, and D. Ronneburger, *Power from random
  strings*][AllenderBuhrmanKouckyVanMelkebeekRonneburger2006]
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.Kolmogorov.MKTP

open Turing Turing.MultiTapeTM

/-! ### Deterministic execution of `Turing.MultiTapeMachine` with pure oracles -/

/-- One deterministic step of `U : Turing.MultiTapeMachine k Bool State Oracle Id` with pure
oracle handler `handler`. Halted configurations (`state = none`) stay put. -/
@[expose] def stepOracle {k : ℕ} {State Oracle : Type} [DecidableEq Oracle]
    (U : MultiTapeMachine k Bool State Oracle Id)
    (handler : Oracle → List Bool → List Bool)
    {input : List Bool}
    (cfg : MultiTapeMachine.Config k Bool State Oracle input) :
    MultiTapeMachine.Config k Bool State Oracle input :=
  match cfg.tapes.state with
  | none => cfg
  | some s =>
    match U.tr s cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols with
    | .step action qSym aMove => cfg.step action qSym aMove
    | .query o next => cfg.receive o next (handler o (cfg.channels o).queryBuffer)

/-- Execute `t` deterministic steps of `U` starting from `U.initialConfig input`. -/
@[expose] def runOracle {k : ℕ} {State Oracle : Type} [DecidableEq Oracle]
    (U : MultiTapeMachine k Bool State Oracle Id)
    (handler : Oracle → List Bool → List Bool)
    (input : List Bool) (t : ℕ) :
    MultiTapeMachine.Config k Bool State Oracle input :=
  (stepOracle U handler)^[t] (U.initialConfig input)

private theorem stepOracle_iterate_of_halted {k : ℕ} {State Oracle : Type} [DecidableEq Oracle]
    (U : MultiTapeMachine k Bool State Oracle Id)
    (handler : Oracle → List Bool → List Bool)
    {input : List Bool} {cfg : MultiTapeMachine.Config k Bool State Oracle input}
    (h : cfg.tapes.state = none) (m : ℕ) :
    (stepOracle U handler)^[m] cfg = cfg := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, stepOracle, h]

/-- If `U` halts at step `t` with output `out`, it remains halted with `out` at every `t' ≥ t`. -/
theorem runOracle_mono_halted {k : ℕ} {State Oracle : Type} [DecidableEq Oracle]
    (U : MultiTapeMachine k Bool State Oracle Id)
    (handler : Oracle → List Bool → List Bool)
    {input out : List Bool} {t t' : ℕ} (hle : t ≤ t')
    (hState : (runOracle U handler input t).tapes.state = none)
    (hOut : (runOracle U handler input t).tapes.output = out) :
    (runOracle U handler input t').tapes.state = none ∧
      (runOracle U handler input t').tapes.output = out := by
  have heq : runOracle U handler input t' = runOracle U handler input t := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    simp only [runOracle, Nat.add_comm t m, Function.iterate_add_apply]
    exact stepOracle_iterate_of_halted U handler hState m
  rw [heq]
  exact ⟨hState, hOut⟩

/-- Random-access oracle for a description string `d : List Bool`: replies `[d[p]]` for
`p = ofBits q < d.length`, and `[]` (`⊥`) when `p ≥ d.length`. -/
@[expose] def descOracle (d : List Bool) (q : List Bool) : List Bool :=
  (d[ofBits q]?).toList

/-- Combined oracle for a two-channel side-oracle machine: channel `false` serves `d`, and
channel `true` serves an arbitrary external oracle `side`. -/
@[expose] def sideHandler (d : List Bool) (side : List Bool → List Bool) :
    Bool → List Bool → List Bool
  | false => descOracle d
  | true => side

/-- Predicate that `U` halts within `t` steps on input `encNat i` outputting `out`. -/
@[expose] def HaltsWithWithin {k : ℕ} {State Oracle : Type} [DecidableEq Oracle]
    (U : MultiTapeMachine k Bool State Oracle Id)
    (handler : Oracle → List Bool → List Bool)
    (i : ℕ) (out : List Bool) (t : ℕ) : Prop :=
  let cfg := runOracle U handler (encNat i) t
  cfg.tapes.state = none ∧ cfg.tapes.output = out

/-- Halting with output `out` within `t` steps is monotone in the step budget `t`. -/
theorem HaltsWithWithin.mono {k : ℕ} {State Oracle : Type} [DecidableEq Oracle]
    {U : MultiTapeMachine k Bool State Oracle Id}
    {handler : Oracle → List Bool → List Bool}
    {i : ℕ} {out : List Bool} {t t' : ℕ} (hle : t ≤ t')
    (h : HaltsWithWithin U handler i out t) :
    HaltsWithWithin U handler i out t' :=
  runOracle_mono_halted U handler hle h.1 h.2

/-! ### ABKMR (2006) `KT` complexity, counting bounds, and direct-copy machine -/

private noncomputable def ktComplexityOf {k : ℕ} {State Oracle : Type} [DecidableEq Oracle]
    (U : MultiTapeMachine k Bool State Oracle Id)
    (mkHandler : List Bool → Oracle → List Bool → List Bool) (x : List Bool) : ℕ∞ :=
  sInf { c : ℕ∞ | ∃ (d : List Bool) (t : ℕ),
    c = ((d.length + t : ℕ) : ℕ∞) ∧
    ∀ i ≤ x.length, HaltsWithWithin U (mkHandler d) i (x[i]?).toList t }

/-- Additive random-access time-bounded Kolmogorov complexity `KT_U(x) ∈ ℕ∞` on canonical
`Turing.MultiTapeMachine`
([Allender et al., Section 2][AllenderBuhrmanKouckyVanMelkebeekRonneburger2006]):
$$\mathrm{KT}_U(x) := \min\{|d| + t \mid \forall i \le |x|,\ U^d(\mathrm{encNat}\ i)
\text{ halts in } \le t \text{ steps with output } (x[i]?).\mathrm{toList}\}.$$ -/
noncomputable def ktComplexity {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Unit Id) (x : List Bool) : ℕ∞ :=
  ktComplexityOf U (fun d _ => descOracle d) x

/-- Side-oracle additive random-access `KT` complexity for an arbitrary two-channel
`Turing.MultiTapeMachine k Bool State Bool Id` and arbitrary external oracle
`side : List Bool → List Bool`. -/
noncomputable def ktComplexityWithSideOracle {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Bool Id)
    (side : List Bool → List Bool) (x : List Bool) : ℕ∞ :=
  ktComplexityOf U (fun d => sideHandler d side) x

private theorem kt_sInf_le_natCast_iff {P : List Bool → ℕ → Prop} {s : ℕ} :
    sInf { c : ℕ∞ | ∃ (d : List Bool) (t : ℕ), c = ((d.length + t : ℕ) : ℕ∞) ∧ P d t } ≤
      (s : ℕ∞) ↔
      ∃ (d : List Bool) (t : ℕ), d.length + t ≤ s ∧ P d t := by
  constructor
  · intro hle
    by_contra hnone
    push Not at hnone
    have hge : ((s + 1 : ℕ) : ℕ∞) ≤
        sInf { c : ℕ∞ | ∃ (d : List Bool) (t : ℕ), c = ((d.length + t : ℕ) : ℕ∞) ∧ P d t } := by
      refine le_sInf ?_
      rintro _ ⟨d, t, rfl, h⟩
      have hlt : s < d.length + t := Nat.lt_of_not_ge fun hle' => hnone d t hle' h
      exact_mod_cast hlt
    have hnat : s + 1 ≤ s := by exact_mod_cast hge.trans hle
    omega
  · rintro ⟨d, t, hns, h⟩
    have hmem : ((d.length + t : ℕ) : ℕ∞) ∈
        { c : ℕ∞ | ∃ (d : List Bool) (t : ℕ), c = ((d.length + t : ℕ) : ℕ∞) ∧ P d t } :=
      ⟨d, t, rfl, h⟩
    exact (sInf_le hmem).trans (by exact_mod_cast hns)

/-- Witness characterization of finite `ktComplexity` bounds: `KT_U(x) ≤ s` iff there exist a
description `d` and step bound `t` with `|d| + t ≤ s` producing every bit `(x[i]?).toList`
(`0 ≤ i ≤ |x|`). -/
theorem ktComplexity_le_natCast_iff {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Unit Id) (x : List Bool) (s : ℕ) :
    ktComplexity U x ≤ (s : ℕ∞) ↔
      ∃ (d : List Bool) (t : ℕ),
        d.length + t ≤ s ∧
        ∀ i ≤ x.length, HaltsWithWithin U (fun _ => descOracle d) i (x[i]?).toList t :=
  kt_sInf_le_natCast_iff

/-- Witness characterization of finite `ktComplexityWithSideOracle` bounds. -/
theorem ktComplexityWithSideOracle_le_natCast_iff {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Bool Id)
    (side : List Bool → List Bool) (x : List Bool) (s : ℕ) :
    ktComplexityWithSideOracle U side x ≤ (s : ℕ∞) ↔
      ∃ (d : List Bool) (t : ℕ),
        d.length + t ≤ s ∧
        ∀ i ≤ x.length, HaltsWithWithin U (sideHandler d side) i (x[i]?).toList t :=
  kt_sInf_le_natCast_iff

private theorem pos_of_haltsWithWithin {k : ℕ} {State Oracle : Type} [DecidableEq Oracle]
    {U : MultiTapeMachine k Bool State Oracle Id}
    {handler : Oracle → List Bool → List Bool}
    {i : ℕ} {out : List Bool} {t : ℕ}
    (h : HaltsWithWithin U handler i out t) : 1 ≤ t := by
  cases t with
  | zero => exact absurd h.1 (Option.some_ne_none _)
  | succ _ => exact Nat.succ_pos _

private def ktDecodeOf {k : ℕ} {State Oracle : Type} [DecidableEq Oracle]
    (U : MultiTapeMachine k Bool State Oracle Id)
    (mkHandler : List Bool → Oracle → List Bool → List Bool)
    (n s : ℕ) (d : List Bool) : List Bool :=
  List.ofFn fun i : Fin n =>
    (runOracle U (mkHandler d) (encNat i.val) s).tapes.output.headD false

private theorem subset_image_shortWords_ktDecodeOf {k : ℕ} {State Oracle : Type}
    [DecidableEq Oracle]
    (U : MultiTapeMachine k Bool State Oracle Id)
    (mkHandler : List Bool → Oracle → List Bool → List Bool) (n m : ℕ) :
    {x : List Bool | x.length = n ∧ ktComplexityOf U mkHandler x ≤ ((m + 1 : ℕ) : ℕ∞)} ⊆
      ((Cslib.BitString.shortWords m).image (ktDecodeOf U mkHandler n (m + 1)) :
        Set (List Bool)) := by
  rintro x ⟨rfl, hkt⟩
  obtain ⟨d, t, hdt, hrun⟩ := kt_sInf_le_natCast_iff.mp hkt
  have ht : 1 ≤ t := pos_of_haltsWithWithin (hrun 0 (Nat.zero_le _))
  rw [Finset.coe_image, Set.mem_image]
  refine ⟨d, Finset.mem_coe.mpr (Cslib.BitString.mem_shortWords.mpr (by omega)), ?_⟩
  refine List.ext_getElem (by simp [ktDecodeOf]) fun i hi _ => ?_
  have hlt : i < x.length := by simpa [ktDecodeOf] using hi
  have hout := ((hrun i hlt.le).mono (by omega : t ≤ m + 1)).2
  simp only [ktDecodeOf, List.getElem_ofFn, hout, List.getElem?_eq_getElem hlt,
    Option.toList_some, List.headD_cons]

private theorem encard_setOf_length_eq_ktComplexityOf_le_le {k : ℕ} {State Oracle : Type}
    [DecidableEq Oracle]
    (U : MultiTapeMachine k Bool State Oracle Id)
    (mkHandler : List Bool → Oracle → List Bool → List Bool) (n s : ℕ) :
    {x : List Bool | x.length = n ∧ ktComplexityOf U mkHandler x ≤ (s : ℕ∞)}.encard ≤
      ((2 ^ s - 1 : ℕ) : ℕ∞) := by
  cases s with
  | zero =>
    have hempty :
        {x : List Bool | x.length = n ∧ ktComplexityOf U mkHandler x ≤ ((0 : ℕ) : ℕ∞)} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hkt
      obtain ⟨d, t, hdt, hrun⟩ := kt_sInf_le_natCast_iff.mp hkt
      have ht := pos_of_haltsWithWithin (hrun 0 (Nat.zero_le _))
      omega
    rw [hempty]
    simp
  | succ m =>
    calc _ ≤ (((Cslib.BitString.shortWords m).image (ktDecodeOf U mkHandler n (m + 1)) :
              Set (List Bool))).encard :=
            Set.encard_le_encard (subset_image_shortWords_ktDecodeOf U mkHandler n m)
      _ = (((Cslib.BitString.shortWords m).image (ktDecodeOf U mkHandler n (m + 1))).card : ℕ∞) :=
            Set.encard_coe_eq_coe_finsetCard _
      _ ≤ ((Cslib.BitString.shortWords m).card : ℕ∞) :=
            Nat.cast_le.mpr Finset.card_image_le
      _ = ((2 ^ (m + 1) - 1 : ℕ) : ℕ∞) := by rw [Cslib.BitString.card_shortWords]

private theorem exists_length_eq_le_ktComplexityOf {k : ℕ} {State Oracle : Type}
    [DecidableEq Oracle]
    (U : MultiTapeMachine k Bool State Oracle Id)
    (mkHandler : List Bool → Oracle → List Bool → List Bool) (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ ((n + 1 : ℕ) : ℕ∞) ≤ ktComplexityOf U mkHandler x := by
  cases n with
  | zero =>
    refine ⟨[], rfl, le_sInf ?_⟩
    rintro _ ⟨d, t, rfl, hrun⟩
    have ht := pos_of_haltsWithWithin (hrun 0 (Nat.zero_le _))
    exact_mod_cast (by omega : 1 ≤ d.length + t)
  | succ m =>
    have hcard :
        ((Cslib.BitString.shortWords m).image (ktDecodeOf U mkHandler (m + 1) (m + 1))).card <
          (Cslib.BitString.wordsOfLength (m + 1)).card := by
      rw [Cslib.BitString.card_wordsOfLength]
      have h1 : ((Cslib.BitString.shortWords m).image
          (ktDecodeOf U mkHandler (m + 1) (m + 1))).card ≤ 2 ^ (m + 1) - 1 :=
        Finset.card_image_le.trans_eq (Cslib.BitString.card_shortWords m)
      have h2 : 0 < 2 ^ (m + 1) := Nat.two_pow_pos (m + 1)
      omega
    obtain ⟨x, hx_mem, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hx_len : x.length = m + 1 := Cslib.BitString.mem_wordsOfLength.mp hx_mem
    refine ⟨x, hx_len, ?_⟩
    by_contra hlt
    have hle : ktComplexityOf U mkHandler x ≤ ((m + 1 : ℕ) : ℕ∞) := by
      rcases eq_or_ne (ktComplexityOf U mkHandler x) ⊤ with htop | hne
      · simp [htop] at hlt
      · lift ktComplexityOf U mkHandler x to ℕ using hne with c
        exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast lt_of_not_ge hlt)
    exact hx_not (Finset.mem_coe.mp
      (subset_image_shortWords_ktDecodeOf U mkHandler (m + 1) m ⟨hx_len, hle⟩))

/-- **Counting bound for `ktComplexity`:** at most `2 ^ s - 1` binary strings of length `n`
satisfy `KT_U(x) ≤ s`, since every witness `(d, t)` needs `t ≥ 1` (hence `|d| ≤ s - 1`) and
determines `x` from `d` alone via monotonicity at step `s`. -/
theorem encard_setOf_length_eq_ktComplexity_le_le {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Unit Id) (n s : ℕ) :
    {x : List Bool | x.length = n ∧ ktComplexity U x ≤ (s : ℕ∞)}.encard ≤
      ((2 ^ s - 1 : ℕ) : ℕ∞) :=
  encard_setOf_length_eq_ktComplexityOf_le_le U (fun d _ => descOracle d) n s

/-- **Incompressibility for `ktComplexity`:** for every deterministic oracle machine `U` and every
length `n`, there exists a binary string `x` of length `n` with `KT_U(x) ≥ n + 1`. -/
theorem exists_length_eq_le_ktComplexity {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Unit Id) (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ ((n + 1 : ℕ) : ℕ∞) ≤ ktComplexity U x :=
  exists_length_eq_le_ktComplexityOf U (fun d _ => descOracle d) n

/-- **Counting bound for `ktComplexityWithSideOracle`:** at most `2 ^ s - 1` binary strings
of length `n` satisfy `KT_U^side(x) ≤ s`. -/
theorem encard_setOf_length_eq_ktComplexityWithSideOracle_le_le {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Bool Id) (side : List Bool → List Bool) (n s : ℕ) :
    {x : List Bool | x.length = n ∧ ktComplexityWithSideOracle U side x ≤ (s : ℕ∞)}.encard ≤
      ((2 ^ s - 1 : ℕ) : ℕ∞) :=
  encard_setOf_length_eq_ktComplexityOf_le_le U (fun d => sideHandler d side) n s

/-- **Incompressibility for `ktComplexityWithSideOracle`:** for every two-channel oracle machine
`U`, side oracle `side`, and length `n`, there exists a binary string `x` of length `n` with
`KT_U^side(x) ≥ n + 1`. -/
theorem exists_length_eq_le_ktComplexityWithSideOracle {k : ℕ} {State : Type}
    (U : MultiTapeMachine k Bool State Bool Id) (side : List Bool → List Bool) (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ ((n + 1 : ℕ) : ℕ∞) ≤ ktComplexityWithSideOracle U side x :=
  exists_length_eq_le_ktComplexityOf U (fun d => sideHandler d side) n

/-- Direct random-access copy machine: streams input bits (`encNat i`) onto the oracle query
buffer until reaching the right blank, queries `descOracle`, emits the single returned bit (if
any), and halts. -/
def directCopyMachine : MultiTapeMachine 0 Bool Bool Unit Id where
  initial := false
  tr s inSym _ ansSym :=
    match s with
    | false =>
      match inSym with
      | some b =>
        .step { state := some false, inputTape := 1, workTapes := Fin.elim0, output := none }
          (fun _ => some b) (fun _ => 0)
      | none => .query () true
    | true =>
      .step { state := none, inputTape := 0, workTapes := Fin.elim0, output := ansSym () }
        (fun _ => none) (fun _ => 0)

private theorem directCopyMachine_scan (d input : List Bool) (k : ℕ) (hk : k ≤ input.length) :
    (stepOracle directCopyMachine (fun _ => descOracle d))^[k]
        (directCopyMachine.initialConfig input) =
      { tapes := Cfg.mk (some false) ⟨1 + k, by omega⟩ Fin.elim0 Fin.elim0 []
        channels := fun _ => ⟨input.take k, [], 0⟩ } := by
  induction k with
  | zero =>
    exact MultiTapeMachine.Config.ext (Cfg.ext_zero_tapes rfl rfl rfl) (funext fun _ => rfl)
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hk_lt : k < input.length := by omega
    have hsym : (Cfg.mk (k := 0) (State := Bool) (input := input)
        (some false) ⟨1 + k, by omega⟩ Fin.elim0 Fin.elim0 []).inputSymbol = some input[k] :=
      inputSymbolInner k rfl hk_lt
    simp only [stepOracle, directCopyMachine, hsym, MultiTapeMachine.Config.step]
    refine MultiTapeMachine.Config.ext ?_ (funext fun _ => ?_)
    · refine Cfg.ext_zero_tapes rfl ?_ rfl
      simpa [Action.apply, Nat.add_assoc] using
        moveInputPos_pos_of_ne_right (⟨1 + k, by omega⟩ : Fin (input.length + 2)) (by simp; omega)
    · refine MultiTapeMachine.Channel.ext ?_ rfl (by simp)
      simp only [Option.toList_some, List.take_succ_eq_append_getElem hk_lt]

private theorem directCopyMachine_run (d : List Bool) (i : ℕ) :
    runOracle directCopyMachine (fun _ => descOracle d) (encNat i) ((encNat i).length + 1) =
      { tapes := Cfg.mk (some true) ⟨1 + (encNat i).length, by omega⟩ Fin.elim0 Fin.elim0 []
        channels := fun _ => ⟨[], (d[i]?).toList, 0⟩ } ∧
    HaltsWithWithin directCopyMachine (fun _ => descOracle d) i (d[i]?).toList
      ((encNat i).length + 2) := by
  have hscan := directCopyMachine_scan d (encNat i) (encNat i).length le_rfl
  have hstep1 :
      runOracle directCopyMachine (fun _ => descOracle d) (encNat i) ((encNat i).length + 1) =
        { tapes := Cfg.mk (some true) ⟨1 + (encNat i).length, by omega⟩ Fin.elim0 Fin.elim0 []
          channels := fun _ => ⟨[], (d[i]?).toList, 0⟩ } := by
    rw [runOracle, Function.iterate_succ_apply', hscan]
    have hblank : (Cfg.mk (k := 0) (State := Bool) (input := encNat i)
        (some false) ⟨1 + (encNat i).length, by omega⟩ Fin.elim0 Fin.elim0 []).inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (Or.inr (by simp; omega))
    simp only [stepOracle, directCopyMachine, hblank, MultiTapeMachine.Config.receive,
      List.take_length, descOracle, ofBits_encNat]
    exact MultiTapeMachine.Config.ext (Cfg.ext_zero_tapes rfl rfl rfl)
      (funext fun u => by cases u; rfl)
  refine ⟨hstep1, ?_⟩
  have hstep2 :
      runOracle directCopyMachine (fun _ => descOracle d) (encNat i) ((encNat i).length + 2) =
        { tapes := Cfg.mk none ⟨1 + (encNat i).length, by omega⟩
            Fin.elim0 Fin.elim0 (d[i]?).toList
          channels := fun _ => ⟨[], (d[i]?).toList, 0⟩ } := by
    rw [runOracle, Function.iterate_succ_apply', ← runOracle, hstep1]
    have hans : (MultiTapeMachine.Config.mk (k := 0) (State := Bool) (Oracle := Unit)
        (input := encNat i)
        (Cfg.mk (some true) ⟨1 + (encNat i).length, by omega⟩ Fin.elim0 Fin.elim0 [])
        (fun _ => ⟨[], (d[i]?).toList, 0⟩)).answerSymbols () = d[i]? := by
      simp only [MultiTapeMachine.Config.answerSymbols, MultiTapeMachine.Channel.answerSymbol]
      cases d[i]? <;> simp
    simp only [stepOracle, directCopyMachine, hans, MultiTapeMachine.Config.step]
    refine MultiTapeMachine.Config.ext (Cfg.ext_zero_tapes rfl (by simp [Action.apply])
      (by simp [Action.apply])) (funext fun _ => by simp)
  exact ⟨by rw [hstep2], by rw [hstep2]⟩

/-- **Exact `KT` complexity for `directCopyMachine`:** every binary string `x` achieves
`KT_{directCopyMachine}(x) = |x| + |x|.size + 2`, with optimal witness `(x, |x|.size + 2)`. -/
theorem ktComplexity_directCopyMachine (x : List Bool) :
    ktComplexity directCopyMachine x = ((x.length + x.length.size + 2 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ (le_sInf ?_)
  · refine (ktComplexity_le_natCast_iff directCopyMachine x _).mpr
      ⟨x, x.length.size + 2, by omega, fun i hi => ?_⟩
    have hlen : (encNat i).length ≤ x.length.size := by
      simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hi
    exact (directCopyMachine_run x i).2.mono (by omega)
  · rintro _ ⟨d, t, rfl, hrun⟩
    have hlen_end : (encNat x.length).length = x.length.size := by
      simp [encNat_apply, Nat.size_eq_bits_len]
    have ht_ge : x.length.size + 2 ≤ t := by
      have hend := hrun x.length le_rfl
      by_contra hlt
      push Not at hlt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : t < (encNat x.length).length + 2))
        with hscan_lt | rfl
      · have hst := congrArg (·.tapes.state)
          (directCopyMachine_scan d (encNat x.length) t (by omega))
        exact Option.some_ne_none _ (hst.symm.trans hend.1)
      · have hst := congrArg (·.tapes.state) (directCopyMachine_run d x.length).1
        exact Option.some_ne_none _ (hst.symm.trans hend.1)
    have hd_len : x.length ≤ d.length := by
      by_cases hx : x = []
      · simp [hx]
      · have hx_pos : 0 < x.length := List.length_pos_of_ne_nil hx
        have hlen_prev : (encNat (x.length - 1)).length ≤ x.length.size := by
          simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (Nat.sub_le x.length 1)
        have hlast := hrun (x.length - 1) (Nat.sub_le _ _)
        have hsame := runOracle_mono_halted directCopyMachine (fun _ => descOracle d) (t' := t)
          (by omega) (directCopyMachine_run d (x.length - 1)).2.1
          (directCopyMachine_run d (x.length - 1)).2.2
        have hout : (d[x.length - 1]?).toList = (x[x.length - 1]?).toList :=
          hsame.2.symm.trans hlast.2
        have hx_some : x[x.length - 1]? = some (x[x.length - 1]'(by omega)) :=
          List.getElem?_eq_getElem (by omega)
        by_contra hd_lt
        rw [List.getElem?_eq_none (by omega), hx_some] at hout
        cases hout
    exact_mod_cast (by omega : x.length + x.length.size + 2 ≤ d.length + t)

/-! ### `MKTP` instances, encoding, language, and theorems -/

/-- An instance `(word, threshold)` of the Minimum `KT`-Complexity Problem (`MKTP`). -/
structure Instance where
  /-- Target binary string `x`. -/
  word : List Bool
  /-- Upper-bound threshold `s` on `ktComplexity U word`. -/
  threshold : ℕ
  deriving DecidableEq

/-- Canonical encoding of `MKTP.Instance`: frames `word : List Bool` (`encBits`) followed by
`threshold : ℕ` in **unary** (`encUnary`), matching
[Allender et al., Section 2][AllenderBuhrmanKouckyVanMelkebeekRonneburger2006] (`(x, 1^s)`) and
`MKtP` / `MINKT`. -/
enc_structure enc : Instance where
  word : encBits, threshold : encUnary

/-- A machine with a finite set of control states for the decision problem. The counting
bounds on raw complexity also apply without this restriction. -/
structure FiniteControl where
  /-- Number of work tapes. -/
  k : ℕ
  /-- Control states. -/
  State : Type
  /-- Excludes unbounded information stored in control. -/
  finite : Finite State
  /-- Random-access machine operating on these states. -/
  machine : MultiTapeMachine k Bool State Unit Id

/-- Decision language for a fixed finite-control machine. Counting lemmas for `ktComplexity`
allow arbitrary state spaces. Finiteness here excludes encoding a noneffective function in
unbounded control. A universal-machine interpretation additionally needs universality of `U`.
For this machine, `(x, s) ∈ language U` iff `ktComplexity U.machine x ≤ s`
([Allender et al., Section 2][AllenderBuhrmanKouckyVanMelkebeekRonneburger2006]). -/
def language (U : FiniteControl) : Set Instance :=
  { inst | ktComplexity U.machine inst.word ≤ (inst.threshold : ℕ∞) }

/-- Membership characterization for `MKTP.language U`. -/
theorem mem_language_iff (U : FiniteControl) (inst : Instance) :
    inst ∈ language U ↔ ktComplexity U.machine inst.word ≤ (inst.threshold : ℕ∞) :=
  Iff.rfl

/-- `MKTP.language U` is monotone in the threshold. -/
theorem mem_language_mono (U : FiniteControl) {x : List Bool} {s s' : ℕ}
    (hmem : (⟨x, s⟩ : Instance) ∈ language U) (hs : s ≤ s') :
    (⟨x, s'⟩ : Instance) ∈ language U :=
  (mem_language_iff U _).mpr (((mem_language_iff U _).mp hmem).trans (Nat.cast_le.mpr hs))

/-- **Counting bound for `MKTP.language`:** at most `2 ^ s - 1` binary strings of length `n`
satisfy `⟨x, s⟩ ∈ language U`. -/
theorem encard_setOf_length_eq_mem_language_le (U : FiniteControl) (n s : ℕ) :
    {x : List Bool | x.length = n ∧ (⟨x, s⟩ : Instance) ∈ language U}.encard ≤
      ((2 ^ s - 1 : ℕ) : ℕ∞) :=
  encard_setOf_length_eq_ktComplexity_le_le U.machine n s

/-- **Incompressibility for `MKTP.language`:** for every finite-control machine `U`,
length `n`, and threshold `s ≤ n`, there exists a string `x` of length `n` with
`⟨x, s⟩ ∉ language U`. -/
theorem exists_not_mem_language (U : FiniteControl) {n s : ℕ} (hs : s ≤ n) :
    ∃ x : List Bool, x.length = n ∧ (⟨x, s⟩ : Instance) ∉ language U := by
  obtain ⟨x, hx_len, hx_kt⟩ := exists_length_eq_le_ktComplexity U.machine n
  refine ⟨x, hx_len, fun hmem => ?_⟩
  have hle : ((n + 1 : ℕ) : ℕ∞) ≤ (s : ℕ∞) := hx_kt.trans hmem
  have : n + 1 ≤ s := by exact_mod_cast hle
  omega

/-! ### Non-vacuity and boundary witnesses for `MKTP.language` -/

private def copyControl : FiniteControl := ⟨0, Bool, inferInstance, directCopyMachine⟩

private example : ⟨[true], 4⟩ ∈ language copyControl := by
  rw [mem_language_iff]
  simp only [copyControl, ktComplexity_directCopyMachine]
  decide

private example : ⟨[true], 3⟩ ∉ language copyControl := by
  rw [mem_language_iff]
  simp only [copyControl, ktComplexity_directCopyMachine]
  decide

private example : ⟨[], 2⟩ ∈ language copyControl := by
  rw [mem_language_iff]
  simp only [copyControl, ktComplexity_directCopyMachine]
  decide

private example : ⟨[], 1⟩ ∉ language copyControl := by
  rw [mem_language_iff]
  simp only [copyControl, ktComplexity_directCopyMachine]
  decide

end Cslib.Kolmogorov.MKTP
