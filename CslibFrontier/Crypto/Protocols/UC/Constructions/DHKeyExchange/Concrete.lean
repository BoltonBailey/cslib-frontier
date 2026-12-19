/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Reduction
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Corrupted
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Corrupted
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.SuppCases

/-!
# DHKE simulator call budgets, corrupted bounds, DDH transfer helpers, and `7`-query separation

This module packages single-session (`dhReal` vs. `fkeGroup`) and tight factor-`1` multi-session
(`dhMultiReal` vs. `fkeGroupMulti`) UC Diffie–Hellman key exchange lemmas in `cslib-frontier`'s
**static-corruption, pull-based, unbounded-local-computation port model** (`UC.Execution`,
`UC.ConcreteCalls`, `#6043`, `#11047`, `#4088`). No equivalence with PPT ITM UC
([Canetti2020]) is claimed; all theorems here are original library call-budget, corrupted-party,
conditional algebraic transfer helpers, and statistical separation results built over
`DHKeyExchange.Corrupted`, `DHKeyExchange.Reduction`, `DHKeyExchange.MultiSession.Corrupted`, and
`DHKeyExchange.MultiSession.Reduction`.

1. **Concrete simulator call budgets (`dhSim_isBounded`, `dhMultiSim_isBounded`):** when every
   group description in `F` has bit-length bounded order `(encNat (F.order d)).length ≤ orderBits`,
   both `dhSim F κ C` and `dhMultiSim F SID κ C` satisfy
   `Machine.IsBounded (2 * (κ + orderBits) + 3)`
   (`1` status query, `≤ 2 * (κ + orderBits)` `sampleExp` coin flips in `dhResolveExps`, and `≤ 2`
   idempotent backdoor queries in `dhFlushBackdoor`). Because `Machine.IsBounded` leaves oracle
   replies unconstrained, unbounded-order families require `PPTParam.replyBound` truncation as in
   `Realize.lean` and `MultiSession.lean` (`#8377`, `#5293`).
2. **Unconditional `0`-error corrupted-party security (`dh_corrupt_indistinguishableWithin`,
   `dhMulti_corrupt_indistinguishableWithin`):** whenever `test.corrupted.Nonempty`, both
   single-session and multi-session protocols realize their ideal functionalities with exact error
   `0` against arbitrary adversaries over any resource type, without DDH or query bounds.
3. **Conditional single-session and tight factor-`1` multi-session DDH transfer helpers:**
   * Single-session `dh_indistinguishableWithin_of_ddh_of_reduction_within` and
     `dh_dummy_indistinguishableWithin_of_ddh_of_reduction_within` are conditional transfer helpers
     taking a caller-supplied `WithinUC` and reduction-membership premise `hMap` (`WithinDDH` on
     `dhDistinguisher`) with additive error `4 / 2 ^ κ`.
   * Multi-session `dhMulti_indistinguishableWithin_of_ddh_of_reduction_within` and
     `dhMulti_dummy_indistinguishableWithin_of_ddh_of_reduction_within` are conditional transfer
     helpers over a caller-supplied `WithinUC` (accompanied by `hQ` bounding honest-run calls via
     `ucWithinCalls` or external queries `ProbOracleComp.IsQueryBounded` in the dummy case)
     connecting to `advantage_dhMulti_le_of_queryBounded`, yielding
     **factor `1`** on the single-DDH advantage plus expected inverse group order and
     `10 * (Q + 1) / 2 ^ κ` statistical loss. Because the port model has unbounded local
     computation and `ucWithinCalls` alone does not rule out Section 4's `7`-query key-checking
     attack (`hDDH` + `hMap` over unbounded `ucWithinCalls` at `qZ ≥ 7` is unsatisfiable),
     `WithinUC` must restrict to a computational class rather than `ucWithinCalls` alone (`#5285`).
4. **`7`-query all-honest statistical impossibility (`dhKeyCheckEnv`,
   `not_dh_indistinguishableWithin_ucWithinCalls`):** an explicit `7`-query environment
   (`ucWithinCalls κ 7`) extracts the public transcript `(d, u, v, w)` and checks Diffie–Hellman
   consistency, achieving probability `1` against `ucDummyGame (dhReal F gen)` and probability at
   most `(∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal` against
   `ucGame (fkeGroup F gen).toProtocol S` for **every** (even computationally unbounded) simulator
   `S`, refuting `Game.IndistinguishableWithin ... ucWithinCalls ε` whenever
   `ε κ qZ + E[1 / |G|] < 1` (`qZ ≥ 7`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.dhKeyCheckEnv`: `7`-query transcript-checking environment against
  `dhReal` and `fkeGroup`.

## Main results

* `Cslib.Crypto.Protocols.UC.dhFlushBackdoor_length_le`,
  `Cslib.Crypto.Protocols.UC.dhSim_isBounded`,
  `Cslib.Crypto.Protocols.UC.dhMultiSim_isBounded`: tight simulator call budgets under a uniform
  group-order bit-length bound.
* `Cslib.Crypto.Protocols.UC.dh_corrupt_indistinguishableWithin`,
  `Cslib.Crypto.Protocols.UC.dhMulti_corrupt_indistinguishableWithin`: unconditional `0`-error
  concrete UC security on nonempty corruption sets.
* `Cslib.Crypto.Protocols.UC.dh_indistinguishableWithin_of_ddh_of_reduction_within`,
  `Cslib.Crypto.Protocols.UC.dh_dummy_indistinguishableWithin_of_ddh_of_reduction_within`:
  single-session conditional DDH transfer helpers across static corruption sets.
* `Cslib.Crypto.Protocols.UC.dhMulti_indistinguishableWithin_of_ddh_of_reduction_within`,
  `Cslib.Crypto.Protocols.UC.dhMulti_dummy_indistinguishableWithin_of_ddh_of_reduction_within`:
  tight factor-`1` multi-session conditional DDH transfer helpers over caller-supplied `WithinUC`.
* `Cslib.Crypto.Protocols.UC.dhKeyCheckEnv_withinCalls`,
  `Cslib.Crypto.Protocols.UC.succProbability_ucDummyGame_dhReal_keyCheck_eq_one`,
  `Cslib.Crypto.Protocols.UC.succProbability_ucGame_fkeGroup_keyCheck_le`,
  `Cslib.Crypto.Protocols.UC.not_dh_indistinguishableWithin_ucWithinCalls`: `7`-query all-honest
  impossibility separation showing computational hardness is required.

## References

* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002: two-party key exchange over authenticated channels.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework background.
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Construction 11.2: Diffie–Hellman key exchange.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5 and Section 10.11 (Exercise 10.11, Multi-DDH random self-reducibility).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Concrete simulator call budgets (`Machine.IsBounded`) -/

section Budgets

/-- `dhFlushBackdoor` emits at most `2` backdoor calls for any `C : Finset (Fin 2)` and state:
either both parties are honest (at most `[.deliver 0, .deliver 1]`), or one honest party checks at
most `[.setKey k, .deliver j]`. -/
theorem dhFlushBackdoor_length_le (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (e : DhExps) (auth : DuplexState) :
    (dhFlushBackdoor F C d e auth).length ≤ 2 := by
  dsimp only [dhFlushBackdoor]
  have h10 : (1 : Fin 2) - 0 = 1 := rfl
  have h11 : (1 : Fin 2) - 1 = 0 := rfl
  rw [List.length_append, h10, h11]
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C
  · simp [h0, h1]
  · simp only [h0, h1, not_false_eq_true, not_true_eq_false, false_and, true_and, ↓reduceIte,
      List.length_nil, zero_add]
    split_ifs
    · cases (auth.get 0).msg.bind (deriveKey F d (e.get 1)) <;> simp
    · simp
  · simp only [h0, h1, not_false_eq_true, not_true_eq_false, false_and, true_and, ↓reduceIte,
      List.length_nil, add_zero]
    split_ifs
    · cases (auth.get 1).msg.bind (deriveKey F d (e.get 0)) <;> simp
    · simp
  · simp only [h0, h1, not_false_eq_true, true_and, ↓reduceIte]
    split_ifs <;> simp

private theorem isQueryBounded_dhResolveExps (F : DecodablePrimeOrderGroupFamily) {orderBits : ℕ}
    (hord : ∀ d : F.Desc, (Encoding.encNat (F.order d)).length ≤ orderBits) (κ : ℕ) (d : F.Desc)
    (ox : Option DhExps) :
    (dhResolveExps F κ d ox).IsQueryBounded (2 * (κ + orderBits)) := by
  cases ox with
  | some e => exact OracleComp.IsCostBounded.pure _ _
  | none =>
    have h0 : (F.sampleExp κ d).IsQueryBounded (κ + orderBits) :=
      (F.sampleExp_isQueryBounded κ d).mono (Nat.add_le_add_left (hord d) κ)
    exact (h0.bind fun _ => h0.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private theorem isQueryBounded_queryNet {NetQ NetR : Type} (q : NetQ) :
    OracleComp.IsQueryBounded (queryNet (NetQ := NetQ) (NetR := NetR) q) 1 := by
  dsimp only [queryNet, ProbOracleComp.query]
  exact OracleComp.IsCostBounded.query _

private theorem isQueryBounded_dhMultiCallBackdoors (F : DecodablePrimeOrderGroupFamily)
    {SID : Type} (sid : SID) (qs : List KeBackdoor) :
    OracleComp.IsQueryBounded (dhMultiCallBackdoors F sid qs) qs.length := by
  have hf : ∀ (_ : Unit) (q : KeBackdoor),
      OracleComp.IsQueryBounded
        ((fun _ => ()) <$> queryNet (NetQ := KeMultiGroupNetQ SID) (NetR := KeGroupNetR F)
          (.inr (.inr ⟨sid, q⟩))) 1 := fun _ q =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_queryNet _)
  simpa only [dhMultiCallBackdoors, Nat.mul_one] using OracleComp.IsCostBounded.foldlM hf () qs

/-- Under a uniform descriptor order bit-length bound `orderBits`, every activation of `dhSim F`
makes at most `2 * (κ + orderBits) + 3` calls (`1` status query, `≤ 2 * (κ + orderBits)` fair coins
for `dhResolveExps`, and `≤ 2` backdoor flush calls). -/
theorem dhSim_isBounded (F : DecodablePrimeOrderGroupFamily) {orderBits : ℕ}
    (hord : ∀ d : F.Desc, (Encoding.encNat (F.order d)).length ≤ orderBits) (κ : ℕ)
    (C : Finset (Fin 2)) :
    (dhSim F κ C).IsBounded (2 * (κ + orderBits) + 3) := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, inp⟩ | ⟨⟨⟩ | a⟩
  · exact OracleComp.IsCostBounded.pure _ _
  · have h : OracleComp.IsQueryBounded (((dhSim F κ C).handle (.inr (.inl ()))).run s)
        (1 + 0) :=
      OracleComp.IsCostBounded.bind (isQueryBounded_queryNet _) fun r => by
        cases r <;> exact OracleComp.IsCostBounded.pure _ 0
    refine h.mono ?_; omega
  · suffices h : OracleComp.IsQueryBounded (((dhSim F κ C).handle (.inr (.inr a))).run s)
        (1 + (2 * (κ + orderBits) + 2)) by refine h.mono ?_; omega
    refine OracleComp.IsCostBounded.bind (isQueryBounded_queryNet _) fun r => ?_
    cases r with
    | inl o => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
    | inr st =>
      refine (Machine.isQueryBounded_sample
        (isQueryBounded_dhResolveExps F hord κ st.desc s.exps)).bind fun e => ?_
      refine ((isQueryBounded_queryNetAll _).mono ?_).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
      simpa using dhFlushBackdoor_length_le F C st.desc e
        (DuplexState.routed (fun _ _ => true) C a
          (dhSyncAuth F C st e { s.auth with secParam := κ })).2

/-- Under a uniform descriptor order bit-length bound `orderBits`, every activation of
`dhMultiSim F SID` makes at most `2 * (κ + orderBits) + 3` calls (`1` status query,
`≤ 2 * (κ + orderBits)` fair coins for `dhResolveExps`, and `≤ 2` backdoor flush calls). -/
theorem dhMultiSim_isBounded (F : DecodablePrimeOrderGroupFamily) {orderBits : ℕ}
    (hord : ∀ d : F.Desc, (Encoding.encNat (F.order d)).length ≤ orderBits) (SID : Type)
    [DecidableEq SID] (κ : ℕ) (C : Finset (Fin 2)) :
    (dhMultiSim F SID κ C).IsBounded (2 * (κ + orderBits) + 3) := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, inp⟩ | ⟨⟨⟩ | a⟩
  · exact OracleComp.IsCostBounded.pure _ _
  · have h : OracleComp.IsQueryBounded (((dhMultiSim F SID κ C).handle (.inr (.inl ()))).run s)
        (1 + 0) :=
      OracleComp.IsCostBounded.bind (isQueryBounded_queryNet _) fun r => by
        cases r <;> exact OracleComp.IsCostBounded.pure _ 0
    refine h.mono ?_; omega
  · suffices h : OracleComp.IsQueryBounded (((dhMultiSim F SID κ C).handle (.inr (.inr a))).run s)
        (1 + (2 * (κ + orderBits) + 2)) by refine h.mono ?_; omega
    refine OracleComp.IsCostBounded.bind (isQueryBounded_queryNet _) fun r => ?_
    cases r with
    | inl o => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
    | inr st =>
      by_cases hact : C ≠ ∅ ∨ st.req0 ∨ st.req1
      · simp only [hact, ↓reduceIte]
        refine (Machine.isQueryBounded_sample
          (isQueryBounded_dhResolveExps F hord κ st.desc _)).bind fun e => ?_
        refine ((isQueryBounded_dhMultiCallBackdoors F _ _).mono ?_).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0
        exact dhFlushBackdoor_length_le F C st.desc e _
      · simp only [hact, ↓reduceIte]
        exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)

end Budgets

/-! ### Unconditional `0`-error corrupted-party security -/

section Corrupted

/-- **Unconditional `0`-error concrete UC security under corruption (single-session):** whenever
`test.corrupted.Nonempty`, `dhReal F gen` with any adversary `A` has exact `0` distinguishing
advantage against `(fkeGroup F gen).toProtocol` with `compSim (dhSim F) A`, over any resource
type `Resource` and with no DDH or call-budget assumptions. -/
theorem dh_corrupt_indistinguishableWithin (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
    {Resource : Type*} :
    Game.IndistinguishableWithin
      (ucGame (dhReal F gen) A)
      (ucGame (fkeGroup F gen).toProtocol (compSim (dhSim F) A))
      (fun (_ : ℕ) (_ : Resource)
        (test : UCTest 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR) =>
          test.corrupted.Nonempty)
      (fun _ _ => 0) := by
  intro κ _ test hC
  change Game.advantage (exec (dhReal F gen) A test.corrupted test.env κ test.aux).eval
    (exec (fkeGroup F gen).toProtocol (compSim (dhSim F) A)
      test.corrupted test.env κ test.aux).eval ≤ 0
  rw [eval_exec_dh_eq_of_nonempty F gen A hC test.env κ test.aux, Game.advantage_self]

/-- **Unconditional `0`-error concrete UC security under corruption (multi-session):** whenever
`test.corrupted.Nonempty`, `dhMultiReal F gen SID` with any adversary `A` has exact `0`
distinguishing advantage against `(fkeGroupMulti F gen SID).toProtocol` with
`compSim (dhMultiSim F SID) A`, over any resource type `Resource` and with no DDH, order, or
call-budget assumptions. -/
theorem dhMulti_corrupt_indistinguishableWithin (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (SID : Type) [DecidableEq SID] {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    {Resource : Type*} :
    Game.IndistinguishableWithin
      (ucGame (dhMultiReal F gen SID) A)
      (ucGame (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A))
      (fun (_ : ℕ) (_ : Resource)
        (test : UCTest 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR) =>
          test.corrupted.Nonempty)
      (fun _ _ => 0) := by
  intro κ _ test hC
  change Game.advantage (exec (dhMultiReal F gen SID) A test.corrupted test.env κ test.aux).eval
    (exec (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A)
      test.corrupted test.env κ test.aux).eval ≤ 0
  rw [eval_exec_dhMulti_eq_of_nonempty F gen test.corrupted hC A test.env κ test.aux,
    Game.advantage_self]

end Corrupted

/-! ### Conditional single-session DDH transfer helpers -/

section SingleSession

/-- **Conditional algebraic transfer helper (single-session, general adversary):** assumes
`WithinDDH` holds on the constructed reduction distinguisher `dhDistinguisher F A test.env test.aux`
for every `WithinUC`-admissible honest test (`hMap`, `#5285`), rather than standing alone as a
computational security theorem. Transfers `hDDH` (`(WithinDDH, εDDH)`) to
`ucGame (dhReal F gen) A` vs. `ucGame (fkeGroup F gen).toProtocol (compSim (dhSim F) A)` with error
`εDDH κ (mapRes κ r) + 4 / 2 ^ κ` (`0` when `test.corrupted.Nonempty`).

Static-corruption, pull-based, unbounded-local-computation UC port model (`#11047`, `#4088`,
`#6043`); any nontrivial `WithinUC` / `WithinDDH` instantiation must restrict environments and
distinguishers to a computational class rather than `ucWithinCalls` alone (Section 4). -/
theorem dh_indistinguishableWithin_of_ddh_of_reduction_within {UCRes DDHRes : Type*}
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) DhNetQ (DhNetR F) AdvQ AdvR)
    {WithinUC : ℕ → UCRes → UCTest 2 KeGroupInput (F.Desc ⊕ List Bool) AdvQ AdvR → Prop}
    {WithinDDH : ℕ → DDHRes → F.toPrimeOrderGroupFamily.DDHDistinguisher → Prop}
    {εDDH : ℕ → DDHRes → ℝ≥0} (mapRes : ℕ → UCRes → DDHRes)
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => (gen n).eval)
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => (gen n).eval)
      WithinDDH εDDH)
    (hMap : ∀ κ r test, WithinUC κ r test → test.corrupted = ∅ →
      WithinDDH κ (mapRes κ r) (dhDistinguisher F A test.env test.aux)) :
    Game.IndistinguishableWithin
      (ucGame (dhReal F gen) A)
      (ucGame (fkeGroup F gen).toProtocol (compSim (dhSim F) A))
      WithinUC (fun κ r => εDDH κ (mapRes κ r) + 4 / 2 ^ κ) := by
  intro κ r test hW
  rcases test.corrupted.eq_empty_or_nonempty with hC | hC
  · have hadv := advantage_dh_le F gen A test.env κ test.aux
    have hddh := hDDH κ (mapRes κ r) (dhDistinguisher F A test.env test.aux) (hMap κ r test hW hC)
    change advantage (dhReal F gen) (fkeGroup F gen).toProtocol A (compSim (dhSim F) A)
      test.corrupted test.env κ test.aux ≤ _
    rw [hC]
    exact hadv.trans (add_le_add hddh le_rfl)
  · change Game.advantage (exec (dhReal F gen) A test.corrupted test.env κ test.aux).eval
      (exec (fkeGroup F gen).toProtocol (compSim (dhSim F) A)
        test.corrupted test.env κ test.aux).eval ≤ _
    rw [eval_exec_dh_eq_of_nonempty F gen A hC test.env κ test.aux, Game.advantage_self]
    exact zero_le

/-- **Conditional algebraic transfer helper (single-session, dummy adversary):** instantiates
`dh_indistinguishableWithin_of_ddh_of_reduction_within` with
`dummyAdversary 2 DhRealQ (DhRealR F)` and simplifies `compSim (dhSim F) dummyAdversary` to
`dhSim F`. This is a conditional transfer helper assuming `WithinDDH` on the constructed
`dhDistinguisher` (`hMap`, `#5285`), not a standalone computational security theorem; `WithinUC`
cannot simply be taken to be unbounded `ucWithinCalls` (Section 4). -/
theorem dh_dummy_indistinguishableWithin_of_ddh_of_reduction_within {UCRes DDHRes : Type*}
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    {WithinUC : ℕ → UCRes →
      UCTest 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F) → Prop}
    {WithinDDH : ℕ → DDHRes → F.toPrimeOrderGroupFamily.DDHDistinguisher → Prop}
    {εDDH : ℕ → DDHRes → ℝ≥0} (mapRes : ℕ → UCRes → DDHRes)
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => (gen n).eval)
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => (gen n).eval)
      WithinDDH εDDH)
    (hMap : ∀ κ r test, WithinUC κ r test → test.corrupted = ∅ →
      WithinDDH κ (mapRes κ r)
        (dhDistinguisher F (dummyAdversary 2 DhRealQ (DhRealR F)) test.env test.aux)) :
    Game.IndistinguishableWithin
      (ucDummyGame (dhReal F gen))
      (ucGame (fkeGroup F gen).toProtocol (dhSim F))
      WithinUC (fun κ r => εDDH κ (mapRes κ r) + 4 / 2 ^ κ) := by
  have h := dh_indistinguishableWithin_of_ddh_of_reduction_within F gen
    (dummyAdversary 2 DhRealQ (DhRealR F)) mapRes hDDH hMap
  intro κ r test hW
  simpa only [ucDummyGame, ucGame, exec_compSim, absorbAdversary_dummy] using h κ r test hW

end SingleSession

/-! ### Conditional multi-session factor-`1` DDH transfer helpers -/

section MultiSession

private theorem dhMulti_advantage_le_of_ddh_at {DDHRes : Type*}
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (SID : Type) [DecidableEq SID] {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (test : UCTest 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (κ Q : ℕ) {WithinDDH : ℕ → DDHRes → F.toPrimeOrderGroupFamily.DDHDistinguisher → Prop}
    {εDDH : ℕ → DDHRes → ℝ≥0} (rDDH : DDHRes)
    (hQ : test.corrupted = ∅ →
      ProbOracleComp.IsQueryBounded (absorbAdversary ∅ A test.env κ test.aux) Q)
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => (gen n).eval)
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => (gen n).eval)
      WithinDDH εDDH)
    (hMap : test.corrupted = ∅ →
      WithinDDH κ rDDH
        (dhMultiDistinguisherOfQueryBounded F SID (fun _ => Q) A test.env test.aux)) :
    Game.advantage
        (ucGame (dhMultiReal F gen SID) A test κ)
        (ucGame (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A) test κ) ≤
      εDDH κ rDDH +
        (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        (10 * (Q + 1) : ℝ≥0) / 2 ^ κ := by
  rcases test.corrupted.eq_empty_or_nonempty with hC | hC
  · have hadv :=
      advantage_dhMulti_le_of_queryBounded F gen (fun _ => Q) A test.env κ test.aux (hQ hC)
    have hddh := hDDH κ rDDH
      (dhMultiDistinguisherOfQueryBounded F SID (fun _ => Q) A test.env test.aux) (hMap hC)
    change advantage (dhMultiReal F gen SID) (fkeGroupMulti F gen SID).toProtocol A
      (compSim (dhMultiSim F SID) A) test.corrupted test.env κ test.aux ≤ _
    rw [hC]
    exact hadv.trans (add_le_add (add_le_add hddh le_rfl) le_rfl)
  · change Game.advantage
      (exec (dhMultiReal F gen SID) A test.corrupted test.env κ test.aux).eval
      (exec (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A)
        test.corrupted test.env κ test.aux).eval ≤ _
    rw [eval_exec_dhMulti_eq_of_nonempty F gen test.corrupted hC A test.env κ test.aux,
      Game.advantage_self]
    exact zero_le

/-- **Conditional algebraic transfer helper (multi-session, general adversary):** assumes both
an honest-run call budget `hQ` (`ucWithinCalls κ (qZ κ r) test` for `WithinUC`-admissible honest
tests) and the reduction-membership premise `hMap` (`WithinDDH` on
`dhMultiDistinguisherOfQueryBounded`, `#5285`), rather than standing alone as a computational
security theorem. For any `[DecidableEq SID]` and `A` with call budget `(A κ ∅).IsBounded (qA κ)`,
bounds the distinguishing advantage by **`1` ×** `εDDH κ (mapRes κ r)` plus expected inverse group
order and `10 * (ucAbsorbBound (qZ κ r) (qA κ) + 1) / 2 ^ κ`. Because `ucWithinCalls` alone does
not bound local computation, taking `WithinUC := ucWithinCalls` at `qZ ≥ 7` makes `(hDDH, hMap)`
unsatisfiable against Section 4's attack. -/
theorem dhMulti_indistinguishableWithin_of_ddh_of_reduction_within {UCRes DDHRes : Type*}
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (SID : Type) [DecidableEq SID] {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    {qA : ℕ → ℕ} (hA : ∀ κ, (A κ ∅).IsBounded (qA κ))
    {WithinUC : ℕ → UCRes →
      UCTest 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR → Prop}
    {WithinDDH : ℕ → DDHRes → F.toPrimeOrderGroupFamily.DDHDistinguisher → Prop}
    {εDDH : ℕ → DDHRes → ℝ≥0} (qZ : ℕ → UCRes → ℕ) (mapRes : ℕ → UCRes → DDHRes)
    (hQ : ∀ κ r test, WithinUC κ r test → test.corrupted = ∅ → ucWithinCalls κ (qZ κ r) test)
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => (gen n).eval)
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => (gen n).eval)
      WithinDDH εDDH)
    (hMap : ∀ κ r test, WithinUC κ r test → test.corrupted = ∅ →
      WithinDDH κ (mapRes κ r)
        (dhMultiDistinguisherOfQueryBounded F SID
          (fun _ => ucAbsorbBound (qZ κ r) (qA κ)) A test.env test.aux)) :
    Game.IndistinguishableWithin
      (ucGame (dhMultiReal F gen SID) A)
      (ucGame (fkeGroupMulti F gen SID).toProtocol (compSim (dhMultiSim F SID) A))
      WithinUC
      (fun κ r =>
        εDDH κ (mapRes κ r) +
          (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          (10 * (ucAbsorbBound (qZ κ r) (qA κ) + 1) : ℝ≥0) / 2 ^ κ) := fun κ r test hW =>
  dhMulti_advantage_le_of_ddh_at F gen SID A test κ (ucAbsorbBound (qZ κ r) (qA κ)) (mapRes κ r)
    (fun hC => (Machine.isQueryBounded_link
      (Machine.isBounded_liftRight (partySpec 2 (SubSessionInput SID KeGroupInput)
        (F.Desc ⊕ List Bool)) (hA κ))
      (hQ κ r test hW hC)).of_le fun q => by cases q <;> simp)
    hDDH (hMap κ r test hW)

/-- **Conditional algebraic transfer helper (multi-session, dummy adversary):** sharper
dummy-adversary instantiation using `absorbAdversary_dummy` directly so the `MultiDDH` query bound
is `qZ κ r` (giving `(10 * (qZ κ r + 1) : ℝ≥0) / 2 ^ κ`), requiring only an external-query bound
`ProbOracleComp.IsQueryBounded (test.env κ test.aux) (qZ κ r)` (`hQ`). Assumes both `hQ` and
`hMap` (`WithinDDH` on `dhMultiDistinguisherOfQueryBounded`, `#5285`), and is not a standalone
computational security theorem; callers must instantiate `WithinUC` with a computational class
rather than `ucWithinCalls` alone (Section 4). -/
theorem dhMulti_dummy_indistinguishableWithin_of_ddh_of_reduction_within {UCRes DDHRes : Type*}
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (SID : Type) [DecidableEq SID]
    {WithinUC : ℕ → UCRes →
      UCTest 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F) → Prop}
    {WithinDDH : ℕ → DDHRes → F.toPrimeOrderGroupFamily.DDHDistinguisher → Prop}
    {εDDH : ℕ → DDHRes → ℝ≥0} (qZ : ℕ → UCRes → ℕ) (mapRes : ℕ → UCRes → DDHRes)
    (hQ : ∀ κ r test, WithinUC κ r test → test.corrupted = ∅ →
      ProbOracleComp.IsQueryBounded (test.env κ test.aux) (qZ κ r))
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => (gen n).eval)
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => (gen n).eval)
      WithinDDH εDDH)
    (hMap : ∀ κ r test, WithinUC κ r test → test.corrupted = ∅ →
      WithinDDH κ (mapRes κ r)
        (dhMultiDistinguisherOfQueryBounded F SID (fun _ => qZ κ r)
          (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) test.env test.aux)) :
    Game.IndistinguishableWithin
      (ucDummyGame (dhMultiReal F gen SID))
      (ucGame (fkeGroupMulti F gen SID).toProtocol (dhMultiSim F SID))
      WithinUC
      (fun κ r =>
        εDDH κ (mapRes κ r) +
          (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          (10 * (qZ κ r + 1) : ℝ≥0) / 2 ^ κ) := by
  intro κ r test hW
  have h := dhMulti_advantage_le_of_ddh_at F gen SID
    (dummyAdversary 2 (DhMultiRealQ SID) (DhMultiRealR F)) test κ (qZ κ r) (mapRes κ r)
    (fun hC => by simpa only [absorbAdversary_dummy] using hQ κ r test hW hC)
    hDDH (hMap κ r test hW)
  simpa only [ucDummyGame, ucGame, exec_compSim, absorbAdversary_dummy] using h

end MultiSession

/-! ### `7`-query all-honest statistical impossibility separation -/

section Separation

/-- Explicit `7`-query all-honest UC environment against `dhReal` and `fkeGroup`: reads the sampled
group description `d` via party `0`'s `.params` port, initiates `.key` on both parties, leaks both
public shares via the dummy adversary port, releases party `1`'s share, polls party `0`'s derived
key, and evaluates `check d u v w` on the observed transcript `(d, u, v, w)`. -/
@[expose] def dhKeyCheckEnv (F : DecodablePrimeOrderGroupFamily)
    (check : F.Desc → List Bool → List Bool → List Bool → Bool) :
    Environment 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F) :=
  fun _ _ => do
    match ← queryParty (Out := F.Desc ⊕ List Bool) (AdvQ := DhRealQ) (AdvR := DhRealR F)
        0 .params with
    | some (.inl d) =>
      let _ ← queryParty 0 .key
      let _ ← queryParty 1 .key
      let r0 ← queryAdv (.inr (.inr (.inr (.leak 0))))
      let r1 ← queryAdv (.inr (.inr (.inr (.leak 1))))
      let _ ← queryAdv (.inr (.inr (.inr (.release 1))))
      match r0, r1 with
      | .inr (.inr (.inr (some u))), .inr (.inr (.inr (some v))) =>
        match ← queryParty 0 .key with
        | some (.inr w) => pure (check d u v w)
        | _ => pure false
      | _, _ => pure false
    | _ => pure false

/-- `dhKeyCheckEnv` respects `ucWithinCalls κ qZ` for every `qZ ≥ 7`, every `check`, and every
auxiliary word `aux`. -/
theorem dhKeyCheckEnv_withinCalls (F : DecodablePrimeOrderGroupFamily)
    (check : F.Desc → List Bool → List Bool → List Bool → Bool)
    (C : Finset (Fin 2)) (aux : List Bool) {κ qZ : ℕ} (hq : 7 ≤ qZ) :
    ucWithinCalls κ qZ ⟨C, dhKeyCheckEnv F check, aux⟩ := by
  dsimp only [ucWithinCalls]
  suffices h7 : OracleComp.IsQueryBounded (dhKeyCheckEnv F check κ aux)
      (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))) by refine h7.mono ?_; omega
  dsimp only [dhKeyCheckEnv, queryParty, queryAdv, ProbOracleComp.query]
  refine OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun r => ?_
  cases r with
  | none => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  | some val =>
    cases val with
    | inr _ => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
    | inl d =>
      refine OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ =>
        OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ =>
          OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun r0 =>
            OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun r1 =>
              OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun _ => ?_
      rcases r0 with _ | _ | _ | (_ | u) <;>
        try exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
      rcases r1 with _ | _ | _ | (_ | v) <;>
        try exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le _)
      exact OracleComp.IsCostBounded.bind (OracleComp.IsCostBounded.query _) fun rKey =>
        match rKey with
        | none => OracleComp.IsCostBounded.pure _ 0
        | some (.inl _) | some (.inr _) => OracleComp.IsCostBounded.pure _ 0

private theorem dhRealMachine_empty_handle_params (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (i : Fin 2) (p : DhState F) (d : DuplexState) :
    ((dhRealMachine F gen κ ∅).handle (.inl (i, .params))).run (p, d) =
      pure (some (Sum.inl p.desc), (p, d)) :=
  dhRealMachine_handle_params F gen κ ∅ (Finset.notMem_empty i) p d

private theorem dhRealMachine_empty_handle_key (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) (i : Fin 2) (p : DhState F) (d : DuplexState) :
    ((dhRealMachine F gen κ ∅).handle (.inl (i, .key))).run (p, d) =
      pure (dhRealKeyStep F i p d) :=
  dhRealMachine_handle_key F gen κ ∅ (Finset.notMem_empty i) p d

attribute [local uc_norm]
  dhRealMachine_empty_handle_params dhRealMachine_empty_handle_key dhRealMachine_handle_net_duplex

private theorem dhRealMachine_fst_runFrom_keyCheckEnv (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (check : F.Desc → List Bool → List Bool → List Bool → Bool)
    (aux : List Bool) (κ : ℕ) (hreal : ∀ d ∈ (gen κ).eval.support, ∀ a b : ZMod (F.order d),
      check d (F.encode d (a • F.generator d)) (F.encode d (b • F.generator d))
        (F.encode d ((a * b) • F.generator d)) = true)
    (d : F.Desc) (hd : d ∈ (gen κ).eval.support) (x0 x1 : ℕ) :
    Prod.fst <$> (dhRealMachine F gen κ ∅).runFrom (dhKeyCheckEnv F check κ aux)
        ({ desc := d, exps := { exp0 := x0 % F.order d, exp1 := x1 % F.order d } },
         { secParam := κ }) =
      pure true := by
  let p0 : DhState F := { desc := d, exps := { exp0 := x0 % F.order d, exp1 := x1 % F.order d } }
  let p1 : DhState F := { p0 with started0 := true }
  let p2 : DhState F := { p1 with started1 := true }
  let d0 : DuplexState := { secParam := κ }
  let d1 : DuplexState := { secParam := κ, slot0 := { msg := some (shareWord F d x0) } }
  let d2 : DuplexState := { d1 with slot1 := { msg := some (shareWord F d x1) } }
  let d3 : DuplexState := { d1 with slot1 := { msg := some (shareWord F d x1), released := true } }
  have hs2 : dhRealKeyStep F 0 p0 d0 = (none, (p1, d1)) := by
    simp [dhRealKeyStep, dhke_simps, DhState.setStarted, DuplexState.get, DuplexState.set,
      AuthSlot.submit, AuthSlot.read, p0, d0, p1, d1]
  have hs3 : dhRealKeyStep F 1 p1 d1 = (none, (p2, d2)) := by
    simp [dhRealKeyStep, dhke_simps, DhState.setStarted, DuplexState.get, DuplexState.set,
      AuthSlot.submit, AuthSlot.read, p1, d1, p2, d2, p0]
  have hs7 : dhRealKeyStep F 0 p2 d3 =
      (some (.inr (F.encode d
        (((x0 : ZMod (F.order d)) * (x1 : ZMod (F.order d))) • F.generator d))), (p2, d3)) := by
    simp [dhRealKeyStep, dhke_simps, DuplexState.get, AuthSlot.read, p2, d3, p1, p0]
  have hck : check d (shareWord F d x0) (shareWord F d x1)
      (F.encode d (((x0 : ZMod (F.order d)) * (x1 : ZMod (F.order d))) • F.generator d)) =
      true := by rw [shareWord_eq_encode, shareWord_eq_encode]; exact hreal d hd x0 x1
  have hlk0 : DuplexState.routed (fun _ _ => true) ∅ (.inr (.leak 0)) d2 =
      (.inr (some (shareWord F d x0)), d2) := rfl
  have hlk1 : DuplexState.routed (fun _ _ => true) ∅ (.inr (.leak 1)) d2 =
      (.inr (some (shareWord F d x1)), d2) := rfl
  have hrl1 : DuplexState.routed (fun _ _ => true) ∅ (.inr (.release 1)) d2 =
      (.inr none, d3) := rfl
  change Prod.fst <$> (dhRealMachine F gen κ ∅).runFrom (dhKeyCheckEnv F check κ aux) (p0, d0) = _
  uc_norm [dhKeyCheckEnv, queryParty, queryAdv, hs2, hs3, hlk0, hlk1, hrl1, hs7, p0, hck]

private theorem dhRealMachine_init_bind {F : DecodablePrimeOrderGroupFamily}
    (gen : ℕ → ProbComp F.Desc) (κ : ℕ) {γ : Type}
    (f : (dhRealMachine F gen κ ∅).State → PMF γ) :
    (dhRealMachine F gen κ ∅).init.eval.bind f =
      (gen κ).eval.bind fun d => (F.sampleExp κ d).eval.bind fun x0 =>
        (F.sampleExp κ d).eval.bind fun x1 =>
          f ({ desc := d, exps := { exp0 := x0 % F.order d, exp1 := x1 % F.order d } },
             { secParam := κ }) := by
  dsimp only [dhRealMachine, corruptRouter, dhReal, compose, dhProtocol, hybridWrap,
    Machine.comp, fauthDuplex, IdealFunctionality.toProtocol]
  uc_norm

/-- Against `dhReal F gen` with `dummyAdversary` at `C = ∅`, `dhKeyCheckEnv F check` succeeds with
probability `1` whenever `check` accepts all valid Diffie–Hellman triples on `(gen κ).eval.support`.
-/
theorem succProbability_ucDummyGame_dhReal_keyCheck_eq_one (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) (check : F.Desc → List Bool → List Bool → List Bool → Bool)
    (aux : List Bool) (κ : ℕ)
    (hreal : ∀ d ∈ (gen κ).eval.support, ∀ a b : ZMod (F.order d),
      check d (F.encode d (a • F.generator d)) (F.encode d (b • F.generator d))
        (F.encode d ((a * b) • F.generator d)) = true) :
    Game.succProbability (ucDummyGame (dhReal F gen) ⟨∅, dhKeyCheckEnv F check, aux⟩ κ) = 1 := by
  have hrun :
      ucDummyGame (dhReal F gen) ⟨∅, dhKeyCheckEnv F check, aux⟩ κ = PMF.pure true := by
    dsimp only [ucDummyGame, ucGame]
    rw [exec_dummyAdversary]
    change ((dhRealMachine F gen κ ∅).run (dhKeyCheckEnv F check κ aux)).eval = PMF.pure true
    rw [Machine.run, Machine.link, Machine.closeProgram_bind, Machine.closeProgram_sample,
      ProbComp.eval_bind, dhRealMachine_init_bind]
    have heval (d : F.Desc) (hd : d ∈ (gen κ).eval.support) (x0 x1 : ℕ) :
        (Machine.closeProgram (Prod.fst <$> (dhRealMachine F gen κ ∅).runFrom
          (dhKeyCheckEnv F check κ aux)
          ({ desc := d, exps := { exp0 := x0 % F.order d, exp1 := x1 % F.order d } },
            { secParam := κ }))).eval = PMF.pure true := by
      uc_norm [dhRealMachine_fst_runFrom_keyCheckEnv F gen check aux κ hreal d hd x0 x1]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_).trans
      (PMF.bind_const (gen κ).eval (PMF.pure true))
    simp only [heval d hd, PMF.bind_const]
  rw [hrun]
  simp [Game.succProbability]

private def maskKeGroupState {F : DecodablePrimeOrderGroupFamily} (ke : KeGroupState F) :
    KeGroupState F :=
  { ke with ke := { ke.ke with key := ke.ke.key.map fun _ => [] } }

private theorem keGroupState_backdoor_mask {F : DecodablePrimeOrderGroupFamily}
    (b : KeBackdoor) (ke : KeGroupState F) (hext : ke.ke.external = false) :
    (KeGroupState.backdoor F b ke).2.ke.external = false ∧
      (KeGroupState.backdoor F b ke).2.ke.key = ke.ke.key ∧
      (KeGroupState.backdoor F b (maskKeGroupState ke)).1 = (KeGroupState.backdoor F b ke).1 ∧
      (KeGroupState.backdoor F b (maskKeGroupState ke)).2 =
        maskKeGroupState (KeGroupState.backdoor F b ke).2 := by
  cases b with
  | status => simp [KeGroupState.backdoor, KeState.backdoor, maskKeGroupState, hext]
  | deliver i =>
    cases hk : ke.ke.key with
    | none => simp [KeGroupState.backdoor, KeState.backdoor, maskKeGroupState, hk, hext]
    | some w =>
      fin_cases i <;>
        simp [KeGroupState.backdoor, KeState.backdoor, KeState.setOut, maskKeGroupState, hk, hext]
  | setKey w =>
    simp [KeGroupState.backdoor, KeState.backdoor, maskKeGroupState, hext]

private theorem corruptRouter_fkeGroup_liftNet_runFrom_mask
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (netSpec KeGroupNetQ (KeGroupNetR F)) α)
    (ke : KeGroupState F) (hext : ke.ke.external = false) :
    (corruptRouter ∅ ((fkeGroup F gen).toProtocol κ ∅)).runFrom (liftNet prog)
        (maskKeGroupState ke) =
      Prod.map _root_.id maskKeGroupState <$>
        (corruptRouter ∅ ((fkeGroup F gen).toProtocol κ ∅)).runFrom (liftNet prog) ke := by
  let Inv : (Fin 2 × KeGroupInput ⊕ RoutedNetQ 2 KeGroupInput KeBackdoor) → Prop :=
    Sum.elim (fun _ => False) (fun _ => True)
  let Rel : KeGroupState F → KeGroupState F → Prop :=
    fun s₁ s₂ => s₁ = maskKeGroupState s₂ ∧ s₂.ke.external = false
  have hsat : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) Inv)
      (liftNet (n := 2) (In := KeGroupInput) (Out := F.Desc ⊕ List Bool) prog) :=
    OracleComp.IsCostBounded.interpret
      (fun q => by rcases q with k | qNet <;>
        exact OracleComp.IsCostBounded.mono (OracleComp.IsCostBounded.query _) (by simp [Inv]))
      (OracleComp.QueriesSatisfy.of_forall (fun _ => trivial) prog)
  have hinter := Machine.runFrom_intertwine
    (corruptRouter ∅ ((fkeGroup F gen).toProtocol κ ∅))
    (corruptRouter ∅ ((fkeGroup F gen).toProtocol κ ∅))
    Inv Rel (liftNet prog) hsat (maskKeGroupState ke) ke ⟨rfl, hext⟩ pure
    (fun x => pure (x.1, maskKeGroupState x.2)) (fun _ _ _ ⟨hs, _⟩ => by subst hs; rfl)
    (fun q s₁ s₂ k₁ k₂ hq ⟨hs12, hs2ext⟩ hcont => by
      rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | b⟩
      · exact False.elim hq
      · subst hs12
        rw [corruptRouter_handle_inr_inl_of_notMem _ _ (Finset.notMem_empty i),
          StateT.run_pure, pure_bind]
        exact hcont (.inl none) _ _ ⟨rfl, hs2ext⟩
      · subst hs12
        rw [corruptRouter_handle_inr_inr]
        obtain ⟨he1, _, h1, h2⟩ := keGroupState_backdoor_mask b s₂ hs2ext
        change ((fun p => (Sum.inr p.1, p.2)) <$>
            pure (KeGroupState.backdoor F b (maskKeGroupState s₂)) >>= k₁) =
          ((fun p => (Sum.inr p.1, p.2)) <$> pure (KeGroupState.backdoor F b s₂) >>= k₂)
        simp only [map_pure, pure_bind, h1, h2]
        exact hcont _ _ _ ⟨rfl, he1⟩)
  refine (bind_pure _).symm.trans (hinter.trans ?_)
  rw [bind_pure_comp]; rfl

private theorem corruptRouter_fkeGroup_liftNet_support
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (netSpec KeGroupNetQ (KeGroupNetR F)) α)
    (ke : KeGroupState F) (hext : ke.ke.external = false) :
    ∀ y, y ∈ (Machine.closeEval
        ((corruptRouter ∅ ((fkeGroup F gen).toProtocol κ ∅)).runFrom (liftNet prog) ke)).support →
      y.2.ke.external = false ∧ y.2.ke.key = ke.ke.key := fun y hy =>
  corruptRouter_invariant_of_mem_support_runFrom ∅ ((fkeGroup F gen).toProtocol κ ∅)
    (fun a b : KeGroupState F => a.ke.external = false →
      b.ke.external = false ∧ b.ke.key = a.ke.key)
    (fun _ ha => ⟨ha, rfl⟩)
    (fun h1 h2 ha => let h := h1 ha; ⟨(h2 h.1).1, (h2 h.1).2.trans h.2⟩)
    (fun q₀ s r hr ha => by
      rcases q₀ with ⟨i, x⟩ | b
      · uc_norm [fkeGroup, IdealFunctionality.toProtocol, StateT.run] at hr
        supp_cases hr
        cases x
        · exact ⟨ha, rfl⟩
        · fin_cases i <;> simp [KeGroupState.input, KeState.input, KeState.setReq, ha]
      · uc_norm [fkeGroup, IdealFunctionality.toProtocol, StateT.run] at hr
        supp_cases hr
        exact ⟨(keGroupState_backdoor_mask b s ha).1, (keGroupState_backdoor_mask b s ha).2.1⟩)
    (liftNet prog) ke hy hext

private theorem execMachine_fkeGroup_inr_mask (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {AdvQ AdvR : Type}
    (S : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) KeBackdoor (KeGroupStatus F) AdvQ AdvR)
    (κ : ℕ) (q : AdvQ) (sS : (S κ ∅).State) (ke : KeGroupState F) (hext : ke.ke.external = false) :
    ((execMachine (fkeGroup F gen).toProtocol S κ ∅).handle (.inr q)).run
        (sS, maskKeGroupState ke) =
      Prod.map _root_.id (Prod.map _root_.id maskKeGroupState) <$>
        ((execMachine (fkeGroup F gen).toProtocol S κ ∅).handle (.inr q)).run (sS, ke) ∧
      ∀ y, y ∈ (Machine.closeEval (((execMachine (fkeGroup F gen).toProtocol S κ ∅).handle
          (.inr q)).run (sS, ke))).support →
        y.2.2.ke.external = false ∧ y.2.2.ke.key = ke.ke.key := by
  let M := execMachine (fkeGroup F gen).toProtocol S κ ∅
  have h1 := execMachine_handle_inr (fkeGroup F gen).toProtocol S κ ∅ q (sS, maskKeGroupState ke)
  have h2 := execMachine_handle_inr (fkeGroup F gen).toProtocol S κ ∅ q (sS, ke)
  refine ⟨?_, fun y hy => ?_⟩
  · have hsub := corruptRouter_fkeGroup_liftNet_runFrom_mask F gen κ (((S κ ∅).handle q).run sS)
      ke hext
    refine h1.trans ((congrArg (Equiv.prodAssoc _ _ _ <$> ·) hsub).trans ?_)
    rw [h2]
    uc_norm
  · have hy1 : y ∈ (Machine.closeEval (Equiv.prodAssoc _ _ _ <$>
        (corruptRouter ∅ ((fkeGroup F gen).toProtocol κ ∅)).runFrom
          (liftNet (((S κ ∅).handle q).run sS)) ke)).support :=
      (congrArg Machine.closeEval h2) ▸ hy
    supp_cases hy1 [Machine.closeEval_map] with ⟨z, hz, rfl⟩
    exact corruptRouter_fkeGroup_liftNet_support F gen κ (((S κ ∅).handle q).run sS) ke hext z hz

private theorem closeEval_fkeGroup_bind_inr_mask
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc) {AdvQ AdvR γ : Type}
    (S : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) KeBackdoor (KeGroupStatus F) AdvQ AdvR)
    (κ : ℕ) (q : AdvQ) (sS : (S κ ∅).State) (ke : KeGroupState F) (hext : ke.ke.external = false)
    (f : AdvR × (S κ ∅).State × KeGroupState F → PMF γ)
    (g : AdvR × (S κ ∅).State × KeGroupState F → Option (List Bool) → PMF γ)
    (hfg : ∀ r sS' ke', ke'.ke.external = false → ke'.ke.key = ke.ke.key →
      f (r, sS', ke') = g (r, sS', maskKeGroupState ke') ke.ke.key) :
    (Machine.closeEval (((execMachine (fkeGroup F gen).toProtocol S κ ∅).handle (.inr q)).run
        (sS, ke))).bind f =
      (Machine.closeEval (((execMachine (fkeGroup F gen).toProtocol S κ ∅).handle (.inr q)).run
          (sS, maskKeGroupState ke))).bind (fun y => g y ke.ke.key) := by
  have h := execMachine_fkeGroup_inr_mask F gen S κ q sS ke hext
  have hm :
      Machine.closeEval (((execMachine (fkeGroup F gen).toProtocol S κ ∅).handle (.inr q)).run
          (sS, maskKeGroupState ke)) =
        PMF.map (Prod.map _root_.id (Prod.map _root_.id maskKeGroupState))
          (Machine.closeEval
            (((execMachine (fkeGroup F gen).toProtocol S κ ∅).handle (.inr q)).run (sS, ke))) :=
    (congrArg Machine.closeEval h.1).trans (Machine.closeEval_map _ _)
  rw [hm]
  uc_norm
  exact Probability.PMF.bind_congr_on_support _ _ _ fun y hy =>
    hfg y.1 y.2.1 y.2.2 (h.2 y hy).1 (h.2 y hy).2

private theorem closeEval_fst_runFrom_query_bind {ιE : Type} {E : ιE → Type} {β : Type}
    (M : Machine OracleSpec.empty E) (q : ιE) (k : E q → ProbOracleComp E β) (s : M.State) :
    Machine.closeEval (Prod.fst <$> M.runFrom (ProbOracleComp.query q >>= k) s) =
      (Machine.closeEval ((M.handle q).run s)).bind fun y =>
        Machine.closeEval (Prod.fst <$> M.runFrom (k y.1) y.2) := by
  uc_norm

private def keyCheckMaskEval {F : DecodablePrimeOrderGroupFamily}
    (check : F.Desc → List Bool → List Bool → List Bool → Bool)
    (d : F.Desc) (r0 r1 : DhRealR F) (keMask : KeGroupState F)
    (w₀ : Option (List Bool)) : Bool :=
  match r0, r1, keMask.ke.out 0, w₀ with
  | .inr (.inr (.inr (some u))), .inr (.inr (.inr (some v))), true, some w => check d u v w
  | _, _, _, _ => false

private theorem closeEval_fkeGroup_queryParty_bind (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc)
    (S : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) KeBackdoor (KeGroupStatus F)
      DhRealQ (DhRealR F))
    (κ : ℕ) (i : Fin 2) (req : KeGroupInput) (sS : (S κ ∅).State) (ke : KeGroupState F)
    {β : Type} (k : Option (F.Desc ⊕ List Bool) →
      ProbOracleComp (execSpec 2 KeGroupInput (F.Desc ⊕ List Bool) DhRealQ (DhRealR F)) β) :
    Machine.closeEval (Prod.fst <$> (execMachine (fkeGroup F gen).toProtocol S κ ∅).runFrom
        (queryParty i req >>= k) (sS, ke)) =
      Machine.closeEval (Prod.fst <$> (execMachine (fkeGroup F gen).toProtocol S κ ∅).runFrom
        (k (KeGroupState.input i req ke).1) (sS, (KeGroupState.input i req ke).2)) := by
  let M := execMachine (fkeGroup F gen).toProtocol S κ ∅
  let st : M.State := (sS, ke)
  have h : (M.handle (.inl (i, req))).run st =
      pure ((KeGroupState.input i req ke).1, (sS, (KeGroupState.input i req ke).2)) :=
    (execMachine_handle_inl_of_notMem (fkeGroup F gen).toProtocol S κ ∅
      (Finset.notMem_empty i) req (sS, ke)).trans rfl
  change Machine.closeEval (Prod.fst <$> M.runFrom
      (ProbOracleComp.query (.inl (i, req)) >>= k) st) = _
  rw [closeEval_fst_runFrom_query_bind, h]
  uc_norm

private theorem execMachine_fkeGroup_key0_runFrom (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc)
    (S : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) KeBackdoor (KeGroupStatus F)
      DhRealQ (DhRealR F))
    (κ : ℕ) (check : F.Desc → List Bool → List Bool → List Bool → Bool) (d : F.Desc)
    (r0 r1 : DhRealR F) (sS' : (S κ ∅).State) (ke' : KeGroupState F) :
    Machine.closeEval (Prod.fst <$>
      (execMachine (fkeGroup F gen).toProtocol S κ ∅).runFrom
        (match r0, r1 with
         | .inr (.inr (.inr (some u))), .inr (.inr (.inr (some v))) => do
           match ← queryParty 0 .key with
           | some (.inr w) => pure (check d u v w)
           | _ => pure false
         | _, _ => pure false)
        (sS', ke')) =
      PMF.pure (keyCheckMaskEval check d r0 r1 (maskKeGroupState ke') ke'.ke.key) := by
  match r0, r1 with
  | .inr (.inr (.inr (some u))), .inr (.inr (.inr (some v))) =>
    rw [closeEval_fkeGroup_queryParty_bind]
    cases hout : ke'.ke.out0 <;> cases hkey : ke'.ke.key <;>
      · simp only [KeGroupState.input, KeState.input, KeState.setReq, KeState.out,
          keyCheckMaskEval, maskKeGroupState, hout, hkey, ↓reduceIte, Bool.false_eq_true,
          Functor.map, Option.map]
        uc_norm
  | .inl _, _ | .inr (.inl _), _ | .inr (.inr (.inl _)), _ | .inr (.inr (.inr none)), _
  | _, .inl _ | _, .inr (.inl _) | _, .inr (.inr (.inl _)) | _, .inr (.inr (.inr none)) =>
    uc_norm [keyCheckMaskEval]

private noncomputable def dhKeyCheckMaskedRun (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc)
    (S : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) KeBackdoor (KeGroupStatus F)
      DhRealQ (DhRealR F))
    (κ : ℕ) (d : F.Desc) (sS : (S κ ∅).State) :
    PMF (DhRealR F × DhRealR F × KeGroupState F) :=
  let M := execMachine (fkeGroup F gen).toProtocol S κ ∅
  let keMask : KeGroupState F :=
    { desc := d, ke := KeState.mk κ false (some []) true true false false }
  (Machine.closeEval ((M.handle (.inr (.inr (.inr (.inr (.leak 0)))))).run (sS, keMask))).bind
    fun y0 =>
      (Machine.closeEval ((M.handle (.inr (.inr (.inr (.inr (.leak 1)))))).run y0.2)).bind
        fun y1 =>
          (Machine.closeEval ((M.handle (.inr (.inr (.inr (.inr (.release 1)))))).run y1.2)).bind
            fun y2 => PMF.pure (y0.1, y1.1, y2.2.2)

private theorem closeEval_fkeGroup_keyCheckEnv_eq (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc)
    (S : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) KeBackdoor (KeGroupStatus F)
      DhRealQ (DhRealR F))
    (check : F.Desc → List Bool → List Bool → List Bool → Bool) (aux : List Bool) (κ : ℕ)
    (d : F.Desc) (k₀ : List Bool) (sS : (S κ ∅).State) :
    Machine.closeEval (Prod.fst <$> (execMachine (fkeGroup F gen).toProtocol S κ ∅).runFrom
        (dhKeyCheckEnv F check κ aux)
        (sS, { desc := d, ke := { secParam := κ, external := false, key := some k₀ } })) =
      (dhKeyCheckMaskedRun F gen S κ d sS).bind fun y =>
        PMF.pure (keyCheckMaskEval check d y.1 y.2.1 y.2.2 (some k₀)) := by
  let M := execMachine (fkeGroup F gen).toProtocol S κ ∅
  let rel1 := M.handle (.inr (.inr (.inr (.inr (.release 1)))))
  let ke (b0 b1 : Bool) : KeGroupState F :=
    { desc := d, ke := KeState.mk κ false (some k₀) b0 b1 false false }
  dsimp only [dhKeyCheckEnv, queryAdv]
  rw [closeEval_fkeGroup_queryParty_bind,
    show KeGroupState.input 0 .params (ke false false) =
      (some (.inl d), ke false false) from rfl]
  dsimp only
  rw [closeEval_fkeGroup_queryParty_bind,
    show KeGroupState.input 0 .key (ke false false) = (none, ke true false) from rfl,
    closeEval_fkeGroup_queryParty_bind,
    show KeGroupState.input 1 .key (ke true false) = (none, ke true true) from rfl]
  refine (closeEval_fst_runFrom_query_bind M _ _ (sS, ke true true)).trans ?_
  dsimp only [dhKeyCheckMaskedRun]
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine closeEval_fkeGroup_bind_inr_mask F gen S κ (.inr (.inr (.inr (.leak 0)))) sS
    (ke true true) rfl _
    (fun y0 w => (Machine.closeEval ((M.handle (.inr (.inr (.inr (.inr (.leak 1)))))).run
      y0.2)).bind fun y1 => (Machine.closeEval (rel1.run y1.2)).bind fun y2 =>
        PMF.pure (keyCheckMaskEval check d y0.1 y1.1 y2.2.2 w)) ?_
  intro r0 sS1 ke3 he3 hkey3
  rw [← hkey3]
  refine (closeEval_fst_runFrom_query_bind M _ _ (sS1, ke3)).trans ?_
  refine closeEval_fkeGroup_bind_inr_mask F gen S κ (.inr (.inr (.inr (.leak 1)))) sS1 ke3 he3 _
    (fun y1 w => (Machine.closeEval (rel1.run y1.2)).bind fun y2 =>
      PMF.pure (keyCheckMaskEval check d r0 y1.1 y2.2.2 w)) ?_
  intro r1 sS2 ke4 he4 hkey4
  rw [← hkey4]
  refine (closeEval_fst_runFrom_query_bind M _ _ (sS2, ke4)).trans ?_
  refine closeEval_fkeGroup_bind_inr_mask F gen S κ (.inr (.inr (.inr (.release 1)))) sS2 ke4 he4 _
    (fun y2 w => PMF.pure (keyCheckMaskEval check d r0 r1 y2.2.2 w)) ?_
  intro _ sS3 ke5 _ hkey5
  rw [← hkey5]
  exact execMachine_fkeGroup_key0_runFrom F gen S κ check d r0 r1 sS3 ke5

private theorem execMachine_fkeGroup_init_bind (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc)
    (S : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) KeBackdoor (KeGroupStatus F)
      DhRealQ (DhRealR F))
    (κ : ℕ) {γ : Type}
    (f : (execMachine (fkeGroup F gen).toProtocol S κ ∅).State → PMF γ) :
    (execMachine (fkeGroup F gen).toProtocol S κ ∅).init.eval.bind f =
      (gen κ).eval.bind fun d => (uniformKey F d).eval.bind fun k =>
        (S κ ∅).init.eval.bind fun sS =>
          f (sS, { desc := d, ke := { secParam := κ, external := false, key := some k } }) := by
  dsimp only [execMachine, liftAdversary, Machine.comp, Machine.liftRight, corruptRouter,
    IdealFunctionality.toProtocol, fkeGroup]
  uc_norm [↓reduceIte]

private theorem keyCheckMaskEval_subsingleton (F : DecodablePrimeOrderGroupFamily)
    (check : F.Desc → List Bool → List Bool → List Bool → Bool) (d : F.Desc)
    (huniq : ∀ u v w₁ w₂ : List Bool, check d u v w₁ = true → check d u v w₂ = true → w₁ = w₂)
    (y : DhRealR F × DhRealR F × KeGroupState F) :
    {c : ZMod (F.order d) |
      keyCheckMaskEval check d y.1 y.2.1 y.2.2
        (some (F.encode d (c • F.generator d))) = true}.Subsingleton := by
  intro c₁ hc₁ c₂ hc₂
  rcases y with ⟨r0, r1, ke'⟩
  rcases r0 with _ | _ | _ | (_ | u) <;> rcases r1 with _ | _ | _ | (_ | v) <;>
    simp only [Set.mem_ofPred_eq, keyCheckMaskEval, Bool.false_eq_true] at hc₁ hc₂
  cases hout : ke'.ke.out 0
  · rw [hout] at hc₁; dsimp only at hc₁; exact False.elim (Bool.false_ne_true hc₁)
  · rw [hout] at hc₁ hc₂; dsimp only at hc₁ hc₂
    exact F.smul_generator_injective d (F.encode_injective d (huniq u v _ _ hc₁ hc₂))

/-- Against `fkeGroup F gen` with **any** simulator `S` (even computationally and call-unbounded)
at `C = ∅`, `dhKeyCheckEnv F check` succeeds with probability at most
`(∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal` whenever `check d u v` returns `true` for
at most one key `w`. -/
theorem succProbability_ucGame_fkeGroup_keyCheck_le (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc)
    (S : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) KeBackdoor (KeGroupStatus F)
      DhRealQ (DhRealR F))
    (check : F.Desc → List Bool → List Bool → List Bool → Bool) (aux : List Bool) (κ : ℕ)
    (huniq : ∀ d ∈ (gen κ).eval.support, ∀ u v w₁ w₂ : List Bool,
      check d u v w₁ = true → check d u v w₂ = true → w₁ = w₂) :
    Game.succProbability
        (ucGame (fkeGroup F gen).toProtocol S ⟨∅, dhKeyCheckEnv F check, aux⟩ κ) ≤
      (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  have htsum : (ucGame (fkeGroup F gen).toProtocol S ⟨∅, dhKeyCheckEnv F check, aux⟩ κ true) ≤
      ∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹ := by
    change ((execMachine (fkeGroup F gen).toProtocol S κ ∅).run (dhKeyCheckEnv F check κ aux)).eval
        true ≤ _
    rw [Machine.run, Machine.link, Machine.closeProgram_bind, Machine.closeProgram_sample,
      ProbComp.eval_bind, execMachine_fkeGroup_init_bind, PMF.bind_apply]
    refine tsum_le_tsum fun d => ?_
    by_cases hd : d ∈ (gen κ).eval.support
    · refine mul_le_mul_of_nonneg_left ?_ zero_le
      have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
      simp only [uniformKey, ProbComp.eval_uniform, pmf_norm]
      have hbind := Probability.PMF.bind_congr_on_support
        (PMF.uniformOfFintype (ZMod (F.order d))) _ _ fun c _ =>
          Probability.PMF.bind_congr_on_support (S κ ∅).init.eval _ _ fun sS _ =>
            closeEval_fkeGroup_keyCheckEnv_eq F gen S check aux κ d
              (F.encode d (c • F.generator d)) sS
      refine le_of_eq_of_le (congrArg (fun p : PMF Bool => p true) hbind) ?_
      rw [PMF.bind_comm]
      refine Probability.PMF.bind_apply_le_on_support _ fun sS _ => ?_
      rw [PMF.bind_comm]
      refine Probability.PMF.bind_apply_le_on_support _ fun y _ => ?_
      simpa only [ZMod.card] using Probability.PMF.uniformOfFintype_bind_pure_apply_true_le
        (keyCheckMaskEval_subsingleton F check d (huniq d hd) y)
    · simp [(PMF.apply_eq_zero_iff (gen κ).eval d).mpr hd]
  have hfin : ∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹ ≤ 1 :=
    Probability.PMF.tsum_mul_le_of_support (gen κ).eval fun d _ => by
      simpa using ENNReal.inv_le_inv.mpr
        (show (1 : ℝ≥0∞) ≤ F.order d by exact_mod_cast (F.prime_order d).one_lt.le)
  exact ENNReal.toNNReal_mono (lt_of_le_of_lt hfin ENNReal.one_lt_top).ne htsum

private theorem not_dh_indistinguishableWithin_ucWithinCalls_of_check
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (S : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) KeBackdoor (KeGroupStatus F)
      DhRealQ (DhRealR F))
    (check : F.Desc → List Bool → List Bool → List Bool → Bool)
    {ε : ℕ → ℕ → ℝ≥0} {κ qZ : ℕ} (hq : 7 ≤ qZ)
    (hreal : ∀ d ∈ (gen κ).eval.support, ∀ a b : ZMod (F.order d),
      check d (F.encode d (a • F.generator d)) (F.encode d (b • F.generator d))
        (F.encode d ((a * b) • F.generator d)) = true)
    (huniq : ∀ d ∈ (gen κ).eval.support, ∀ u v w₁ w₂ : List Bool,
      check d u v w₁ = true → check d u v w₂ = true → w₁ = w₂)
    (hε : ε κ qZ + (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal < 1) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (dhReal F gen))
      (ucGame (fkeGroup F gen).toProtocol S)
      ucWithinCalls ε := by
  refine Game.IndistinguishableWithin.not_of_lt κ qZ ⟨∅, dhKeyCheckEnv F check, []⟩
    (dhKeyCheckEnv_withinCalls F check ∅ [] hq) ?_
  have hr := succProbability_ucDummyGame_dhReal_keyCheck_eq_one F gen check [] κ hreal
  have hi := succProbability_ucGame_fkeGroup_keyCheck_le F gen S check [] κ huniq
  have hadv : (1 : ℝ) ≤
      (ucGame (fkeGroup F gen).toProtocol S ⟨∅, dhKeyCheckEnv F check, []⟩ κ).succProbability +
        Game.advantage (ucDummyGame (dhReal F gen) ⟨∅, dhKeyCheckEnv F check, []⟩ κ)
          (ucGame (fkeGroup F gen).toProtocol S ⟨∅, dhKeyCheckEnv F check, []⟩ κ) := by
    rw [Game.coe_advantage, hr, NNReal.coe_one]
    linarith [le_abs_self ((1 : ℝ) -
      (ucGame (fkeGroup F gen).toProtocol S ⟨∅, dhKeyCheckEnv F check, []⟩ κ).succProbability)]
  have hiR : ((ucGame (fkeGroup F gen).toProtocol S
      ⟨∅, dhKeyCheckEnv F check, []⟩ κ).succProbability : ℝ) ≤
      ((∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal : ℝ) :=
    NNReal.coe_le_coe.mpr hi
  have hsum :
      1 ≤
        (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          Game.advantage (ucDummyGame (dhReal F gen) ⟨∅, dhKeyCheckEnv F check, []⟩ κ)
            (ucGame (fkeGroup F gen).toProtocol S ⟨∅, dhKeyCheckEnv F check, []⟩ κ) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_add]
    linarith
  exact lt_of_not_ge fun hle =>
    not_le_of_gt hε (hsum.trans (by rw [add_comm]; exact add_le_add hle le_rfl))

open Classical in
/-- **Concrete `7`-query statistical UC impossibility separation (`dhReal` vs. `fkeGroup`):** for
any `DecodablePrimeOrderGroupFamily` `F`, any group-parameter sampler `gen`, and any (even
computationally and call-unbounded) simulator `S`, no concrete `Game.IndistinguishableWithin` bound
against `ucWithinCalls` holds at `qZ ≥ 7` with error `ε κ qZ < 1 - E[1 / F.order d]`. -/
theorem not_dh_indistinguishableWithin_ucWithinCalls
    (F : DecodablePrimeOrderGroupFamily) (gen : ℕ → ProbComp F.Desc)
    (S : ExecAdversary 2 KeGroupInput (F.Desc ⊕ List Bool) KeBackdoor (KeGroupStatus F)
      DhRealQ (DhRealR F))
    {ε : ℕ → ℕ → ℝ≥0} {κ qZ : ℕ} (hq : 7 ≤ qZ)
    (hε : ε κ qZ + (∑' d, (gen κ).eval d * (F.order d : ℝ≥0∞)⁻¹).toNNReal < 1) :
    ¬ Game.IndistinguishableWithin
      (ucDummyGame (dhReal F gen))
      (ucGame (fkeGroup F gen).toProtocol S)
      ucWithinCalls ε := by
  let check : F.Desc → List Bool → List Bool → List Bool → Bool := fun d u v w =>
    decide (∃ a b : ZMod (F.order d),
      u = F.encode d (a • F.generator d) ∧
      v = F.encode d (b • F.generator d) ∧
      w = F.encode d ((a * b) • F.generator d))
  refine not_dh_indistinguishableWithin_ucWithinCalls_of_check F gen S check hq
    (fun d _ a b => decide_eq_true ⟨a, b, rfl, rfl, rfl⟩)
    (fun d _ u v w₁ w₂ h1 h2 => ?_) hε
  obtain ⟨a₁, b₁, rfl, hv₁, rfl⟩ := of_decide_eq_true h1
  obtain ⟨a₂, b₂, hu₂, hv₂, rfl⟩ := of_decide_eq_true h2
  have ha : a₁ = a₂ :=
    F.smul_generator_injective d (F.encode_injective d hu₂)
  have hb : b₁ = b₂ :=
    F.smul_generator_injective d (F.encode_injective d (hv₁.symm.trans hv₂))
  rw [ha, hb]

end Separation

end Cslib.Crypto.Protocols.UC
