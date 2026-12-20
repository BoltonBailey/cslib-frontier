/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.GapCDH.WordKEM
public import CslibFrontier.Computability.Probabilistic.Oracle.ReplayParameter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Probability.PMF.Marginal

/-!
# Asymptotic ROM IND-CCA security of the Diffie–Hellman KEM under Gap-CDH

This module bridges the fair-coin word-level random-oracle DH-KEM (`dhKEMCCAWordGame`) and its
certified word-level reduction (`dhKEMToGapCDHWord`) from
`CslibFrontier.Crypto.Computational.DiffieHellman.GapCDH.WordKEM` to the typed per-group games and
reduction (`PrimeOrderGroupFamily.dhKEMCCAGame`, `PrimeOrderGroupFamily.gapCDHGame`,
`PrimeOrderGroupFamily.dhKEMToGapCDH`) of
`CslibFrontier.Crypto.Computational.DiffieHellman.GapCDH`, and proves the asymptotic security
theorem ([KatzLindell2020], Theorem 12.22, p. 435).

For any uniform strict oracle-PPT adversary `A`, `IsOraclePPTOn.exists_savedCoins` yields a
coin-tape machine whose fixed-coin replays `savedCoinDHKEMAdversary` instantiate typed
`PrimeOrderGroupFamily.DHKEMAdversary` adversaries at each `(n, d)`. Because `F.Carrier d` is
finite, every challenge word at `(n, d)` has bounded length, so padding the coin tape to
`dhKEMCoinBudget` makes the coin draw independent of `(x, y, H, key)`. Query-by-query simulation
through `routeToTypedQuery` and `tableRep` equates:
1. the ideal-exponent-sampling step `dhKEMCCAWordIdealGameAt` with the coin-averaged typed
   `dhKEMCCAGame`, and
2. the execution of `dhKEMToGapCDHWord` on every encoded Gap-CDH instance (and hence
   `gapCDHWordGame`) with the coin-averaged typed `dhKEMToGapCDH` (`eval_run_dhKEMToGapCDHWord_eq`
   and `gapCDHWordGame_dhKEMToGapCDHWord_eq`).

Averaging `PrimeOrderGroupFamily.advantage_dhKEMCCAGame_le_ideal` over the coin tape and `setup n`
bounds the advantage in the ideal-exponent-sampling game `dhKEMCCAWordIdealGame`.
Replacing the two exact uniform exponent draws in each world by `dhKEMKeyGenWordProb` and
`dhKEMEncapsWordProb` (`PrimeOrderGroupFamily.sampleExp`) via `advantage_bind_sampleExp_pair_le` and
`Game.advantage_four_hop_le` adds at most `4 / 2 ^ n` (`advantage_dhKEMCCAWordGame_le`), yielding
`GapCDH.dhKEMROMINDCCA`.

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.routeToTypedQuery`: translate word-level `DHKEMOp`
  requests to typed `PrimeOrderGroupFamily.DHKEMQuery` calls via `F.decode d`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.dhKEMCoinBudget`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.savedCoinDHKEMAdversary`: per-`(n, d)` coin budget
  and typed fixed-coin replay KEM adversary.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.eval_run_dhKEMToGapCDHWord_eq`: exact distributional
  equality between `dhKEMToGapCDHWord` and the coin-averaged typed `dhKEMToGapCDH` on every encoded
  Gap-CDH challenge.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_dhKEMCCAWordGame_le`: concrete fair-coin
  family bound `Adv_CCA(A) ≤ Succ_GapCDH(dhKEMToGapCDHWord A) + 4 / 2 ^ n` at every `n`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.GapCDH.dhKEMROMINDCCA`: **[KatzLindell2020],
  Theorem 12.22** — under `F.GapCDH setup`, the fair-coin word-level Construction 12.19 is ROM
  IND-CCA secure for any polynomial-time `keyLen` (`keyLen = id` gives the `n`-bit keys of
  Definition 12.13).

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], 3rd edition,
  Definition 12.13 (p. 425), Construction 12.19 (p. 431), §12.4.4 (p. 434), Theorem 12.22
  (p. 435), and Construction 12.23 (pp. 435–436).
-/

@[expose] public section

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open scoped NNReal

variable (F : DecodablePrimeOrderGroupFamily)

/-- Translate a word-level `DHKEMOp` request at group `d` into a typed `DHKEMQuery` program,
answering out-of-group requests (`F.decode d w = none`) with `[]` without making any oracle call. -/
def routeToTypedQuery (d : F.Desc) {m : ℕ} :
    DHKEMOp → List Bool →
      OracleComp (PrimeOrderGroupFamily.DHKEMSpec (F.Carrier d) (BitString m)) (List Bool)
  | .hash, w =>
    match F.decode d w with
    | some z =>
      List.ofFn <$> OracleComp.query
        (spec := PrimeOrderGroupFamily.DHKEMSpec (F.Carrier d) (BitString m)) (.hash z)
    | none => pure []
  | .decaps, c =>
    match F.decode d c with
    | some C =>
      (fun r => encSilentOption encBits (r.map List.ofFn)) <$> OracleComp.query
        (spec := PrimeOrderGroupFamily.DHKEMSpec (F.Carrier d) (BitString m)) (.decaps C)
    | none => pure []

/-- Maximum encoded bit length among all elements of `F.Carrier d`. -/
noncomputable def maxElemEncLen (d : F.Desc) : ℕ :=
  letI : Fintype (F.Carrier d) := F.fintypeCarrier d
  Finset.univ.sup fun u : F.Carrier d => (F.encode d u).length

theorem length_encode_le_maxElemEncLen (d : F.Desc) (u : F.Carrier d) :
    (F.encode d u).length ≤ F.maxElemEncLen d := by
  let _ : Fintype (F.Carrier d) := F.fintypeCarrier d
  exact Finset.le_sup (f := fun v : F.Carrier d => (F.encode d v).length) (Finset.mem_univ u)

/-- Uniform upper bound on the bit length of every encoded `DHKEMChallenge` at `(n, d)` with a
`keyLen n`-bit key. -/
noncomputable def maxChallengeLen (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc) : ℕ :=
  2 * (F.encDesc d).length + 4 * F.maxElemEncLen d + keyLen n + 10

theorem length_encDHKEMChallenge_le (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (h cStar : F.Carrier d) (key : BitString (keyLen n)) :
    (encDHKEMChallenge F.toPrimeOrderGroupFamily
      ⟨d, F.encode d h, F.encode d cStar, List.ofFn key⟩).length ≤
        F.maxChallengeLen keyLen n d := by
  have hh := F.length_encode_le_maxElemEncLen d h
  have hc := F.length_encode_le_maxElemEncLen d cStar
  have hk : (List.ofFn key).length = keyLen n := List.length_ofFn
  unfold maxChallengeLen
  enc_len [encDHKEMChallenge_apply, hk]

/-- Uniform coin-tape length for replaying an oracle machine with clock `(c, deg)` on any challenge
at `(n, d)`. -/
noncomputable def dhKEMCoinBudget (keyLen : ℕ → ℕ) (c deg n : ℕ) (d : F.Desc) : ℕ :=
  c * (2 * n + 4 + F.maxChallengeLen keyLen n d) ^ deg

theorem clock_le_dhKEMCoinBudget (keyLen : ℕ → ℕ) (c deg n : ℕ) (d : F.Desc)
    {w : List Bool} (hw : w.length ≤ F.maxChallengeLen keyLen n d) :
    c * ((encProd encUnary encBits (n, w)).length + 1) ^ deg ≤
      F.dhKEMCoinBudget keyLen c deg n d := by
  apply Nat.mul_le_mul_left c
  apply Nat.pow_le_pow_left
  enc_len

/-- Fixed-coin typed KEM adversary obtained by replaying `machine` on the encoded challenge word
and routing its queries through `routeToTypedQuery`. -/
noncomputable def savedCoinDHKEMAdversary {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control DHKEMOp)
    (keyLen : ℕ → ℕ) (c deg n : ℕ) (d : F.Desc) (coins : List Bool) :
    F.toPrimeOrderGroupFamily.DHKEMAdversary d (BitString (keyLen n)) :=
  fun ⟨h, cStar, key⟩ =>
    let challenge := encDHKEMChallenge F.toPrimeOrderGroupFamily
      ⟨d, F.encode d h, F.encode d cStar, List.ofFn key⟩
    let input := encProd encUnary encBits (n, challenge)
    Decoder.bool.decode <$>
      machine.runCoins (F.routeToTypedQuery d)
        (coins.take (c * (input.length + 1) ^ deg)) input

/-- Word-level representation of a typed `SimTable`. -/
def tableRep (d : F.Desc) {m : ℕ}
    (table : F.toPrimeOrderGroupFamily.SimTable d (BitString m)) : List DHKEMSimEntry :=
  table.map fun
    | (.inl z, k) => ⟨false, F.encode d z, List.ofFn k⟩
    | (.inr c, k) => ⟨true, F.encode d c, List.ofFn k⟩

/-! ### Query-by-query and table simulation -/

private theorem eval_run_findSomeM?_eq_find? (d : F.Desc) (y : ZMod (F.order d))
    (select : DHKEMSimEntry → FunctionOracleComp Unit (Option (List Bool)))
    (pred : DHKEMSimEntry → Bool) (extract : DHKEMSimEntry → List Bool)
    (hsel : ∀ e, ProbComp.eval ((select e).run fun req => pure (F.ddhFunctionOracle d y req.2)) =
      PMF.pure (if pred e then some (extract e) else none))
    (t : List DHKEMSimEntry) :
    ProbComp.eval ((t.findSomeM? select).run fun req => pure (F.ddhFunctionOracle d y req.2)) =
      PMF.pure ((t.find? pred).map extract) := by
  induction t with
  | nil => simp [List.findSomeM?_nil]
  | cons e rest ih =>
    simp only [List.findSomeM?_cons, ProbOracleComp.run_bind, ProbComp.eval_bind, hsel e,
      PMF.pure_bind]
    cases h : pred e <;> simp [h, ih]

private theorem interpret_routeToTypedQuery_dhKEMAnswer (d : F.Desc) {m : ℕ}
    (H : F.Carrier d → BitString m) (x y : ZMod (F.order d)) (op : DHKEMOp) (w : List Bool) :
    OracleComp.interpret
        (fun q => PMF.pure (F.toPrimeOrderGroupFamily.dhKEMAnswer d H x (y • F.generator d) q))
        (F.routeToTypedQuery d op w) =
      PMF.pure (F.dhKEMCCAWordAnswer d H x (F.encode d (y • F.generator d)) (op, w)) := by
  cases op with
  | hash =>
    simp only [routeToTypedQuery, dhKEMCCAWordAnswer, dhKEMROAnswer]
    cases F.decode d w <;>
      simp [OracleComp.interpret_map, OracleComp.interpret_query,
        PrimeOrderGroupFamily.dhKEMAnswer]
  | decaps =>
    simp only [routeToTypedQuery, dhKEMCCAWordAnswer]
    cases hdec : F.decode d w with
    | none =>
      have hne : w ≠ F.encode d (y • F.generator d) := by
        rintro rfl; simp [F.decode_encode] at hdec
      simp [hne, dhKEMDecapsWord, hdec, encSilentOption]
    | some C =>
      have hw : w = F.encode d C := F.encode_eq_of_decode_eq_some hdec
      subst hw
      by_cases hc : C = y • F.generator d
      · subst hc
        simp [OracleComp.interpret_map, OracleComp.interpret_query,
          PrimeOrderGroupFamily.dhKEMAnswer, encSilentOption]
      · have hwne : F.encode d C ≠ F.encode d (y • F.generator d) :=
          fun h => hc (F.encode_injective d h)
        simp [hc, hwne, OracleComp.interpret_map, OracleComp.interpret_query,
          PrimeOrderGroupFamily.dhKEMAnswer, dhKEMDecapsWord, PrimeOrderGroupFamily.dhKEMDecaps,
          F.decode_encode]

private theorem run_runCoins_routeToTypedQuery (d : F.Desc) {m : ℕ} {σ σ' : Type}
    (rep : σ' → σ)
    (handler' : (q : PrimeOrderGroupFamily.DHKEMQuery (F.Carrier d)) →
      StateT σ' PMF (PrimeOrderGroupFamily.DHKEMSpec (F.Carrier d) (BitString m) q))
    (handler : DHKEMOp × List Bool → StateT σ PMF (List Bool))
    (hstep : ∀ op w s,
      (((OracleComp.interpret handler' (F.routeToTypedQuery (m := m) d op w)).run s)).map
        (fun p => (p.1, rep p.2)) = (handler (op, w)).run (rep s))
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control DHKEMOp)
    (tape input : List Bool) (s : σ') :
    (((OracleComp.interpret handler'
        (machine.runCoins (F.routeToTypedQuery (m := m) d) tape input)).run s)).map
        (fun p => (p.1, rep p.2)) =
      ProbOracleComp.runWith handler
        (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) tape input) (rep s) := by
  let W := machine.runCoins
    (fun op w => OracleComp.query (spec := fun _ : DHKEMOp × List Bool => List Bool) (op, w))
    tape input
  have h₁ : machine.runCoins (F.routeToTypedQuery (m := m) d) tape input =
      OracleComp.interpret (fun q => F.routeToTypedQuery (m := m) d q.1 q.2) W := by
    simp only [W, _root_.Turing.MultiTapePTM.interpret_runCoins, OracleComp.interpret_query]
  have h₂ : machine.runCoins (fun op w => ProbOracleComp.query (op, w)) tape input =
      OracleComp.interpret (fun q => ProbOracleComp.query q) W := by
    simp only [W, _root_.Turing.MultiTapePTM.interpret_runCoins, OracleComp.interpret_query]
  rw [h₁, h₂, OracleComp.interpret_interpret, ProbOracleComp.runWith_eq_run_interpret,
    OracleComp.interpret_interpret]
  simp only [ProbOracleComp.interpret_query]
  exact OracleComp.run_interpret_map_state _ _ rep (fun q st => hstep q.1 q.2 st) W s

private theorem eval_run_eq_fst_runWith {Query α : Type} {spec : Query → Type}
    (ans : (q : Query) → spec q) (program : ProbOracleComp spec α) :
    ProbComp.eval (program.run fun q => pure (ans q)) =
      (ProbOracleComp.runWith (fun q (st : Unit) => PMF.pure (ans q, st)) program ()).map
        Prod.fst := by
  simp only [runWith_norm, pmf_norm]

private theorem find?_tableRep_hash (d : F.Desc) {m : ℕ} (y : ZMod (F.order d))
    (z : F.Carrier d) (table : F.toPrimeOrderGroupFamily.SimTable d (BitString m)) :
    ((F.tableRep d table).find? fun e =>
        if e.isDecaps then F.ddhOraclePred d y e.elem (F.encode d z)
        else e.elem == F.encode d z).map DHKEMSimEntry.key =
      ((table.find? fun e => F.toPrimeOrderGroupFamily.hashMatches d y z e.1).map Prod.snd).map
        List.ofFn := by
  induction table with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨z' | c, k⟩
    · rw [tableRep, List.map_cons, ← tableRep]
      by_cases hz : z' = z <;>
        simp [PrimeOrderGroupFamily.hashMatches, (F.encode_injective d).eq_iff, hz, ih]
    · rw [tableRep, List.map_cons, ← tableRep]
      by_cases hz : z = y • c <;>
        simp [PrimeOrderGroupFamily.hashMatches, ddhOraclePred_encode, hz, ih]

private theorem find?_tableRep_decaps (d : F.Desc) {m : ℕ} (y : ZMod (F.order d))
    (c : F.Carrier d) (table : F.toPrimeOrderGroupFamily.SimTable d (BitString m)) :
    ((F.tableRep d table).find? fun e =>
        if e.isDecaps then e.elem == F.encode d c
        else F.ddhOraclePred d y (F.encode d c) e.elem).map DHKEMSimEntry.key =
      ((table.find? fun e => F.toPrimeOrderGroupFamily.decapsMatches d y c e.1).map Prod.snd).map
        List.ofFn := by
  induction table with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨z | c', k⟩
    · rw [tableRep, List.map_cons, ← tableRep]
      by_cases hz : z = y • c <;>
        simp [PrimeOrderGroupFamily.decapsMatches, ddhOraclePred_encode, hz, ih]
    · rw [tableRep, List.map_cons, ← tableRep]
      by_cases hc : c' = c <;>
        simp [PrimeOrderGroupFamily.decapsMatches, (F.encode_injective d).eq_iff, hc, ih]

private theorem simWordHandler_step (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (y : ZMod (F.order d)) (cStar : F.Carrier d) (op : DHKEMOp) (w : List Bool)
    (table : F.toPrimeOrderGroupFamily.SimTable d (BitString (keyLen n))) :
    (((OracleComp.interpret
        (F.toPrimeOrderGroupFamily.lowerHandler d y
          (F.toPrimeOrderGroupFamily.simHandler d
            (ProbComp.uniform (BitString (keyLen n))) cStar))
        (F.routeToTypedQuery d op w)).run table)).map (fun p => (p.1, F.tableRep d p.2)) =
      ProbComp.eval (((F.simWordHandler keyLen n d (F.encode d cStar) (op, w)
        (F.tableRep d table))).run fun req => pure (F.ddhFunctionOracle d y req.2)) := by
  cases op with
  | hash =>
    simp only [routeToTypedQuery, simWordHandler]
    cases hdec : F.decode d w with
    | none => simp [isElem, hdec]
    | some z =>
      obtain rfl := F.encode_eq_of_decode_eq_some hdec
      simp only [F.isElem_encode, ↓reduceIte, OracleComp.run_interpret_map,
        OracleComp.run_interpret_query, PMF.monad_map_eq_map, PMF.map_comp,
        PrimeOrderGroupFamily.lowerHandler, F.toPrimeOrderGroupFamily.runDDH_simHandler_hash,
        simLookupWord, ProbOracleComp.run_bind, ProbComp.eval_bind]
      have hsel (e) : ProbComp.eval
          ((hashSelectWord (F.encode d z) e).run fun req => pure (F.ddhFunctionOracle d y req.2)) =
          PMF.pure (if (if e.isDecaps then F.ddhOraclePred d y e.elem (F.encode d z)
            else e.elem == F.encode d z) then some e.key else none) := by
        by_cases hd : e.isDecaps <;> simp [hashSelectWord, hd]
      rw [F.eval_run_findSomeM?_eq_find? d y _ _ DHKEMSimEntry.key hsel,
        F.find?_tableRep_hash d y z table, PMF.pure_bind]
      cases hfind : (table.find? fun e =>
          F.toPrimeOrderGroupFamily.hashMatches d y z e.1).map Prod.snd with
      | some key => simp
      | none =>
        simp [ProbOracleComp.run_sample, BitString.eval_sampleList, BitString.uniformList,
          BitString, PMF.map_comp, Function.comp_def, tableRep]
  | decaps =>
    simp only [routeToTypedQuery, simWordHandler]
    cases hdec : F.decode d w with
    | none => simp [isElem, hdec]
    | some C =>
      obtain rfl := F.encode_eq_of_decode_eq_some hdec
      simp only [F.isElem_encode, Bool.not_true, Bool.false_or, beq_iff_eq,
        (F.encode_injective d).eq_iff, OracleComp.run_interpret_map,
        OracleComp.run_interpret_query, PMF.monad_map_eq_map, PMF.map_comp,
        PrimeOrderGroupFamily.lowerHandler, F.toPrimeOrderGroupFamily.runDDH_simHandler_decaps]
      by_cases hc : C = cStar
      · subst hc; simp [encSilentOption]
      · simp only [hc, ↓reduceIte, ProbOracleComp.run_map, ProbComp.eval_map, simLookupWord,
          ProbOracleComp.run_bind, ProbComp.eval_bind]
        have hsel (e) : ProbComp.eval
            ((decapsSelectWord (F.encode d C) e).run fun req => pure
                (F.ddhFunctionOracle d y req.2)) =
            PMF.pure (if (if e.isDecaps then e.elem == F.encode d C
              else F.ddhOraclePred d y (F.encode d C) e.elem) then some e.key else none) := by
          by_cases hd : e.isDecaps <;> simp [decapsSelectWord, hd]
        rw [F.eval_run_findSomeM?_eq_find? d y _ _ DHKEMSimEntry.key hsel,
          F.find?_tableRep_decaps d y C table, PMF.pure_bind]
        cases hfind : (table.find? fun e =>
            F.toPrimeOrderGroupFamily.decapsMatches d y C e.1).map Prod.snd with
        | some key => simp
        | none =>
          simp [ProbOracleComp.run_sample, BitString.eval_sampleList, BitString.uniformList,
            BitString, PMF.map_comp, Function.comp_def, tableRep]

private theorem eval_run_extractDHWord (d : F.Desc) {m : ℕ} (y : ZMod (F.order d))
    (cStar : F.Carrier d) (table : F.toPrimeOrderGroupFamily.SimTable d (BitString m)) :
    ProbComp.eval ((F.extractDHWord d (F.encode d cStar) (F.tableRep d table)).run
        fun req => pure (F.ddhFunctionOracle d y req.2)) =
      (F.toPrimeOrderGroupFamily.runDDH d y
        (F.toPrimeOrderGroupFamily.extractDH d cStar table)).map (F.encode d) := by
  induction table with
  | nil => simp [extractDHWord, List.findSomeM?_nil, tableRep]
  | cons e rest ih =>
    obtain ⟨l, k⟩ := e
    cases l with
    | inl z =>
      by_cases hz : z = y • cStar <;>
        simp [extractDHWord, List.findSomeM?_cons, extractSelectWord, tableRep,
          ddhOraclePred_encode, hz, ProbComp.eval_map, ← ih]
    | inr c =>
      simpa [extractDHWord, List.findSomeM?_cons, extractSelectWord, tableRep] using ih

/-! ### Saved-coin replay equalities and Theorem 12.22 -/

private theorem replay_runWith_eq (keyLen : ℕ → ℕ)
    {adversary : ℕ → List Bool → FunctionOracleComp DHKEMOp Bool}
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control DHKEMOp)
    (c deg : ℕ)
    (hrun : ∀ (x : ℕ × List Bool) (Store : Type)
      (oracle : DHKEMOp × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle (encBool <$> adversary x.1 x.2) s =
        (BitString.uniformList (c * ((encProd encUnary encBits x).length + 1) ^ deg)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary encBits x)) s)
    (n : ℕ) (d : F.Desc) (h cStar : F.Carrier d) (key : BitString (keyLen n))
    {σ σ' : Type} (rep : σ' → σ)
    (handler' : (q : PrimeOrderGroupFamily.DHKEMQuery (F.Carrier d)) →
      StateT σ' PMF (PrimeOrderGroupFamily.DHKEMSpec (F.Carrier d) (BitString (keyLen n)) q))
    (handler : DHKEMOp × List Bool → StateT σ PMF (List Bool))
    (hstep : ∀ op w s,
      (((OracleComp.interpret handler' (F.routeToTypedQuery d op w)).run s)).map
        (fun p => (p.1, rep p.2)) = (handler (op, w)).run (rep s))
    (s : σ') :
    ProbOracleComp.runWith handler
        (adversary n (encDHKEMChallenge F.toPrimeOrderGroupFamily
          ⟨d, F.encode d h, F.encode d cStar, List.ofFn key⟩)) (rep s) =
      (BitString.uniformList (F.dhKEMCoinBudget keyLen c deg n d)).bind fun coins =>
        (((OracleComp.interpret handler'
          (F.savedCoinDHKEMAdversary machine keyLen c deg n d coins (h, cStar, key))).run s)).map
          (fun p => (p.1, rep p.2)) := by
  let w := encDHKEMChallenge F.toPrimeOrderGroupFamily
    ⟨d, F.encode d h, F.encode d cStar, List.ofFn key⟩
  have hclock := F.clock_le_dhKEMCoinBudget keyLen c deg n d
    (F.length_encDHKEMChallenge_le keyLen n d h cStar key)
  have hdecode (μ : PMF (Bool × σ)) :
      (μ.map (Prod.map encBool id)).map (Prod.map Decoder.bool.decode id) = μ :=
    PMF.map_map_eq_self μ fun _ => Prod.ext (Decoder.bool.decode_enc _) rfl
  rw [← hdecode (ProbOracleComp.runWith handler (adversary n w) (rep s)),
    ← ProbOracleComp.runWith_map, hrun (n, w) σ handler (rep s),
    ← BitString.uniformList_take hclock, PMF.bind_map, PMF.map_bind]
  peel_binds coins
  simp only [savedCoinDHKEMAdversary, w, Function.comp_def]
  rw [OracleComp.run_interpret_map, PMF.monad_map_eq_map, PMF.map_comp,
    ← F.run_runCoins_routeToTypedQuery d rep handler' handler hstep machine _ _ s, PMF.map_comp]
  rfl

/-- The fixed-group word-level ROM IND-CCA game for Construction 12.19 at parameter `n` and group
`d` once the key exponent `x` and the encapsulation exponent `y` are fixed: draw the random oracle
`H` and the random key, build the challenge, and run the adversary against
`dhKEMCCAWordAnswer`. Shared by the ideal game and the fair-coin sampling comparison. -/
private noncomputable def dhKEMCCAWordGameGivenExps (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp DHKEMOp Bool) (bit : Bool) (n : ℕ)
    (d : F.Desc) (x y : ZMod (F.order d)) : Game :=
  letI : Fintype (F.Carrier d) := F.fintypeCarrier d
  (Probability.PMF.pi fun _ : F.Carrier d =>
    ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun H =>
    (ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun random =>
      let ⟨cStar, kReal⟩ := F.dhKEMEncapsWord d H (x • F.generator d) y
      let challenge := encDHKEMChallenge F.toPrimeOrderGroupFamily
        ⟨d, F.encode d (x • F.generator d), cStar, if bit then kReal else List.ofFn random⟩
      ProbComp.eval ((adversary n challenge).run
        fun req => pure (F.dhKEMCCAWordAnswer d H x cStar req))

/-- Ideal-sampling fixed-group word-level ROM IND-CCA game for Construction 12.19 at parameter `n`
and group `d`, drawing `x, y : ZMod (F.order d)` from `PMF.uniformOfFintype` rather than
`sampleExp`; intermediate step toward `dhKEMCCAWordGameAt`. -/
private noncomputable def dhKEMCCAWordIdealGameAt (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp DHKEMOp Bool) (bit : Bool) (n : ℕ)
    (d : F.Desc) : Game :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
      F.dhKEMCCAWordGameGivenExps keyLen adversary bit n d x y

/-- Ideal-sampling word-level ROM IND-CCA game over `setup` and `keyLen`, drawing the key and
encapsulation exponents from `PMF.uniformOfFintype (ZMod (F.order d))`; intermediate step toward
`dhKEMCCAWordGame`. -/
private noncomputable def dhKEMCCAWordIdealGame (setup : ℕ → PMF F.Desc) (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp DHKEMOp Bool) (bit : Bool) (n : ℕ) : Game :=
  (setup n).bind (F.dhKEMCCAWordIdealGameAt keyLen adversary bit n)

private theorem dhKEMCCAWordIdealGameAt_eq_savedCoin (keyLen : ℕ → ℕ)
    {adversary : ℕ → List Bool → FunctionOracleComp DHKEMOp Bool}
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control DHKEMOp)
    (c deg : ℕ)
    (hrun : ∀ (x : ℕ × List Bool) (Store : Type)
      (oracle : DHKEMOp × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle (encBool <$> adversary x.1 x.2) s =
        (BitString.uniformList (c * ((encProd encUnary encBits x).length + 1) ^ deg)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary encBits x)) s)
    (bit : Bool) (n : ℕ) (d : F.Desc) :
    F.dhKEMCCAWordIdealGameAt keyLen adversary bit n d =
      letI : Fintype (F.Carrier d) := F.fintypeCarrier d
      (BitString.uniformList (F.dhKEMCoinBudget keyLen c deg n d)).bind fun coins =>
        F.toPrimeOrderGroupFamily.dhKEMCCAGame d (ProbComp.uniform (BitString (keyLen n)))
          (F.savedCoinDHKEMAdversary machine keyLen c deg n d coins) bit := by
  let _ : Fintype (F.Carrier d) := F.fintypeCarrier d
  simp only [dhKEMCCAWordIdealGameAt, dhKEMCCAWordGameGivenExps, PrimeOrderGroupFamily.dhKEMCCAGame,
    dhKEMEncapsWord, PrimeOrderGroupFamily.dhKEMEncaps, Probability.PMF.monad_bind_eq_bind]
  have hite (kReal kRand : BitString (keyLen n)) :
      (if bit = true then List.ofFn kReal else List.ofFn kRand) =
        List.ofFn (if bit = true then kReal else kRand) := by
    cases bit <;> rfl
  have hbody (x y : ZMod (F.order d)) (H : F.Carrier d → BitString (keyLen n))
      (random : BitString (keyLen n)) :
      ProbComp.eval ((adversary n (encDHKEMChallenge F.toPrimeOrderGroupFamily
        ⟨d, F.encode d (x • F.generator d), F.encode d (y • F.generator d),
          if bit = true then List.ofFn (H (y • x • F.generator d)) else List.ofFn random⟩)).run
        fun req => pure (F.dhKEMCCAWordAnswer d H x (F.encode d (y • F.generator d)) req)) =
        (BitString.uniformList (F.dhKEMCoinBudget keyLen c deg n d)).bind fun coins =>
          OracleComp.interpret
            (fun q => PMF.pure (F.toPrimeOrderGroupFamily.dhKEMAnswer d H x (y • F.generator d) q))
            (F.savedCoinDHKEMAdversary machine keyLen c deg n d coins
              (x • F.generator d, y • F.generator d,
                if bit = true then H (y • x • F.generator d) else random)) := by
    rw [hite, eval_run_eq_fst_runWith]
    have hrep := F.replay_runWith_eq keyLen machine c deg hrun n d (x • F.generator d)
      (y • F.generator d) (if bit = true then H (y • x • F.generator d) else random) id
      (fun q => StateT.lift
        (PMF.pure (F.toPrimeOrderGroupFamily.dhKEMAnswer d H x (y • F.generator d) q)))
      (fun req st => PMF.pure (F.dhKEMCCAWordAnswer d H x (F.encode d (y • F.generator d)) req, st))
      (fun op w s => by
        rw [OracleComp.run_interpret_lift, PMF.monad_map_eq_map,
          F.interpret_routeToTypedQuery_dhKEMAnswer d H x y op w, PMF.pure_map, PMF.pure_map]
        rfl) ()
    rw [hrep, PMF.map_bind]
    peel_binds coins
    rw [OracleComp.run_interpret_lift, PMF.monad_map_eq_map, PMF.map_comp, PMF.map_comp]
    simp only [Function.comp_def, id_eq, PMF.map_id']
  simp_rw [hbody]
  pmf_swap

/-- **Exact reduction equality** on every encoded Gap-CDH challenge `(a • g, b • g)`: running
`dhKEMToGapCDHWord` against `ddhFunctionOracle d b` has the exact `PMF` law of drawing saved coins
from `BitString.uniformList (dhKEMCoinBudget ...)` and encoding the output of the typed reduction
`PrimeOrderGroupFamily.dhKEMToGapCDH` on `savedCoinDHKEMAdversary`. -/
theorem eval_run_dhKEMToGapCDHWord_eq (keyLen : ℕ → ℕ)
    {adversary : ℕ → List Bool → FunctionOracleComp DHKEMOp Bool}
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control DHKEMOp)
    (c deg : ℕ)
    (hrun : ∀ (x : ℕ × List Bool) (Store : Type)
      (oracle : DHKEMOp × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle (encBool <$> adversary x.1 x.2) s =
        (BitString.uniformList (c * ((encProd encUnary encBits x).length + 1) ^ deg)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary encBits x)) s)
    (n : ℕ) (d : F.Desc) (a b : ZMod (F.order d)) :
    ProbComp.eval
        ((F.dhKEMToGapCDHWord keyLen adversary
          ⟨n, d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)⟩).run
          fun req => pure (F.ddhFunctionOracle d b req.2)) =
      (BitString.uniformList (F.dhKEMCoinBudget keyLen c deg n d)).bind fun coins =>
        (F.toPrimeOrderGroupFamily.runDDH d b
          (F.toPrimeOrderGroupFamily.dhKEMToGapCDH d
            (ProbComp.uniform (BitString (keyLen n)))
            (F.savedCoinDHKEMAdversary machine keyLen c deg n d coins)
            (a • F.generator d, b • F.generator d))).map (F.encode d) := by
  have hz : (F.encode d (b • F.generator d) == F.encode d 0) = decide (b • F.generator d = 0) :=
    Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, (F.encode_injective d).eq_iff, decide_eq_true_eq])
  by_cases hb0 : b • F.generator d = 0
  · rw [hb0]
    simp [dhKEMToGapCDHWord, PrimeOrderGroupFamily.dhKEMToGapCDH]
  · simp only [dhKEMToGapCDHWord, PrimeOrderGroupFamily.dhKEMToGapCDH, hz, hb0, decide_false,
      Bool.false_eq_true, ↓reduceIte, BitString.eval_sampleList,
      F.toPrimeOrderGroupFamily.runDDH_bind, F.toPrimeOrderGroupFamily.runDDH_sample,
      F.toPrimeOrderGroupFamily.runDDH_run_interpret, runWith_norm, pmf_norm]
    conv_lhs => rw [BitString.uniformList]
    simp only [ProbComp.eval_uniform, BitString, StateT.run, pmf_norm]
    pmf_swap with key
    have hrep := F.replay_runWith_eq keyLen machine c deg hrun n d (b • F.generator d)
      (a • F.generator d) key (F.tableRep d)
      (F.toPrimeOrderGroupFamily.lowerHandler d b
        (F.toPrimeOrderGroupFamily.simHandler d (ProbComp.uniform (BitString (keyLen n)))
          (a • F.generator d)))
      (fun req st =>
        OracleComp.evalWith
          (OracleComp.sumHandler ProbComp.unifOracle fun r => PMF.pure
              (F.ddhFunctionOracle d b r.2))
          (F.simWordHandler keyLen n d (F.encode d (a • F.generator d)) req st))
      (fun op w table => by
        simpa only [StateT.run, runWith_norm, pmf_norm] using
          F.simWordHandler_step keyLen n d b (a • F.generator d) op w table)
      ([] : F.toPrimeOrderGroupFamily.SimTable d (BitString (keyLen n)))
    change (ProbOracleComp.runWith _ _
      (F.tableRep d ([] : F.toPrimeOrderGroupFamily.SimTable d (BitString (keyLen n))))).bind _ = _
    rw [hrep]
    simp only [BitString, StateT.run, pmf_norm]
    pmf_swap with coins res
    simpa only [runWith_norm, pmf_norm] using F.eval_run_extractDHWord d b (a • F.generator d) res.2

/-- **Game-level reduction equality**: at every security parameter `n`, the word-level Gap-CDH
experiment of `dhKEMToGapCDHWord` equals the `setup n`- and coin-averaged typed `gapCDHGame` of
`PrimeOrderGroupFamily.dhKEMToGapCDH` on `savedCoinDHKEMAdversary`. -/
theorem gapCDHWordGame_dhKEMToGapCDHWord_eq (setup : ℕ → PMF F.Desc) (keyLen : ℕ → ℕ)
    {adversary : ℕ → List Bool → FunctionOracleComp DHKEMOp Bool}
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control DHKEMOp)
    (c deg : ℕ)
    (hrun : ∀ (x : ℕ × List Bool) (Store : Type)
      (oracle : DHKEMOp × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle (encBool <$> adversary x.1 x.2) s =
        (BitString.uniformList (c * ((encProd encUnary encBits x).length + 1) ^ deg)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary encBits x)) s)
    (n : ℕ) :
    F.gapCDHWordGame setup (F.dhKEMToGapCDHWord keyLen adversary) n =
      (setup n).bind fun d =>
        (BitString.uniformList (F.dhKEMCoinBudget keyLen c deg n d)).bind fun coins =>
          F.toPrimeOrderGroupFamily.gapCDHGame d
            (F.toPrimeOrderGroupFamily.dhKEMToGapCDH d
              (ProbComp.uniform (BitString (keyLen n)))
              (F.savedCoinDHKEMAdversary machine keyLen c deg n d coins)) := by
  simp only [gapCDHWordGame, Game.withSetup]
  pmf_swap with d
  simp only [ProbComp.eval_uniform, F.eval_run_dhKEMToGapCDHWord_eq keyLen machine c deg hrun n d,
    PrimeOrderGroupFamily.gapCDHGame, pmf_norm, (F.encode_injective d).eq_iff]
  pmf_swap

/-- Ideal-sampling step toward [KatzLindell2020], Theorem 12.22 (p. 435), not the cited result: in
`dhKEMCCAWordIdealGame`, whose secret key and challenge encapsulation exponents are drawn from
`PMF.uniformOfFintype (ZMod (F.order d))` at the `PMF` level rather than via fair coins, the ROM
IND-CCA advantage of every uniform strict oracle-PPT adversary `adversary` is at most the Gap-CDH
success probability of `dhKEMToGapCDHWord`. Consumed by `advantage_dhKEMCCAWordGame_le`. -/
private theorem advantage_dhKEMCCAWordIdealGame_le (setup : ℕ → PMF F.Desc) (keyLen : ℕ → ℕ)
    {adversary : ℕ → List Bool → FunctionOracleComp DHKEMOp Bool}
    (hA : IsOraclePPT encBool adversary) (n : ℕ) :
    Game.advantage (F.dhKEMCCAWordIdealGame setup keyLen adversary true n)
        (F.dhKEMCCAWordIdealGame setup keyLen adversary false n) ≤
      Game.succProbability
        (F.gapCDHWordGame setup (F.dhKEMToGapCDHWord keyLen adversary) n) := by
  obtain ⟨k, Control, _, machine, c, deg, _, hrun⟩ := hA.on.exists_savedCoins
  rw [F.gapCDHWordGame_dhKEMToGapCDHWord_eq setup keyLen machine c deg hrun n]
  simp only [dhKEMCCAWordIdealGame]
  refine Game.advantage_bind_le_succProbability_bind (setup n) _ _ _ fun d => ?_
  let _ : Fintype (F.Carrier d) := F.fintypeCarrier d
  have hle_d : Game.advantage (F.dhKEMCCAWordIdealGameAt keyLen adversary true n d)
      (F.dhKEMCCAWordIdealGameAt keyLen adversary false n d) ≤
      Game.succProbability
        ((BitString.uniformList (F.dhKEMCoinBudget keyLen c deg n d)).bind fun coins =>
          F.toPrimeOrderGroupFamily.gapCDHGame d
            (F.toPrimeOrderGroupFamily.dhKEMToGapCDH d
              (ProbComp.uniform (BitString (keyLen n)))
              (F.savedCoinDHKEMAdversary machine keyLen c deg n d coins))) := by
    rw [F.dhKEMCCAWordIdealGameAt_eq_savedCoin keyLen machine c deg hrun true n d,
      F.dhKEMCCAWordIdealGameAt_eq_savedCoin keyLen machine c deg hrun false n d]
    refine Game.advantage_bind_le_succProbability_bind _ _ _ _ fun coins => ?_
    have hadv := Game.apply_true_le_of_advantage_le
      (F.toPrimeOrderGroupFamily.advantage_dhKEMCCAGame_le_ideal d
        (ProbComp.uniform (BitString (keyLen n)))
        (F.savedCoinDHKEMAdversary machine keyLen c deg n d coins))
    rwa [ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)] at hadv
  have hadv_d := Game.apply_true_le_of_advantage_le hle_d
  rwa [ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)] at hadv_d

private theorem advantage_dhKEMCCAWordGame_ideal_le (setup : ℕ → PMF F.Desc) (keyLen : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp DHKEMOp Bool) (bit : Bool) (n : ℕ) :
    Game.advantage (F.dhKEMCCAWordGame setup keyLen adversary bit n)
        (F.dhKEMCCAWordIdealGame setup keyLen adversary bit n) ≤
      2 / 2 ^ n := by
  simp only [dhKEMCCAWordGame, dhKEMCCAWordIdealGame]
  peel_binds d
  let _ : Fintype (F.Carrier d) := F.fintypeCarrier d
  have hprob : F.dhKEMCCAWordGameAt keyLen adversary bit n d =
      (ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)).bind fun x =>
        (ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)).bind fun y =>
          F.dhKEMCCAWordGameGivenExps keyLen adversary bit n d (x : ZMod (F.order d))
            (y : ZMod (F.order d)) := by
    simp only [dhKEMCCAWordGameAt, dhKEMKeyGenWordProb, F.smul_encode,
      F.run_dhKEMEncapsWordProb, dhKEMCCAWordGameGivenExps, pmf_norm]
    pmf_swap
    congr 2
    funext ⟨op, w⟩
    cases op with
    | hash => rfl
    | decaps =>
      dsimp only [dhKEMCCAWordAnswer]
      rw [F.run_dhKEMDecapsFunctionOracle, map_pure]
      split_ifs <;> rfl
  rw [hprob]
  exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d
    (F.dhKEMCCAWordGameGivenExps keyLen adversary bit n d)

/-- **Concrete family-level reduction** for [KatzLindell2020], Theorem 12.22 (p. 435): for every
setup distribution, key length, uniform strict oracle-PPT adversary `adversary`, and security
parameter `n`, the fair-coin word-level ROM IND-CCA advantage is at most the Gap-CDH success
probability of `dhKEMToGapCDHWord` plus the `4 / 2 ^ n` exponent-sampling loss (`2 / 2 ^ n` in each
of the real-key and random-key worlds). -/
theorem advantage_dhKEMCCAWordGame_le (setup : ℕ → PMF F.Desc) (keyLen : ℕ → ℕ)
    {adversary : ℕ → List Bool → FunctionOracleComp DHKEMOp Bool}
    (hA : IsOraclePPT encBool adversary) (n : ℕ) :
    Game.advantage (F.dhKEMCCAWordGame setup keyLen adversary true n)
        (F.dhKEMCCAWordGame setup keyLen adversary false n) ≤
      Game.succProbability
        (F.gapCDHWordGame setup (F.dhKEMToGapCDHWord keyLen adversary) n) +
      4 / 2 ^ n := by
  game_trans using [F.advantage_dhKEMCCAWordGame_ideal_le setup keyLen adversary true n,
    F.advantage_dhKEMCCAWordIdealGame_le setup keyLen hA n,
    F.advantage_dhKEMCCAWordGame_ideal_le setup keyLen adversary false n]

/-- Saved-coin word-level Gap-CDH reduction that decodes valid group inputs and directly invokes
the typed reduction `PrimeOrderGroupFamily.dhKEMToGapCDH` on `savedCoinDHKEMAdversary`, forwarding
each typed DDH query to `queryDDHWord`. -/
private noncomputable def dhKEMToGapCDHReplay {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control DHKEMOp)
    (keyLen : ℕ → ℕ) (c deg : ℕ) : F.GapCDHAdversary :=
  fun input =>
    let d := input.groupParameters
    match F.decode d input.leftPublic, F.decode d input.rightPublic with
    | some cStar, some h =>
      let challenge0 := encDHKEMChallenge F.toPrimeOrderGroupFamily
        ⟨d, input.rightPublic, input.leftPublic, List.replicate (keyLen input.secParam) false⟩
      let tapeLen :=
        c * ((encProd encUnary encBits (input.secParam, challenge0)).length + 1) ^ deg
      do
        let coins ← ProbOracleComp.sample (BitString.sampleList tapeLen)
        (F.encode d) <$>
          ProbOracleComp.simulate
            (fun q => queryDDHWord (F.encode d q.1) (F.encode d q.2))
            (F.toPrimeOrderGroupFamily.dhKEMToGapCDH d
              (ProbComp.uniform (BitString (keyLen input.secParam)))
              (F.savedCoinDHKEMAdversary machine keyLen c deg input.secParam d coins)
              (cStar, h))
    | _, _ => pure (F.encode d 0)

private def entryRep (d : F.Desc) {m : ℕ} :
    (F.Carrier d ⊕ F.Carrier d) × BitString m → DHKEMSimEntry
  | (.inl z, k) => ⟨false, F.encode d z, List.ofFn k⟩
  | (.inr c, k) => ⟨true, F.encode d c, List.ofFn k⟩

private theorem runWith_queryDDH_opt_eq (d : F.Desc) {γ Store : Type}
    (oracle : Unit × List Bool → StateT Store PMF (List Bool))
    (repVal : γ → List Bool) (c z : F.Carrier d) (v : γ) (s : Store) :
    (ProbOracleComp.runWith
        (fun q => ProbOracleComp.runWith oracle (queryDDHWord (F.encode d q.1) (F.encode d q.2)))
        ((fun b => if b then some v else none) <$> ProbOracleComp.query (c, z)) s).map
        (Prod.map (Option.map repVal) id) =
      ProbOracleComp.runWith oracle
        ((fun b => if b then some (repVal v) else none) <$>
          queryDDHWord (F.encode d c) (F.encode d z)) s := by
  simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun ⟨b, _⟩ => ?_)
  cases b <;> rfl

private theorem runWith_findSomeM?_tableRep (d : F.Desc) {m : ℕ} {γ δ Store : Type}
    (oracle : Unit × List Bool → StateT Store PMF (List Bool))
    (repVal : γ → List Bool)
    (sel₁ : (F.Carrier d ⊕ F.Carrier d) × BitString m →
      ProbOracleComp (F.toPrimeOrderGroupFamily.DDHSpec d) (Option γ))
    (sel₂ : DHKEMSimEntry → FunctionOracleComp Unit (Option (List Bool)))
    (hsel : ∀ e s,
      (ProbOracleComp.runWith
          (fun q => ProbOracleComp.runWith oracle (queryDDHWord (F.encode d q.1) (F.encode d q.2)))
          (sel₁ e) s).map (Prod.map (Option.map repVal) id) =
        ProbOracleComp.runWith oracle (sel₂ (F.entryRep d e)) s)
    (k₁ : Option γ × Store → PMF δ) (k₂ : Option (List Bool) × Store → PMF δ)
    (hnone : ∀ s', k₁ (none, s') = k₂ (none, s'))
    (hsome : ∀ v s', k₁ (some v, s') = k₂ (some (repVal v), s'))
    (table : F.toPrimeOrderGroupFamily.SimTable d (BitString m)) (s : Store) :
    (ProbOracleComp.runWith
        (fun q => ProbOracleComp.runWith oracle (queryDDHWord (F.encode d q.1) (F.encode d q.2)))
        (table.findSomeM? sel₁) s).bind k₁ =
      (ProbOracleComp.runWith oracle ((F.tableRep d table).findSomeM? sel₂) s).bind k₂ := by
  induction table generalizing s with
  | nil => simpa [tableRep, List.findSomeM?_nil, runWith_norm] using hnone s
  | cons a rest ih =>
    simp only [tableRep, List.map_cons, List.findSomeM?_cons, ProbOracleComp.runWith_bind,
      PMF.bind_bind]
    have ha : (match a with
      | (.inl z, k) => ⟨false, F.encode d z, List.ofFn k⟩
      | (.inr c, k) => ⟨true, F.encode d c, List.ofFn k⟩ : DHKEMSimEntry) = F.entryRep d a := by
      rcases a with ⟨z | c, k⟩ <;> rfl
    rw [ha, ← hsel a s, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun ⟨r, s'⟩ => ?_)
    cases r with
    | none => simpa [tableRep] using ih s'
    | some v => simpa [runWith_norm] using hsome v s'

private theorem runWith_sampleKey_eq (d : F.Desc) {m : ℕ} {α Store : Type}
    (oracle : Unit × List Bool → StateT Store PMF (List Bool))
    (label : F.Carrier d ⊕ F.Carrier d) (wrapKey : BitString m → α) (wrapOut : α → List Bool)
    (wrapWord : List Bool → List Bool) (hwrap : ∀ k, wrapOut (wrapKey k) = wrapWord (List.ofFn k))
    (table : F.toPrimeOrderGroupFamily.SimTable d (BitString m)) (s : Store) :
    (ProbOracleComp.runWith
        (fun q : F.Carrier d × F.Carrier d =>
          ProbOracleComp.runWith oracle (queryDDHWord (F.encode d q.1) (F.encode d q.2)))
        (do
          let key ← ProbOracleComp.sample (ProbComp.uniform (BitString m))
          pure (wrapKey key, (label, key) :: table)) s).map
        (fun r => (wrapOut r.1.1, (F.tableRep d r.1.2, r.2))) =
      (ProbOracleComp.runWith oracle
        (do
          let key ← ProbOracleComp.sample (BitString.sampleList m)
          pure (key, ⟨label.isRight, F.encode d (label.elim id id), key⟩ :: F.tableRep d table))
        s).map (fun r => (wrapWord r.1.1, (r.1.2, r.2))) := by
  have hsample : ProbComp.eval (BitString.sampleList m) =
      (ProbComp.eval (ProbComp.uniform (BitString m))).map List.ofFn := by
    rw [BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_uniform]
  cases label <;>
    simp [hsample, hwrap, PMF.map_comp, Function.comp_def, tableRep, runWith_norm]

private theorem runWith_run_interpret_bind {Query : Type} {spec : Query → Type}
    {σ ι State α β : Type} {spec' : OracleSpec ι}
    (oracle : (q : Query) → StateT State PMF (spec q))
    (handler : (q : ι) → StateT σ (ProbOracleComp spec) (spec' q))
    (program : OracleComp spec' α) (t : σ) (s : State) (f : σ → State → PMF β) :
    (ProbOracleComp.runWith oracle ((OracleComp.interpret handler program).run t) s).bind
        (fun x => f x.1.2 x.2) =
      ((OracleComp.interpret (m := StateT (σ × State) PMF) (fun q st =>
        (ProbOracleComp.runWith oracle ((handler q).run st.1) st.2).map
          (fun p => (p.1.1, (p.1.2, p.2)))) program).run (t, s)).bind
        (fun p => f p.2.1 p.2.2) := by
  induction program using OracleComp.induction generalizing t s with
  | pure a => simp [runWith_norm]
  | query_bind q cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.run_interpret_bind,
      OracleComp.run_interpret_query, ProbOracleComp.runWith_bind, PMF.bind_bind,
      PMF.monad_bind_eq_bind, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun ⟨⟨r, t'⟩, s'⟩ => ih r t' s')

private theorem runWith_run_interpret_sumHandler_bind {Query Query' : Type}
    {spec : Query → Type} {spec' : Query' → Type} {σ State α β : Type}
    (oracle : (q : Query) → StateT State PMF (spec q))
    (handler : (q : Query') → StateT σ (ProbOracleComp spec) (spec' q))
    (program : ProbOracleComp spec' α) (t : σ) (s : State) (f : σ → State → PMF β) :
    (ProbOracleComp.runWith oracle ((OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          handler) program).run t) s).bind (fun x => f x.1.2 x.2) =
      (ProbOracleComp.runWith (fun q (st : σ × State) =>
        (ProbOracleComp.runWith oracle ((handler q).run st.1) st.2).map
          (fun p => (p.1.1, (p.1.2, p.2)))) program (t, s)).bind (fun p => f p.2.1 p.2.2) := by
  rw [runWith_run_interpret_bind, ProbOracleComp.runWith_eq_run_interpret]
  refine congrArg (fun h =>
    ((OracleComp.interpret (m := StateT (σ × State) PMF) h program).run (t, s)).bind _) ?_
  funext q ⟨t', s'⟩
  cases q with
  | inl n =>
    simp only [OracleComp.sumHandler, StateT.run_lift, ProbOracleComp.runWith_sample_bind,
      ProbOracleComp.runWith_pure, ProbComp.eval_unifFin, PMF.map_bind, PMF.pure_map]
    rfl
  | inr q => rfl

private theorem simHandler_runWith_step (keyLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (cStar : F.Carrier d) {Store : Type}
    (oracle : Unit × List Bool → StateT Store PMF (List Bool))
    (op : DHKEMOp) (w : List Bool)
    (st : F.toPrimeOrderGroupFamily.SimTable d (BitString (keyLen n)) × Store) :
    (((OracleComp.interpret
        (m := StateT (F.toPrimeOrderGroupFamily.SimTable d (BitString (keyLen n)) × Store) PMF)
        (fun q p =>
          (ProbOracleComp.runWith
            (fun q => ProbOracleComp.runWith oracle
              (queryDDHWord (F.encode d q.1) (F.encode d q.2)))
            ((F.toPrimeOrderGroupFamily.simHandler d
              (ProbComp.uniform (BitString (keyLen n))) cStar q).run p.1) p.2).map
            (fun r => (r.1.1, (r.1.2, r.2))))
        (F.routeToTypedQuery d op w)).run st)).map
        (fun p => (p.1, Prod.map (F.tableRep d) id p.2)) =
      StateT.run (σ := List DHKEMSimEntry × Store) (m := PMF)
        (fun st' =>
          (ProbOracleComp.runWith oracle
            (F.simWordHandler keyLen n d (F.encode d cStar) (op, w) st'.1) st'.2).map
            (fun r => (r.1.1, (r.1.2, r.2))))
        (Prod.map (F.tableRep d) id st) := by
  rcases st with ⟨table, s⟩
  dsimp only [Prod.map, id_eq]
  conv_rhs => dsimp only [StateT.run]
  cases hdec : F.decode d w with
  | none => cases op <;> simp [routeToTypedQuery, simWordHandler, isElem, hdec, runWith_norm]
  | some x =>
    obtain rfl := F.encode_eq_of_decode_eq_some hdec
    cases op with
    | hash =>
      simp only [routeToTypedQuery, simWordHandler, F.decode_encode, F.isElem_encode, ↓reduceIte,
        OracleComp.run_interpret_map, OracleComp.run_interpret_query, PMF.monad_map_eq_map,
        PMF.map_comp, Function.comp_def, Prod.map, id_eq,
        F.toPrimeOrderGroupFamily.simHandler_hash_eq, simLookupWord, ProbOracleComp.runWith_bind,
        PMF.map_bind]
      refine F.runWith_findSomeM?_tableRep d oracle List.ofFn _ _ (fun e s' => ?_) _ _
        (F.runWith_sampleKey_eq d oracle (.inl x) id List.ofFn id (fun _ => rfl) table)
        (fun key s' => by simp [runWith_norm]) table s
      rcases e with ⟨z' | c, k⟩
      · by_cases hz : z' = x <;>
          simp [entryRep, hashSelectWord, (F.encode_injective d).eq_iff, hz, runWith_norm]
      · simpa [entryRep, hashSelectWord] using F.runWith_queryDDH_opt_eq d oracle List.ofFn c x k s'
    | decaps =>
      by_cases hc : x = cStar
      · simp only [routeToTypedQuery, F.decode_encode, OracleComp.run_interpret_map,
          OracleComp.run_interpret_query, F.toPrimeOrderGroupFamily.simHandler_decaps_eq, hc,
          ↓reduceIte]
        simp [simWordHandler, encSilentOption, runWith_norm]
      · simp only [routeToTypedQuery, simWordHandler, F.decode_encode, F.isElem_encode,
          Bool.not_true, Bool.false_or, beq_iff_eq, (F.encode_injective d).eq_iff, hc, ↓reduceIte,
          OracleComp.run_interpret_map, OracleComp.run_interpret_query, PMF.monad_map_eq_map,
          PMF.map_comp, Function.comp_def, Prod.map, id_eq,
          F.toPrimeOrderGroupFamily.simHandler_decaps_eq, simLookupWord, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_bind, PMF.map_bind]
        refine F.runWith_findSomeM?_tableRep d oracle List.ofFn _ _ (fun e s' => ?_) _ _
          (F.runWith_sampleKey_eq d oracle (.inr x) some
            (fun r => encSilentOption encBits (r.map List.ofFn))
            (fun key => encSilentOption encBits (some key)) (fun _ => rfl) table)
          (fun key s' => by simp [runWith_norm]) table s
        rcases e with ⟨z | c', k⟩
        · simpa [entryRep, decapsSelectWord] using
            F.runWith_queryDDH_opt_eq d oracle List.ofFn x z k s'
        · by_cases hc' : c' = x <;>
            simp [entryRep, decapsSelectWord, (F.encode_injective d).eq_iff, hc', runWith_norm]

private theorem runWith_extractDH_eq (d : F.Desc) {m : ℕ} (cStar : F.Carrier d) {Store : Type}
    (oracle : Unit × List Bool → StateT Store PMF (List Bool))
    (table : F.toPrimeOrderGroupFamily.SimTable d (BitString m)) (s : Store) :
    (ProbOracleComp.runWith
        (fun q => ProbOracleComp.runWith oracle (queryDDHWord (F.encode d q.1) (F.encode d q.2)))
        (F.toPrimeOrderGroupFamily.extractDH d cStar table) s).map
        (Prod.map (F.encode d) id) =
      ProbOracleComp.runWith oracle
        (F.extractDHWord d (F.encode d cStar) (F.tableRep d table)) s := by
  simp only [F.toPrimeOrderGroupFamily.extractDH_eq_findSomeM?, extractDHWord,
    ProbOracleComp.runWith_map, PMF.map_comp]
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  refine F.runWith_findSomeM?_tableRep d oracle (F.encode d) _ _ (fun e s' => ?_)
    _ _ (fun _ => rfl) (fun _ _ => rfl) table s
  rcases e with ⟨z | c, k⟩
  · simpa [entryRep, extractSelectWord] using
      F.runWith_queryDDH_opt_eq d oracle (F.encode d) cStar z z s'
  · simp [entryRep, extractSelectWord, runWith_norm]

private theorem runWith_dhKEMToGapCDHReplay_eq (keyLen : ℕ → ℕ)
    {adversary : ℕ → List Bool → FunctionOracleComp DHKEMOp Bool}
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control DHKEMOp)
    (c deg : ℕ)
    (hrun : ∀ (x : ℕ × List Bool) (Store : Type)
      (oracle : DHKEMOp × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle (encBool <$> adversary x.1 x.2) s =
        (BitString.uniformList (c * ((encProd encUnary encBits x).length + 1) ^ deg)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary encBits x)) s)
    (input : GapCDHInput F.toPrimeOrderGroupFamily)
    (Store : Type) (oracle : Unit × List Bool → StateT Store PMF (List Bool)) (s : Store) :
    ProbOracleComp.runWith oracle (F.dhKEMToGapCDHReplay machine keyLen c deg input) s =
      ProbOracleComp.runWith oracle
        (if F.isElem (input.groupParameters, input.leftPublic) &&
            F.isElem (input.groupParameters, input.rightPublic) then
          F.dhKEMToGapCDHWord keyLen adversary input
        else pure (F.encode input.groupParameters 0)) s := by
  rcases input with ⟨n, d, leftPublic, rightPublic⟩
  dsimp only [dhKEMToGapCDHReplay]
  cases hdecL : F.decode d leftPublic with
  | none => simp [isElem, hdecL]
  | some cStar =>
    cases hdecR : F.decode d rightPublic with
    | none => simp [isElem, hdecL, hdecR]
    | some h =>
      obtain rfl := F.encode_eq_of_decode_eq_some hdecL
      obtain rfl := F.encode_eq_of_decode_eq_some hdecR
      by_cases hh0 : h = 0
      · simp [hh0, dhKEMToGapCDHWord, PrimeOrderGroupFamily.dhKEMToGapCDH, runWith_norm,
          PMF.map, Function.comp_def, PMF.bind_const]
      · simp only [F.isElem_encode, Bool.and_self, ↓reduceIte, dhKEMToGapCDHWord,
          PrimeOrderGroupFamily.dhKEMToGapCDH, beq_iff_eq, (F.encode_injective d).eq_iff, hh0,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, BitString.eval_sampleList, BitString.uniformList,
          ProbComp.eval_uniform, BitString, PMF.bind_map, PMF.map_bind, Function.comp_def]
        let ddhOrac : F.Carrier d × F.Carrier d → StateT Store PMF Bool :=
          fun q => ProbOracleComp.runWith oracle (queryDDHWord (F.encode d q.1) (F.encode d q.2))
        pmf_swap with key
        let w := encDHKEMChallenge F.toPrimeOrderGroupFamily
          ⟨d, F.encode d h, F.encode d cStar, List.ofFn key⟩
        have hkey_len : (encProd encUnary encBits (n, w)).length =
            (encProd encUnary encBits (n, encDHKEMChallenge F.toPrimeOrderGroupFamily
              ⟨d, F.encode d h, F.encode d cStar, List.replicate (keyLen n) false⟩)).length := by
          simp [w, encDHKEMChallenge_apply, encBits_apply]
        symm
        rw [← hkey_len,
          runWith_run_interpret_sumHandler_bind (f := fun t st =>
            ProbOracleComp.runWith oracle (F.extractDHWord d (F.encode d cStar) t) st),
          ← PMF.map_map_eq_self (ProbOracleComp.runWith _ (adversary n w) ([], s))
            (f := Prod.map encBool id) (g := Prod.map Decoder.bool.decode id)
            (fun _ => Prod.ext (Decoder.bool.decode_enc _) rfl),
          ← ProbOracleComp.runWith_map, hrun (n, w) (List DHKEMSimEntry × Store) _ ([], s),
          BitString.uniformList, PMF.bind_map, PMF.bind_map, PMF.bind_bind]
        refine congrArg (PMF.bind _) (funext fun bits => ?_)
        conv_lhs => dsimp only [Function.comp_def, StateT.run]
        have hrunCoins := F.run_runCoins_routeToTypedQuery d (Prod.map (F.tableRep d) id) _
          (fun q st => (ProbOracleComp.runWith oracle
            (F.simWordHandler keyLen n d (F.encode d cStar) q st.1) st.2).map
            fun r => (r.1.1, (r.1.2, r.2)))
          (F.simHandler_runWith_step keyLen n d cStar oracle)
          machine (List.ofFn bits) (encProd encUnary encBits (n, w))
          (([] : F.toPrimeOrderGroupFamily.SimTable d (BitString (keyLen n))), s)
        change _ = ProbOracleComp.runWith _ _ ([], s) at hrunCoins
        rw [← hrunCoins, PMF.bind_map,
          runWith_run_interpret_bind ddhOrac (f := fun t st =>
            (ProbOracleComp.runWith ddhOrac
              (F.toPrimeOrderGroupFamily.extractDH d cStar t) st).map (Prod.map (F.encode d) id))]
        simp only [savedCoinDHKEMAdversary, w, List.take_of_length_le List.length_ofFn.le,
          OracleComp.run_interpret_map, PMF.monad_map_eq_map, PMF.bind_map, Function.comp_def,
          Prod.map, id_eq]
        exact congrArg (PMF.bind _) (funext fun p =>
          (F.runWith_extractDH_eq d cStar oracle p.2.1 p.2.2).symm)

private theorem isOraclePPTOn_dhKEMToGapCDHReplay {keyLen : ℕ → ℕ}
    {adversary : ℕ → List Bool → FunctionOracleComp DHKEMOp Bool}
    (hA : IsOraclePPT encBool adversary)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control DHKEMOp)
    (c deg : ℕ)
    (hrun : ∀ (x : ℕ × List Bool) (Store : Type)
      (oracle : DHKEMOp × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle (encBool <$> adversary x.1 x.2) s =
        (BitString.uniformList (c * ((encProd encUnary encBits x).length + 1) ^ deg)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary encBits x)) s) :
    IsOraclePPTOn (encGapCDHInput F.toPrimeOrderGroupFamily) encBits
      (F.dhKEMToGapCDHReplay machine keyLen c deg) := by
  have hword := F.isOraclePPTOn_dhKEMToGapCDHWord hA hkeyLen
  have hisElem := F.computableInPolyTime_isElem
  have hcond : ComputableInPolyTime
      (fun input : GapCDHInput F.toPrimeOrderGroupFamily =>
        F.isElem (input.groupParameters, input.leftPublic) &&
          F.isElem (input.groupParameters, input.rightPublic))
      (encGapCDHInput F.toPrimeOrderGroupFamily) encBool := by
    realize_ppt
  have hzero : IsOraclePPTOn (encGapCDHInput F.toPrimeOrderGroupFamily) encBits
      (fun input =>
        (pure (F.encode input.groupParameters 0) : FunctionOracleComp Unit (List Bool))) := by
    realize_oracle_ppt
  exact (IsOraclePPTOn.ite (condition := fun input =>
      (F.isElem (input.groupParameters, input.leftPublic) &&
        F.isElem (input.groupParameters, input.rightPublic)) = true)
    (by simpa using hcond) hword hzero).congr fun input Store oracle s =>
    (F.runWith_dhKEMToGapCDHReplay_eq keyLen machine c deg hrun input Store oracle s).symm

private theorem gapCDHWordGame_dhKEMToGapCDHReplay_eq (setup : ℕ → PMF F.Desc) (keyLen : ℕ → ℕ)
    {adversary : ℕ → List Bool → FunctionOracleComp DHKEMOp Bool}
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control DHKEMOp)
    (c deg : ℕ)
    (hrun : ∀ (x : ℕ × List Bool) (Store : Type)
      (oracle : DHKEMOp × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle (encBool <$> adversary x.1 x.2) s =
        (BitString.uniformList (c * ((encProd encUnary encBits x).length + 1) ^ deg)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word)) coins
              (encProd encUnary encBits x)) s)
    (n : ℕ) :
    F.gapCDHWordGame setup (F.dhKEMToGapCDHReplay machine keyLen c deg) n =
      F.gapCDHWordGame setup (F.dhKEMToGapCDHWord keyLen adversary) n := by
  simp only [gapCDHWordGame, Game.withSetup, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun d =>
    congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun b => ?_)))
  have hrun' := congrArg (PMF.map Prod.fst)
    (F.runWith_dhKEMToGapCDHReplay_eq keyLen machine c deg hrun
      ⟨n, d, F.encode d (a • F.generator d), F.encode d (b • F.generator d)⟩
      Unit (fun req st => PMF.pure (F.ddhFunctionOracle d b req.2, st)) ())
  simp only [F.isElem_encode, Bool.and_self, ↓reduceIte, ← eval_run_eq_fst_runWith] at hrun'
  rw [hrun']

/-- **[KatzLindell2020], Theorem 12.22 (p. 435).**
If Gap-CDH is hard relative to `(F, setup)` and `keyLen` is computable in polynomial time in unary,
then the fair-coin word-level random-oracle Diffie–Hellman KEM (Construction 12.19, p. 431) is
IND-CCA secure in the random-oracle model (`DHKEMROMINDCCA`); taking `keyLen = id` gives the
`n`-bit keys of Definition 12.13 (p. 425).

Model and deviations from [KatzLindell2020], Theorem 12.22:
* Group parameters are drawn from an arbitrary `setup : ℕ → PMF F.Desc` rather than an efficient
  group generator `G(1^n)` (§12.4.1, p. 427), matching `DiscreteLog`, `CDH`, `DDH`, and `GapCDH`.
* Honest key generation (`dhKEMKeyGenWordProb`) and encapsulation (`dhKEMEncapsWordProb`) sample
  their exponents in uniform strict (oracle) PPT over fair coins via
  `PrimeOrderGroupFamily.sampleExp` (within statistical distance `1 / 2 ^ n` of uniform on
  `ZMod (F.order d)`), incurring the negligible `4 / 2 ^ n` additive loss in
  `advantage_dhKEMCCAWordGame_le`.
* Decapsulation (`dhKEMDecapsFunctionOracle`) validates canonical group membership via `F.isElem`,
  rejecting non-group words with `none` (encoded as `[]` alongside `c = cStar`) as in the
  ciphertext-validation remark of Construction 12.23 (pp. 435–436); hash queries outside
  `Set.range (F.encode d)` return `[]`.
* `DHKEMROMINDCCA` bounds the two-world distinguishing advantage (`Game.Indistinguishable`), twice
  the textbook's hidden-bit bias `|Pr[KEM^cca = 1] - 1/2|`. -/
theorem GapCDH.dhKEMROMINDCCA {F : DecodablePrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {keyLen : ℕ → ℕ}
    (hGap : F.GapCDH setup)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    F.DHKEMROMINDCCA setup keyLen := by
  intro adversary hA
  obtain ⟨k, Control, _, machine, c, deg, _, hrun⟩ := hA.on.exists_savedCoins
  have hred := hGap (F.dhKEMToGapCDHReplay machine keyLen c deg)
    (F.isOraclePPTOn_dhKEMToGapCDHReplay hA hkeyLen machine c deg hrun)
  simp_rw [F.gapCDHWordGame_dhKEMToGapCDHReplay_eq setup keyLen machine c deg hrun] at hred
  negligible using F.advantage_dhKEMCCAWordGame_le setup keyLen hA

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
