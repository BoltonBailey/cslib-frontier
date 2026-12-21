/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Iteration.OracleBatchLowerBound.Tradeoff
public import CslibFrontier.Computability.Circuit.Replication
public import Cslib.Computability.Circuit.Boolean.Basic
import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Black-box permutation-oracle circuits and zero-log-loss lower bound

This module defines topologically ordered De Morgan Boolean circuits augmented with black-box
`n`-to-`n` permutation oracle gates (`OracleStep`, `OracleProgram`, `PermOracleCircuit`), proves
the wire-count lower bound `k * n ≤ c.gateCount + c.oracleCount * n` via `bitFlipPerm`, and
derives the zero-log-loss lower bound `G ≥ (ε / 100) * min (2 ^ n) (√(k * s * 2 ^ n))` for
non-uniform circuits inverting `k` blocks of a permutation of `BitString n`.

## Main definitions

* `Cslib.Circuits.Boolean.Iteration.OracleStep`: a single De Morgan gate (`width = 1`) or
  black-box `n`-to-`n` permutation oracle call (`width = n`).
* `Cslib.Circuits.Boolean.Iteration.OracleProgram`: a topologically ordered sequence of
  `OracleStep`s with `gateCount`, `oracleCount`, and `eval`.
* `Cslib.Circuits.Boolean.Iteration.PermOracleCircuit`: a De Morgan + permutation-oracle circuit
  mapping `BitString (k * n)` to `BitString (k * n)`, with `gateCount`, `oracleCount`, weighted
  `cost`, and `eval`.

## Main results

* `Cslib.Circuits.Boolean.Iteration.OracleProgram.totalWires_eq`: exact wire-count accounting
  `w = w₀ + p.gateCount + p.oracleCount * n`.
* `Cslib.Circuits.Boolean.Iteration.permOracleCircuit_wires_ge_mul_of_bitFlip` and
  `Cslib.Circuits.Boolean.Iteration.permOracleCircuit_wires_ge_mul`: any batched inverter has at
  least `k * n` non-input wires (`k * n ≤ c.gateCount + c.oracleCount * n`).
* `Cslib.Circuits.Boolean.Iteration.permOracleCircuit_batch_inversion_lower_bound`: exact
  zero-log-loss weighted-cost lower bound
  `(ε / 100) * min (2 ^ n) (√(k * s * 2 ^ n)) ≤ G` for oracle gate cost `s ≥ n`.

## Implementation notes

To avoid any logarithmic loss when reducing circuits to `(S, Q)` oracle algorithms, each witness
circuit `c` of weighted cost `c.cost s ≤ G ≤ 2 ^ (2 * n)` has at most `2 ^ (3 * n)` wires, so
every wire pointer fits in `3 * n` bits (`encodeWires`) and the entire circuit encodes
prefix-freely into `S = 18 * G * n` bits (`encodeCircuitBits`), while making at most `Q = ⌊G / s⌋`
oracle calls (`PermOracleCircuit.toQueryTree`). The factor of `n` in `S = O(G * n)` cancels
against the factor of `n` on the left-hand side of `oracle_batch_inversion_tradeoff`.
-/

public section

namespace Cslib.Circuits.Boolean.Iteration

/-! ### Permutation-oracle circuit model -/

/-- One topologically ordered step in an `n`-bit permutation-oracle circuit with `w` previously
defined wires: either a De Morgan gate (`Boolean.Op`, adding 1 wire) or a black-box `n`-to-`n`
permutation oracle gate (adding `n` wires simultaneously). -/
inductive OracleStep (n w : ℕ) where
  /-- A De Morgan Boolean gate (`const`, `not`, `and`, `or`) of arity 0, 1, or 2. -/
  | gate (op : Boolean.Op) (args : Fin (Boolean.signature.Arity op) → Fin w)
  /-- A black-box `n`-to-`n` permutation oracle call. -/
  | oracle (args : Fin n → Fin w)

section OracleStepOps

variable {n w : ℕ}

/-- Number of new wires introduced by one step (`1` for a De Morgan gate, `n` for an oracle
call). -/
@[expose] def OracleStep.width : OracleStep n w → ℕ
  | .gate _ _ => 1
  | .oracle _ => n

/-- Evaluate one step against an oracle `π : BitString n → BitString n`, appending its output
wire(s) to the existing `w` wire values. -/
@[expose] def OracleStep.eval (π : BitString n → BitString n)
    (vals : Fin w → Bool) : (step : OracleStep n w) → Fin (w + step.width) → Bool
  | .gate op args =>
      Fin.append vals (fun _ : Fin 1 => Boolean.interpretation op (vals ∘ args))
  | .oracle args =>
      Fin.append vals (π (vals ∘ args))

end OracleStepOps

/-- A topologically ordered sequence of De Morgan gates and black-box `n`-bit oracle calls,
starting from `w₀` available wires and ending with `w` total wires. -/
inductive OracleProgram (n : ℕ) : ℕ → ℕ → Type where
  | nil {w : ℕ} : OracleProgram n w w
  | cons {w₀ w : ℕ} (step : OracleStep n w₀)
      (rest : OracleProgram n (w₀ + step.width) w) : OracleProgram n w₀ w

section OracleProgramOps

variable {n : ℕ}

/-- Number of De Morgan Boolean gates in an oracle program. -/
@[expose] def OracleProgram.gateCount : {w₀ w : ℕ} → OracleProgram n w₀ w → ℕ
  | _, _, .nil => 0
  | _, _, .cons (.gate _ _) rest => rest.gateCount + 1
  | _, _, .cons (.oracle _) rest => rest.gateCount

/-- Number of black-box `n`-bit permutation oracle calls in an oracle program. -/
@[expose] def OracleProgram.oracleCount : {w₀ w : ℕ} → OracleProgram n w₀ w → ℕ
  | _, _, .nil => 0
  | _, _, .cons (.gate _ _) rest => rest.oracleCount
  | _, _, .cons (.oracle _) rest => rest.oracleCount + 1

/-- Evaluate an oracle program from initial wire values `vals : Fin w₀ → Bool`. -/
@[expose] def OracleProgram.eval (π : BitString n → BitString n) :
    {w₀ w : ℕ} → OracleProgram n w₀ w → (Fin w₀ → Bool) → (Fin w → Bool)
  | _, _, .nil, vals => vals
  | _, _, .cons step rest, vals => rest.eval π (step.eval π vals)

/-- Exact total wire count of an oracle program: initial wires plus 1 per De Morgan gate plus `n`
per oracle call. -/
theorem OracleProgram.totalWires_eq {w₀ w : ℕ} (p : OracleProgram n w₀ w) :
    w = w₀ + p.gateCount + p.oracleCount * n := by
  induction p with
  | nil => simp [OracleProgram.gateCount, OracleProgram.oracleCount]
  | cons step rest ih =>
    cases step <;>
      simp only [OracleStep.width, OracleProgram.gateCount, OracleProgram.oracleCount,
        Nat.add_mul, Nat.one_mul] at ih ⊢ <;> omega

/-- An oracle program never reduces the number of wires. -/
theorem OracleProgram.le_totalWires {w₀ w : ℕ} (p : OracleProgram n w₀ w) : w₀ ≤ w := by
  grind [p.totalWires_eq]

/-- Initial wires retain their values after evaluating an oracle program. -/
theorem OracleProgram.eval_castLE {w₀ w : ℕ} (p : OracleProgram n w₀ w)
    (π : BitString n → BitString n) (vals : Fin w₀ → Bool) (i : Fin w₀) :
    p.eval π vals (Fin.castLE p.le_totalWires i) = vals i := by
  induction p with
  | nil => rfl
  | cons step rest ih =>
    rw [OracleProgram.eval, show Fin.castLE (OracleProgram.cons step rest).le_totalWires i =
      Fin.castLE rest.le_totalWires (Fin.castAdd step.width i) from rfl, ih]
    cases step <;> exact Fin.append_left vals _ i

end OracleProgramOps

/-- A non-uniform De Morgan circuit augmented with black-box `n`-to-`n` permutation oracle gates,
mapping `k` blocks of `n` input bits to `k` blocks of `n` output bits. -/
structure PermOracleCircuit (n k : ℕ) where
  /-- Total number of wires (`k * n` inputs plus all gate and oracle outputs). -/
  totalWires : ℕ
  /-- Topologically ordered sequence of De Morgan gates and `n`-bit oracle calls. -/
  program : OracleProgram n (k * n) totalWires
  /-- Wire index for each of the `k * n` output bits. -/
  outputs : Fin (k * n) → Fin totalWires

section PermOracleCircuitOps

variable {n k : ℕ}

/-- Number of De Morgan Boolean gates (`const`, `not`, `and`, `or`) in `c`. -/
@[expose] def PermOracleCircuit.gateCount (c : PermOracleCircuit n k) : ℕ :=
  c.program.gateCount

/-- Number of black-box `n`-bit permutation oracle calls in `c`. -/
@[expose] def PermOracleCircuit.oracleCount (c : PermOracleCircuit n k) : ℕ :=
  c.program.oracleCount

/-- Weighted cost of `c`: `1` per De Morgan gate plus `s` per `n`-bit oracle call. -/
@[expose] def PermOracleCircuit.cost (c : PermOracleCircuit n k) (s : ℕ) : ℕ :=
  c.gateCount + c.oracleCount * s

/-- Evaluate `c` with permutation oracle `π : BitString n → BitString n` on input
`x : BitString (k * n)`. -/
@[expose] def PermOracleCircuit.eval (c : PermOracleCircuit n k)
    (π : BitString n → BitString n) (x : BitString (k * n)) : BitString (k * n) :=
  fun i => c.program.eval π x (c.outputs i)

/-- Any `PermOracleCircuit n k` computing batched inversion on the single permutation
`π(x) = x ⊕ 1^n` must have at least `k * n` non-input wires:
`k * n ≤ c.gateCount + c.oracleCount * n`. Hence `k * n ≤ c.cost s` whenever `n ≤ s`. -/
theorem permOracleCircuit_wires_ge_mul_of_bitFlip (c : PermOracleCircuit n k)
    (hc : ∀ x : BitString (k * n),
      c.eval (bitFlipPerm n) x =
        blockMap (bitFlipPerm n : BitString n → BitString n)^[(2 ^ n).factorial - 1] k x) :
    k * n ≤ c.gateCount + c.oracleCount * n := by
  have heval_not (x : BitString (k * n)) (i : Fin (k * n)) : c.eval (bitFlipPerm n) x i = !x i := by
    rw [hc x, perm_bitString_iterate_factorial_sub_one]
    exact congrArg (!x ·) (Equiv.apply_symm_apply finProdFinEquiv i)
  have hout_ge (i : Fin (k * n)) : k * n ≤ (c.outputs i).val := by
    by_contra hlt
    have h0 := heval_not (fun _ => false) i
    exact Bool.false_ne_true <| by
      rwa [PermOracleCircuit.eval, show c.outputs i =
        Fin.castLE c.program.le_totalWires ⟨_, Nat.lt_of_not_ge hlt⟩ from rfl,
        OracleProgram.eval_castLE] at h0
  have hout_inj : Function.Injective c.outputs := fun i₁ i₂ heq => by
    have h := Bool.not_inj ((heval_not (fun j => decide (j = i₁)) i₁).symm.trans
      ((congrArg (c.program.eval _ _) heq).trans (heval_not (fun j => decide (j = i₁)) i₂)))
    simpa [eq_comm] using h
  have htw : c.totalWires = k * n + c.gateCount + c.oracleCount * n := c.program.totalWires_eq
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
    (fun i : Fin (k * n) => (⟨(c.outputs i).val - k * n,
      by grind [(c.outputs i).isLt, hout_ge i]⟩ : Fin (c.gateCount + c.oracleCount * n)))
    fun i₁ i₂ heq => hout_inj (Fin.ext (by grind [congrArg Fin.val heq, hout_ge i₁, hout_ge i₂]))

/-- If a `PermOracleCircuit n k` computes batched permutation inversion for every permutation
`π : Equiv.Perm (BitString n)`, then `k * n ≤ c.gateCount + c.oracleCount * n` (and hence
`k * n ≤ c.cost s` whenever `n ≤ s`). -/
theorem permOracleCircuit_wires_ge_mul (c : PermOracleCircuit n k)
    (hc : ∀ π : Equiv.Perm (BitString n), ∀ x : BitString (k * n),
      c.eval π x = blockMap (π : BitString n → BitString n)^[(2 ^ n).factorial - 1] k x) :
    k * n ≤ c.gateCount + c.oracleCount * n :=
  permOracleCircuit_wires_ge_mul_of_bitFlip c (hc (bitFlipPerm n))

end PermOracleCircuitOps

/-! ### Prefix-free circuit encoding and query-tree compilation -/

section CircuitEncodingAndCompilation

/-- Bijective numbering of the 5 De Morgan operations into `Fin 5`. -/
private def opToFin : Boolean.Op → Fin 5
  | .const false => 0
  | .const true => 1
  | .not => 2
  | .and => 3
  | .or => 4

private theorem opToFin_injective : Function.Injective opToFin := by
  rintro (⟨_ | _⟩ | _ | _ | _) (⟨_ | _⟩ | _ | _ | _) h <;> simp_all [opToFin]

section WireEncoding

variable {W w : ℕ} (hw : w ≤ W)

/-- Fixed-width encoding of a tuple of `d` wire indices in `Fin w` (embedded into `Fin W`). -/
private def encodeWires : {d : ℕ} → (Fin d → Fin w) → List Bool
  | 0, _ => []
  | d + 1, args =>
      Cslib.BitString.finIdxBits W (Fin.castLE hw (args 0)) ++
        encodeWires (fun j : Fin d => args j.succ)

private theorem length_encodeWires {d : ℕ} (args : Fin d → Fin w) :
    (encodeWires hw args).length = d * Nat.clog 2 W := by
  induction d with
  | zero => simp [encodeWires]
  | succ d ih =>
    simp [encodeWires, Cslib.BitString.length_finIdxBits, ih, Nat.succ_mul, Nat.add_comm]

private theorem encodeWires_inj_of_append {d : ℕ}
    {args₁ args₂ : Fin d → Fin w} {t₁ t₂ : List Bool}
    (h : encodeWires hw args₁ ++ t₁ = encodeWires hw args₂ ++ t₂) :
    args₁ = args₂ ∧ t₁ = t₂ := by
  induction d with
  | zero => exact ⟨funext fun i => Fin.elim0 i, by simpa [encodeWires] using h⟩
  | succ d ih =>
    simp only [encodeWires, List.append_assoc] at h
    obtain ⟨hhead, htail⟩ := List.append_inj h (by simp [Cslib.BitString.length_finIdxBits])
    obtain ⟨hrest, ht⟩ := ih htail
    exact ⟨funext (Fin.cases
      (Fin.castLE_injective hw (Cslib.BitString.finIdxBits_injective W hhead))
      (congrFun hrest)), ht⟩

end WireEncoding

/-- Prefix-free encoding of an `OracleProgram n w₀ w` with all wire indices bounded by `W`. -/
private def encodeProgram {n W : ℕ} :
    {w₀ w : ℕ} → w ≤ W → OracleProgram n w₀ w → List Bool
  | _, _, _, .nil => [false]
  | _, _, hw, .cons (.gate op args) rest =>
      let hw₀ : _ ≤ W :=
        le_trans (Nat.le_add_right _ (OracleStep.width (.gate op args)))
          (le_trans rest.le_totalWires hw)
      true :: false :: Cslib.BitString.finIdxBits 5 (opToFin op) ++
        encodeWires hw₀ args ++ encodeProgram hw rest
  | _, _, hw, .cons (.oracle args) rest =>
      let hw₀ : _ ≤ W :=
        le_trans (Nat.le_add_right _ (OracleStep.width (.oracle args)))
          (le_trans rest.le_totalWires hw)
      true :: true :: encodeWires hw₀ args ++ encodeProgram hw rest

private theorem encodeProgram_eq_of_append {n W w₀ : ℕ} :
    ∀ {w₁ : ℕ} (hw₁ : w₁ ≤ W) (p₁ : OracleProgram n w₀ w₁)
      {w₂ : ℕ} (hw₂ : w₂ ≤ W) (p₂ : OracleProgram n w₀ w₂)
      {t₁ t₂ : List Bool},
      encodeProgram hw₁ p₁ ++ t₁ = encodeProgram hw₂ p₂ ++ t₂ →
      w₁ = w₂ ∧ HEq p₁ p₂ ∧ t₁ = t₂ := by
  intro w₁ hw₁ p₁
  induction p₁ with
  | nil =>
    rintro w₂ hw₂ (_ | ⟨⟨_, _⟩ | ⟨_⟩, _⟩) t₁ t₂ heq <;>
      simp only [encodeProgram, List.cons_append, List.nil_append, List.cons.injEq, true_and,
        Bool.false_eq_true, false_and] at heq
    exact ⟨rfl, HEq.rfl, heq⟩
  | cons step₁ rest₁ ih =>
    rintro w₂ hw₂ (_ | ⟨⟨op₂, args₂⟩ | ⟨args₂⟩, rest₂⟩) t₁ t₂ heq <;>
      cases step₁ <;>
      simp only [encodeProgram, List.append_assoc, List.cons_append, List.nil_append,
        List.cons.injEq, true_and, Bool.false_eq_true, Bool.true_eq_false, false_and] at heq
    · obtain ⟨hop_bits, hrest1⟩ := List.append_inj heq (by simp [Cslib.BitString.length_finIdxBits])
      obtain rfl := opToFin_injective (Cslib.BitString.finIdxBits_injective 5 hop_bits)
      obtain ⟨rfl, hrest2⟩ := encodeWires_inj_of_append _ hrest1
      obtain ⟨rfl, hrest_heq, ht⟩ := ih hw₁ hw₂ rest₂ hrest2
      obtain rfl := eq_of_heq hrest_heq
      exact ⟨rfl, HEq.rfl, ht⟩
    · obtain ⟨rfl, hrest2⟩ := encodeWires_inj_of_append _ heq
      obtain ⟨rfl, hrest_heq, ht⟩ := ih hw₁ hw₂ rest₂ hrest2
      obtain rfl := eq_of_heq hrest_heq
      exact ⟨rfl, HEq.rfl, ht⟩

private theorem length_encodeProgram_le {n w₀ w : ℕ} (hw : w ≤ 2 ^ (3 * n))
    (p : OracleProgram n w₀ w) :
    (encodeProgram hw p).length ≤
      p.gateCount * (6 * n + 5) + p.oracleCount * (3 * n * n + 2) + 1 := by
  have hclogW : Nat.clog 2 (2 ^ (3 * n)) = 3 * n := Nat.clog_pow 2 (3 * n) (by norm_num)
  induction p with
  | nil => simp [encodeProgram, OracleProgram.gateCount, OracleProgram.oracleCount]
  | cons step rest ih =>
    cases step with
    | gate op args =>
      simp only [encodeProgram, List.length_append, List.length_cons,
        Cslib.BitString.length_finIdxBits, length_encodeWires, hclogW,
        show Nat.clog 2 5 = 3 by decide, OracleProgram.gateCount, OracleProgram.oracleCount]
      nlinarith [ih hw, show Boolean.signature.Arity op ≤ 2 by cases op <;> simp]
    | oracle args =>
      simp only [encodeProgram, List.length_append, List.length_cons,
        length_encodeWires, hclogW, OracleProgram.gateCount, OracleProgram.oracleCount]
      nlinarith [ih hw]

/-- Raw prefix-free bitstring encoding of a `PermOracleCircuit n k` (program + all `k * n` output
wire pointers). -/
private def encodeCircuitRaw {n k : ℕ} (c : PermOracleCircuit n k)
    (hw : c.totalWires ≤ 2 ^ (3 * n)) : List Bool :=
  encodeProgram hw c.program ++ encodeWires hw c.outputs

private theorem totalWires_le_two_pow_three_mul {n k s G : ℕ}
    (hn : 1 ≤ n) (hs : n ≤ s) (hknG : k * n ≤ G) (hG_le : G ≤ 2 ^ (2 * n))
    (c : PermOracleCircuit n k) (hc : c.cost s ≤ G) :
    c.totalWires ≤ 2 ^ (3 * n) := by
  have htw : c.totalWires = k * n + c.gateCount + c.oracleCount * n := c.program.totalWires_eq
  have h2G : c.totalWires ≤ 2 * G := by nlinarith [show c.gateCount + c.oracleCount * s ≤ G from hc]
  exact h2G.trans ((Nat.mul_le_mul_left 2 hG_le).trans
    ((pow_succ' 2 (2 * n)).symm.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))))

private theorem length_encodeCircuitRaw_le {n k s G : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hs : n ≤ s) (hknG : k * n ≤ G) (hG_le : G ≤ 2 ^ (2 * n))
    (c : PermOracleCircuit n k) (hc : c.cost s ≤ G) :
    (encodeCircuitRaw c (totalWires_le_two_pow_three_mul hn hs hknG hG_le c hc)).length ≤
      18 * G * n := by
  have hprog := length_encodeProgram_le (totalWires_le_two_pow_three_mul hn hs hknG hG_le c hc)
    c.program
  simp only [encodeCircuitRaw, List.length_append, length_encodeWires,
    Nat.clog_pow 2 (3 * n) (by norm_num)]
  have hcost : c.program.gateCount + c.program.oracleCount * s ≤ G := hc
  nlinarith [Nat.mul_le_mul hk hn, Nat.mul_le_mul hn hs, Nat.mul_le_mul hn hn,
    Nat.mul_le_mul_left c.program.gateCount (show 6 * n + 5 ≤ 11 * n by omega),
    Nat.mul_le_mul_left c.program.oracleCount (show 3 * n * n + 2 ≤ 11 * n * s by nlinarith)]

/-- Padded fixed-width `BitString (18 * G * n)` encoding of a `PermOracleCircuit n k`. -/
private def encodeCircuitBits {n k G : ℕ} (c : PermOracleCircuit n k)
    (hw : c.totalWires ≤ 2 ^ (3 * n)) : BitString (18 * G * n) :=
  fun i =>
    if h : i.val < (encodeCircuitRaw c hw).length then (encodeCircuitRaw c hw)[i.val] else false

private theorem ofFn_encodeCircuitBits {n k G : ℕ} (c : PermOracleCircuit n k)
    (hw : c.totalWires ≤ 2 ^ (3 * n)) (hlen : (encodeCircuitRaw c hw).length ≤ 18 * G * n) :
    List.ofFn (encodeCircuitBits (G := G) c hw) =
      encodeCircuitRaw c hw ++
        List.replicate (18 * G * n - (encodeCircuitRaw c hw).length) false := by
  refine List.ext_getElem (by simp [hlen]) fun i _ _ => ?_
  simp only [List.getElem_ofFn, encodeCircuitBits]
  split_ifs with hi
  · exact (List.getElem_append_left hi).symm
  · simp [List.getElem_append_right (Nat.le_of_not_lt hi)]

private theorem encodeCircuitBits_injective {n k G : ℕ}
    {c₁ c₂ : PermOracleCircuit n k}
    {hw₁ : c₁.totalWires ≤ 2 ^ (3 * n)} {hw₂ : c₂.totalWires ≤ 2 ^ (3 * n)}
    (hlen₁ : (encodeCircuitRaw c₁ hw₁).length ≤ 18 * G * n)
    (hlen₂ : (encodeCircuitRaw c₂ hw₂).length ≤ 18 * G * n)
    (heq : encodeCircuitBits (G := G) c₁ hw₁ = encodeCircuitBits (G := G) c₂ hw₂) :
    c₁ = c₂ := by
  have hlist := congrArg List.ofFn heq
  rw [ofFn_encodeCircuitBits c₁ hw₁ hlen₁, ofFn_encodeCircuitBits c₂ hw₂ hlen₂] at hlist
  rcases c₁ with ⟨w₁, p₁, out₁⟩
  rcases c₂ with ⟨w₂, p₂, out₂⟩
  obtain ⟨rfl, hprog_heq, htail⟩ := encodeProgram_eq_of_append hw₁ p₁ hw₂ p₂
    (by simpa only [encodeCircuitRaw, List.append_assoc] using hlist)
  obtain rfl := eq_of_heq hprog_heq
  obtain ⟨rfl, _⟩ := encodeWires_inj_of_append hw₁ htail
  rfl

/-- Transport a permutation of `Fin (2 ^ n)` along `BitString.equivFin n` to `BitString n`. -/
private def permOfFinPerm (n : ℕ) (π : Equiv.Perm (Fin (2 ^ n))) : Equiv.Perm (BitString n) :=
  ((BitString.equivFin n).trans π).trans (BitString.equivFin n).symm

/-- Compile an `OracleProgram` into a deterministic `QueryTree` on `Fin (2 ^ n)` with exact
query depth `p.oracleCount`. -/
private def OracleProgram.toQueryTree {n : ℕ} {α : Type} :
    {w₀ w : ℕ} → (p : OracleProgram n w₀ w) → (Fin w₀ → Bool) → ((Fin w → Bool) → α) →
      QueryTree (Fin (2 ^ n)) (Fin (2 ^ n)) α p.oracleCount
  | _, _, .nil, vals, finish => .ret (finish vals)
  | _, _, .cons (.gate op args) rest, vals, finish =>
      rest.toQueryTree
        (Fin.append vals (fun _ : Fin 1 => Boolean.interpretation op (vals ∘ args)))
        finish
  | _, _, .cons (.oracle args) rest, vals, finish =>
      .query (BitString.equivFin n (vals ∘ args)) fun y =>
        rest.toQueryTree (Fin.append vals ((BitString.equivFin n).symm y)) finish

private theorem OracleProgram.eval_toQueryTree {n : ℕ} {α : Type} {w₀ w : ℕ}
    (p : OracleProgram n w₀ w) (vals : Fin w₀ → Bool) (finish : (Fin w → Bool) → α)
    (π : Fin (2 ^ n) → Fin (2 ^ n)) :
    (p.toQueryTree vals finish).eval π =
      finish (p.eval (fun u => (BitString.equivFin n).symm (π (BitString.equivFin n u))) vals) := by
  induction p with
  | nil => rfl
  | cons step rest ih => cases step <;> exact ih _ finish

/-- Compile a `PermOracleCircuit n k` with `c.oracleCount ≤ Q` and a `k`-tuple
`B : Fin k ↪ Fin (2 ^ n)` into a depth-`Q` `QueryTree` returning `Fin k → Fin (2 ^ n)`. -/
private def PermOracleCircuit.toQueryTree {n k Q : ℕ} (c : PermOracleCircuit n k)
    (hcQ : c.program.oracleCount ≤ Q) (B : Fin k ↪ Fin (2 ^ n)) :
    QueryTree (Fin (2 ^ n)) (Fin (2 ^ n)) (Fin k → Fin (2 ^ n)) Q :=
  let init : BitString (k * n) :=
    BitString.blocksEquiv.symm fun j => (BitString.equivFin n).symm (B j)
  let finish : (Fin c.totalWires → Bool) → (Fin k → Fin (2 ^ n)) :=
    fun wires j => BitString.equivFin n (BitString.block (fun i => wires (c.outputs i)) j)
  (c.program.toQueryTree init finish).weaken hcQ

private theorem PermOracleCircuit.eval_toQueryTree {n k Q : ℕ} (c : PermOracleCircuit n k)
    (hcQ : c.program.oracleCount ≤ Q) (π : Equiv.Perm (Fin (2 ^ n)))
    (hc_correct : ∀ x : BitString (k * n),
      c.eval (permOfFinPerm n π) x =
        blockMap (permOfFinPerm n π : BitString n → BitString n)^[(2 ^ n).factorial - 1] k x)
    (B : Fin k ↪ Fin (2 ^ n)) (j : Fin k) :
    (c.toQueryTree hcQ B).eval π j = π.symm (B j) := by
  rw [PermOracleCircuit.toQueryTree, QueryTree.eval_weaken, OracleProgram.eval_toQueryTree]
  change BitString.equivFin n (BitString.block (c.eval (permOfFinPerm n π) _) j) = π.symm (B j)
  rw [hc_correct, perm_bitString_iterate_factorial_sub_one, block_blockMap,
    BitString.block_blocksEquiv_symm]
  simp [permOfFinPerm]

end CircuitEncodingAndCompilation

/-- **Theorem 4 (Part 3, exact zero-log-loss black-box oracle circuit lower bound)**:
For every `0 < ε < 1 / 4`, every `n` with `2^(ε * n) ≥ 32 * e / ε`, every `1 ≤ k ≤ 2^((1 - 2ε) n)`,
and every oracle gate cost `s ≥ n`, if for every permutation `π : Equiv.Perm (BitString n)` there
exists a non-uniform De Morgan + permutation-oracle circuit `c : PermOracleCircuit n k` of total
weighted cost `c.cost s ≤ G` computing `blockMap π^[(2^n)! - 1] k`, then
`G ≥ (ε / 100) * min (2^n) (√(k * s * 2^n))`. -/
theorem permOracleCircuit_batch_inversion_lower_bound {n k s G : ℕ} {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4)
    (hn_large : 32 * Real.exp 1 / ε ≤ (2 : ℝ) ^ (ε * (n : ℝ)))
    (hk_pos : 1 ≤ k) (hk_le : (k : ℝ) ≤ (2 : ℝ) ^ ((1 - 2 * ε) * (n : ℝ)))
    (hs : n ≤ s)
    (hcircuit : ∀ π : Equiv.Perm (BitString n), ∃ c : PermOracleCircuit n k,
      c.cost s ≤ G ∧
      ∀ x : BitString (k * n),
        c.eval π x = blockMap (π : BitString n → BitString n)^[(2 ^ n).factorial - 1] k x) :
    (ε / 100) * min ((2 : ℝ) ^ n) (Real.sqrt ((k : ℝ) * (s : ℝ) * (2 : ℝ) ^ n)) ≤ (G : ℝ) := by
  classical
  have hn_ge : 33 ≤ n := (large_n_bounds_of_eps hε_pos hε_lt hn_large).le_n
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  obtain ⟨cf, hcf_cost, hcf_eval⟩ := hcircuit (bitFlipPerm n)
  have hknG : k * n ≤ G := (permOracleCircuit_wires_ge_mul_of_bitFlip cf hcf_eval).trans
    ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hs) _).trans hcf_cost)
  by_cases hG_huge : 2 ^ (2 * n) < G
  · nlinarith [min_le_left ((2 : ℝ) ^ n) (Real.sqrt ((k : ℝ) * s * 2 ^ n)),
      show (0 : ℝ) < 2 ^ n by positivity,
      show (2 : ℝ) ^ n ≤ G by
        exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega : n ≤ 2 * n)).trans
          hG_huge.le]
  have hG_le : G ≤ 2 ^ (2 * n) := Nat.le_of_not_lt hG_huge
  have hQs_le_G : ((G / s : ℕ) : ℝ) * s ≤ G := by exact_mod_cast Nat.div_mul_le_self G s
  by_cases hQ_high : (ε / (32 * Real.exp 1)) * (2 : ℝ) ^ ((1 - ε) * n) < (G / s : ℕ)
  · have hsqrt : Real.sqrt ((k : ℝ) * s * 2 ^ n) ≤ s * (2 : ℝ) ^ ((1 - ε) * n) := by
      have : (0 : ℝ) < k := by exact_mod_cast hk_pos
      have : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
      real_log [hk_le]
    nlinarith [min_le_right ((2 : ℝ) ^ n) (Real.sqrt ((k : ℝ) * s * 2 ^ n)),
      mul_le_mul_of_nonneg_right hQ_high.le hs_pos.le,
      mul_le_mul (show ε / 100 ≤ ε / (32 * Real.exp 1) from
        div_le_div_of_nonneg_left hε_pos.le (by positivity) (by linarith [Real.exp_one_lt_d9]))
        hsqrt (Real.sqrt_nonneg _) (by positivity)]
  let T := {c : PermOracleCircuit n k // c.cost s ≤ G}
  let enc : T → BitString (18 * G * n) := fun ⟨c, hc⟩ =>
    encodeCircuitBits c (totalWires_le_two_pow_three_mul (by omega) hs hknG hG_le c hc)
  have henc_inj : Function.Injective enc := fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ h =>
    Subtype.ext (encodeCircuitBits_injective
      (length_encodeCircuitRaw_le (by omega) hk_pos hs hknG hG_le c₁ hc₁)
      (length_encodeCircuitRaw_le (by omega) hk_pos hs hknG hG_le c₂ hc₂) h)
  let circ (π : Equiv.Perm (Fin (2 ^ n))) : T :=
    ⟨(hcircuit (permOfFinPerm n π)).choose, (hcircuit (permOfFinPerm n π)).choose_spec.1⟩
  have : Nonempty T := ⟨circ 1⟩
  let alg (a : BitString (18 * G * n)) (B : Fin k ↪ Fin (2 ^ n)) :=
    let ⟨c, hc⟩ := Function.invFun enc a
    c.toQueryTree ((Nat.le_div_iff_mul_le (by omega)).mpr ((Nat.le_add_left _ _).trans hc)) B
  have htrade := oracle_batch_inversion_tradeoff hε_pos hε_lt hn_large hk_pos hk_le
    (le_of_not_gt hQ_high) (fun π => enc (circ π)) alg fun π B j => by
      simpa only [alg, Function.leftInverse_invFun henc_inj (circ π)] using
        (circ π).val.eval_toQueryTree _ π (hcircuit (permOfFinPerm n π)).choose_spec.2 B j
  have hS1 : ((18 * G * n : ℕ) : ℝ) + 1 ≤ (75 / 4 : ℝ) * G * n := by
    have : (2 : ℝ) ≤ (G : ℝ) * n := by exact_mod_cast (show 2 ≤ G * n by nlinarith)
    push_cast
    linarith
  rcases htrade with h1 | ⟨_, h2⟩
  · nlinarith [min_le_left ((2 : ℝ) ^ n) (Real.sqrt ((k : ℝ) * s * 2 ^ n)),
      le_of_mul_le_mul_right (by linarith : (3 * ε / 16) * 2 ^ n * n ≤ (75 / 4) * G * n) hn_pos]
  · have hmul_s := le_of_mul_le_mul_right (by
      linarith [mul_le_mul hS1 hQs_le_G (by positivity) (by positivity),
        mul_le_mul_of_nonneg_right h2 hs_pos.le] :
        ((ε ^ 2 / 8) * k * s * 2 ^ n) * n ≤ ((75 / 4 : ℝ) * G ^ 2) * n) hn_pos
    have hG_sq : ((ε / 100) * Real.sqrt ((k : ℝ) * s * 2 ^ n)) ^ 2 ≤ G ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [show (0 : ℝ) ≤ ε ^ 2 * k * s * 2 ^ n by positivity]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
      (abs_le_of_sq_le_sq' hG_sq (Nat.cast_nonneg G)).2

end Cslib.Circuits.Boolean.Iteration
