/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.CircuitInverters
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Primitives.Garbling.Games
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Probabilistic.Sampling
public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import CslibFrontier.Languages.Probabilistic.Oracle.Tabulate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Foundations.Data.List.GetD

/-!
# Efficient garbling schemes

The algorithms of a garbling scheme in the sense of Bellare, Hoang and Rogaway
[BellareHoangRogaway2012] are meant to be efficient. `Scheme.IsEfficient G encFn` states this for
a scheme `G` whose function descriptions are encoded by `encFn`: the length readers `f.n` and
`f.m`, the number of coins, the deterministic core `gb` of the garbling algorithm, encoding,
evaluation, decoding and the semantics `ev` are computed in polynomial time, on the security
parameter in unary and the encoded arguments.

For circuit garbling, `encConventionalCircuit` encodes a conventional circuit by `n` and `m` in
unary followed by its gates, each the binary numbers of its two argument wires and its truth table
as four bits; `encValidCircuit` restricts it to valid circuits. `encValidTopo` encodes the
topology `(n, m, q, A, B)` revealed by `phiTopo` in the same layout without the truth tables, and
`encPrvView` and `encObvView` encode the views `(F, X, d)` of a privacy adversary and `(F, X)` of an
obliviousness or authenticity adversary.

The plaintext wire values and the semantics `evalCirc` of a valid circuit are computed in
polynomial time from its word (`wires_polyTime`, `evalCirc_polyTime`), by a fold over the gates
whose state grows by one bit per gate. This is the `ev` field of `Scheme.IsEfficient` for every
scheme whose semantics is `evalCirc`.

## Main definitions

* `Cslib.Crypto.Garbling.Scheme.encGarbled`: the encoding of a garbled triple `(F, e, d)`.
* `Cslib.Crypto.Garbling.Scheme.IsEfficient`: polynomial-time algorithms.
* `Cslib.Crypto.Garbling.ConventionalCircuit.gateList`,
  `Cslib.Crypto.Garbling.encConventionalCircuit`, `Cslib.Crypto.Garbling.encValidCircuit`:
  conventional circuits as data.
* `Cslib.Crypto.Garbling.Topo.gateList`, `Cslib.Crypto.Garbling.encTopo`,
  `Cslib.Crypto.Garbling.encValidTopo`: topologies, the side information of `phiTopo`, as data.
* `Cslib.Crypto.Garbling.encPrvView`, `Cslib.Crypto.Garbling.encObvView`,
  `Cslib.Crypto.Garbling.encQuery`: the encodings of a privacy view `(F, X, d)`, of an
  obliviousness or authenticity view `(F, X)` and of a query `(f, x)`.

## Main results

* `Cslib.Crypto.Garbling.evalCirc_polyTime`: the semantics of valid circuits is computed in
  polynomial time.
* `Cslib.Crypto.Garbling.phiTopo_polyTime`: so is the side information `Φ_topo`.
* `Cslib.Crypto.Garbling.runWith_iterate_replyStepWord_tabulate`: stateful-oracle `runWith`
  equivalence between iterated word-oracle replies and `ProbOracleComp.tabulate`.

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
-/

public section

namespace Cslib.Crypto.Garbling

open Turing.MultiTapeTM

namespace Scheme

/-- The encoding of a garbled triple `(F, e, d)`: `F` and `e` framed, then `d`
(`encGarbled_apply`). -/
enc_structure encGarbled : Garbled where
  fn : encBits, encInfo : encBits, decInfo : encBits

variable {Fn : Type}

/-- A garbling scheme is **efficient** for the encoding `encFn` of its function descriptions when
its algorithms run in polynomial time: the length readers `f.n` and `f.m` on the encoded function,
the number of coins and the deterministic core `gb` of `Gb` on the parameter in unary and the
encoded function (and coins), and `En`, `Ev`, `De` and `ev` on their encoded arguments.
[BellareHoangRogaway2012], §3.1, fixes linear-time algorithms for `f.n` and `f.m`; here they are
only required to run in polynomial time. -/
structure IsEfficient (G : Scheme Fn) (encFn : Fn ↪ List Bool) : Prop where
  /-- The input length `f.n` is read from `f` in polynomial time, in unary. -/
  inLen : ComputableInPolyTime G.inLen encFn encUnary
  /-- The output length `f.m` is read from `f` in polynomial time, in unary. -/
  outLen : ComputableInPolyTime G.outLen encFn encUnary
  /-- The number of coins is polynomial-time computable in unary. -/
  coins : ComputableInPolyTime (fun (k, f) => G.coins k f) (encProd encUnary encFn) encUnary
  /-- The deterministic core of garbling is polynomial-time on `(1^k, f, r)`. -/
  gb : ComputableInPolyTime (fun (k, f, coins) => G.gb k f coins)
    (encProd encUnary (encProd encFn encBits)) encGarbled
  /-- Encoding is polynomial-time on `(e, x)`. -/
  encode : ComputableInPolyTime (fun (e, x) => G.encode e x) (encProd encBits encBits) encBits
  /-- Evaluation is polynomial-time on `(F, X)`. -/
  evalGarbled : ComputableInPolyTime (fun (F, X) => G.evalGarbled F X) (encProd encBits encBits)
    encBits
  /-- Decoding is polynomial-time on `(d, Y)`. -/
  decode : ComputableInPolyTime (fun (d, Y) => G.decode d Y) (encProd encBits encBits)
    (encSilentOption encBits)
  /-- The semantics is polynomial-time on `(f, x)`. -/
  ev : ComputableInPolyTime (fun (f, x) => G.ev f x) (encProd encFn encBits) encBits

end Scheme

namespace ConventionalCircuit

/-- The gates of a conventional circuit as data: for each gate its argument wires `A g` and `B g`
and its truth table as the four bits `G g 0 0`, `G g 0 1`, `G g 1 0`, `G g 1 1`. -/
@[expose] def gateList (f : ConventionalCircuit) : List (ℕ × ℕ × List Bool) :=
  List.ofFn fun g => (f.A g, f.B g,
    [f.G g false false, f.G g false true, f.G g true false, f.G g true true])

@[simp] theorem length_gateList (f : ConventionalCircuit) : f.gateList.length = f.q := by
  simp [gateList]

/-- A conventional circuit is determined by `n`, `m` and its gates. -/
theorem gateList_injective {f f' : ConventionalCircuit} (hn : f.n = f'.n) (hm : f.m = f'.m)
    (h : f.gateList = f'.gateList) : f = f' := by
  obtain ⟨n, m, q, A, B, G⟩ := f
  obtain ⟨n', m', q', A', B', G'⟩ := f'
  simp only at hn hm
  subst hn hm
  obtain ⟨rfl, hfun⟩ := Sigma.mk.inj_iff.mp (List.ofFn_inj'.mp h)
  have hfun := eq_of_heq hfun
  have hA : A = A' := funext fun g => congrArg Prod.fst (congrFun hfun g)
  have hB : B = B' := funext fun g => congrArg (fun p => p.2.1) (congrFun hfun g)
  have hG : G = G' := funext fun g => funext fun x => funext fun y => by
    have ht := congrArg (fun p => p.2.2) (congrFun hfun g)
    simp only [List.cons.injEq, and_true] at ht
    obtain ⟨h₀, h₁, h₂, h₃⟩ := ht
    cases x <;> cases y <;> assumption
  subst hA hB hG
  rfl

end ConventionalCircuit

/-- The data of a conventional circuit: `n` and `m` in unary, then its gates, each the binary
numbers of its two argument wires followed by its truth table as four bits. -/
abbrev encCircuitData : (ℕ × ℕ × List (ℕ × ℕ × List Bool)) ↪ List Bool :=
  encProd encUnary (encProd encUnary (encList (encProd encNat (encProd encNat encBits))))

/-- **Conventional circuits as words**: `n` and `m` in unary, then the gates in order, each the
binary numbers of its argument wires `A g` and `B g` and its truth table as four bits
(`encCircuitData` of `(n, m, gateList f)`). -/
def encConventionalCircuit : ConventionalCircuit ↪ List Bool :=
  ⟨fun f => encCircuitData (f.n, f.m, f.gateList), fun f f' h => by
    obtain ⟨hn, hrest⟩ := Prod.ext_iff.mp (encCircuitData.injective h)
    obtain ⟨hm, hg⟩ := Prod.ext_iff.mp hrest
    exact ConventionalCircuit.gateList_injective hn hm hg⟩

/-- Valid conventional circuits as words, by `encConventionalCircuit`. -/
def encValidCircuit : ValidCircuit ↪ List Bool :=
  (Function.Embedding.subtype _).trans encConventionalCircuit

/-- Specification of `encValidCircuit` in terms of `encCircuitData`. -/
theorem encValidCircuit_apply (f : ValidCircuit) :
    encValidCircuit f = encCircuitData (f.val.n, f.val.m, f.val.gateList) := by
  rfl

/-- A valid circuit's word has at least `n + q` bits: `n` in unary and at least one bit per
gate. -/
theorem n_add_q_le_length_encValidCircuit (f : ValidCircuit) :
    f.val.n + f.val.q ≤ (encValidCircuit f).length := by
  have h := length_le_length_encList (encProd encNat (encProd encNat encBits)) f.val.gateList
  simp only [ConventionalCircuit.length_gateList] at h
  enc_len [encValidCircuit_apply, encCircuitData]

/-- The data of a valid circuit is read from its word in polynomial time. -/
theorem circuitData_polyTime :
    ComputableInPolyTime (fun f : ValidCircuit => (f.val.n, f.val.m, f.val.gateList))
      encValidCircuit encCircuitData :=
  .of_eq fun _ => rfl

/-- The input count `f.val.n` of a valid circuit is computed in polynomial time from its word. -/
@[scoped fun_prop] theorem validCircuit_n_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ValidCircuit} (hf : ComputableInPolyTime f encIn encValidCircuit) :
    ComputableInPolyTime (fun x => (f x).val.n) encIn encUnary :=
  circuitData_polyTime.fst'.comp hf

/-- The output count `f.val.m` of a valid circuit is computed in polynomial time from its word. -/
@[scoped fun_prop] theorem validCircuit_m_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ValidCircuit} (hf : ComputableInPolyTime f encIn encValidCircuit) :
    ComputableInPolyTime (fun x => (f x).val.m) encIn encUnary :=
  circuitData_polyTime.snd'.fst'.comp hf

/-- The gate list `f.val.gateList` of a valid circuit is computed in polynomial time from its
word. -/
@[scoped fun_prop] theorem validCircuit_gateList_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ValidCircuit} (hf : ComputableInPolyTime f encIn encValidCircuit) :
    ComputableInPolyTime (fun x => (f x).val.gateList) encIn
      (encList (encProd encNat (encProd encNat encBits))) :=
  circuitData_polyTime.snd'.snd'.comp hf

/-- The gate count `f.val.q` of a valid circuit is computed in polynomial time from its word. -/
@[scoped fun_prop] theorem validCircuit_q_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → ValidCircuit} (hf : ComputableInPolyTime f encIn encValidCircuit) :
    ComputableInPolyTime (fun x => (f x).val.q) encIn encUnary := by
  simpa only [Function.comp_def, ConventionalCircuit.length_gateList] using
    (ComputableInPolyTime.length_list _).comp (validCircuit_gateList_polyTime hf)

/-! ### Evaluating conventional circuits -/

/-- The truth table of a gate read from its four bits, listed as in
`ConventionalCircuit.gateList`. -/
theorem getD_table (G : Bool → Bool → Bool) (x y : Bool) :
    [G false false, G false true, G true false, G true true].getD
      ((if x then 2 else 0) + (if y then 1 else 0)) false = G x y := by
  cases x <;> cases y <;> rfl

/-- One gate of the plaintext evaluation, from the gate's data. -/
private def wireStep (ws : List Bool) (gate : ℕ × ℕ × List Bool) : List Bool :=
  ws ++ [gate.2.2.getD ((if ws.getD (min (ws.length + 1) gate.1 - 1) false then 2 else 0) +
    (if ws.getD (min (ws.length + 1) gate.2.1 - 1) false then 1 else 0)) false]

private theorem wires_eq_foldl (f : ConventionalCircuit) (x : List Bool) {s : ℕ} (hs : s ≤ f.q) :
    f.wires x s = (f.gateList.take s).foldl wireStep
      (x.take f.n ++ List.replicate (f.n - x.length) false) := by
  induction s with
  | zero => simp [ConventionalCircuit.wires]
  | succ s ih =>
    have hsq : s < f.q := hs
    rw [List.take_add_one, List.foldl_append, ← ih hsq.le, ConventionalCircuit.wires,
      dite_eq_left hsq]
    have hget : f.gateList[s]? = some (f.A ⟨s, hsq⟩, f.B ⟨s, hsq⟩,
        [f.G ⟨s, hsq⟩ false false, f.G ⟨s, hsq⟩ false true, f.G ⟨s, hsq⟩ true false,
          f.G ⟨s, hsq⟩ true true]) := by
      simp [ConventionalCircuit.gateList, hsq]
    rw [hget]
    simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, wireStep,
      List.getD_min_length_succ_sub_one,
      getD_table, ConventionalCircuit.wireVal, ← List.getD_eq_getElem?_getD]

/-- **The plaintext wire values** `f.wires x f.q` of a valid circuit on an input, the `n` input
bits followed by the `q` gate values, are computed in polynomial time. -/
theorem wires_polyTime :
    ComputableInPolyTime (fun (f, x) => f.val.wires x f.val.q) (encProd encValidCircuit encBits)
      encBits := by
  have heq : (fun (f, x) => f.val.wires x f.val.q) = fun p : ValidCircuit × List Bool =>
      p.1.val.gateList.foldl wireStep (p.2.take p.1.val.n ++
        List.replicate (p.1.val.n - p.2.length) false) := by
    funext ⟨f, x⟩
    simp only [wires_eq_foldl _ _ le_rfl,
      List.take_of_length_le (show f.val.gateList.length ≤ f.val.q by simp)]
  rw [heq]
  refine ComputableInPolyTime.foldl_of_bounded_growth
    (encL := encList (encProd encNat (encProd encNat encBits)))
    (encA := encProd encNat (encProd encNat encBits)) (growth := 1)
    (by polytime) (by polytime) (by polytime [wireStep]) fun _ _ => by simp [wireStep]

/-- **The semantics** `evalCirc` of a valid circuit on an input, the semantics `ev` of the
garbling schemes over conventional circuits, is computed in polynomial time. -/
theorem evalCirc_polyTime :
    ComputableInPolyTime (fun (f, x) => f.val.evalCirc x) (encProd encValidCircuit encBits)
      encBits := by
  have := wires_polyTime
  polytime [ConventionalCircuit.evalCirc]

namespace Topo

/-- The gates of a topology as data: for each gate its argument wires `A g` and `B g`. -/
@[expose] def gateList (t : Topo) : List (ℕ × ℕ) := List.ofFn fun g => (t.A g, t.B g)

@[simp] theorem length_gateList (t : Topo) : t.gateList.length = t.q := by
  simp [gateList]

/-- A topology is determined by `n`, `m` and its gates. -/
theorem gateList_injective {t t' : Topo} (hn : t.n = t'.n) (hm : t.m = t'.m)
    (h : t.gateList = t'.gateList) : t = t' := by
  obtain ⟨n, m, q, A, B⟩ := t
  obtain ⟨n', m', q', A', B'⟩ := t'
  simp only at hn hm
  subst hn hm
  obtain ⟨rfl, hfun⟩ := Sigma.mk.inj_iff.mp (List.ofFn_inj'.mp h)
  have hfun := eq_of_heq hfun
  have hA : A = A' := funext fun g => congrArg Prod.fst (congrFun hfun g)
  have hB : B = B' := funext fun g => congrArg Prod.snd (congrFun hfun g)
  subst hA hB
  rfl

end Topo

/-- The data of a topology: `n` and `m` in unary, then each gate's argument wires in binary. -/
abbrev encTopoData : (ℕ × ℕ × List (ℕ × ℕ)) ↪ List Bool :=
  encProd encUnary (encProd encUnary (encList (encProd encNat encNat)))

/-- **Topologies as words**: `n` and `m` in unary, then the gates in order, each the binary numbers
of its argument wires `A g` and `B g` (`encTopoData` of `(n, m, gateList t)`). This is the layout
of `encConventionalCircuit` without the truth tables. -/
def encTopo : Topo ↪ List Bool :=
  ⟨fun t => encTopoData (t.n, t.m, t.gateList), fun t t' h => by
    obtain ⟨hn, hrest⟩ := Prod.ext_iff.mp (encTopoData.injective h)
    obtain ⟨hm, hg⟩ := Prod.ext_iff.mp hrest
    exact Topo.gateList_injective hn hm hg⟩

/-- Valid topologies, the side information of `phiTopo`, as words by `encTopo`. -/
def encValidTopo : ValidTopo ↪ List Bool :=
  (Function.Embedding.subtype _).trans encTopo

/-- Specification of `encValidTopo` in terms of `encTopoData`. -/
theorem encValidTopo_apply (t : ValidTopo) :
    encValidTopo t = encTopoData (t.val.n, t.val.m, t.val.gateList) := by
  rfl

/-- The data of a valid topology is read from its word in polynomial time. -/
theorem topoData_polyTime :
    ComputableInPolyTime (fun t : ValidTopo => (t.val.n, t.val.m, t.val.gateList)) encValidTopo
      encTopoData :=
  .of_eq fun _ => rfl

/-- The input count `t.val.n` of a valid topology is computed in polynomial time from its word. -/
@[scoped fun_prop] theorem validTopo_n_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {t : γ → ValidTopo} (ht : ComputableInPolyTime t encIn encValidTopo) :
    ComputableInPolyTime (fun x => (t x).val.n) encIn encUnary :=
  topoData_polyTime.fst'.comp ht

/-- The output count `t.val.m` of a valid topology is computed in polynomial time from its word. -/
@[scoped fun_prop] theorem validTopo_m_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {t : γ → ValidTopo} (ht : ComputableInPolyTime t encIn encValidTopo) :
    ComputableInPolyTime (fun x => (t x).val.m) encIn encUnary :=
  topoData_polyTime.snd'.fst'.comp ht

/-- The gate list `t.val.gateList` of a valid topology is computed in polynomial time from its
word. -/
@[scoped fun_prop] theorem validTopo_gateList_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {t : γ → ValidTopo} (ht : ComputableInPolyTime t encIn encValidTopo) :
    ComputableInPolyTime (fun x => (t x).val.gateList) encIn (encList (encProd encNat encNat)) :=
  topoData_polyTime.snd'.snd'.comp ht

/-- The gate count `t.val.q` of a valid topology is computed in polynomial time from its word. -/
@[scoped fun_prop] theorem validTopo_q_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {t : γ → ValidTopo} (ht : ComputableInPolyTime t encIn encValidTopo) :
    ComputableInPolyTime (fun x => (t x).val.q) encIn encUnary := by
  simpa only [Function.comp_def, Topo.length_gateList] using
    (ComputableInPolyTime.length_list _).comp (validTopo_gateList_polyTime ht)

/-- The topology `Φ_topo(f)` of a valid circuit is computed in polynomial time from its word: drop
the truth table of each gate. -/
theorem phiTopo_polyTime : ComputableInPolyTime phiTopo.phi encValidCircuit encValidTopo := by
  refine (by polytime : ComputableInPolyTime (fun f : ValidCircuit =>
      (f.val.n, f.val.m, f.val.gateList.map fun t => (t.1, t.2.1))) encValidCircuit
      encTopoData).of_enc_eq fun f => ?_
  simp only [encValidTopo_apply, Topo.gateList, ConventionalCircuit.gateList, List.map_ofFn]
  rfl

/-- The encoding of a privacy view `(F, X, d)`: `F` and `X` framed, then `d`. -/
enc_structure encPrvView : PrvView where
  fn : encBits, input : encBits, decInfo : encBits

/-- The encoding of an obliviousness or authenticity view `(F, X)`: `F` framed, then `X`. -/
enc_structure encObvView : ObvView where
  fn : encBits, input : encBits

/-- The encoding of a query `(f, x)`: `f` by `encFn`, framed, then `x`. -/
enc_structure encQuery (Fn : Type) (encFn : Fn ↪ List Bool) : Query Fn where
  fn : encFn, input : encBits

/-- Library construction (no cited definition): the state after a `prv.sim` adversary's choice
stage: `((1^k, aux), (query, state))`. -/
abbrev encPrvChosen {Fn σ : Type} (encFn : Fn ↪ List Bool) (encσ : σ ↪ List Bool) :
    ((ℕ × List Bool) × (Query Fn × σ)) ↪ List Bool :=
  encProd (encProd encUnary encBits) (encProd (encQuery Fn encFn) encσ)

/-- Library infrastructure (no cited result): a uniform strict PPT `prv.sim` adversary chooses
functions whose words have length polynomial in the security parameter `k`. -/
theorem exists_length_fn_le_of_isPPT {Fn σ : Type} {encFn : Fn ↪ List Bool}
    {encσ : σ ↪ List Bool} {B : ℕ → PrvSimAdversary Fn σ}
    (hB : TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encPrvView) encBool encσ B) :
    ∃ c d : ℕ, ∀ k query state, (query, state) ∈ (ProbComp.eval ((B k).choose ())).support →
      (encFn query.fn).length ≤ c * (4 * (k + 1)) ^ d := by
  obtain ⟨c, d, hlen⟩ := hB.choose.length_le
  refine ⟨c, d, fun k query state hmem => ?_⟩
  have h₁ := hlen (k, ()) (query, state) hmem
  have h₂ : (encProd encUnary encUnit (k, ())).length + 1 ≤ 4 * (k + 1) := by
    enc_len [encUnit_apply]
  have h₃ : (encFn query.fn).length ≤
      (encProd (encQuery Fn encFn) encσ (query, state)).length := by
    enc_len [encQuery_apply]
  exact h₃.trans (h₁.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left h₂ d)))

/-- Library infrastructure (no cited result): uniform strict PPT combinator for a two-stage
`prv.sim` reduction that runs `B.choose ()`, branches on a polynomial-time guard `guard`, delegates
to `cont` when `guard` holds, and runs `B.guess` on `⊥` otherwise. -/
theorem isOraclePPT_prvSimReduction_of_guard
    {Fn σ : Type} {encFn : Fn ↪ List Bool} {encσ : σ ↪ List Bool}
    {B : ℕ → PrvSimAdversary Fn σ}
    (hB : TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encPrvView) encBool encσ B)
    (guard : ℕ → Query Fn → Prop) [∀ k q, Decidable (guard k q)]
    (hguard : ComputableInPolyTime (fun p : (ℕ × List Bool) × (Query Fn × σ) =>
      decide (guard p.1.1 p.2.1)) (encPrvChosen encFn encσ) encBool)
    (cont : ℕ → Query Fn → σ → Probability.FunctionOracleComp Unit Bool)
    (hcont : Probability.IsOraclePPTOn (encPrvChosen encFn encσ) encBool
      (fun p => cont p.1.1 p.2.1 p.2.2)) :
    Probability.IsOraclePPT encBool (fun k _ => do
      let (query, state) ← ProbOracleComp.sample ((B k).choose ())
      if guard k query then cont k query state
      else ProbOracleComp.sample ((B k).guess state none)) := by
  have := hB.choose
  have := hB.guess
  realize_ppt

/-- Library infrastructure (no cited result): uniform strict PPT combinator for a two-stage
`prv.sim` reduction that checks `query.input.length = n query.fn ∧ mult * q query.fn ≤ 2 ^ k`,
samples `coinLen k query.fn` uniform coin bits and delegates to `cont`, or runs `B.guess` on `⊥`.
-/
theorem isOraclePPT_prvSimReduction_of_bounded
    {Fn σ : Type} {encFn : Fn ↪ List Bool} {encσ : σ ↪ List Bool}
    {B : ℕ → PrvSimAdversary Fn σ}
    (hB : TwoStage.IsPPT encUnit (encQuery Fn encFn) (encSilentOption encPrvView) encBool encσ B)
    {n q : Fn → ℕ} (mult : ℕ) {coinLen : ℕ × Fn → ℕ}
    (hn : ComputableInPolyTime n encFn encUnary)
    (hq : ComputableInPolyTime q encFn encUnary)
    (hlen : ComputableInPolyTime coinLen (encProd encUnary encFn) encUnary)
    (cont : ℕ → Query Fn → σ → List Bool → Probability.FunctionOracleComp Unit Bool)
    (hcont : Probability.IsOraclePPTOn (encProd (encPrvChosen encFn encσ) encBits) encBool
      (fun p => cont p.1.1.1 p.1.2.1 p.1.2.2 p.2)) :
    Probability.IsOraclePPT encBool (fun k _ => do
      let (query, state) ← ProbOracleComp.sample ((B k).choose ())
      if query.input.length = n query.fn ∧ mult * q query.fn ≤ 2 ^ k then do
        let coins ← ProbOracleComp.sample (BitString.sampleList (coinLen (k, query.fn)))
        cont k query state coins
      else ProbOracleComp.sample ((B k).guess state none)) := by
  have := hB.choose
  have := hB.guess
  realize_ppt

/-- Library construction (no cited definition): one function-oracle step querying `req` and
appending the reply truncated to `len` bits. -/
@[expose] noncomputable def replyStepWord (len : ℕ) (req : List Bool) (rs : List (List Bool)) :
    Probability.FunctionOracleComp Unit (List (List Bool)) :=
  (fun reply => rs ++ [reply]) <$> (List.take len <$> ProbOracleComp.query
    (spec := fun _ : Unit × List Bool => List Bool) ((), req))

/-- Library infrastructure (no cited result): one `replyStepWord` step is uniform strict oracle
PPT whenever the request and length bound are computed in polynomial time. -/
theorem isOraclePPTOn_replyStepWord {γ : Type} {encIn : γ ↪ List Bool}
    {len : γ → ℕ} {req : γ × List (List Bool) → List Bool}
    (hlen : ComputableInPolyTime len encIn encUnary)
    (hreq : ComputableInPolyTime req (encProd encIn (encList encBits)) encBits) :
    Probability.IsOraclePPTOn (encProd encIn (encList encBits)) (encList encBits)
      (fun p : γ × List (List Bool) => replyStepWord (len p.1) (req p) p.2) := by
  realize_ppt [replyStepWord]

/-- Library infrastructure (no cited result): a `replyStepWord len` step increases the encoded
reply-list length by at most `2 * len + 2`. -/
theorem length_le_of_mem_support_replyStepWord {len : ℕ} {req : List Bool}
    {rs next : List (List Bool)}
    (hnext : next ∈ OracleComp.support (replyStepWord len req rs)) :
    (encList encBits next).length ≤ (encList encBits rs).length + (2 * len + 2) := by
  supp_cases hnext [replyStepWord]
  enc_len [length_encList, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.length_take]

/-- Library infrastructure (no cited result): iterating `replyStepWord len (req ·.length)` from
`[]` for `c` steps against a pure-answering function oracle collects `(List.range c).map` of the
replies truncated to `len` bits. -/
theorem run_iterate_replyStepWord (len c : ℕ) (req : ℕ → List Bool)
    (O : Unit × List Bool → ProbComp (List Bool)) (ans : ℕ → List Bool)
    (hO : ∀ idx < c, O ((), req idx) = pure (ans idx)) :
    ProbOracleComp.run
        (OracleComp.iterate c (fun rs => replyStepWord len (req rs.length) rs) []) O =
      pure ((List.range c).map fun idx => (ans idx).take len) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [OracleComp.iterate_succ, ProbOracleComp.run_bind, ih fun idx h => hO idx (by omega),
      pure_bind]
    simp [replyStepWord, ProbOracleComp.run_map, ProbOracleComp.run_query,
      hO c (Nat.lt_succ_self c), List.range_succ]

/-- Library infrastructure (no cited result): iterating `replyStepWord` from `[]` for a
polynomial-time unary count `count` is uniform strict oracle PPT whenever the reply cap `len` and
request function `req` are computed in polynomial time. -/
theorem isOraclePPTOn_iterate_replyStepWord {γ : Type} {encIn : γ ↪ List Bool}
    {count len : γ → ℕ} {req : γ × List (List Bool) → List Bool}
    (hcount : ComputableInPolyTime count encIn encUnary)
    (hlen : ComputableInPolyTime len encIn encUnary)
    (hreq : ComputableInPolyTime req (encProd encIn (encList encBits)) encBits) :
    Probability.IsOraclePPTOn encIn (encList encBits)
      (fun p : γ => OracleComp.iterate (count p)
        (fun rs => replyStepWord (len p) (req (p, rs)) rs) []) :=
  Probability.IsOraclePPTOn.iterateWith_of_bounded_growth (Operation := Unit)
    (stateEncoding := encList encBits) hcount (by polytime)
    (isOraclePPTOn_replyStepWord hlen hreq)
    ((by polytime : ComputableInPolyTime (fun p => 2 * len p + 2) encIn encUnary)
      |>.polyBounded_length.mono fun _ => by simp)
    (fun _ _ _ => length_le_of_mem_support_replyStepWord)

private theorem prefix_of_mem_support_runWith_iterate_replyStepWord {State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (len : ℕ) (req : ℕ → List Bool) :
    ∀ (m : ℕ) (acc : List (List Bool)) (s : State) {rs : List (List Bool)} {s' : State},
      (rs, s') ∈ (ProbOracleComp.runWith oracle
          (OracleComp.iterate m (fun rs => replyStepWord len (req rs.length) rs) acc) s).support →
        acc <+: rs
  | 0, acc, s, rs, s', h => by
    supp_cases h [OracleComp.iterate_zero, ProbOracleComp.runWith_pure]
    exact List.prefix_refl _
  | m + 1, acc, s, rs, s', h => by
    rw [OracleComp.iterate_succ_bind, ProbOracleComp.runWith_bind] at h
    supp_cases h [replyStepWord, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query] with ⟨⟨w, s₁⟩, hw, hrest⟩
    obtain ⟨⟨raw, s₀⟩, _, hpair⟩ := hw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact (List.prefix_append _ _).trans
      (prefix_of_mem_support_runWith_iterate_replyStepWord oracle len req m _ s₀ hrest)

/-- Library infrastructure (no cited result): against any stateful function oracle, iterating
`replyStepWord len (req ·.length)` for `ps.length` steps and looking up each `x ∈ ps` at
`acc.length + ps.idxOf x` has the exact `runWith` distribution of `ProbOracleComp.tabulate q ps`
whenever `decode` ignores bits past `len` and each word request matches `encode (q ps[idx])`
(on duplicate entries in `ps`, both `List.idxOf` and `ProbOracleComp.tabulate` read the first
occurrence). -/
theorem runWith_iterate_replyStepWord_tabulate {P Q R State : Type} [DecidableEq P] [Zero R]
    (len : ℕ) (encode : Q → Unit × List Bool) (decode : List Bool → R)
    (hdec : ∀ w, decode (w.take len) = decode w)
    (oracle : Unit × List Bool → StateT State PMF (List Bool))
    (req : ℕ → List Bool) (q : P → Q) (ps : List P) :
    ∀ (acc : List (List Bool)) (s : State),
      (∀ (idx : ℕ) (hidx : idx < ps.length), ((), req (acc.length + idx)) = encode (q ps[idx])) →
      (ProbOracleComp.runWith oracle
          (OracleComp.iterate ps.length
            (fun rs => replyStepWord len (req rs.length) rs) acc) s).map
          (fun p => (fun x => if x ∈ ps then
              decode (p.1.getD (acc.length + ps.idxOf x) []) else 0, p.2)) =
        ProbOracleComp.runWith
          (fun x s' => (oracle (encode x) s').map fun p => (decode p.1, p.2))
          (ProbOracleComp.tabulate q ps) s := by
  induction ps with
  | nil =>
    intro acc s _
    simp only [List.length_nil, OracleComp.iterate_zero, ProbOracleComp.tabulate,
      ProbOracleComp.runWith_pure, PMF.pure_map, List.not_mem_nil, ↓reduceIte]
    rfl
  | cons p ps ih =>
    intro acc s hreq
    have hreq0 : ((), req acc.length) = encode (q p) := by
      have h0 := hreq 0 (by simp)
      simpa only [Nat.add_zero, List.getElem_cons_zero] using h0
    rw [List.length_cons, OracleComp.iterate_succ_bind, ProbOracleComp.runWith_bind, PMF.map_bind]
    simp only [replyStepWord, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      hreq0, PMF.bind_map, ProbOracleComp.tabulate, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_pure]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨w, s₁⟩ _ => ?_
    dsimp only [Function.comp_def, Prod.map_apply, id_eq]
    have hih := ih (acc ++ [w.take len]) s₁ fun idx hidx => by
      have h1 := hreq (idx + 1) (Nat.succ_lt_succ hidx)
      simpa only [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 idx,
        List.getElem_cons_succ] using h1
    rw [← hih, PMF.bind_map, PMF.map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨rs, s₂⟩ hrs => ?_
    have hpref : acc ++ [w.take len] <+: rs :=
      prefix_of_mem_support_runWith_iterate_replyStepWord oracle len req ps.length _ s₁ hrs
    have hget : rs.getD acc.length [] = w.take len := by
      obtain ⟨t, rfl⟩ := hpref
      simp [List.getD_eq_getElem?_getD]
    dsimp only [Function.comp_def]
    congr 1
    refine Prod.ext (funext fun x => ?_) rfl
    by_cases hxp : x = p
    · subst hxp
      simp only [Function.update_self, List.mem_cons_self, ↓reduceIte, List.idxOf_cons_self,
        Nat.add_zero, hget, hdec]
    · simp only [Function.update_of_ne hxp, List.mem_cons, hxp, false_or,
        List.idxOf_cons_ne _ (Ne.symm hxp), List.length_append, List.length_singleton]
      split_ifs
      · congr 2
        omega
      · rfl

end Cslib.Crypto.Garbling
