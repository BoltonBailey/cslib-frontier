/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Asymptotic
public import CslibFrontier.Crypto.Protocols.MPC.OTPrecomputation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Crypto.Protocols.MPC.EmptyCoalition
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Uniform Strict-PPT OT-Precomputation Simulator over `BitString (w n)`

This module lifts the single-instance Beaver OT-precomputation protocol `otPrecompProtocol`
(`Cslib.Crypto.Protocols.MPC`) to a `ProtocolFamily 2` (`otPrecompFamily k w`) transferring `k n`
bit strings `BitString (w n)` from one `randomOTSpec (k n) (BitString (w n))` oracle call,
matching the `BitString` word-vector convention of
`CslibFrontier/Crypto/Protocols/MPC/IKNP/Family.lean`.

## Scope

* **Simulator-only strict PPT in encoded `SimInput` length:** `isPPT_otPrecompSim` certifies
  strict-PPT executability **only for the simulator** `otPrecompSim` over `BitString (w n)` (not
  for arbitrary finite `AddGroup R` and not for honest-party protocol implementations), measured
  against the encoded `SimInput` length (not `n` alone when `k` or `w` is superpolynomial; per
  `Asymptotic.lean`, no PPT environment can emit superpolynomially long inputs from `(1^n, ())`).
* **Static semi-honest security:** `otPrecompFamily_semiHonestWithin` and
  `otPrecompFamily_semiHonestSecure` establish concrete and asymptotic **static** semi-honest
  security against all four static coalitions `I : Finset (Fin 2)` (not adaptive `[Beaver1995]`
  security).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.otPrecompPairsToWords`,
  `Cslib.Crypto.Protocols.MPC.OTPrecompSenderViewWords`,
  `Cslib.Crypto.Protocols.MPC.OTPrecompReceiverViewWords`, their encoders, and
  `Cslib.Crypto.Protocols.MPC.otPrecompSenderViewWords`,
  `Cslib.Crypto.Protocols.MPC.otPrecompReceiverViewWords`: a party's view as words.
* `Cslib.Crypto.Protocols.MPC.otPrecompFamily`: 2-party protocol family realizing
  `batchOTFunctionality (k n) (BitString (w n))` in `randomOTWorld`.
* `Cslib.Crypto.Protocols.MPC.otPrecompEncoding`: machine-level encodings of inputs, outputs,
  and views.

## Main results

* `Cslib.Crypto.Protocols.MPC.isPPT_otPrecompSim`: uniform strict-PPT certification of
  `otPrecompSim` across all four static coalitions `I : Finset (Fin 2)` and all `(k, w : ℕ → ℕ)`.
* `Cslib.Crypto.Protocols.MPC.otPrecompFamily_semiHonestWithin`: `0`-error concrete
  `ProtocolFamily.SemiHonestWithin` across all coalitions and `{setup, Resource, Within}`.
* `Cslib.Crypto.Protocols.MPC.otPrecompFamily_semiHonestSecure`: asymptotic
  `ProtocolFamily.SemiHonestSecure` across all coalitions and all `(k, w, setup)`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Protocol family and machine encodings -/

private def rotSenderPiEquiv (k : ℕ) (R : Type) :
    ((Fin k → R) × (Fin k → R)) ≃ (Fin k → Bool → R) :=
  (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => R) (fun _ => R)).symm.trans
    (Equiv.piCongrRight fun _ => (Equiv.boolArrowEquivProd R).symm)

private theorem uniform_rotSender_bind {k w : ℕ} {α : Type}
    (f : (Fin k → Bool → BitString w) → PMF α) :
    (PMF.uniformOfFintype (Fin k → Bool → BitString w)).bind f =
      (PMF.uniformOfFintype (Fin k → BitString w)).bind fun r0 =>
        (PMF.uniformOfFintype (Fin k → BitString w)).bind fun r1 =>
          f (rotSenderPiEquiv k (BitString w) (r0, r1)) := by
  have heq : (PMF.uniformOfFintype (Fin k → Bool → BitString w)).map id =
      (PMF.uniformOfFintype (Fin k → BitString w)).bind fun r0 =>
        (PMF.uniformOfFintype (Fin k → BitString w)).map fun r1 =>
          rotSenderPiEquiv k (BitString w) (r0, r1) := by
    relabel_uniform (rotSenderPiEquiv k (BitString w)).symm
    exact ((rotSenderPiEquiv k (BitString w)).apply_symm_apply _).symm
  rw [← PMF.map_id (PMF.uniformOfFintype (Fin k → Bool → BitString w)), heq]
  simp [PMF.bind_map, PMF.bind_bind, Function.comp_def]

/-- Convert a sender's `Fin k → Bool → BitString w` payload table into `(branch₀, branch₁)`
word lists. -/
@[expose] def otPrecompPairsToWords {k w : ℕ} (f : Fin k → Bool → BitString w) :
    List (List Bool) × List (List Bool) :=
  (List.ofFn fun j => List.ofFn (f j false), List.ofFn fun j => List.ofFn (f j true))

/-- `otPrecompPairsToWords` is injective. -/
theorem otPrecompPairsToWords_injective {k w : ℕ} :
    Function.Injective (otPrecompPairsToWords (k := k) (w := w)) :=
  fun _ _ h => funext fun j => funext fun bit => by
    cases bit
    · exact List.ofFn_injective (congrFun (List.ofFn_injective (congrArg Prod.fst h)) j)
    · exact List.ofFn_injective (congrFun (List.ofFn_injective (congrArg Prod.snd h)) j)

/-- **Uniform family of Beaver OT precomputation protocols** transferring `k n` strings of width
`w n` over `BitString (w n)` in one call to `randomOTSpec (k n) (BitString (w n))`. -/
noncomputable abbrev otPrecompFamily (k w : ℕ → ℕ) : ProtocolFamily 2 where
  Desc := Unit
  spec n _ := randomOTSpec (k n) (BitString (w n))
  sc n _ := otPrecompSchedule (k n) (BitString (w n))
  In n _ := (batchOTSpec (k n) (BitString (w n))).Query ()
  Coins _ _ := fun _ => Unit
  Out n _ := (batchOTSpec (k n) (BitString (w n))).Answer ()
  protocol n _ := otPrecompProtocol (k n) (BitString (w n))

/-- Words of a corrupted sender's (`0`) view in `otPrecompFamily`: its message pairs `(pairs₀,
pairs₁)`, its Random-OT pad pairs `(pads₀, pads₁)`, and the receiver's masked choice bits
`maskedChoice`. -/
@[ext] structure OTPrecompSenderViewWords where
  /-- Branch-`false` sender payload words. -/
  pairs₀ : List (List Bool)
  /-- Branch-`true` sender payload words. -/
  pairs₁ : List (List Bool)
  /-- Offline Random-OT branch-`false` pad words. -/
  pads₀ : List (List Bool)
  /-- Offline Random-OT branch-`true` pad words. -/
  pads₁ : List (List Bool)
  /-- Online masked choice bits `d = c ^^ b`. -/
  maskedChoice : List Bool

/-- Machine encoding of `OTPrecompSenderViewWords`. -/
enc_structure encOTPrecompSenderViewWords : OTPrecompSenderViewWords where
  pairs₀ : (encList encBits), pairs₁ : (encList encBits),
  pads₀ : (encList encBits), pads₁ : (encList encBits), maskedChoice : encBits

/-- Words of a corrupted receiver's (`1`) view in `otPrecompFamily`: its choice bits `choice`,
offline Random-OT choice bits `otChoice` and chosen pads `otPads`, and the sender's masked payload
lists `(masked₀, masked₁)`. -/
@[ext] structure OTPrecompReceiverViewWords where
  /-- Receiver choice bits `c`. -/
  choice : List Bool
  /-- Offline Random-OT choice bits `b`. -/
  otChoice : List Bool
  /-- Offline Random-OT chosen pad words `r_b`. -/
  otPads : List (List Bool)
  /-- Online masked branch-`false` payload words. -/
  masked₀ : List (List Bool)
  /-- Online masked branch-`true` payload words. -/
  masked₁ : List (List Bool)

/-- Machine encoding of `OTPrecompReceiverViewWords`. -/
enc_structure encOTPrecompReceiverViewWords : OTPrecompReceiverViewWords where
  choice : encBits, otChoice : encBits, otPads : (encList encBits),
  masked₀ : (encList encBits), masked₁ : (encList encBits)

/-- View-word type assignment for parties `0, 1` of `otPrecompFamily`. -/
abbrev OTPrecompViewWords : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) OTPrecompSenderViewWords
    (fun _ => OTPrecompReceiverViewWords) i

section ViewWords

variable {k w : ℕ}

/-- Word representation of party `0`'s view in `otPrecompProtocol`. -/
@[expose] def otPrecompSenderViewWords
    (view : PartyView ((batchOTSpec k (BitString w)).Query ()) (fun _ => Unit)
      (otPrecompSchedule k (BitString w)) 0) : OTPrecompSenderViewWords :=
  match view.received with
  | (rRecv, dRecv, _) =>
    match otPrecompPairsToWords view.input, otPrecompPairsToWords (rRecv 0 rfl) with
    | (m0, m1), (r0, r1) => ⟨m0, m1, r0, r1, List.ofFn (dRecv rfl)⟩

/-- Word representation of party `1`'s view in `otPrecompProtocol`. -/
@[expose] def otPrecompReceiverViewWords
    (view : PartyView ((batchOTSpec k (BitString w)).Query ()) (fun _ => Unit)
      (otPrecompSchedule k (BitString w)) 1) : OTPrecompReceiverViewWords :=
  match view.received with
  | (rRecv, _, uRecv, _) =>
    match rRecv 1 rfl, otPrecompPairsToWords (uRecv rfl) with
    | (b, rb), (u0, u1) =>
      ⟨List.ofFn view.input, List.ofFn b, List.ofFn fun j => List.ofFn (rb j), u0, u1⟩

/-- The words determine party `0`'s `PartyView`. -/
theorem otPrecompSenderViewWords_injective :
    Function.Injective (otPrecompSenderViewWords (k := k) (w := w)) := by
  rintro ⟨m, ⟨⟩, ⟨r, d, u0, ⟨⟩⟩⟩ ⟨m', ⟨⟩, ⟨r', d', u0', ⟨⟩⟩⟩ h
  obtain ⟨hm0, hm1, hr0, hr1, hd⟩ := OTPrecompSenderViewWords.mk.inj h
  refine PartyView.ext (otPrecompPairsToWords_injective (Prod.ext hm0 hm1)) rfl
    (Prod.ext (Round.received_oracle_ext fun sl hsl => ?_)
      (Prod.ext (Round.received_message_ext fun _ => List.ofFn_injective hd)
        (Prod.ext (Round.received_message_eq_of_ne Fin.zero_ne_one _ _) rfl)))
  rcases sl with ⟨_ | _ | v, hv⟩
  · exact otPrecompPairsToWords_injective (Prod.ext hr0 hr1)
  · exact absurd hsl.symm Fin.zero_ne_one
  · dsimp only [randomOTSpec] at hv
    omega

/-- The words determine party `1`'s `PartyView`. -/
theorem otPrecompReceiverViewWords_injective :
    Function.Injective (otPrecompReceiverViewWords (k := k) (w := w)) := by
  rintro ⟨c, ⟨⟩, ⟨brb, d1, u, ⟨⟩⟩⟩ ⟨c', ⟨⟩, ⟨brb', d1', u', ⟨⟩⟩⟩ h
  obtain ⟨hc, hb, hrb, hu0, hu1⟩ := OTPrecompReceiverViewWords.mk.inj h
  refine PartyView.ext (List.ofFn_injective hc) rfl
    (Prod.ext (Round.received_oracle_ext fun sl hsl => ?_)
      (Prod.ext (Round.received_message_eq_of_ne Fin.zero_ne_one.symm _ _)
        (Prod.ext (Round.received_message_ext fun _ =>
          otPrecompPairsToWords_injective (Prod.ext hu0 hu1)) rfl)))
  rcases sl with ⟨_ | _ | v, hv⟩
  · exact absurd hsl Fin.zero_ne_one
  · exact Prod.ext (List.ofFn_injective hb)
      (funext fun j => List.ofFn_injective (congrFun (List.ofFn_injective hrb) j))
  · dsimp only [randomOTSpec] at hv
    omega

end ViewWords

/-- Input word types for `otPrecompFamily`. -/
abbrev OTPrecompInputWords : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) (List (List Bool) × List (List Bool))
    (fun _ => List Bool) i

/-- Output word types for `otPrecompFamily`. -/
abbrev OTPrecompOutputWords : Fin 2 → Type :=
  fun i => Fin.cases (motive := fun _ => Type) Unit (fun _ => List (List Bool)) i

/-- Machine encoding of `otPrecompFamily k w` (`BitString (w n)` strings). -/
@[expose] noncomputable def otPrecompEncoding (k w : ℕ → ℕ) : (otPrecompFamily k w).Encoding where
  desc := encUnit
  input :=
    { Rep := OTPrecompInputWords
      enc := fun i => Fin.cases (motive := fun i => OTPrecompInputWords i ↪ List Bool)
        (encProd (encList encBits) (encList encBits)) (fun _ => encBits) i
      rep := fun n _ i =>
        Fin.cases (motive := fun i =>
            (batchOTSpec (k n) (BitString (w n))).Query () i ↪ OTPrecompInputWords i)
          ⟨otPrecompPairsToWords, otPrecompPairsToWords_injective⟩
          (fun _ => ⟨List.ofFn, List.ofFn_injective⟩) i }
  output :=
    { Rep := OTPrecompOutputWords
      enc := fun i => Fin.cases (motive := fun i => OTPrecompOutputWords i ↪ List Bool)
        encUnit (fun _ => encList encBits) i
      rep := fun n _ i =>
        Fin.cases (motive := fun i =>
            (batchOTSpec (k n) (BitString (w n))).Answer () i ↪ OTPrecompOutputWords i)
          (Function.Embedding.refl Unit)
          (fun _ => ⟨fun out => List.ofFn fun j => List.ofFn (out j), fun _ _ huv =>
            funext fun j => List.ofFn_injective (congrFun (List.ofFn_injective huv) j)⟩) i }
  view :=
    { Rep := OTPrecompViewWords
      enc := fun i => Fin.cases (motive := fun i => OTPrecompViewWords i ↪ List Bool)
        encOTPrecompSenderViewWords (fun _ => encOTPrecompReceiverViewWords) i
      rep := fun n _ i => Fin.cases (motive := fun i =>
          PartyView ((batchOTSpec (k n) (BitString (w n))).Query ()) (fun _ => Unit)
            (otPrecompSchedule (k n) (BitString (w n))) i ↪ OTPrecompViewWords i)
        ⟨otPrecompSenderViewWords, otPrecompSenderViewWords_injective⟩
        (Fin.cases (motive := fun j =>
            PartyView ((batchOTSpec (k n) (BitString (w n))).Query ()) (fun _ => Unit)
              (otPrecompSchedule (k n) (BitString (w n))) j.succ ↪
              OTPrecompViewWords j.succ)
          ⟨otPrecompReceiverViewWords, otPrecompReceiverViewWords_injective⟩
          fun z => z.elim0) i }

/-! ### Uniform strict-PPT simulator certification (`isPPT_otPrecompSim`) -/

private noncomputable def singletonWordOT {α : Type} (i : Fin 2) (encA : α ↪ List Bool)
    (a : α) : List Bool :=
  encPi encBits fun _ : ({i} : Finset (Fin 2)) => encA a

@[local fun_prop]
private theorem singletonWordOT_polyTime {α γ : Type} {enc : γ ↪ List Bool} {i : Fin 2}
    {encA : α ↪ List Bool} {f : γ → α} (hf : ComputableInPolyTime f enc encA) :
    ComputableInPolyTime (fun c => singletonWordOT i encA (f c)) enc encBits :=
  (ComputableInPolyTime.pi fun _ => hf.encoding_comp).encoding_comp

private noncomputable def univViewWordsOT (sv : OTPrecompSenderViewWords)
    (rv : OTPrecompReceiverViewWords) : List Bool :=
  encDPi (fun i : (Finset.univ : Finset (Fin 2)) =>
      Fin.cases (motive := fun j => OTPrecompViewWords j ↪ List Bool)
        encOTPrecompSenderViewWords (fun _ => encOTPrecompReceiverViewWords) i.val)
    fun i => match i with
      | ⟨⟨0, _⟩, _⟩ => sv
      | ⟨⟨1, _⟩, _⟩ => rv

@[local fun_prop]
private theorem univViewWordsOT_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {sv : γ → OTPrecompSenderViewWords} {rv : γ → OTPrecompReceiverViewWords}
    (hsv : ComputableInPolyTime sv enc encOTPrecompSenderViewWords)
    (hrv : ComputableInPolyTime rv enc encOTPrecompReceiverViewWords) :
    ComputableInPolyTime (fun x => univViewWordsOT (sv x) (rv x)) enc encBits := by
  have hdpi : ComputableInPolyTime
      (fun x (i : (Finset.univ : Finset (Fin 2))) => match i with
        | ⟨⟨0, _⟩, _⟩ => sv x
        | ⟨⟨1, _⟩, _⟩ => rv x)
      enc (encDPi fun i : (Finset.univ : Finset (Fin 2)) =>
        Fin.cases (motive := fun j => OTPrecompViewWords j ↪ List Bool)
          encOTPrecompSenderViewWords (fun _ => encOTPrecompReceiverViewWords) i.val) := by
    refine ComputableInPolyTime.dpi fun i => ?_
    rcases i with ⟨⟨_ | _ | v, hv⟩, _⟩
    · exact hsv
    · exact hrv
    · omega
  exact hdpi.encoding_comp

private def zipXorWords (a b : List (List Bool)) : List (List Bool) :=
  (a.zip b).map fun p => p.1.zipWith xor p.2

@[local fun_prop]
private theorem zipXorWords_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {a b : γ → List (List Bool)}
    (ha : ComputableInPolyTime a enc (encList encBits))
    (hb : ComputableInPolyTime b enc (encList encBits)) :
    ComputableInPolyTime (fun x => zipXorWords (a x) (b x)) enc (encList encBits) := by
  have hpair : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.zipWith xor p.2)
      (encProd encBits encBits) encBits := ComputableInPolyTime.bitsZipWith xor
  realize_ppt [zipXorWords]

private def selectWords (bit : Bool) (sel : List Bool) (a b : List (List Bool)) :
    List (List Bool) :=
  (sel.zip (a.zip b)).map fun p => if p.1 = bit then p.2.1 else p.2.2

@[local fun_prop]
private theorem selectWords_polyTime (bit : Bool) {γ : Type} {enc : γ ↪ List Bool}
    {sel : γ → List Bool} {a b : γ → List (List Bool)}
    (hsel : ComputableInPolyTime sel enc encBits)
    (ha : ComputableInPolyTime a enc (encList encBits))
    (hb : ComputableInPolyTime b enc (encList encBits)) :
    ComputableInPolyTime (fun x => selectWords bit (sel x) (a x) (b x))
      enc (encList encBits) := by
  have hcond : ComputableInPolyTime
      (fun p : Bool × (List Bool × List Bool) => if p.1 = bit then p.2.1 else p.2.2)
      (encProd encBool (encProd encBits encBits)) encBits := by
    realize_ppt
  realize_ppt [selectWords]

private def senderSimTag : ({0} : Finset (Fin 2)) := ⟨0, Finset.mem_singleton_self 0⟩
private def receiverSimTag : ({1} : Finset (Fin 2)) := ⟨1, Finset.mem_singleton_self 1⟩
private def senderUnivTag : (Finset.univ : Finset (Fin 2)) := ⟨0, Finset.mem_univ 0⟩
private def receiverUnivTag : (Finset.univ : Finset (Fin 2)) := ⟨1, Finset.mem_univ 1⟩

private theorem zipXorWords_ofFn {k w : ℕ} (u v : Fin k → BitString w) :
    zipXorWords (List.ofFn fun j => List.ofFn (u j)) (List.ofFn fun j => List.ofFn (v j)) =
      List.ofFn fun j => List.ofFn (u j + v j) := by
  refine List.ext_getElem (by simp [zipXorWords]) fun i h1 h2 => ?_
  simp only [zipXorWords, List.getElem_map, List.getElem_zip, List.getElem_ofFn,
    Cslib.BitString.ofFn_add]

private theorem selectWords_ofFn {k w : ℕ} (bit : Bool) (sel : Fin k → Bool)
    (a b : Fin k → BitString w) :
    selectWords bit (List.ofFn sel) (List.ofFn fun j => List.ofFn (a j))
        (List.ofFn fun j => List.ofFn (b j)) =
      List.ofFn fun j => List.ofFn (if sel j = bit then a j else b j) := by
  refine List.ext_getElem (by simp [selectWords]) fun i h1 h2 => ?_
  simp only [selectWords, List.getElem_map, List.getElem_zip, List.getElem_ofFn]
  split_ifs <;> rfl

private theorem eval_replicate_sampleList_of_len_eq {k w w' : ℕ} (hw : k ≠ 0 → w' = w) :
    ProbComp.eval (OracleComp.replicate k (BitString.sampleList w')) =
      (PMF.uniformOfFintype (Fin k → BitString w)).map
        fun f => List.ofFn fun j => List.ofFn (f j) := by
  by_cases hkn : k = 0
  · subst hkn
    simpa only [OracleComp.replicate_zero, List.map_ofFn, Function.comp_def] using
      ProbComp.eval_replicate_sampleList 0 w
  · rw [hw hkn]
    simpa only [List.map_ofFn, Function.comp_def] using ProbComp.eval_replicate_sampleList k w

private theorem eval_encCoalition_map (k w : ℕ → ℕ) (n : ℕ) (d : Unit) (I : Finset (Fin 2))
    (s : ProbComp ((i : I) → PartyView ((batchOTSpec (k n) (BitString (w n))).Query ())
      (fun _ => Unit) (otPrecompSchedule (k n) (BitString (w n))) i.val)) :
    ProbComp.eval ((fun v => encDPi
        (fun i : I => (otPrecompEncoding k w).view.enc i.val)
        (fun i => (otPrecompEncoding k w).view.rep n d i.val (v i))) <$>
        ((fun v i => v i) <$> s)) =
      (ProbComp.eval s).map ((otPrecompEncoding (fun _ => k n) (fun _ => w n)).view.encCoalition
        0 () I) := by
  rw [ProbComp.eval_map, ProbComp.eval_map, PMF.map_comp]
  rfl

private theorem otPrecompSim_sender_eval (k w : ℕ)
    (xs : (i : ({0} : Finset (Fin 2))) → (batchOTSpec k (BitString w)).Query () i.val)
    (ys : (i : ({0} : Finset (Fin 2))) → (batchOTSpec k (BitString w)).Answer () i.val) :
    let mW := otPrecompPairsToWords (xs senderSimTag)
    let k' := mW.1.length
    let w' := (mW.1.getD 0 []).length
    ProbComp.eval (do
        let r0 ← OracleComp.replicate k' (BitString.sampleList w')
        let r1 ← OracleComp.replicate k' (BitString.sampleList w')
        let d ← BitString.sampleList k'
        pure (singletonWordOT 0 encOTPrecompSenderViewWords ⟨mW.1, mW.2, r0, r1, d⟩)) =
      (ProbComp.eval (otPrecompSim k (BitString w) {0} xs ys)).map
        ((otPrecompEncoding (fun _ => k) (fun _ => w)).view.encCoalition 0 () {0}) := by
  have hk : (otPrecompPairsToWords (xs senderSimTag)).1.length = k := List.length_ofFn
  have hw : k ≠ 0 → ((otPrecompPairsToWords (xs senderSimTag)).1.getD 0 []).length = w :=
    fun hkn => by simp [otPrecompPairsToWords, List.getD_eq_getElem?_getD,
      Nat.pos_of_ne_zero hkn]
  simp only [hk, eval_replicate_sampleList_of_len_eq hw, BitString.eval_sampleList,
    BitString.uniformList, otPrecompSim, Finset.mem_singleton, Fin.reduceEq, ↓reduceDIte,
    ProbComp.eval_uniform, pmf_norm]
  rw [uniform_rotSender_bind]
  pmf_swap with r0 r1 ds
  rw [PartyEncoding.encCoalition_singleton]
  dsimp only [singletonWordOT, otPrecompEncoding, Function.Embedding.coeFn_mk, Fin.cases_zero]
  congr 2

private theorem isPPT_otPrecompSim_sender (k w : ℕ → ℕ) :
    SimulatorFamily.IsPPT (otPrecompEncoding k w) (P := otPrecompFamily k w)
      fun n _ => otPrecompSim (k n) (BitString (w n)) {0} := by
  let E := otPrecompEncoding k w
  have hm : ComputableInPolyTime (fun x : SimInput (otPrecompFamily k w) {0} =>
      E.input.rep x.secParam x.desc 0 (x.inputs senderSimTag))
      (encSimInput E) (encProd (encList encBits) (encList encBits)) :=
    E.input.encCoalition_apply_polyTime (encSimInput_inputs_polyTime E .id') senderSimTag
  have hprog : IsPPTOn (encSimInput E) encBits (fun x => do
      let m := E.input.rep x.secParam x.desc 0 (x.inputs senderSimTag)
      let k' := m.1.length
      let w' := (m.1.getD 0 []).length
      let r0 ← OracleComp.replicate k' (BitString.sampleList w')
      let r1 ← OracleComp.replicate k' (BitString.sampleList w')
      let d ← BitString.sampleList k'
      pure (singletonWordOT 0 encOTPrecompSenderViewWords ⟨m.1, m.2, r0, r1, d⟩)) := by
    realize_ppt
  refine isPPTOn_iff_encoded.mpr (hprog.congr fun ⟨n, d, xs, ys⟩ => ?_)
  obtain rfl := PUnit.ext d ()
  exact (otPrecompSim_sender_eval (k n) (w n) xs ys).trans
    (eval_encCoalition_map k w n () {0} _).symm

private theorem otPrecompSim_receiver_match (k w : ℕ)
    (c : Fin k → Bool) (y1 : Fin k → BitString w) (b : Fin k → Bool)
    (rb rnot : Fin k → BitString w) :
    (⟨List.ofFn c, List.ofFn b, List.ofFn fun j => List.ofFn (rb j),
      List.ofFn fun j => List.ofFn (if c j = false then y1 j + rb j else rnot j),
      List.ofFn fun j => List.ofFn (if c j = true then y1 j + rb j else rnot j)⟩ :
      OTPrecompReceiverViewWords) =
      otPrecompReceiverViewWords (otPrecompView1 c b rb
        fun j bit => if bit = c j then y1 j + rb j else rnot j) := by
  simp only [otPrecompView1, otPrecompReceiverViewWords, otPrecompPairsToWords,
    Round.receivedOracleRefl, Round.deliverMessage]
  refine OTPrecompReceiverViewWords.ext rfl rfl rfl ?_ ?_ <;>
    refine List.ext_getElem (by simp) fun j h1 _ => ?_ <;>
    · simp only [List.length_ofFn] at h1
      simp only [List.getElem_ofFn]
      by_cases hc : c ⟨j, h1⟩ <;> simp [hc]

private theorem otPrecompSim_receiver_eval (k w : ℕ)
    (xs : (i : ({1} : Finset (Fin 2))) → (batchOTSpec k (BitString w)).Query () i.val)
    (ys : (i : ({1} : Finset (Fin 2))) → (batchOTSpec k (BitString w)).Answer () i.val) :
    let cW := List.ofFn (xs receiverSimTag)
    let y1W := List.ofFn fun j => List.ofFn (ys receiverSimTag j)
    let k' := cW.length
    let w' := (y1W.getD 0 []).length
    ProbComp.eval (do
        let b ← BitString.sampleList k'
        let rb ← OracleComp.replicate k' (BitString.sampleList w')
        let rnot ← OracleComp.replicate k' (BitString.sampleList w')
        let same := zipXorWords y1W rb
        pure (singletonWordOT 1 encOTPrecompReceiverViewWords
          ⟨cW, b, rb, selectWords false cW same rnot, selectWords true cW same rnot⟩)) =
      (ProbComp.eval (otPrecompSim k (BitString w) {1} xs ys)).map
        ((otPrecompEncoding (fun _ => k) (fun _ => w)).view.encCoalition 0 () {1}) := by
  have hk : (List.ofFn (xs receiverSimTag)).length = k := List.length_ofFn
  have hw : k ≠ 0 → ((List.ofFn fun j => List.ofFn (ys receiverSimTag j)).getD 0 []).length = w :=
    fun hkn => by simp [List.getD_eq_getElem?_getD, Nat.pos_of_ne_zero hkn]
  simp only [hk, eval_replicate_sampleList_of_len_eq hw, BitString.eval_sampleList,
    BitString.uniformList, otPrecompSim, Finset.mem_singleton, Fin.reduceEq, ↓reduceDIte,
    ProbComp.eval_uniform, pmf_norm]
  pmf_swap with b rb rnot
  rw [PartyEncoding.encCoalition_singleton, zipXorWords_ofFn (ys receiverSimTag) rb,
    selectWords_ofFn false (xs receiverSimTag), selectWords_ofFn true (xs receiverSimTag)]
  dsimp only [singletonWordOT, otPrecompEncoding, Function.Embedding.coeFn_mk]
  congr 2
  funext _
  congr 1
  exact otPrecompSim_receiver_match k w (xs receiverSimTag) (ys receiverSimTag) b rb rnot

private theorem isPPT_otPrecompSim_receiver (k w : ℕ → ℕ) :
    SimulatorFamily.IsPPT (otPrecompEncoding k w) (P := otPrecompFamily k w)
      fun n _ => otPrecompSim (k n) (BitString (w n)) {1} := by
  let E := otPrecompEncoding k w
  have hc : ComputableInPolyTime (fun x : SimInput (otPrecompFamily k w) {1} =>
      E.input.rep x.secParam x.desc 1 (x.inputs receiverSimTag)) (encSimInput E) encBits :=
    E.input.encCoalition_apply_polyTime (encSimInput_inputs_polyTime E .id') receiverSimTag
  have hy : ComputableInPolyTime (fun x : SimInput (otPrecompFamily k w) {1} =>
      E.output.rep x.secParam x.desc 1 (x.outputs receiverSimTag))
      (encSimInput E) (encList encBits) :=
    E.output.encCoalition_apply_polyTime (encSimInput_outputs_polyTime E .id') receiverSimTag
  have hprog : IsPPTOn (encSimInput E) encBits (fun x => do
      let c := E.input.rep x.secParam x.desc 1 (x.inputs receiverSimTag)
      let y1 := E.output.rep x.secParam x.desc 1 (x.outputs receiverSimTag)
      let k' := c.length
      let w' := (y1.getD 0 []).length
      let b ← BitString.sampleList k'
      let rb ← OracleComp.replicate k' (BitString.sampleList w')
      let rnot ← OracleComp.replicate k' (BitString.sampleList w')
      let same := zipXorWords y1 rb
      pure (singletonWordOT 1 encOTPrecompReceiverViewWords
        ⟨c, b, rb, selectWords false c same rnot, selectWords true c same rnot⟩)) := by
    realize_ppt
  refine isPPTOn_iff_encoded.mpr (hprog.congr fun ⟨n, d, xs, ys⟩ => ?_)
  obtain rfl := PUnit.ext d ()
  exact (otPrecompSim_receiver_eval (k n) (w n) xs ys).trans
    (eval_encCoalition_map k w n () {1} _).symm

private theorem otPrecompSim_univ_match (k w : ℕ)
    (m : Fin k → Bool → BitString w) (c : Fin k → Bool)
    (r0 r1 : Fin k → BitString w) (b : Fin k → Bool)
    (i : (Finset.univ : Finset (Fin 2))) :
    (let mW := otPrecompPairsToWords m
     let r0W := List.ofFn fun j => List.ofFn (r0 j)
     let r1W := List.ofFn fun j => List.ofFn (r1 j)
     let cW := List.ofFn c
     let bW := List.ofFn b
     let dW := cW.zipWith xor bW
     (match i with
       | ⟨⟨0, _⟩, _⟩ => (⟨mW.1, mW.2, r0W, r1W, dW⟩ : OTPrecompSenderViewWords)
       | ⟨⟨1, _⟩, _⟩ => (⟨cW, bW, selectWords true bW r1W r0W,
           zipXorWords mW.1 (selectWords true dW r1W r0W),
           zipXorWords mW.2 (selectWords false dW r1W r0W)⟩ : OTPrecompReceiverViewWords))) =
      ((otPrecompEncoding (fun _ => k) (fun _ => w)).view.rep 0 () i.val
        (otPrecompViews m c (rotSenderPiEquiv k (BitString w) (r0, r1)) b i.val)) := by
  have hd : (List.ofFn c).zipWith xor (List.ofFn b) = List.ofFn (otPrecompMaskChoice c b) :=
    List.ext_getElem (by simp) fun j _ _ => by simp [otPrecompMaskChoice]
  rcases i with ⟨⟨_ | _ | v, hv⟩, _⟩
  · dsimp only
    change _ = otPrecompSenderViewWords _
    rw [hd]
    simp only [otPrecompViews, otPrecompSenderViewWords, otPrecompPairsToWords, otPrecompView0,
      rotSenderPiEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply, Round.receivedOracleRefl,
      Round.deliverMessage]
    exact OTPrecompSenderViewWords.ext rfl rfl rfl rfl rfl
  · dsimp only [otPrecompPairsToWords]
    change _ = otPrecompReceiverViewWords _
    rw [hd, selectWords_ofFn, selectWords_ofFn, selectWords_ofFn,
      zipXorWords_ofFn, zipXorWords_ofFn]
    simp only [otPrecompViews, otPrecompReceiverViewWords, otPrecompView1, otPrecompPairsToWords,
      otPrecompMaskPayload, otPrecompMaskChoice, rotSenderPiEquiv, Equiv.trans_apply,
      Equiv.piCongrRight_apply, Round.receivedOracleRefl, Round.deliverMessage]
    refine OTPrecompReceiverViewWords.ext rfl rfl ?_ ?_ ?_ <;>
      refine List.ext_getElem (by simp) fun j _ _ => by simp
  · omega

private theorem otPrecompSim_univ_eval_aux (k w : ℕ)
    (xs : (i : (Finset.univ : Finset (Fin 2))) →
      (batchOTSpec k (BitString w)).Query () i.val)
    (ys : (i : (Finset.univ : Finset (Fin 2))) →
      (batchOTSpec k (BitString w)).Answer () i.val) :
    let mW := otPrecompPairsToWords (xs senderUnivTag)
    let cW := List.ofFn (xs receiverUnivTag)
    let k' := cW.length
    let w' := (mW.1.getD 0 []).length
    ProbComp.eval (do
        let r0 ← OracleComp.replicate k' (BitString.sampleList w')
        let r1 ← OracleComp.replicate k' (BitString.sampleList w')
        let b ← BitString.sampleList k'
        let d := cW.zipWith xor b
        let sv : OTPrecompSenderViewWords := ⟨mW.1, mW.2, r0, r1, d⟩
        let rv : OTPrecompReceiverViewWords :=
          ⟨cW, b, selectWords true b r1 r0, zipXorWords mW.1 (selectWords true d r1 r0),
            zipXorWords mW.2 (selectWords false d r1 r0)⟩
        pure (univViewWordsOT sv rv)) =
      (ProbComp.eval (otPrecompSim k (BitString w) Finset.univ xs ys)).map
        ((otPrecompEncoding (fun _ => k) (fun _ => w)).view.encCoalition 0 () Finset.univ) := by
  have hk : (List.ofFn (xs receiverUnivTag)).length = k := List.length_ofFn
  have hw : k ≠ 0 → ((otPrecompPairsToWords (xs senderUnivTag)).1.getD 0 []).length = w :=
    fun hkn => by simp [otPrecompPairsToWords, List.getD_eq_getElem?_getD,
      Nat.pos_of_ne_zero hkn]
  simp only [hk, eval_replicate_sampleList_of_len_eq hw, BitString.eval_sampleList,
    BitString.uniformList, otPrecompSim, Finset.mem_univ, ↓reduceDIte, ProbComp.eval_uniform,
    pmf_norm]
  rw [uniform_rotSender_bind]
  pmf_swap with r0 r1 b
  dsimp only [univViewWordsOT, PartyEncoding.encCoalition, Function.Embedding.coeFn_mk,
    otPrecompEncoding]
  exact congrArg PMF.pure (congrArg (encDPi _) (funext (otPrecompSim_univ_match k w
    (xs senderUnivTag) (xs receiverUnivTag) r0 r1 b)))

private theorem isPPT_otPrecompSim_univ (k w : ℕ → ℕ) :
    SimulatorFamily.IsPPT (otPrecompEncoding k w) (P := otPrecompFamily k w)
      fun n _ => otPrecompSim (k n) (BitString (w n)) Finset.univ := by
  let E := otPrecompEncoding k w
  have hm : ComputableInPolyTime (fun x : SimInput (otPrecompFamily k w) Finset.univ =>
      E.input.rep x.secParam x.desc 0 (x.inputs senderUnivTag))
      (encSimInput E) (encProd (encList encBits) (encList encBits)) :=
    E.input.encCoalition_apply_polyTime (encSimInput_inputs_polyTime E .id') senderUnivTag
  have hc : ComputableInPolyTime (fun x : SimInput (otPrecompFamily k w) Finset.univ =>
      E.input.rep x.secParam x.desc 1 (x.inputs receiverUnivTag)) (encSimInput E) encBits :=
    E.input.encCoalition_apply_polyTime (encSimInput_inputs_polyTime E .id') receiverUnivTag
  have hprog : IsPPTOn (encSimInput E) encBits (fun x => do
      let m := E.input.rep x.secParam x.desc 0 (x.inputs senderUnivTag)
      let c := E.input.rep x.secParam x.desc 1 (x.inputs receiverUnivTag)
      let k' := c.length
      let w' := (m.1.getD 0 []).length
      let r0 ← OracleComp.replicate k' (BitString.sampleList w')
      let r1 ← OracleComp.replicate k' (BitString.sampleList w')
      let b ← BitString.sampleList k'
      let d := c.zipWith xor b
      let sv : OTPrecompSenderViewWords := ⟨m.1, m.2, r0, r1, d⟩
      let rv : OTPrecompReceiverViewWords :=
        ⟨c, b, selectWords true b r1 r0, zipXorWords m.1 (selectWords true d r1 r0),
          zipXorWords m.2 (selectWords false d r1 r0)⟩
      pure (univViewWordsOT sv rv)) := by
    have hzip : ComputableInPolyTime
        (fun p : List Bool × List Bool => p.1.zipWith xor p.2)
        (encProd encBits encBits) encBits := ComputableInPolyTime.bitsZipWith xor
    realize_ppt
  refine isPPTOn_iff_encoded.mpr (hprog.congr fun ⟨n, d, xs, ys⟩ => ?_)
  obtain rfl := PUnit.ext d ()
  exact (otPrecompSim_univ_eval_aux (k n) (w n) xs ys).trans
    (eval_encCoalition_map k w n () Finset.univ _).symm

/-- **Uniform strict-PPT simulator family (`otPrecompSim`)**: certifies `otPrecompSim` as uniform
strict PPT in encoded `SimInput` length across all four static coalitions `I : Finset (Fin 2)`
and all `(k, w : ℕ → ℕ)` over `BitString (w n)`. -/
theorem isPPT_otPrecompSim (k w : ℕ → ℕ) (I : Finset (Fin 2)) :
    SimulatorFamily.IsPPT (otPrecompEncoding k w) (P := otPrecompFamily k w)
      fun n _ => otPrecompSim (k n) (BitString (w n)) I := by
  by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
  · obtain rfl : I = Finset.univ := by
      ext i
      fin_cases i <;> simp [h0, h1]
    exact isPPT_otPrecompSim_univ k w
  · obtain rfl : I = {0} := by
      ext i
      fin_cases i <;> simp [h0, h1]
    exact isPPT_otPrecompSim_sender k w
  · obtain rfl : I = {1} := by
      ext i
      fin_cases i <;> simp [h0, h1]
    exact isPPT_otPrecompSim_receiver k w
  · obtain rfl : I = ∅ := by
      ext i
      fin_cases i <;> simp [h0, h1]
    refine (SimulatorFamily.isPPT_empty (otPrecompEncoding k w)).congr fun x => ?_
    simp only [SimulatorFamily.empty, otPrecompSim]
    exact congrArg PMF.pure (funext fun i => (Finset.notMem_empty _ i.property).elim)

/-- **Concrete `0`-error static `ProtocolFamily.SemiHonestWithin`** for `otPrecompFamily k w` in
`randomOTWorld` across all four coalitions `I`, arbitrary `(k, w : ℕ → ℕ)`, and arbitrary
`{setup, Resource, Within}`. -/
theorem otPrecompFamily_semiHonestWithin {Resource : Type*} (k w : ℕ → ℕ)
    (setup : ℕ → PMF Unit) (I : Finset (Fin 2))
    (Within : ℕ → Resource → Environment (otPrecompFamily k w) setup I → Prop) :
    (otPrecompFamily k w).SemiHonestWithin
      (fun n _ => randomOTWorld (k n) (BitString (w n)))
      (fun n _ => batchOTFunctionality (k n) (BitString (w n))) setup I
      (otPrecompEncoding k w) Within (fun _ _ => 0) :=
  ProtocolFamily.SemiHonestWithin.of_perfect (isPPT_otPrecompSim k w I) Within
    fun n _ x => perfectSemiHonestPrivate_otPrecomp (k n) (BitString (w n)) I x

/-- **Asymptotic static `ProtocolFamily.SemiHonestSecure`** for `otPrecompFamily k w` in
`randomOTWorld` across all four coalitions `I` and arbitrary `(k, w, setup)`. -/
theorem otPrecompFamily_semiHonestSecure (k w : ℕ → ℕ) (setup : ℕ → PMF Unit)
    (I : Finset (Fin 2)) :
    (otPrecompFamily k w).SemiHonestSecure
      (fun n _ => randomOTWorld (k n) (BitString (w n)))
      (fun n _ => batchOTFunctionality (k n) (BitString (w n))) setup I
      (otPrecompEncoding k w) :=
  ProtocolFamily.SemiHonestSecure.of_perfect (isPPT_otPrecompSim k w I)
    fun n _ x => perfectSemiHonestPrivate_otPrecomp (k n) (BitString (w n)) I x

end Cslib.Crypto.Protocols.MPC
