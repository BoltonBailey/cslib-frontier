/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.Decode
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.Leaf
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.SumTree

/-!
# The increment of a group as a digit procedure

The increment digits of a group (`DescriptorRead.incrementDigits`) are the sum of the
contributions of the numbered descriptors of the group, by the sum tree
(`Turing.CounterProgram.WithCalls.Digits.SumHyp`). Its leaf procedure decodes the descriptor whose
number is in the offset register of the tree into the field registers
(`decodeBody`), asks the contribution procedure, and clears the fields (`clearBody`), by
`Turing.CounterProgram.WithCalls.Digits.setBody`.

## Main results

* `decodedLeaf_digitProc`: the leaf answers the contribution of the descriptor of its offset.
* `DecodeIdx.getD_decoded_of_not_mem`, `DecodeIdx.desc_decoded`, `DecodeIdx.decoded_term`: the
  decoded registers keep the inputs and hold the coefficient of the term.
* `incrementDigits_digitProc`: the doubled sum tree answers the increment digits.
* `decodedOperand_digitProc`: the line chosen by the kind answers the value operand at the
  decoded registers, with the exact line on the decoded exponent and place.
* `contributionLeaf_digitProc`: the leaf answers the contribution of the descriptor of its
  global registers, with the coefficient read from the decoded registers; with
  `DecodeIdx.Pinned.desc_eq` this is the leaf of `incrementDigits_digitProc`.
* `Desc.abs_streamVal_contributionDigits_le`: the contribution digits are normalized.
* `incrementLeaves_sumHyp`: the sum tree over the contribution leaves meets `SumHyp` on the
  registers `DecodeIdx.SumBase`, whose decoding bounds hold for every descriptor number below the
  count (the offset register is written by the tree, so a bound at one descriptor would not
  survive).
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Turing.CounterProgram Turing.CounterProgram.WithCalls
open Turing.CounterProgram.WithCalls.Digits Turing.MultiTapeTM Cslib.RowCompression

attribute [-simp] List.getD_eq_getElem?_getD

namespace DecodeIdx

variable (R : DecodeIdx) {m : ℕ}

/-- The decoding keeps the registers outside the fields. -/
theorem getD_decoded_of_not_mem {g : List ℕ} {x : ℕ} (hx : x ∉ R.outputs) :
    (R.decoded m g).getD x 0 = g.getD x 0 :=
  getD_writes_of_not_mem hx

/-- The decoding keeps the descriptor. -/
theorem desc_decoded {g : List ℕ} (h : ∀ x ∈ R.inputs, x ∉ R.outputs) :
    R.desc m (R.decoded m g) = R.desc m g := by
  simp only [desc, inputs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h ⊢
  rw [R.getD_decoded_of_not_mem h.1, R.getD_decoded_of_not_mem h.2.1,
    R.getD_decoded_of_not_mem h.2.2.1]

/-- **The coefficient in the decoded registers**: the numerator, the denominator and the flag of
a negative term, for the parameters in the input registers. -/
theorem decoded_term {g : List ℕ} (hnd : R.outputs.Nodup) :
    let D := R.desc m g
    let a := g.getD R.task 0
    let d := g.getD R.slack 0
    (R.decoded m g).getD R.num 0 = D.scaleNum (g.getD R.prime 0) a d ∧
      (R.decoded m g).getD R.den 0 = D.scaleDen (g.getD R.zeta 0) (g.getD R.margin 0)
        (g.getD R.prime 0) a (g.getD R.walk 0) (g.getD R.budget 0) d ∧
      (R.decoded m g).getD R.neg 0 = if D.negativeTerm a d then 1 else 0 :=
  ⟨R.getD_decoded hnd (by simp [fieldsAt, fields]), R.getD_decoded hnd (by simp [fieldsAt, fields]),
    R.getD_decoded hnd (by simp [fieldsAt, fields])⟩

end DecodeIdx

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

/-- **The leaf of the increment sum.** If the body at `self` sets the fields of the descriptor
of the global registers around the procedure `d` (`setBody` with `decodeBody` and `clearBody`),
and `d` answers, at the decoded registers of `g`, the digits of `z g` at the descriptor of `g`,
then `self` answers them at `g`. The fields must hold zeros at the start. -/
theorem decodedLeaf_digitProc {m self st d cl pl J D b V L : ℕ} {R : DecodeIdx}
    {Ok : List ℕ → Prop} {x : List ℕ → ℕ → ℤ} {z : List ℕ → Desc m → ℕ → Dig}
    (hself : P.body self = setBody st d cl) (hst : P.body st = decodeBody m R)
    (hcl : P.body cl = clearBody R)
    (hOk : ∀ g, Ok g → g.length = L ∧ (∀ v ∈ g, v ≤ V) ∧ (∀ o ∈ R.outputs, g.getD o 0 = 0) ∧
      R.Bounded m V g)
    (hout : ∀ o ∈ R.outputs, o < L) (hpl : pl < L) (hplI : pl ∉ R.inputs)
    (hplO : pl ∉ R.outputs) (hJ : J ≤ V) (hG : L * (2 * (encNat V).length + 1) ≤ G)
    (hW : 21 * (2 * (encNat V).length + 1) ≤ W)
    (hd : DigitProc P w W G pl d (fun g' => ∃ g, Ok g ∧ g' = R.decoded m g) x J D b)
    (hxz : ∀ g, Ok g → x (R.decoded m g) = fun t => (z g (R.desc m g) t).val) :
    DigitProc P w W G pl self Ok (fun g t => (z g (R.desc m g) t).val) J D (b + 10) := by
  have h := setBody_digitProc (n := 0) hself
    (decodeBody_setGlobals hst (fun g hg => ⟨(hOk g hg).1, (hOk g hg).2.1, (hOk g hg).2.2.2⟩)
      hout hpl hplI hplO hJ hG hW)
    (clearBody_setGlobals hcl (fun g hg => ⟨(hOk g hg).1, (hOk g hg).2.1, (hOk g hg).2.2.1,
      (hOk g hg).2.2.2.2.2.2⟩) hout hpl hplO hJ hG (by omega))
    hd (fun g hg => ⟨g, hg, rfl⟩) (fun g hg => by rw [hxz g hg]; exact isSignedStream_val _)
    (by omega)
  rw [Nat.max_zero] at h
  exact h.congr fun g hg => hxz g hg

/-- **The increment digits as a digit procedure.** If the leaves of a sum tree are the
contributions of the numbered descriptors of the group `j`, its doubling procedure answers the
increment digits, with a tree of depth `u + 1` doubled `u + 1` times, for `u` the binary
logarithm of the number of descriptors. -/
theorem incrementDigits_digitProc {m : ℕ} {a : SumIdx} {pl : ℕ} {Base : List ℕ → Prop}
    {V JL D b Mw J : ℕ} (read : DescriptorRead m) (p : EstimatorParams) (τ : RowTaskData m)
    (rounds N M P' ζBits c margin : ℕ) (σ : EnvData 3) (x j y : ℕ) (ν : Fin 2)
    (h : SumHyp P w W G a pl Base (fun _ i =>
      (Desc.ofNat m N (dyadicSlack (groups M) j) i).contributionDigits read p τ rounds N M
        (dyadicSlack (groups M) j) P' ζBits c margin σ x y ν) V JL D b Mw)
    (hJ : J + 21 * ((descCount m p.walk N (dyadicSlack (groups M) j)).log2 + 1) ≤ JL) :
    let u := (descCount m p.walk N (dyadicSlack (groups M) j)).log2
    DigitProc P w W G pl a.dbl (fun g => DblOk a Base V u (u + 1) g ∧
        g.getD a.cnt 0 = descCount m p.walk N (dyadicSlack (groups M) j))
      (fun _ t => (read.incrementDigits p τ rounds N M P' ζBits c margin σ x j y ν t).val) J D
      (b + 12 + (u + 1) * sumLevelCost D + (u + 1) * sumDblCost D) :=
  h.scaledSum_digitProc (by omega)

/-! ### The contribution at the decoded registers -/

/-- The parameters of a row in the input registers of the decoding. -/
structure DecodeIdx.Pinned (R : DecodeIdx) (p : EstimatorParams) {m : ℕ} (τ : RowTaskData m)
    (N M d P' ζBits c margin : ℕ) (g : List ℕ) : Prop where
  ports : g.getD R.ports 0 = N
  slack : g.getD R.slack 0 = d
  task : g.getD R.task 0 = τ.frame.a
  prime : g.getD R.prime 0 = P'
  budget : g.getD R.budget 0 = M
  walk : g.getD R.walk 0 = p.walk
  zeta : g.getD R.zeta 0 = ζBits
  margin : g.getD R.margin 0 = margin
  unit : g.getD R.unit 0 = c

/-- At pinned registers, the descriptor of the global registers is the numbered descriptor of
the group: the form of the leaves of `incrementDigits_digitProc` for `R.idx` the offset register
of the sum tree. -/
theorem DecodeIdx.Pinned.desc_eq {R : DecodeIdx} {p : EstimatorParams} {m : ℕ}
    {τ : RowTaskData m} {N M d P' ζBits c margin : ℕ} {g : List ℕ}
    (h : R.Pinned p τ N M d P' ζBits c margin g) :
    R.desc m g = Desc.ofNat m N d (g.getD R.idx 0) := by
  rw [DecodeIdx.desc, h.ports, h.slack]

/-- The global registers after the decoding of the registers `g` with `Ok g`, where the
descriptor ends at `y` with the signal `ν`. -/
@[expose] def DecodeIdx.EndsOk (R : DecodeIdx) (m : ℕ) (Ok : List ℕ → Prop)
    (read : DescriptorRead m) (p : EstimatorParams) (τ : RowTaskData m) (rounds N M d P' : ℕ)
    (σ : EnvData 3) (x y : ℕ) (ν : Fin 2) (g' : List ℕ) : Prop :=
  (∃ g, Ok g ∧ g' = R.decoded m g) ∧
    (R.desc m g').encodedEndpoint read.basePort p τ rounds N M d P' σ read.position x = some y ∧
    ν = (R.desc m g').kind.signal

/-- **The value operand at the decoded registers.** The line chosen by the kind
(`lineDispatch_digitProc`) on the flags of the decoding, with the exact line
(`exactLine_digitProc`) on the exponent and the place of the decoding and the count `cnt` of the
base port, answers the value operand of the decoded descriptor where it ends at `y` with the
signal `ν`, if the lines `dp`, `dc` and `dr` of the product, the copy and the other kinds answer
it there. -/
theorem decodedOperand_digitProc {m self s₁ s₂ de tst u cnt dp dc dr pl J D b nc V : ℕ}
    {R : DecodeIdx} {Ok : List ℕ → Prop} (read : DescriptorRead m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P' ζBits c margin : ℕ) (σ : EnvData 3) (x y : ℕ) (ν : Fin 2)
    (hself : P.body self = rangeBody R.exact 0 s₁ de)
    (h₁ : P.body s₁ = rangeBody R.product 0 s₂ dp) (h₂ : P.body s₂ = rangeBody R.copy 0 dr dc)
    (hde : P.body de = gateBody tst u)
    (htst : P.body tst = baseTestBody cnt R.exponent)
    (hu : P.body u = unitVarBody pl R.exact R.place)
    (hnd : R.outputs.Nodup) (hio : ∀ i ∈ R.inputs, i ∉ R.outputs) (hplO : pl ∉ R.outputs)
    (hpin : ∀ g, Ok g → R.Pinned p τ N M d P' ζBits c margin g)
    (hB : ∀ g, Ok g → R.Bounded m V g)
    (hcnt : ValProc P w W G pl cnt (R.EndsOk m Ok read p τ rounds N M d P' σ x y ν)
      (fun g => read.baseCount x ((R.desc m g).left % N)) J nc)
    (hcntV : ∀ g, R.EndsOk m Ok read p τ rounds N M d P' σ x y ν g →
      read.baseCount x ((R.desc m g).left % N) ≤ V)
    (hp : DigitProc P w W G pl dp (fun g => R.EndsOk m Ok read p τ rounds N M d P' σ x y ν g ∧
      (R.desc m g).kind = .product)
      (fun g t => ((R.desc m g).portDigits read c p τ rounds N M d P' σ x t).val) J D
      (max b (nc + 1) + 4))
    (hc : DigitProc P w W G pl dc (fun g => R.EndsOk m Ok read p τ rounds N M d P' σ x y ν g ∧
      (R.desc m g).kind.isCopy)
      (fun g t => ((R.desc m g).portDigits read c p τ rounds N M d P' σ x t).val) J D
      (max b (nc + 1) + 4))
    (hr : DigitProc P w W G pl dr (fun g => R.EndsOk m Ok read p τ rounds N M d P' σ x y ν g ∧
      (R.desc m g).kind ≠ .exact ∧ (R.desc m g).kind ≠ .product ∧
      (R.desc m g).kind.isCopy = false)
      (fun g t => ((R.desc m g).portDigits read c p τ rounds N M d P' σ x t).val) J D
      (max b (nc + 1) + 4))
    (hcV : c ≤ V) (hV : 12 ≤ V) (hJ : J ≤ V)
    (hWV : 2 * (2 * (encNat V).length + 1) ≤ W) :
    DigitProc P w W G pl self (R.EndsOk m Ok read p τ rounds N M d P' σ x y ν)
      (fun g t => ((R.desc m g).portDigits read c p τ rounds N M d P' σ x t).val) J D
      (max b (nc + 1) + 4 + 12) := by
  have hplF : pl ≠ R.exact ∧ pl ≠ R.product ∧ pl ≠ R.copy ∧ pl ≠ R.exponent ∧ pl ≠ R.place := by
    simp only [DecodeIdx.outputs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hplO
    tauto
  -- the fields at the decoded registers, by the descriptor of the decoded registers
  have hfield : ∀ g', R.EndsOk m Ok read p τ rounds N M d P' σ x y ν g' →
      ∀ o v, (o, v) ∈ R.fields (R.desc m g') P' τ.frame.a M p.walk ζBits margin c d →
      g'.getD o 0 = v := by
    rintro _ ⟨⟨g, hg, rfl⟩, -⟩ o v hov
    have hp := hpin g hg
    rw [R.desc_decoded hio] at hov
    refine R.getD_decoded hnd ?_
    simpa only [DecodeIdx.fieldsAt, hp.prime, hp.task, hp.budget, hp.walk, hp.zeta, hp.margin,
      hp.unit, hp.slack] using hov
  have hvisit : ∀ g', R.EndsOk m Ok read p τ rounds N M d P' σ x y ν g' →
      ∃ v, (R.desc m g').visitPrelude p τ M d P' σ x = some v := fun g' hg' =>
    (R.desc m g').visitPrelude_of_encodedEndpoint hg'.2.1
  refine lineDispatch_digitProc (fun g => (R.desc m g).kind) hself h₁ h₂
    ⟨hplF.1, hplF.2.1, hplF.2.2.1⟩
    (fun g hg => ⟨hfield g hg R.exact _ (by simp [DecodeIdx.fields]),
      hfield g hg R.product _ (by simp [DecodeIdx.fields]),
      hfield g hg R.copy _ (by simp [DecodeIdx.fields])⟩)
    ?_ hp hc hr (fun g _ => isSignedStream_val _)
    (le_trans (by have := length_encNat_mono hV; omega) hWV)
  have he := exactLine_digitProc (P := P) (w := w) (D := D) (J := J) (c := c) (V := V)
    (Ok := fun g => R.EndsOk m Ok read p τ rounds N M d P' σ x y ν g ∧
      (R.desc m g).kind = .exact)
    (k := fun g => (R.desc m g).exponent τ.frame.a d) hde htst hu
    (fun g hg => hcnt g hg.1) ⟨hplF.1, hplF.2.2.2.1, hplF.2.2.2.2⟩
    (fun g hg => ⟨by
      rw [hfield g hg.1 R.exact (if (R.desc m g).kind = .exact then 1 else 0)
        (by simp [DecodeIdx.fields]), ite_eq_left hg.2],
      hfield g hg.1 R.exponent _ (by simp [DecodeIdx.fields]),
      hfield g hg.1 R.place _ (by simp [DecodeIdx.fields])⟩)
    (fun g hg => ⟨hcntV g hg.1, by
      obtain ⟨⟨g₀, hg₀, rfl⟩, -⟩ := hg.1
      have hb : (R.desc m g₀).exponent (g₀.getD R.task 0) (g₀.getD R.slack 0) ≤ V :=
        (hB g₀ hg₀).2.2.2 _
        (List.getElem_mem (n := 7) (by simp [DecodeIdx.fieldsAt, DecodeIdx.fields]))
      have hp := hpin g₀ hg₀
      rw [R.desc_decoded hio]
      simpa only [hp.task, hp.slack] using hb⟩) hcV hJ (by omega) hWV
  refine (he.mono (by omega)).congr fun g hg => funext fun t => ?_
  obtain ⟨v, hv⟩ := hvisit g hg.1
  rw [(R.desc m g).portDigits_of_visit hv,
    (R.desc m g).lineDigits_of_exact read c τ rounds N d P' v x hg.2]

/-- **The contribution leaf.** The leaf `self` decodes the descriptor of the global registers
around the gated term of `contributionDigits_digitProc`, whose coefficient is read from the
decoded registers: it answers the contribution digits of the descriptor of the global
registers, if the endpoint test `tst` and the value operand `a.opnd` answer at the decoded
registers. -/
theorem contributionLeaf_digitProc {m self st dd cl tst pl J J' D b B V L n : ℕ} {R : DecodeIdx}
    {a : TermIdx} {Ok : List ℕ → Prop} (read : DescriptorRead m) (p : EstimatorParams)
    (τ : RowTaskData m) (rounds N M d P' ζBits c margin : ℕ) (σ : EnvData 3) (x y : ℕ) (ν : Fin 2)
    (hself : P.body self = setBody st dd cl) (hst : P.body st = decodeBody m R)
    (hcl : P.body cl = clearBody R) (hdd : P.body dd = gateBody tst a.self)
    (hterm : P.body a.self = termBody a) (hneg : P.body a.neg = negBody a.mul)
    (hmul : P.body a.mul = prodBody pl a.cst a.opnd)
    (hcst : P.body a.cst = constVarBody pl a.num a.den)
    (ha : a.num = R.num ∧ a.den = R.den ∧ a.flag = R.neg)
    (hOk : ∀ g, Ok g → g.length = L ∧ (∀ v ∈ g, v ≤ V) ∧ (∀ o ∈ R.outputs, g.getD o 0 = 0) ∧
      R.Bounded m V g)
    (hpin : ∀ g, Ok g → R.Pinned p τ N M d P' ζBits c margin g)
    (hnd : R.outputs.Nodup) (hio : ∀ i ∈ R.inputs, i ∉ R.outputs)
    (hout : ∀ o ∈ R.outputs, o < L) (hpl : pl < L) (hplI : pl ∉ R.inputs)
    (hplO : pl ∉ R.outputs)
    (htst : TestProc P w W G pl tst (fun g' => ∃ g, Ok g ∧ g' = R.decoded m g)
      (fun g => decide ((R.desc m g).encodedEndpoint read.basePort p τ rounds N M d P' σ
        read.position x = some y ∧ ν = (R.desc m g).kind.signal)) J' n)
    (hz : DigitProc P w W G pl a.opnd (R.EndsOk m Ok read p τ rounds N M d P' σ x y ν)
      (fun g t => ((R.desc m g).portDigits read c p τ rounds N M d P' σ x t).val) J D b)
    (hzv : ∀ g, Ok g → (R.desc m g).encodedEndpoint read.basePort p τ rounds N M d P' σ
      read.position x = some y → ν = (R.desc m g).kind.signal →
      |streamVal fun t => ((R.desc m g).portDigits read c p τ rounds N M d P' σ x t).val| ≤ 1)
    (hq : ∀ g, Ok g → (R.desc m g).encodedEndpoint read.basePort p τ rounds N M d P' σ
      read.position x = some y → ν = (R.desc m g).kind.signal →
      0 < (R.desc m g).scaleDen ζBits margin P' τ.frame.a p.walk M d ∧
      (R.desc m g).scaleNum P' τ.frame.a d ≤
        (R.desc m g).scaleDen ζBits margin P' τ.frame.a p.walk M d)
    (hJV : J' ≤ V) (hGL : L * (2 * (encNat V).length + 1) ≤ G)
    (hW21 : 21 * (2 * (encNat V).length + 1) ≤ W) (hD : 8 ≤ D) (hW : 16 * (2 * B + 1) ≤ W)
    (hB : J / 4 + 24 ≤ B) (hJ : J' + 16 ≤ J) :
    DigitProc P w W G pl self Ok (fun g t => ((R.desc m g).contributionDigits read p τ rounds N M
      d P' ζBits c margin σ x y ν t).val) J' D (max (b + 16 * D + 2008) n + 4 + 10) := by
  obtain ⟨han, had, haf⟩ := ha
  have hdesc : ∀ g, (R.desc m (R.decoded m g)) = R.desc m g := fun g => R.desc_decoded hio
  have hplO' : pl ≠ a.num ∧ pl ≠ a.den ∧ pl ≠ a.flag := by
    simp only [han, had, haf, DecodeIdx.outputs, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hplO ⊢
    tauto
  have hc := contributionDigits_digitProc (P := P) (w := w) (W := W) (G := G) (B := B) (V := V)
    (Ok := fun g' => ∃ g, Ok g ∧ g' = R.decoded m g) (R.desc m) read p τ rounds N M d P' ζBits c
    margin σ x y ν hdd htst hterm hneg hmul hcst hplO'
    (hz.of_imp fun g' hg' => ⟨hg'.1, hg'.2.1, hg'.2.2⟩)
    (by rintro _ ⟨g, hg, rfl⟩; rw [hdesc]; exact hzv g hg)
    (by
      rintro _ ⟨g, hg, rfl⟩ - -
      obtain ⟨h1, h2, h3⟩ := R.decoded_term (m := m) (g := g) hnd
      have hp := hpin g hg
      rw [hdesc, han, had, haf, h1, h2, h3, hp.prime, hp.task, hp.slack, hp.zeta, hp.margin,
        hp.walk, hp.budget]
      exact ⟨rfl, rfl, rfl⟩)
    (by
      rintro _ ⟨g, hg, rfl⟩ he hs
      rw [hdesc] at he hs ⊢
      refine ⟨(hq g hg he hs).1, (hq g hg he hs).2, ?_⟩
      have hb := (hOk g hg).2.2.2.2.2.2
      have hp := hpin g hg
      have := hb (R.den, (R.desc m g).scaleDen (g.getD R.zeta 0) (g.getD R.margin 0)
        (g.getD R.prime 0) (g.getD R.task 0) (g.getD R.walk 0) (g.getD R.budget 0)
        (g.getD R.slack 0)) (by simp [DecodeIdx.fieldsAt, DecodeIdx.fields])
      simpa only [hp.prime, hp.task, hp.slack, hp.zeta, hp.margin, hp.walk, hp.budget] using this)
    (le_trans (by omega) hW21) hD hW hB hJ
  exact decodedLeaf_digitProc (z := fun _ D => D.contributionDigits read p τ rounds N M d P' ζBits
    c margin σ x y ν) hself hst hcl hOk hout hpl hplI hplO (by omega) hGL hW21 hc
    (fun g _ => by rw [hdesc])

/-! ### The sum tree over the contribution leaves -/

namespace DecodeIdx

variable {R : DecodeIdx} {m : ℕ}

/-- The bounds of the decoding depend only on the input registers. -/
theorem bounded_congr {V : ℕ} {g g' : List ℕ} (h : ∀ x ∈ R.inputs, g'.getD x 0 = g.getD x 0)
    (hb : R.Bounded m V g) : R.Bounded m V g' := by
  simp only [inputs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  simp only [Bounded, desc, fieldsAt] at hb ⊢
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  exact hb

/-- The parameters stay pinned under a write outside their registers. -/
theorem Pinned.write {p : EstimatorParams} {τ : RowTaskData m} {N M d P' ζBits c margin : ℕ}
    {g : List ℕ} (h : R.Pinned p τ N M d P' ζBits c margin g) {r : ℕ} (hr : r ∉ R.inputs.tail)
    (v : ℕ) : R.Pinned p τ N M d P' ζBits c margin (write g r v) := by
  simp only [inputs, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hr
  exact ⟨by rw [getD_write_ne (Ne.symm h1)]; exact h.ports,
    by rw [getD_write_ne (Ne.symm h2)]; exact h.slack,
    by rw [getD_write_ne (Ne.symm h3)]; exact h.task,
    by rw [getD_write_ne (Ne.symm h4)]; exact h.prime,
    by rw [getD_write_ne (Ne.symm h5)]; exact h.budget,
    by rw [getD_write_ne (Ne.symm h6)]; exact h.walk,
    by rw [getD_write_ne (Ne.symm h7)]; exact h.zeta,
    by rw [getD_write_ne (Ne.symm h8)]; exact h.margin,
    by rw [getD_write_ne (Ne.symm h9)]; exact h.unit⟩

/-- The global registers of the sum tree over the contributions of a group: `L` registers of
values at most `V`, the fields zero, the parameters of the row pinned, the decoding bounded for
every descriptor number below the count in the register `cnt`, and a property `Extra` of the
caller. -/
@[expose] def SumBase (R : DecodeIdx) (m : ℕ) (p : EstimatorParams) (τ : RowTaskData m)
    (N M d P' ζBits c margin V L cnt : ℕ) (Extra : List ℕ → Prop) (g : List ℕ) : Prop :=
  g.length = L ∧ (∀ v ∈ g, v ≤ V) ∧ (∀ o ∈ R.outputs, g.getD o 0 = 0) ∧
    R.Pinned p τ N M d P' ζBits c margin g ∧
    (∀ i < g.getD cnt 0, R.Bounded m V (write g R.idx i)) ∧ Extra g

/-- The registers of the sum tree survive a write outside the fields and the parameters, other
than the count. -/
theorem SumBase.write {p : EstimatorParams} {τ : RowTaskData m}
    {N M d P' ζBits c margin V L cnt : ℕ} {Extra : List ℕ → Prop} {g : List ℕ}
    (h : R.SumBase m p τ N M d P' ζBits c margin V L cnt Extra g) {r v : ℕ} (hrL : r < L)
    (hv : v ≤ V) (hrO : r ∉ R.outputs) (hrI : r ∉ R.inputs.tail) (hrc : r ≠ cnt)
    (hE : Extra (write g r v)) :
    R.SumBase m p τ N M d P' ζBits c margin V L cnt Extra (write g r v) := by
  obtain ⟨hL, hV, hO, hP, hB, -⟩ := h
  refine ⟨by rw [length_write, hL]; omega, forall_mem_write hV (Nat.zero_le _) hv,
    fun o ho => ?_, hP.write hrI v, fun i hi => ?_, hE⟩
  · have hor : o ≠ r := by rintro rfl; exact hrO ho
    rw [getD_write_ne hor]
    exact hO o ho
  · rw [getD_write_ne (Ne.symm hrc)] at hi
    by_cases hri : r = R.idx
    · subst hri
      rw [write_write]
      exact hB i hi
    · rw [write_comm _ hri]
      refine bounded_congr (fun x hx => ?_) (hB i hi)
      have hxr : x ≠ r := by
        rintro rfl
        simp only [inputs, List.tail_cons] at hrI
        rw [inputs, List.mem_cons] at hx
        rcases hx with hx | hx
        · exact hri hx
        · exact hrI hx
      rw [getD_write_ne hxr]

end DecodeIdx

/-- The contribution digits of a descriptor are normalized if its coefficient is at most one
and its value operand is normalized where it ends at `y` with the signal `ν`. -/
theorem Desc.abs_streamVal_contributionDigits_le {m : ℕ} (D : Desc m) (read : DescriptorRead m)
    (p : EstimatorParams) (τ : RowTaskData m) (rounds N M d P' ζBits c margin : ℕ)
    (σ : EnvData 3) (x y : ℕ) (ν : Fin 2)
    (hq : D.encodedEndpoint read.basePort p τ rounds N M d P' σ read.position x = some y →
      ν = D.kind.signal → 0 < D.scaleDen ζBits margin P' τ.frame.a p.walk M d ∧
        D.scaleNum P' τ.frame.a d ≤ D.scaleDen ζBits margin P' τ.frame.a p.walk M d)
    (hzv : D.encodedEndpoint read.basePort p τ rounds N M d P' σ read.position x = some y →
      ν = D.kind.signal →
      |streamVal fun t => (D.portDigits read c p τ rounds N M d P' σ x t).val| ≤ 1) :
    |streamVal fun t => (D.contributionDigits read p τ rounds N M d P' ζBits c margin σ x y ν
      t).val| ≤ 1 := by
  by_cases h : D.encodedEndpoint read.basePort p τ rounds N M d P' σ read.position x = some y ∧
      ν = D.kind.signal
  · have hv : NumExpr.Valid (fun _ : Unit => streamVal fun t =>
        (D.portDigits read c p τ rounds N M d P' σ x t).val) (.mul (.const _ _) (.leaf ())) :=
      ⟨⟨(hq h.1 h.2).2, (hq h.1 h.2).1⟩, hzv h.1 h.2⟩
    rw [Desc.contributionDigits, ite_eq_left h]
    unfold termExpr
    split
    · exact NumExpr.abs_streamVal_digits_le (e := .neg _) hv
    · exact NumExpr.abs_streamVal_digits_le hv
  · rw [Desc.contributionDigits, ite_eq_right h]
    simp [zeroDig, streamVal]

/-- **The sum tree over the contribution leaves.** The procedures of a sum tree whose leaf is the
contribution leaf of `contributionLeaf_digitProc`, with the descriptor number in the offset
register `a.off = R.idx`, meet `SumHyp` for the contributions of the numbered descriptors of the
group of slack `d`, on the registers `DecodeIdx.SumBase`. With `incrementDigits_digitProc` the
doubling procedure answers the increment digits. -/
theorem incrementLeaves_sumHyp {m st dd cl tst pl Jt JL D b B V L n : ℕ} {a : SumIdx}
    {R : DecodeIdx} {t : TermIdx} {Extra : List ℕ → Prop} (read : DescriptorRead m)
    (p : EstimatorParams) (τ : RowTaskData m) (rounds N M d P' ζBits c margin : ℕ)
    (σ : EnvData 3) (x y : ℕ) (ν : Fin 2)
    (hnode : P.body a.node = nodeBody a) (hclip : P.body a.clip = clipBody pl a.avg 0)
    (havg : P.body a.avg = avgBody pl a.left a.right) (hleft : P.body a.left = leftBody a)
    (hright : P.body a.right = rightBody a) (hdbl : P.body a.dbl = dblBody a)
    (hdclip : P.body a.dclip = clipBody pl a.davg 1)
    (hdavg : P.body a.davg = avgBody pl a.dwrap a.dwrap) (hdwrap : P.body a.dwrap = dwrapBody a)
    (hself : P.body a.leaf = setBody st dd cl) (hst : P.body st = decodeBody m R)
    (hcl : P.body cl = clearBody R) (hdd : P.body dd = gateBody tst t.self)
    (hterm : P.body t.self = termBody t) (hneg : P.body t.neg = negBody t.mul)
    (hmul : P.body t.mul = prodBody pl t.cst t.opnd)
    (hcst : P.body t.cst = constVarBody pl t.num t.den)
    (ht : t.num = R.num ∧ t.den = R.den ∧ t.flag = R.neg) (hidx : R.idx = a.off)
    (hpl : pl ≠ a.half ∧ pl ≠ a.cnt ∧ pl ≠ a.dk)
    (hreg : a.off ≠ a.half ∧ a.off ≠ a.cnt ∧ a.off ≠ a.dk ∧ a.half ≠ a.cnt ∧ a.half ≠ a.dk ∧
      a.cnt ≠ a.dk)
    (hhalf : a.half ∉ R.inputs ∧ a.half ∉ R.outputs ∧ a.half < L)
    (hdk : a.dk ∉ R.inputs ∧ a.dk ∉ R.outputs ∧ a.dk < L)
    (hidxT : R.idx ∉ R.inputs.tail) (hidxL : R.idx < L)
    (hE : ∀ g r v, Extra g → r = a.off ∨ r = a.half ∨ r = a.dk → v ≤ V →
      Extra (write g r v))
    (hnd : R.outputs.Nodup) (hio : ∀ i ∈ R.inputs, i ∉ R.outputs)
    (hout : ∀ o ∈ R.outputs, o < L) (hplL : pl < L) (hplI : pl ∉ R.inputs)
    (hplO : pl ∉ R.outputs)
    (htst : TestProc P w W G pl tst (fun g' => ∃ g,
        (R.SumBase m p τ N M d P' ζBits c margin V L a.cnt Extra g ∧
          g.getD a.off 0 < g.getD a.cnt 0) ∧ g' = R.decoded m g)
      (fun g => decide ((R.desc m g).encodedEndpoint read.basePort p τ rounds N M d P' σ
        read.position x = some y ∧ ν = (R.desc m g).kind.signal)) JL n)
    (hz : DigitProc P w W G pl t.opnd (R.EndsOk m (fun g =>
        R.SumBase m p τ N M d P' ζBits c margin V L a.cnt Extra g ∧
          g.getD a.off 0 < g.getD a.cnt 0) read p τ rounds N M d P' σ x y ν)
      (fun g t => ((R.desc m g).portDigits read c p τ rounds N M d P' σ x t).val) Jt D b)
    (hzv : ∀ i < descCount m p.walk N d,
      (Desc.ofNat m N d i).encodedEndpoint read.basePort p τ rounds N M d P' σ
        read.position x = some y → ν = (Desc.ofNat m N d i).kind.signal →
      |streamVal fun t => ((Desc.ofNat m N d i).portDigits read c p τ rounds N M d P' σ x
        t).val| ≤ 1)
    (hq : ∀ i < descCount m p.walk N d,
      (Desc.ofNat m N d i).encodedEndpoint read.basePort p τ rounds N M d P' σ
        read.position x = some y → ν = (Desc.ofNat m N d i).kind.signal →
      0 < (Desc.ofNat m N d i).scaleDen ζBits margin P' τ.frame.a p.walk M d ∧
      (Desc.ofNat m N d i).scaleNum P' τ.frame.a d ≤
        (Desc.ofNat m N d i).scaleDen ζBits margin P' τ.frame.a p.walk M d)
    (hcnt : ∀ g, R.SumBase m p τ N M d P' ζBits c margin V L a.cnt Extra g →
      g.getD a.cnt 0 ≤ descCount m p.walk N d)
    (hJV : JL ≤ V) (hGL : L * (2 * (encNat V).length + 1) ≤ G)
    (hW21 : 21 * (2 * (encNat V).length + 1) ≤ W) (hD : 8 ≤ D) (hW : 16 * (2 * B + 1) ≤ W)
    (hB : Jt / 4 + 24 ≤ B) (hJ : JL + 16 ≤ Jt) :
    SumHyp P w W G a pl (R.SumBase m p τ N M d P' ζBits c margin V L a.cnt Extra)
      (fun _ i => (Desc.ofNat m N d i).contributionDigits read p τ rounds N M d P' ζBits c
        margin σ x y ν) V JL D (max (b + 16 * D + 2008) n + 4 + 10) B := by
  obtain ⟨hplh, hplc, hpldk⟩ := hpl
  obtain ⟨hoh, hoc, hodk, hhc, hhdk, hcdk⟩ := hreg
  have hplo : pl ≠ a.off := fun h => hplI (by rw [h, ← hidx]; simp [DecodeIdx.inputs])
  have htail : ∀ r, r ∉ R.inputs → r ∉ R.inputs.tail := fun r hr h =>
    hr (by rw [DecodeIdx.inputs] at h ⊢; exact List.mem_cons_of_mem _ h)
  have hidxO : R.idx ∉ R.outputs := hio _ (by simp [DecodeIdx.inputs])
  have hdesc : ∀ g, R.SumBase m p τ N M d P' ζBits c margin V L a.cnt Extra g →
      R.desc m g = Desc.ofNat m N d (g.getD a.off 0) := fun g hg => by
    rw [hg.2.2.2.1.desc_eq, hidx]
  have hcnt' : ∀ g, R.SumBase m p τ N M d P' ζBits c margin V L a.cnt Extra g →
      g.getD a.off 0 < g.getD a.cnt 0 → g.getD a.off 0 < descCount m p.walk N d :=
    fun g hg hi => lt_of_lt_of_le hi (hcnt g hg)
  have hleaf := contributionLeaf_digitProc (P := P) (w := w) (W := W) (G := G) (B := B)
    (Ok := fun g => R.SumBase m p τ N M d P' ζBits c margin V L a.cnt Extra g ∧
      g.getD a.off 0 < g.getD a.cnt 0) read p τ rounds N M d P' ζBits c margin σ x y ν
    hself hst hcl hdd hterm hneg hmul hcst ht
    (fun g hg => ⟨hg.1.1, hg.1.2.1, hg.1.2.2.1, by
      have h := hg.1.2.2.2.2.1 _ hg.2
      rwa [← hidx, write_getD_self (by rw [hg.1.1]; exact hidxL)] at h⟩)
    (fun g hg => hg.1.2.2.2.1) hnd hio hout hplL hplI hplO htst hz
    (fun g hg => by rw [hdesc g hg.1]; exact hzv _ (hcnt' g hg.1 hg.2))
    (fun g hg => by rw [hdesc g hg.1]; exact hq _ (hcnt' g hg.1 hg.2))
    hJV hGL hW21 hD hW hB hJ
  have hM := add_1024_le_two_pow hB
  refine
    { node := hnode, clip := hclip, avg := havg, left := hleft, right := hright, dbl := hdbl,
      dclip := hdclip, davg := hdavg, dwrap := hdwrap
      leaf := hleaf.congr fun g hg => by rw [hdesc g hg.1]
      normal := fun g hg i hi => (Desc.ofNat m N d i).abs_streamVal_contributionDigits_le read p τ
        rounds N M d P' ζBits c margin σ x y ν (hq i (lt_of_lt_of_le hi (hcnt g hg)))
        (hzv i (lt_of_lt_of_le hi (hcnt g hg)))
      pl_off := hplo, pl_half := hplh, pl_cnt := hplc, pl_dk := hpldk, off_half := hoh,
      off_cnt := hoc, off_dk := hodk, half_cnt := hhc, half_dk := hhdk, cnt_dk := hcdk
      len := fun g hg => by
        rw [hg.1]
        exact ⟨hidx ▸ hidxL, hhalf.2.2, hdk.2.2⟩
      base_off := fun g u hg hu => by
        rw [← hidx]
        exact hg.write hidxL hu hidxO hidxT (hidx ▸ hoc) (hE g _ u hg.2.2.2.2.2 (.inl hidx) hu)
      base_half := fun g u hg hu => hg.write hhalf.2.2 hu hhalf.2.1 (htail _ hhalf.1) hhc
        (hE g _ u hg.2.2.2.2.2 (.inr (.inl rfl)) hu)
      base_dk := fun g u hg hu => hg.write hdk.2.2 hu hdk.2.1 (htail _ hdk.1) (Ne.symm hcdk)
        (hE g _ u hg.2.2.2.2.2 (.inr (.inr rfl)) hu)
      y_off := fun _ _ _ => rfl, y_half := fun _ _ _ => rfl, y_dk := fun _ _ _ => rfl
      hG := fun g hg j hj => width_le_of_le (forall_mem_write hg.2.1 (Nat.zero_le _) (by omega))
        (by rw [length_write, hg.1, max_eq_left (by omega)]; exact hGL)
      hWV := le_trans (by omega) hW21, hW := by omega, hM := by omega, hD := by omega }

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
