<a id="corettidodisguosteinberger2018"></a>
## corettidodisguosteinberger2018

Sandro Coretti, Yevgeniy Dodis, Siyao Guo, and John P. Steinberger.
"Random Oracles and Non-Uniformity."
*Advances in Cryptology – EUROCRYPT 2018*, Lecture Notes in Computer Science, Springer, 2018 (bibliography key `CorettiDodisGuoSteinberger2018`).
Author full version PDF: https://cs.nyu.edu/~dodis/ps/presampling.pdf (45 pages; printed page equals PDF page minus 1 after the unnumbered title page).
Checked firsthand on 2026-12-23 UTC against the author full version PDF `presampling.pdf` (SHA-256 `4278c6c2d7ca631eecd21bdef550bd7203cb37d7f0d9df2098c8fc26939f66e3`): Section 2.1 Definition 1 and Lemma 1 (printed p. 10 / PDF p. 11), Claims 2 and 3 (printed pp. 11–12 / PDF pp. 12–13), Claim 4 (printed pp. 12–13 / PDF pp. 13–14), Section 2.2.1 Definition 2 (printed pp. 13–14 / PDF pp. 14–15) and Definition 3 (printed p. 14 / PDF p. 15), Section 2.2.2 Theorem 5 (printed p. 15 / PDF p. 16), Section 2.2.3 Theorem 6 (printed pp. 15–16 / PDF pp. 16–17), Section 3.1 Theorem 7 (printed pp. 17–18 / PDF pp. 18–19), and Appendix A Claims 25 and 26 (printed p. 40 / PDF p. 41; Claim 2 proof finishes printed p. 41 / PDF p. 42).
Cited in [AIROM/Core.lean](../../CslibFrontier/Crypto/Models/AIROM/Core.lean), [AIROM.lean](../../CslibFrontier/Crypto/Models/AIROM.lean), and [CryptoModels.lean](../../CslibFrontierResults/Entries/CryptoModels.lean) for the dense decomposition, bit-fixing presampling reductions (information-theoretic query-bounded case with reparameterized density `δ_Lean = δ_CDGS * log₂ |R|` and `slack = log₂(1/γ) > 0`), and random-oracle one-way-function inversion bounds.

<a id="maurer2012"></a>
## maurer2012

Ueli Maurer.
"Constructive Cryptography – A New Paradigm for Security Definitions and Proofs."
*Theory of Security and Applications (TOSCA 2011)*, Lecture Notes in Computer Science 6993, pp. 33–56, Springer, 2012 (bibliography key `Maurer2012`). https://doi.org/10.1007/978-3-642-27375-9_3 ; author PDF https://crypto.ethz.ch/publications/files/Maurer11.pdf (24 pages; printed page equals PDF page plus 32).
Checked firsthand on 2026-12-23 UTC against the ETH Zurich author PDF `Maurer11.pdf` (SHA-256 `4852a406fa632fa8f1d90448c72085d605c7a7c011893f2d835b833d22054d95`): Sections 3.2–3.3 equation (1) (one-time pad over three interfaces `{A, B, E}` with length leakage, printed pp. 38–40 / PDF pp. 6–8), Section 5.1 Definition 3 (secure construction over three interfaces `{A, B, E}` requiring both Condition 1 honest-only availability and Condition 2 indistinguishability security, printed p. 48 / PDF p. 16), and Section 5.2 Theorem 1 (general composability of Definition 3, printed pp. 49–50 / PDF pp. 17–18).
Referenced as background in [ConstructiveCrypto.lean](../../CslibFrontier/Crypto/Models/ConstructiveCrypto.lean) and [CryptoModels.lean](../../CslibFrontierResults/Entries/CryptoModels.lean); because `ConstructsWith` models only Condition 2 on two interfaces `{H, E}` without the separate honest-only availability clause (tracked under `#18300`), those registry entries remain `original := true`.

<a id="maurerrenner2011"></a>
## maurerrenner2011

Ueli Maurer and Renato Renner.
"Abstract Cryptography."
*Innovations in Computer Science (ICS 2011)*, pp. 1–21, Tsinghua University Press, 2011 (bibliography key `MaurerRenner2011`).
Author PDF: https://crypto.ethz.ch/publications/files/MauRen11.pdf (21 pages; printed page equals PDF page).
Checked firsthand on 2026-12-23 UTC against the ETH Zurich author PDF `MauRen11.pdf` (SHA-256 `9cf1d91696b40876717a58ae4440d33fa14ed38a72225dcc100045c1d52532f5`): Theorem 1 (general composability of abstract resource abstraction, p. 11) and Theorem 2 (simulator and pseudo-metric characterization of abstraction, p. 15).
Referenced as background in [ConstructiveCrypto.lean](../../CslibFrontier/Crypto/Models/ConstructiveCrypto.lean) and [CryptoModels.lean](../../CslibFrontierResults/Entries/CryptoModels.lean), which stay `original := true` (`#18300`).

<a id="ristenpartshachamshrimpton2011"></a>
## ristenpartshachamshrimpton2011

Thomas Ristenpart, Hovav Shacham, and Thomas Shrimpton.
"Careful with Composition: Limitations of the Indifferentiability Framework."
*Advances in Cryptology – EUROCRYPT 2011*, Lecture Notes in Computer Science 6632, pp. 487–506, Springer, 2011 (bibliography key `RistenpartShachamShrimpton2011`). https://doi.org/10.1007/978-3-642-20465-4_27 ; author full version PDF https://hovav.net/ucsd/dist/revindiff.pdf (30 pages, dated 22 June 2011, titled "Careful with Composition: Limitations of Indifferentiability and Universal Composability"; printed page equals PDF page).
Checked firsthand on 2026-12-23 UTC against the author full version PDF `revindiff.pdf` (SHA-256 `40b3adb366e29673cf2b2ec8b1dd0984ad51e6fc51dc7fce376f483b569b8f57`): Section 3 Theorem 3.1 (concrete single-stage indifferentiability composition theorem with query budgets `q_B ≤ q_A · q_S` and `q_D ≤ q_{G,0} + q_{G,1} · q_A`, p. 8) and Section 4 Figure 3 and Theorem 4.1 (two-stage challenge-response property `CRP`, ideal random-oracle upper bound `q / 2^{p-n} + 1 / 2^r + q / 2^s`, and online-computable hash counterexample disproving multi-stage composition, pp. 9–10).
Referenced as background in [CryptoModels.lean](../../CslibFrontierResults/Entries/CryptoModels.lean) for the two `original := true` indifferentiability entries (`indifferentiability-single-stage-composition` and `indifferentiability-multistage-prefix-compression-separation`, tracked under `#5293`, which omit runtime bounds `t_A, t_B, t_D, t_S, t_G` and `OnlineComputable` and specialize Theorem 4.1's parameters `(p, n, s, r)` to `p = L * n`, `s = n`, and `|Advice| = |Range| = |H|` on block lists).
