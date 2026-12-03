# Paper → Lean map

Paper: `paper/paper.tex`. Lean namespace: `LargePrimeGaps`. Every name below is
`LargePrimeGaps.<name>`, except the Mathlib lemma `Chebyshev.theta_le_log4_mul_x`. The headline theorems are restated in `LargePrimeGaps/Main.lean` under
the paper's numbering; the other names live in the file given in the second column.

One command checks everything: `scripts/verify.sh` (builds, prints `#print axioms` for every
theorem below, compares with `scripts/expected_axioms.txt`, and rejects `sorry`, `admit`,
`native_decide`, `implemented_by` and `axiom` declarations). Every listed theorem depends only on the axioms
`propext`, `Classical.choice`, `Quot.sound`.

## Assumptions

| paper | Lean | used by |
|---|---|---|
| Theorem 5.1 (Baker–Harman–Pintz 2001, Thm 1) | `BHP : Prop` (`Inputs.lean`) | Theorem 1.1, Corollary 1.2 |
| Theorem 5.2 (Sander 1994, Thm 1) | `Sander : Prop` (`Inputs.lean`) | Theorem 1.1, Corollary 1.2 |
| Theorem 5.3 (Shorey–Tijdeman 1976, Corollary p. 188) | `ST76 : Prop` (`Inputs.lean`) | Theorem 1.1, Corollary 1.2 |
| Theorem 5.4 (Langevin) | not formalised: alternative, not used | — |
| table value `f_E(126) = 12` (§1.1) | hypothesis `fE 126 = 12` of `fSh_113_of_table`, `fE_113_of_table` | the `k = 113` example only |

They are hypotheses of the theorems that use them, never axioms.

## Definitions (`Defs.lean`)

| paper | Lean |
|---|---|
| `P(n)`, largest prime factor | `Pfac n` (`0` for `n ≤ 1`) |
| `P(x, h) = P(x(x+1)⋯(x+h−1))` | `Pxh x h` |
| `P(B)`, `B = (m−l, m]` | `PB m l` |
| `n₁ < n₂ < ⋯` (integers with a prime factor `> k`) | `nSeq k` (indexed from `0`) |
| `f_Sh(k)`, `f_E(k)` | `fSh k`, `fE k : ℕ∞` (`⊤` if infinite) |
| `P_j(u, k)` (Theorem 5.2) | `Pj j u k` |
| `sf(n) = ∏_{j ≤ n} j!` | `sf n` |
| `K, β, N, Λ, J*` (Theorem A) | `Kf m l`, `betaf m l`, `Nf m l`, `Lamf m ε`, `Jstar m l ε` |
| `P_κ`, `N_κ^{≤Y}` (§2) | `Pk m l κ p`, `NkY m l κ Y` (`Section2/Kummer.lean`) |

## Numbered statements

| paper | Lean name | file |
|---|---|---|
| Theorem 1.1 | `theorem_1_1` | `Main.lean` (proof `Section5/Theorem11.lean`) |
| Theorem 1.1 with `c = min(1, 0.35, (3/2)c_ST(3))` (§5.2, Conclusion) | `theorem_1_1_paper_constant` | `Main.lean` (proof `Section5/PaperConstant.lean`) |
| Corollary 1.2 | `corollary_1_2` | `Main.lean` (proof `Section6.lean`) |
| Theorem A | `theoremA` | `Main.lean` (proof `Section4/TheoremA.lean`) |
| Corollary 1.3, `c₀ = 1/(60 log 4)` | `corollary_1_3` | `Main.lean` (proof `Section4/Corollary13.lean`) |
| Lemma 2.1(a) | `Pk_iff`, `prime_pow_dvd_choose_iff` | `Section2/Kummer.lean` |
| Lemma 2.1(b) | inside the proof of `proposition_2_3` (`mass_ineq`) | `Section2/Mass.lean` |
| Lemma 2.2(a) | `Chebyshev.theta_le_log4_mul_x` (Mathlib), `primeCounting_le` | `Section2/Elementary.lean` |
| Lemma 2.2(b) | `choose_ge` | `Section2/Elementary.lean` |
| Lemma 2.2(c) | `log_sf_ge` | `Section2/Elementary.lean` |
| Proposition 2.3 | `proposition_2_3` | `Main.lean` (proof `Section2/Mass.lean`) |
| Lemma 3.1 (two-sided inequality only) | `lemma_3_1` | `Main.lean` (proof `Section3/Lemma31.lean`) |
| Lemma 3.2: `G` divides `Δ` | `sf_mul_sf_dvd_det_ratMat`, `det_rmat_eq` | `Section3/Integrality.lean` |
| Lemma 3.2: `Δ ≠ 0` implies `abs Δ ≥ G` | `lemma_3_2` | `Main.lean` (proof `Section3/Integrality.lean`) |
| Theorem 3.3 | `theorem_3_3` | `Main.lean` (proof `Section3/Theorem33.lean`) |
| Theorem 4.1 | `theorem_4_1` | `Main.lean` (proof `Section4/Theorem41.lean`) |
| §5.2 ranges I–IV (coverage, some constant) | `range1`, `range2`, `range3`, `range4` | `Section5/Ranges.lean` |
| §5.2 table: ranges I, II with constant 1 | `range12_const` | `Section5/PaperConstant.lean` |
| §5.2 table: range III, `≥ (0.357 − o(1)) g` | `range3_sharp`, `range3_asymp` | `Section5/Ranges.lean`, `Section5/PaperConstant.lean` |
| §5.2 table: range IV, `≥ (3c_ST(3) − o(1)) g` | `range4_sharp`, `range4_asymp` | `Section5/Ranges.lean`, `Section5/PaperConstant.lean` |
| Remarks 1.4, 3.4, 4.2 | not formalised: commentary | — |

## §5.3 Explicit values (`Section5/ExplicitValues.lean`, `Section5/Hypotheses23.lean`)

| paper | Lean |
|---|---|
| table entry `ℓ = 10^{2.5}`: 0.065 | `table_2_5` |
| `ℓ = 10^3`: 0.079 | `table_3` |
| `ℓ = 10^4`: 0.100 | `table_4` |
| `ℓ = 10^6`: 0.123 | `table_6` |
| `ℓ = 10^{10}`: 0.143 | `table_10` |
| `ℓ = 10^{20}`: 0.163 | `table_20` |
| `ℓ = 10^{30}`: 0.175 | `table_30` |
| "it tends to 0.357" | `tableBound_tendsto`, `A_bounds` (`Section5/Remark55.lean`) |
| hypotheses of Theorem A on all of range III once `ℓ ≥ 23` | `theoremA_hyps_of_ell_ge_23` |
| Langevin expression between `0.10 g` and `0.149 g` for `10^{2.5} ≤ ℓ ≤ 10^{30}` | `langevin_range` (and `langevin_gt_148`: it exceeds `0.148 g` at `ℓ = 10^{30}`) |

## Remark 5.5 (`Section5/Remark55.lean`, `Section5/Crossing.lean`)

| paper | Lean |
|---|---|
| `l log m / J* ≤ h ℓ^{3/2}/(2 log₂ m)^{1/2}` | `theoremA_upper` |
| `≤ g/√2` when `log₂ m ≥ L₂*` | `theoremA_upper_switch` |
| Langevin expression `≤ (3/18.01) g` for `e ≤ L₂ ≤ L₂*` | `langIV_le_switch` |
| `c_ST hℓL₂/log L₂ ≤ 3 c_ST g`; full ST76 bound `(3+o(1)) c_ST g` | not formalised separately: same argument as `langIV_le_switch` |
| "no choice of switching point improves the order" | not formalised: deduction in the text |
| crossing in `[1.8 L₂*, 2.1 L₂*]` at `ℓ = 10^4, 10^6, 10^{10}, 10^{20}, 10^{30}` | `cross_1e4`, `cross_1e6`, `cross_1e10`, `cross_1e20`, `cross_1e30` |
| limits `A α^{-1/2} g` and `(3α/18.01) g` at `L₂ = α L₂*` | `dispIII_tendsto`, `langIV_tendsto` |
| `A = 0.7/(√2 log 4) = 0.357…` | `A_bounds` |
| `α* = (18.01 A/3)^{2/3} = 1.662…`, `3α*/18.01 = 0.2769…` | `alphaStar_eq`, `alphaStar_bounds` |
| crossing between `(α* − η) L₂*` and `(α* + η) L₂*` for large `ℓ` | `cross_near_alphaStar` |
| crossing is the best switching point | not formalised: stated as expectation |
| Matveev's bound would change only the constant | not formalised: heuristic remark |

## Remark 5.6 and §1

| paper | Lean |
|---|---|
| Remark 5.6 (Jutila variant, `f(k) ≪ k/(log k)^{5/4}`) | not formalised: heuristic remark |
| `f_E(k) = max(f_Sh(k), p − k)`, `p` the least prime `> k` | `fE_eq_max` (with `n₁ − k`), `nSeq_zero_eq` (`n₁ = p` if `p < 2(k+1)`) (`Intro.lean`) |
| `f_E(113) ≥ 14` | `fE_113_ge` |
| `f_Sh(113) ≥ 12` | `fSh_113_ge` |
| `f_Sh(113) = f_Sh(126)` | `fSh_113_eq_126` |
| `f_E(126) = f_Sh(126)` | `fE_126_eq_fSh` |
| `f_Sh(113) = 12`, `f_E(113) = 14` from the table value `f_E(126) = 12` | `fSh_113_of_table`, `fE_113_of_table` |
| `p − k ≪ k^{0.525}` | not formalised (consequence of Theorem 5.1, not used) |
| §1.4 overview comparisons (`≍`, exponent comparison) | not formalised: heuristic remarks |
| Range II via Jutila, range IV via Langevin + Rosser | not formalised: alternatives, not used |
