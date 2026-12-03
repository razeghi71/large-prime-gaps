# Gaps between integers with a large prime factor

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24784855.svg)](https://doi.org/10.5281/zenodo.24784855)

This repository contains the paper *Gaps between integers with a large prime factor*
(M. Razeghi, [`paper/paper.pdf`](paper/paper.pdf)) and a complete Lean 4 / Mathlib formalization
of its results. The Lean files prove every result proved in the paper, assuming only three
published theorems, which enter as explicit hypotheses.

## What the paper proves

Let `P(n)` be the largest prime factor of `n` and `P(x, h) = P(x (x+1) ⋯ (x+h-1))`.

* **Theorem 1.1.** There are absolute constants `c > 0` and `h₀` such that for all integers
  `h ≥ h₀` and `x > h`,
  `P(x, h) ≥ min(x, c h (log h)^{4/3} / (log log h)^{1/3})`.
* **Corollary 1.2.** For large `k`, every `⌈C k (log log k)^{1/3} / (log k)^{4/3}⌉` consecutive
  integers greater than `k` include a multiple of a prime greater than `k`. Hence Shorey's and
  Erdős's gap functions satisfy `f(k) ≪ k (log log k)^{1/3} / (log k)^{4/3}`, an improvement of
  Shorey's bound `f(k) ≪ k log log log k / (log k log log k)` (1974). Moreover
  `P(C(n, k)) ≥ min(n - k + 1, c k (log k)^{4/3} (log log k)^{-1/3})` for `n ≥ 2k`.
* **Theorem A** (large prime factors in blocks; the new ingredient). An explicit lower bound for
  the largest prime factor `P(B)` of a short block `B = (m - l, m]` of consecutive integers,
  proved with a rational interpolation determinant (Sections 2–4). **Corollary 1.3** is its
  asymptotic form.

Theorem 1.1 follows from Theorem A and three published theorems (Section 5): the
Baker–Harman–Pintz theorem on primes in short intervals, Sander's bound for prime factors of a
block, and a corollary of Shorey and Tijdeman.

## Main theorems in Lean

All names are in the namespace `LargePrimeGaps`. The headline statements are restated under the
paper's numbering in [`LargePrimeGaps/Main.lean`](LargePrimeGaps/Main.lean); the definitions are
in [`LargePrimeGaps/Defs.lean`](LargePrimeGaps/Defs.lean) (see the notation table below).

```lean
/-- Theorem 1.1. -/
theorem theorem_1_1 (hB : BHP) (hS : Sander) (hT : ST76) :
    ∃ c > (0 : ℝ), ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h → ∀ x : ℕ, h < x →
      min (x : ℝ) (c * h * log h ^ ((4 : ℝ) / 3) / log (log h) ^ ((1 : ℝ) / 3)) ≤
          runLargestPrime x h

/-- Theorem A (no hypotheses beyond those of the paper). -/
theorem theoremA {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 10) {m l : ℕ} (hm : 16 ≤ m) (hl2 : 2 ≤ l)
    (hlm : l < m) (hl : 4 * log m ^ 2 * log (log m) / ε ≤ l) (hN : 2 ≤ nodeCount m l) :
    (exponentCutoff m l ε : ℝ) ≤
        6 + logRatio m l * (4 * logLogRatio m l + 1 / log l + √(2 * lambdaParam m ε / log l)) ∧
      (1 - 3 * ε - 1 / logRatio m l - 4 / log l) * l * log m / (exponentCutoff m l ε * log 4) <
          blockLargestPrime m l
```

with

```lean
-- P(n), 0 for n ≤ 1
noncomputable def largestPrimeFactor (n : ℕ) : ℕ := n.primeFactors.sup id
-- P(x, h)
noncomputable def runLargestPrime (x h : ℕ) : ℕ := largestPrimeFactor (∏ i ∈ range h, (x + i))
-- P(B), B = (m - l, m]
noncomputable def blockLargestPrime (m l : ℕ) : ℕ := largestPrimeFactor (∏ b ∈ Ioc (m - l) m, b)
-- K, β, N, Λ, J*
noncomputable def logRatio (m l : ℕ) : ℝ := log m / log l
noncomputable def logLogRatio (m l : ℕ) : ℝ := log (log m) / log l
noncomputable def nodeCount (m l : ℕ) : ℕ := ⌊log m / (1 + (1 + 2 * logLogRatio m l) * log l)⌋₊
noncomputable def lambdaParam (m : ℕ) (ε : ℝ) : ℝ := log (2 * exp 2 * log m / ε)
noncomputable def exponentCutoff (m l : ℕ) (ε : ℝ) : ℕ :=
  ⌈(logRatio m l - nodeCount m l) + 2 + 2 * logRatio m l * log (2 * logRatio m l) / log l +
    √((2 * logRatio m l ^ 2 * lambdaParam m ε + 4) / log l)⌉₊
```

### Notation: paper symbol → Lean name

| Paper | Lean | Meaning |
|---|---|---|
| `P(n)` | `largestPrimeFactor n` | largest prime factor (`0` for `n ≤ 1`) |
| `P(x, h)` | `runLargestPrime x h` | `P(x (x+1) ⋯ (x+h-1))` |
| `P(B)`, `B = (m − l, m]` | `blockLargestPrime m l` | largest prime factor of the block |
| `P_j(u, k)` (Theorem 5.2) | `runLargestPrimeWithPower j u k` | largest `p` with `p^j` dividing one of `u, …, u + k` |
| `n_i` (§1.1) | `bigFactorSeq k (i - 1)`, `HasPrimeFactorAbove k n` | integers with a prime factor `> k` |
| `f_Sh(k)`, `f_E(k)` | `shoreyGap k`, `erdosGap k` | Shorey's and Erdős's gap functions (in `ℕ∞`) |
| `sf(n)` | `superfactorial n` | `∏_{j ≤ n} j!` |
| `K`, `β`, `N`, `Λ`, `J*` (Theorem A) | `logRatio`, `logLogRatio`, `nodeCount`, `lambdaParam`, `exponentCutoff` | quantities of Theorem A |
| `P_κ`, `N_κ^{≤Y}` (§2) | `PowDvdBlock m l κ p`, `powDvdBlockCount m l κ Y` | primes `p > l` with `p^κ` dividing an element of `B`; their number up to `Y` |
| `σ(E)`, `\|μ(E)\|`, `Π` (§3) | `sigma E`, `muSize E`, `piProd κ r0 r1` | |
| `V(x)`, `[x_i^{e_j}]` (§3) | `vandermondeProd x`, `genVandermonde x e` | Vandermonde product, generalised Vandermonde matrix |
| `Δ` (§3.2) | `(interpMat r0 r1 v a).det` | rational interpolation determinant |
| `E₀`, `P` (proof of Theorem 3.3) | `mainExponentSet κ r0 r1`, `perturbationMat` | exponent set of the main term, perturbation |
| `Z_κ`, `T₀` (Theorem 4.1) | `vandermondeLowerFactor`, `spacingThreshold` | |
| `L₂*` (§5.2) | `logLogSwitch ℓ` | switching point between ranges III and IV |
| range-III and range-IV bounds at `log₂ m = L₂` (Remark 5.5) | `rangeIIIBound ℓ L₂`, `rangeIVBound ℓ L₂` | in units of `g` |
| `α*` (Remark 5.5) | `optimalSwitchRatio` | |

`Main.lean` also contains `theorem_1_1_paper_constant` (Theorem 1.1 with the constant
`c = min(1, 0.35, (3/2) c_ST(3))` of Section 5.2), `corollary_1_2`, `corollary_1_3`,
`proposition_2_3`, `lemma_3_1`, `lemma_3_2`, `theorem_3_3` and `theorem_4_1`. In
`corollary_1_2`, `f_Sh` and `f_E` take values in `ℕ∞`, so the finiteness of `f_Sh(k)` and
`f_E(k)` is part of the conclusion.

## What is assumed

Nothing beyond Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and the
following. Theorem A, Corollary 1.3 and everything in Sections 2–4 use **no** hypotheses.

**Three published theorems**, used by Theorem 1.1 and Corollary 1.2 only. Each is a
`def … : Prop` in [`LargePrimeGaps/Inputs.lean`](LargePrimeGaps/Inputs.lean), transcribed from
the original statement (the docstrings give the source and the reading chosen where the quotation
leaves something open), and is a hypothesis of the theorems that use it, never an axiom:

```lean
/-- Baker–Harman–Pintz, Proc. London Math. Soc. (3) 83 (2001) 532–562, Theorem 1. -/
def BHP : Prop :=
  ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
    ∃ p : ℕ, p.Prime ∧ (y : ℝ) - (y : ℝ) ^ (0.525 : ℝ) ≤ p ∧ p ≤ y

/-- Sander, Acta Math. Hungar. 63 (1994) 149–165, Theorem 1. -/
def Sander : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ ν : ℝ, 0 < ν → ∃ δS > (0 : ℝ), ∃ kS : ℕ, ∃ c₇ > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ k u : ℕ, kS < k → (k : ℝ) ^ (1 + ν) ≤ u →
      (u : ℝ) ≤ (k : ℝ) ^ (δS * √(log k / log (log k))) →
      C * (k : ℝ) ^ (1 / (j : ℝ) + c₇ * (log k / log u) ^ 2) ≤ runLargestPrimeWithPower j u k

/-- Shorey–Tijdeman, Compositio Math. 33 (1976) 187–195, Corollary on p. 188. -/
def ST76 : Prop :=
  ∀ A : ℝ, 0 < A → ∃ cST > (0 : ℝ), ∀ n h : ℕ, exp (exp (exp 1)) < n → 2 ≤ h →
    (h : ℝ) ≤ exp (log (log n) ^ A) →
    cST * h * (log (log n) / log (log (log n))) * (log h + log (log (log n))) ≤
      largestPrimeFactor (∏ i ∈ Icc 1 h, (n + i))
```

Here `runLargestPrimeWithPower j u k` is the largest prime `p` with `p ^ j` dividing one of
`u, …, u + k`. Only `Sander` with `j = 1`, `ν = 1/2` and `ST76` with `A = 3` are used.

**One table value**, used only for the example `k = 113` in Section 1.1: the published value
`f_E(126) = 12` (Bauer–Bennett, Najman, OEIS A213253) is the hypothesis `erdosGap 126 = 12` of
`shoreyGap_113_of_table` and `erdosGap_113_of_table` in [`LargePrimeGaps/Intro.lean`](LargePrimeGaps/Intro.lean).

## How to verify

Install [elan](https://github.com/leanprover/elan) (it reads the toolchain
`leanprover/lean4:v4.36.0` from `lean-toolchain`) and `python3` (used by the line-length check),
clone the repository, and run from its root

```bash
scripts/verify.sh
```

It downloads the compiled Mathlib (`lake exe cache get`) if needed, builds the library, prints
`#print axioms` for every theorem of [`docs/PAPER_MAP.md`](docs/PAPER_MAP.md)
([`scripts/check_axioms.lean`](scripts/check_axioms.lean)), compares the output with
[`scripts/expected_axioms.txt`](scripts/expected_axioms.txt) (every theorem:
`[propext, Classical.choice, Quot.sound]`), and rejects `sorry`, `admit`, `native_decide`,
`implemented_by`, `axiom` declarations and lines over 100 characters. It exits with a non-zero
status on any problem; on success its last line is `== OK: all checks passed`. The first run
fetches the dependencies into `.lake/packages` (about 7 GB on disk) and builds the library; later
runs on a built tree take well under a minute. The continuous integration workflow
([`.github/workflows/ci.yml`](.github/workflows/ci.yml)) runs the same script and rebuilds the
paper with [tectonic](https://tectonic-typesetting.github.io) (`make -B -C paper`).

Lake prints a warning for the file that imports `Mathlib` without using the module system; it
does not affect the result. One proof (`blockLargestPrime_lower_bound`, the proof of Theorem A)
raises `maxHeartbeats` to 400000.

Dependencies are pinned in `lake-manifest.json`: Mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (tag `v4.36.0`).

## File map

| File (`LargePrimeGaps/`) | Content | Paper |
|---|---|---|
| `Defs.lean` | `P(n)`, `P(x, h)`, `P(B)`, `P_j(u, k)`, `n_i`, `f_Sh`, `f_E`, `sf`, `K, β, N, Λ, J*` | §1, §1.5 |
| `Section2/Kummer.lean` | `P_κ`, `N_κ^{≤Y}`, Kummer bookkeeping | Lemma 2.1(a) |
| `Section2/Elementary.lean` | `π(x) ≤ 4x/log x`, `C(m, l) ≥ (m/l)^l`, `log sf(n)` | Lemma 2.2 |
| `Section2/Mass.lean` | mass inequality | Lemma 2.1(b), Prop. 2.3 |
| `Section3/Vandermonde.lean` | `σ(E)`, `|μ(E)|`, Vandermonde products, binomial basis | §3.1 |
| `Section3/Lemma31.lean` | two-sided bound for generalised Vandermonde determinants | Lemma 3.1 |
| `Section3/Integrality.lean` | integrality of the rational interpolation determinant | Lemma 3.2 |
| `Section3/Expansion.lean`, `Section3/Layout.lean` | Laplace bound; the exponent set `E₀` | Thm. 3.3, Steps 1–3 |
| `Section3/Theorem33.lean` | the determinant bound | Theorem 3.3 |
| `Section4/Theorem41.lean` | counting prime powers in windows | Theorem 4.1 |
| `Section4/TheoremA.lean` | Theorem A | Theorem A, §4 |
| `Section4/Corollary13.lean` | asymptotic form of Theorem A | Corollary 1.3 |
| `Inputs.lean` | `BHP`, `Sander`, `ST76` | Theorems 5.1–5.3 |
| `Section5/Ranges.lean` | ranges I–IV | §5.2 |
| `Section5/Theorem11.lean` | Theorem 1.1 (some `c > 0`) | §5.2 |
| `Section5/PaperConstant.lean` | Theorem 1.1 with `c = min(1, 0.35, (3/2) c_ST(3))` | §5.2, Conclusion |
| `Section5/ExplicitValues.lean` | the table and the Langevin expression | §5.3 |
| `Section5/Hypotheses23.lean` | hypotheses of Theorem A on range III for `ℓ ≥ 23` | §5.3 |
| `Section5/Remark55.lean`, `Section5/Crossing.lean` | upper limits of Theorem A, crossing of the bounds | Remark 5.5 |
| `Section6.lean` | Corollary 1.2 | §6 |
| `Intro.lean` | `f_E = max(f_Sh, p − k)` and the example `k = 113` | §1.1 |
| `Main.lean` | the headline theorems under the paper's numbering | — |

## Paper → Lean

The complete table, with every numbered statement and every number of §5.3 and Remark 5.5, is
[`docs/PAPER_MAP.md`](docs/PAPER_MAP.md); a summary is Section 8 of the paper. Summary:

| Paper | Lean |
|---|---|
| Theorem 1.1 | `theorem_1_1` |
| Theorem 1.1, `c = min(1, 0.35, (3/2) c_ST(3))` | `theorem_1_1_paper_constant` |
| Corollary 1.2 | `corollary_1_2` |
| Theorem A | `theoremA` |
| Corollary 1.3, `c₀ = 1/(60 log 4)` | `corollary_1_3` |
| Lemma 2.1(a) | `powDvdBlock_iff`, `prime_pow_dvd_choose_iff` |
| Lemma 2.1(b) | inside the proof of `proposition_2_3` |
| Lemma 2.2(a), (b), (c) | `Chebyshev.theta_le_log4_mul_x` (Mathlib), `primeCounting_le_four_mul_div_log`; `div_pow_le_choose`; `log_superfactorial_ge` |
| Proposition 2.3 | `proposition_2_3` |
| Lemma 3.1 (two-sided inequality) | `lemma_3_1` |
| Lemma 3.2: `G` divides `Δ`; `Δ ≠ 0` implies `abs Δ ≥ G` | `superfactorial_mul_dvd_det_interpMatSum`, `det_interpMat_eq`; `lemma_3_2` |
| Theorem 3.3 | `theorem_3_3` |
| Theorem 4.1 | `theorem_4_1` |
| Theorems 5.1, 5.2, 5.3 | hypotheses `BHP`, `Sander`, `ST76` |
| Theorem 5.4 (Langevin) | not formalised: alternative, not used |
| ranges I–IV (§5.2) | `range1`, `range2`, `range3`, `range4` |
| table of §5.2: constant 1 on ranges I, II; `(0.357 − o(1)) g` on III; `(3c_ST(3) − o(1)) g` on IV | `range12_const`; `range3_sharp`, `range3_asymp`; `range4_sharp`, `range4_asymp` |
| table of §5.3 (0.065, 0.079, 0.100, 0.123, 0.143, 0.163, 0.175) | `table_2_5`, `table_3`, `table_4`, `table_6`, `table_10`, `table_20`, `table_30` |
| limit 0.357… (§5.3) | `tableBound_tendsto`, `rangeIIILimit_bounds` |
| hypotheses of Theorem A on range III for `ℓ ≥ 23` | `theoremA_hyps_of_ell_ge_23` |
| Langevin expression in `[0.10 g, 0.149 g]` | `langevin_range` (and `langevin_gt_148`) |
| Remark 5.5: `l log m / J* ≤ h ℓ^{3/2}/(2 log₂ m)^{1/2}`, `≤ g/√2` | `theoremA_upper`, `theoremA_upper_switch` |
| Remark 5.5: Langevin expression `≤ (3/18.01) g` | `rangeIVBound_le_switch` |
| Remark 5.5: `c_ST hℓL₂/log L₂ ≤ 3 c_ST g`; full ST76 bound `(3+o(1)) c_ST g` | not formalised separately: same argument as `rangeIVBound_le_switch` |
| Remark 5.5: crossing in `[1.8 L₂*, 2.1 L₂*]` at `ℓ = 10^4, …, 10^{30}` | `cross_1e4`, `cross_1e6`, `cross_1e10`, `cross_1e20`, `cross_1e30` |
| Remark 5.5: limits `A α^{-1/2}`, `3α/18.01`; `α* = 1.662…`; `0.2769…`; crossing near `α* L₂*` | `rangeIIIBound_tendsto`, `rangeIVBound_tendsto`, `optimalSwitchRatio_eq`, `optimalSwitchRatio_bounds`, `crossing_near_optimalSwitchRatio` |
| Remark 5.5: optimality of the crossing; effect of Matveev's bound | not formalised: heuristic remark |
| Remark 5.5: "no switching point improves the order" | not formalised: deduction in the text |
| Remark 5.6 (Jutila variant) | not formalised: heuristic remark |
| Remarks 1.4, 3.4, 4.2 | not formalised: commentary |
| §1.1: `f_E(k) = max(f_Sh(k), p − k)`, `p` the least prime `> k` | `erdosGap_eq_max` (with `n₁ − k`), `bigFactorSeq_zero_eq` (`n₁ = p` if `p < 2(k+1)`) |
| §1.1: `f_E(113) ≥ 14`, `f_Sh(113) ≥ 12` | `erdosGap_113_ge`, `shoreyGap_113_ge` |
| §1.1: `f_Sh(113) = f_Sh(126)`, `f_E(126) = f_Sh(126)` | `shoreyGap_113_eq_126`, `erdosGap_126_eq_shoreyGap` |
| §1.1: `f_Sh(113) = 12`, `f_E(113) = 14` from `f_E(126) = 12` | `shoreyGap_113_of_table`, `erdosGap_113_of_table` |
| §1.1: `p − k ≪ k^{0.525}` | not formalised (not used) |
| §1.4: overview comparisons | not formalised: heuristic remarks |
| §1.3: crossover with Shorey's bound at `k ≈ 10^66` | not formalised: heuristic remark |

### Deviations of the Lean proofs from the paper's proofs

* Lemma 3.1: only the two-sided inequality is formalised, proved by induction on the number of
  nodes without Schur polynomials; the identity with `s_μ` is not used.
* Theorem 3.3, Steps 2–4: iterated single-column expansion in place of the Laplace expansion and
  Leibniz's bound (same factor `r! C(N, r)`).
* Theorem 4.1: a pigeonhole on cells in place of the chains inside each window; the bound
  obtained has `N - 1` in place of `N` in the second term.
* Theorem A, case `λ < 1`: Proposition 2.3 with `Y = l` in place of the Sylvester–Schur theorem.
* Lemma 2.2(c): induction on `n` in place of the integral comparison.
* Range II (§5.2): `range2` assumes `4h³ < x²` in place of `(h−1)^{3/2} ≤ x`; the remaining `x`
  with `x ≤ 2h^{3/2}` are covered by range I (`range1`), so the coverage argument is unchanged.

## Use of AI

The formalization was produced with heavy assistance from AI coding agents, directed and
reviewed by the author. The correctness of the results does not rest on this process: every
proof is checked by the Lean kernel, and the statements of the main theorems, the definitions
and the three hypotheses are short enough to be compared with the paper and the sources
(`LargePrimeGaps/Defs.lean`, `LargePrimeGaps/Inputs.lean`, `LargePrimeGaps/Main.lean`).

## Citation

See [`CITATION.cff`](CITATION.cff).

## License

Apache License 2.0, see [`LICENSE`](LICENSE).
