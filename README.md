# Spectral Gap and Exact Structural Rigidity for Almost Perfect Additive Complements

[![Lean Build & Axiom Audit](https://github.com/abdulrahimiqbal/additive-complements-gap/actions/workflows/build.yml/badge.svg)](https://github.com/abdulrahimiqbal/additive-complements-gap/actions/workflows/build.yml)
[![Palomar Mechanical Preflight](https://github.com/abdulrahimiqbal/additive-complements-gap/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/abdulrahimiqbal/additive-complements-gap/actions/workflows/palomar-preflight.yml)
[![Build Paper PDF](https://github.com/abdulrahimiqbal/additive-complements-gap/actions/workflows/paper.yml/badge.svg)](https://github.com/abdulrahimiqbal/additive-complements-gap/actions/workflows/paper.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25578090.svg)](https://doi.org/10.5281/zenodo.25578090)

Machine-verified Lean 4 proof and companion preprint ([Zenodo DOI `10.5281/zenodo.25578090`](https://zenodo.org/records/25578090)) resolving Conjecture 1.3 and overcoming the Section 5.1 subsequence-loss barrier of van Doorn–Liu–Tang (`arXiv:2610.35027`, October 2026) on almost perfect additive complements.

## Main Theorem

Let $A, B \subseteq \mathbb{Z}_{\ge 0}$ be infinite **almost perfect additive complements**, meaning $A + B \supseteq [n_0, \infty)$ for some $n_0$ and $A(x)B(x) - x \not\to \infty$ as $x \to \infty$. Suppose
$$\Lambda(A, B) := \limsup_{x \to \infty} \frac{A(x)B(x)}{x} < \frac{8}{5}.$$
Let $a_0 = \min A$, $b_0 = \min B$, and $A' = A - a_0$, $B' = B - b_0$. Then:

1. **Minimal Excess & Global Uniqueness:**
   $$L(A', B') := \liminf_{n \to \infty} \big(A'(n)B'(n) - n\big) = 1,$$
   and $r_{A, B}(n) \le 1$ for **every** $n \ge 0$ (no integer has two representations $a + b$ with $a \in A, b \in B$).
2. **Exact Modular Binary Classification:**
   There exist an integer $M \ge 1$ and finite subsets $C_0, D_0 \subseteq \{0, \dots, M-1\}$ with $0 \in C_0 \cap D_0$ forming a direct-sum modular factorization $C_0 \oplus D_0 \equiv \mathbb{Z}/M\mathbb{Z}$ such that, up to swapping $A$ and $B$,
   $$A = a_0 + C_0 + 2M \cdot E_{\mathrm{bin}}, \qquad B = b_0 + D_0 + M \cdot E_{\mathrm{bin}}, \qquad E_{\mathrm{bin}} = \Big\{\sum_{i \ge 0} \varepsilon_i 4^i : \varepsilon_i \in \{0, 1\}\Big\}.$$
3. **Exact Spectral Gap:**
   Consequently, $\Lambda(A, B) = \frac{3}{2}$, establishing the sharp spectral gap
   $$\Lambda(A, B) \in \Big\{\frac{3}{2}\Big\} \cup \Big[\frac{8}{5}, 2\Big].$$

## Lean 4 Verification (`AdditiveComplementsGap`)

Built with **Lean 4 (`v4.36.0`)** and **Mathlib (`v4.36.0`)**, audited with **zero `sorry`**, **zero `native_decide`**, and **zero custom axioms** (standard `[propext, Classical.choice, Quot.sound]` only across all 30 audited theorems in [`CheckAxioms.lean`](CheckAxioms.lean)):

| Module | Contents |
| :--- | :--- |
| [`AdditiveComplementsGap/Basic.lean`](AdditiveComplementsGap/Basic.lean) | Counting/representation/crossing identities, eventual uniqueness, shift normalization (`Step 0`), binary model $\Lambda = 3/2$, modular lift converse |
| [`AdditiveComplementsGap/ZhangGap.lean`](AdditiveComplementsGap/ZhangGap.lean) | Discrete convolution, difference uniqueness, Zhang's gap propagation & counting relations, coarse endpoint localization |
| [`AdditiveComplementsGap/DiscreteParseval.lean`](AdditiveComplementsGap/DiscreteParseval.lean) | Primitivity & UFD divisibility in $\mathbb{Z}[X]$, shifted $M$-th roots discrete Parseval, AM-GM + pigeonhole polynomial rigidity (`Step 4`) |
| [`AdditiveComplementsGap/PolynomialDoubling.lean`](AdditiveComplementsGap/PolynomialDoubling.lean) | Arbitrary-level difference bound, Step 2 gap & $y$-bound, exact polynomial doubling (`Step 3`), $L \ge 1$, $K$-fold iteration |
| [`AdditiveComplementsGap/BinaryLimit.lean`](AdditiveComplementsGap/BinaryLimit.lean) | Helly diagonal extraction, self-contained Fejér uniqueness, pure-measure binary splitting ($r \in \{2, 3\}$), $r_{k+1} = 1 - 2r_k \implies r_\nu = 1/3$ (`Step 1`) |
| [`AdditiveComplementsGap/GlobalRigidity.lean`](AdditiveComplementsGap/GlobalRigidity.lean) | Alternating doubling rigidity (`Step 5`), `main_theorem`, `spectral_gap_theorem`, `characterization_iff` |

## Palomar Registry Package

The repository includes a self-contained [Palomar Registry](https://submit.palomar-registry.org) verification package:

- [`Challenge.lean`](Challenge.lean): standalone Mathlib-only statement module defining all 11 public definitions and declaring all 8 compared headline theorems (`main_theorem`, `spectral_gap_theorem`, `characterization_iff`, `modBinary_properties`, `upperRatio_ebin_eq_three_halves`, `upperRatio_le_two`, `exact_endpoint_asymptotics`, `pure_polynomial_rigidity`).
- [`Solution.lean`](Solution.lean): imports `Mathlib` and `AdditiveComplementsGap`, exporting all 11 definitions and 8 theorems with zero `sorry`.
- [`comparator.json`](comparator.json): compares all 8 headline theorems with `"definition_names": []` (so `lake comparator` verifies exact kernel equality of every underlying definition body via declaration closure) and standard axioms `["propext", "Quot.sound", "Classical.choice"]` only.
- [`formalization.yaml`](formalization.yaml) & [`CITATION.cff`](CITATION.cff): Palomar `v0.4` formalization metadata and citation record (Zenodo DOI [`10.5281/zenodo.25578090`](https://zenodo.org/records/25578090)).

## Standalone Python Numerical Checks

Separately from the Lean 4 kernel verification, [`scripts/verify_examples.py`](scripts/verify_examples.py) runs finite Python numerical checks on:
- seven specific modular binary lifts ($M \in \{1, 4, 8, 12, 16, 25\}$, including shifted $M = 4$ and absorbed $M = 16$ for $C = \{0, 6\}$) at finite truncation levels (`k_levels` $\in \{3, 4\}$);
- three specific unit-circle-root polynomials ($1 - z + z^2$, $(1 - z + z^2)(1 + z^2)$, and $(1 - z + z^2)^2$) for the discrete Parseval–AM-GM bound $< 2$;
- a 10,001-point grid check of the Step 1 trigonometric barrier on $[-3/8, 3/8]$; and
- finite recurrence evaluations $D_{k+1} = (1 - D_k)/d_k$ for constant radix $2$ (200 steps, approaching $3/2$), constant radix $3$ (200 steps, approaching $8/5$), and periodic radix $3$ every 20 steps (400 steps, approaching $18/11$).

These Python scripts test only those finite inputs; sharpness constructions at or above $8/5$ (such as the constant radix-3 pair and the Section 5.1 radix-3-at-square-indices example) are outside the scope of the Lean theorems in `Challenge.lean`.

## Author & License

Abdul Rahim Iqbal (December 2026) — Licensed under [Apache-2.0](LICENSE).
