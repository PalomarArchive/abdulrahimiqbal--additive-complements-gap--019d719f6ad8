# Spectral Gap and Exact Structural Rigidity for Almost Perfect Additive Complements

[![Lean Build & Axiom Audit](https://github.com/abdulrahimiqbal/additive-complements-gap/actions/workflows/build.yml/badge.svg)](https://github.com/abdulrahimiqbal/additive-complements-gap/actions/workflows/build.yml)
[![Build Paper PDF](https://github.com/abdulrahimiqbal/additive-complements-gap/actions/workflows/paper.yml/badge.svg)](https://github.com/abdulrahimiqbal/additive-complements-gap/actions/workflows/paper.yml)

Machine-verified Lean 4 proof and research manuscript resolving Conjecture 1.3 and the Section 5.1 Remark of van Doorn–Liu–Tang (`arXiv:2610.35027`, October 2026) on almost perfect additive complements.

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

## Independent Numerical Verification

[`scripts/verify_examples.py`](scripts/verify_examples.py) verifies all modular binary lifts, discrete Parseval–AM-GM polynomial bounds, trigonometric splitting barriers, and mixed-radix spectral thresholds ($\frac{3}{2}, \frac{8}{5}, \frac{18}{11}$).

## Author

Abdul Rahim Iqbal (December 23, 2026)
