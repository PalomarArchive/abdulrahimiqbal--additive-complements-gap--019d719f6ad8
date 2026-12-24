module

public import Mathlib

/-!
# Spectral Gap and Exact Structural Rigidity for Almost Perfect Additive Complements

Self-contained Lean 4 + Mathlib statement module (`Challenge.lean`) for the companion preprint
*Spectral Gap and Exact Structural Rigidity for Almost Perfect Additive Complements*
(`doi:10.5281/zenodo.25578090`), resolving Conjecture 1.3 and overcoming the Section 5.1
subsequence-loss barrier of van Doorn–Liu–Tang (`arXiv:2610.35027`).

## Public Definitions (Verified in Full via Comparator Declaration Closure)

All 11 definitions below are stated directly from Mathlib with zero holes (`definition_names: []`
in `comparator.json`, so `lake comparator` checks exact kernel equality of every definition body
as well as every theorem statement):

- `AdditiveComplementsGap.count`: counting function `A(n) = #(A ∩ [0, n])`.
- `AdditiveComplementsGap.rep`: representation count `r_{A, B}(n) = #{(a, b) ∈ A × B : a + b = n}`.
- `AdditiveComplementsGap.IsAlmostPerfect`: infinite almost perfect additive complements in `ℕ`.
- `AdditiveComplementsGap.upperRatio`: `Λ(A, B) = limsup_{x → ∞} A(⌊x⌋) B(⌊x⌋) / x` over `x : ℝ`.
- `AdditiveComplementsGap.minExcess`: `L(A, B) = liminf_{n → ∞} (A(n) B(n) - n)` in `ℤ`.
- `AdditiveComplementsGap.shiftSet`: left-shift `A - a₀ = {n | n + a₀ ∈ A}`.
- `AdditiveComplementsGap.Ebin`: binary-in-base-4 set `{n | ∀ k, (n / 4^k) % 4 < 2}`.
- `AdditiveComplementsGap.IsModFactorization`: direct-sum modular factorization `C₀ ⊕ D₀ ≡ ℤ/Mℤ`.
- `AdditiveComplementsGap.modBinaryA`, `AdditiveComplementsGap.modBinaryB`: affine-shifted modular
  binary lifts `a₀ + C₀ + 2M·E_bin` and `b₀ + D₀ + M·E_bin`.
- `AdditiveComplementsGap.maxBelow`: largest element `max(S ∩ [0, N])`.

## Headline Theorems Compared by Palomar (`theorem_names`)

1. `AdditiveComplementsGap.main_theorem` (Preprint Theorem 1.2): Exact structural rigidity below
   `8/5` — shifted minimal excess `L(A', B') = 1`, global uniqueness `r_{A,B}(n) ≤ 1` for every
   `n : ℕ`, exact modular binary lift classification up to swap, and `Λ(A, B) = 3/2`.
2. `AdditiveComplementsGap.spectral_gap_theorem` (Preprint Corollary 1.3): Exact spectral gap
   `Λ(A, B) ∈ {3/2} ∪ [8/5, 2]` (resolving Conjecture 1.3 of van Doorn–Liu–Tang `arXiv:2610.35027`).
3. `AdditiveComplementsGap.characterization_iff` (Preprint Corollary 1.4): Complete `↔`
   characterization of almost perfect additive complements with `Λ(A, B) < 8/5`.
4. `AdditiveComplementsGap.modBinary_properties` (Preprint Proposition 2.3): Converse verification
   that every affine-shifted modular binary lift is almost perfect with `r(n) ≤ 1`, shifted
   `minExcess = 1`, and `upperRatio = 3/2`.
5. `AdditiveComplementsGap.upperRatio_ebin_eq_three_halves` (Preprint Section 2): Sharpness of the
   canonical Chen–Fang binary pair `Λ(2·E_bin, E_bin) = 3/2`.
6. `AdditiveComplementsGap.upperRatio_le_two` (Preprint Lemma 2.1(3)): General upper bound
   `Λ(A, B) ≤ 2` for every infinite almost perfect pair.
7. `AdditiveComplementsGap.exact_endpoint_asymptotics` (Preprint Theorem 3.6, Step 1): Exact
   `{2/3, 1/3}` endpoint localization along every sufficiently large minimal-excess level.
8. `AdditiveComplementsGap.pure_polynomial_rigidity` (Preprint Theorem 6.3, Step 4): Pure
   polynomial rigidity in `ℤ[X]` via UFD divisibility and shifted discrete Parseval–AM-GM.
-/

@[expose] public section

open scoped BigOperators
open Polynomial Complex Filter Set

namespace AdditiveComplementsGap

noncomputable section

/-- Counting function `A(n) = #(A ∩ [0, n])`. -/
def count (A : Set ℕ) (n : ℕ) : ℕ :=
  letI := Classical.decPred (· ∈ A)
  ((Finset.range (n + 1)).filter (· ∈ A)).card

/-- Representation function `r_{A, B}(n) = #{(a, b) ∈ A × B : a + b = n}`. -/
def rep (A B : Set ℕ) (n : ℕ) : ℕ :=
  letI := Classical.decPred (· ∈ A)
  letI := Classical.decPred (· ∈ B)
  (((Finset.range (n + 1)).filter (· ∈ A)).filter (fun a => n - a ∈ B)).card

/-- Infinite almost perfect additive complements in `ℕ`. -/
structure IsAlmostPerfect (A B : Set ℕ) : Prop where
  A_inf : A.Infinite
  B_inf : B.Infinite
  complement : ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 ≤ rep A B n
  excess_bdd : ∃ M : ℤ, ∀ N : ℕ, ∃ n ≥ N, (count A n * count B n : ℤ) - n ≤ M

/-- Upper limit `Λ(A, B) = limsup_{x → ∞} A(x) B(x) / x` over real `x`. -/
def upperRatio (A B : Set ℕ) : ℝ :=
  Filter.limsup (fun x : ℝ => ((count A ⌊x⌋₊ * count B ⌊x⌋₊ : ℕ) : ℝ) / x) atTop

/-- Lower limit of the integer excess `L(A, B) = liminf_{n → ∞} (A(n) B(n) - n)`. -/
def minExcess (A B : Set ℕ) : ℤ :=
  Filter.liminf (fun n : ℕ => (count A n * count B n : ℤ) - (n : ℤ)) atTop

/-- Left-shift of a subset of `ℕ` by `a₀`: `{n | n + a₀ ∈ A}`. -/
def shiftSet (A : Set ℕ) (a₀ : ℕ) : Set ℕ := {n | n + a₀ ∈ A}

/-- The canonical binary-in-base-4 set `E_bin = {∑ ε_i 4^i : ε_i ∈ {0, 1}}`. -/
def Ebin : Set ℕ := {n | ∀ k : ℕ, (n / 4 ^ k) % 4 < 2}

/-- Direct-sum modular factorization `C₀ ⊕ D₀ ≡ ℤ / Mℤ` with `0 ∈ C₀ ∩ D₀ ⊆ [0, M-1]`. -/
def IsModFactorization (M : ℕ) (C₀ D₀ : Finset ℕ) : Prop :=
  1 ≤ M ∧ 0 ∈ C₀ ∧ 0 ∈ D₀ ∧
  (∀ c ∈ C₀, c < M) ∧ (∀ d ∈ D₀, d < M) ∧
  C₀.card * D₀.card = M ∧
  ∀ c₁ ∈ C₀, ∀ c₂ ∈ C₀, ∀ d₁ ∈ D₀, ∀ d₂ ∈ D₀,
    (c₁ + d₁) % M = (c₂ + d₂) % M → c₁ = c₂ ∧ d₁ = d₂

/-- Modular binary lift `a₀ + C₀ + 2M · E_bin`. -/
def modBinaryA (a₀ M : ℕ) (C₀ : Finset ℕ) : Set ℕ :=
  {n | ∃ c ∈ C₀, ∃ e ∈ Ebin, n = a₀ + c + 2 * M * e}

/-- Modular binary lift `b₀ + D₀ + M · E_bin`. -/
def modBinaryB (b₀ M : ℕ) (D₀ : Finset ℕ) : Set ℕ :=
  {n | ∃ d ∈ D₀, ∃ e ∈ Ebin, n = b₀ + d + M * e}

/-- Largest element of `S ∩ [0, N]` (with `0` when empty). -/
def maxBelow (S : Set ℕ) (N : ℕ) : ℕ :=
  letI := Classical.decPred (· ∈ S)
  ((Finset.range (N + 1)).filter (· ∈ S)).sup id

/-- **Main Theorem (Spectral Gap and Exact Structural Rigidity — Preprint Theorem 1.2):**
Let `A, B ⊆ ℕ` be infinite almost perfect additive complements satisfying
`upperRatio A B < 8 / 5`. Set `a₀ = sInf A`, `b₀ = sInf B`, `A' = shiftSet A a₀`,
`B' = shiftSet B b₀`. Then:
1. `minExcess A' B' = 1`, and `∀ n : ℕ, rep A B n ≤ 1`;
2. There exist `M ≥ 1` and a direct-sum modular factorization `C₀ ⊕ D₀ ≡ ℤ/Mℤ`
   (`IsModFactorization M C₀ D₀`) such that (up to swapping `A` and `B`)
   `A = modBinaryA a₀ M C₀` and `B = modBinaryB b₀ M D₀`;
3. `upperRatio A B = 3 / 2`. -/
theorem main_theorem {A B : Set ℕ} (h : IsAlmostPerfect A B) (hΛ : upperRatio A B < 8 / 5) :
    let a₀ := sInf A
    let b₀ := sInf B
    let A' := shiftSet A a₀
    let B' := shiftSet B b₀
    minExcess A' B' = 1 ∧
    (∀ n : ℕ, rep A B n ≤ 1) ∧
    (∃ (M : ℕ) (C₀ D₀ : Finset ℕ),
      IsModFactorization M C₀ D₀ ∧
      ((A = modBinaryA a₀ M C₀ ∧ B = modBinaryB b₀ M D₀) ∨
       (B = modBinaryA b₀ M C₀ ∧ A = modBinaryB a₀ M D₀))) ∧
    upperRatio A B = 3 / 2 := by
  sorry

/-- **Exact Spectral Gap Theorem (Preprint Corollary 1.3; van Doorn–Liu–Tang Conjecture 1.3):**
For every infinite almost perfect additive complement pair `(A, B)`:
`upperRatio A B ∈ {3/2} ∪ [8/5, 2]`. -/
theorem spectral_gap_theorem {A B : Set ℕ} (h : IsAlmostPerfect A B) :
    upperRatio A B = 3 / 2 ∨ (8 / 5 ≤ upperRatio A B ∧ upperRatio A B ≤ 2) := by
  sorry

/-- **Complete Characterization (`↔`, Preprint Corollary 1.4):**
An arbitrary pair `A, B ⊆ ℕ` forms almost perfect additive complements with
`upperRatio A B < 8 / 5` if and only if `(A, B)` (up to swap) is an affine-shifted
modular binary lift `A = a₀ + C₀ + 2M·E_bin`, `B = b₀ + D₀ + M·E_bin` for some
direct-sum modular factorization `C₀ ⊕ D₀ ≡ ℤ/Mℤ`. -/
theorem characterization_iff (A B : Set ℕ) :
    (IsAlmostPerfect A B ∧ upperRatio A B < 8 / 5) ↔
    ∃ (a₀ b₀ M : ℕ) (C₀ D₀ : Finset ℕ),
      IsModFactorization M C₀ D₀ ∧
      ((A = modBinaryA a₀ M C₀ ∧ B = modBinaryB b₀ M D₀) ∨
       (B = modBinaryA b₀ M C₀ ∧ A = modBinaryB a₀ M D₀)) := by
  sorry

/-- **Converse Properties of Modular Binary Lifts (Preprint Proposition 2.3):**
Any modular binary lift `A = a₀ + C₀ + 2M·E_bin`, `B = b₀ + D₀ + M·E_bin` with
`C₀ ⊕ D₀ ≡ ℤ/Mℤ` is almost perfect, satisfies `r(n) ≤ 1` everywhere, has
`minExcess(A', B') = 1`, and has `upperRatio A B = 3 / 2`. -/
theorem modBinary_properties {a₀ b₀ M : ℕ} {C₀ D₀ : Finset ℕ}
    (hfac : IsModFactorization M C₀ D₀) :
    let A := modBinaryA a₀ M C₀
    let B := modBinaryB b₀ M D₀
    IsAlmostPerfect A B ∧
    (∀ n, rep A B n ≤ 1) ∧
    minExcess (modBinaryA 0 M C₀) (modBinaryB 0 M D₀) = 1 ∧
    upperRatio A B = 3 / 2 := by
  sorry

/-- **Canonical Binary Model Sharpness (Preprint Section 2; Chen–Fang 2011):**
Exact upper ratio of the canonical binary pair `(2·E_bin, E_bin)` equals `3 / 2`. -/
theorem upperRatio_ebin_eq_three_halves :
    upperRatio ((2 * ·) '' Ebin) Ebin = 3 / 2 := by
  sorry

/-- **General Upper Bound (Preprint Lemma 2.1(3)):**
Every infinite almost perfect additive complement pair satisfies `upperRatio A B ≤ 2`. -/
theorem upperRatio_le_two {A B : Set ℕ} (h : IsAlmostPerfect A B) :
    upperRatio A B ≤ 2 := by
  sorry

/-- **Step 1 Main Theorem (`exact_endpoint_asymptotics`, Preprint Theorem 3.6):**
Let `A, B ⊆ ℕ` be infinite almost perfect additive complements with `0 ∈ A ∩ B`,
`L = minExcess A B`, and `upperRatio A B < 8 / 5`. Then for every `ε > 0`, there exists
`N₁ : ℕ` such that for EVERY `N ≥ N₁` with `(count A N * count B N : ℤ) - N = L`, either:
* `|maxBelow A N - (2/3) * N| < ε * N` and `|maxBelow B N - (1/3) * N| < ε * N`, OR
* `|maxBelow B N - (2/3) * N| < ε * N` and `|maxBelow A N - (1/3) * N| < ε * N`. -/
theorem exact_endpoint_asymptotics {A B : Set ℕ} (h : IsAlmostPerfect A B)
    (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    (hΛ : upperRatio A B < 8 / 5) :
    let L := minExcess A B
    ∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ N ≥ N₁,
      (count A N * count B N : ℤ) - N = L →
      (|(maxBelow A N : ℝ) - (2 / 3 : ℝ) * N| < ε * N ∧
       |(maxBelow B N : ℝ) - (1 / 3 : ℝ) * N| < ε * N) ∨
      (|(maxBelow B N : ℝ) - (2 / 3 : ℝ) * N| < ε * N ∧
       |(maxBelow A N : ℝ) - (1 / 3 : ℝ) * N| < ε * N) := by
  sorry

/-- **Pure Polynomial Rigidity Theorem (Step 4, Preprint Theorem 6.3):**
Given `Q ∈ ℤ[X]` with `Q(0) = Q(1) = 1` and `B > 0`, there exists `K₀ ≥ 1` (depending only
on `Q` and `B`) such that any `F, F_K ∈ ℤ[X]` and `y : ℕ` satisfying:
* `∀ n < y, F.coeff n = 0` and `F.coeff y = 1`,
* `F ^ (2 ^ K₀) = Q ^ (2 ^ K₀ - 1) * F_K`,
* `∀ θ : ℝ, ‖F_K(e^{iθ})‖ ≤ B * 2 ^ K₀`,
must satisfy `F = X ^ y * Q`. -/
theorem pure_polynomial_rigidity (Q : ℤ[X]) (hQ0 : Q.coeff 0 = 1) (hQ1 : Q.eval 1 = 1)
    {B : ℝ} (hB : 0 < B) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧
      ∀ (y : ℕ) (F FK : ℤ[X]),
        (∀ n < y, F.coeff n = 0) →
        F.coeff y = 1 →
        F ^ (2 ^ K₀) = Q ^ (2 ^ K₀ - 1) * FK →
        (∀ θ : ℝ, ‖Polynomial.aeval (Complex.exp (Complex.I * θ)) FK‖ ≤ B * ((2 ^ K₀ : ℕ) : ℝ)) →
        F = Polynomial.X ^ y * Q := by
  sorry

end

end AdditiveComplementsGap
