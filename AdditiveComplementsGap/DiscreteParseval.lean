module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic

/-!
# Pure Polynomial Rigidity via UFD Divisibility and Discrete Parseval–AM-GM

This module proves the core algebraic-analytic engine of Step 4 (`pure_polynomial_rigidity`)
with **ZERO improper integrals** and **ZERO measure theory**:

Let `Q ∈ ℤ[X]` satisfy `Q(0) = Q(1) = 1`, and let `B > 0`. Then there exists `K₀ ≥ 1`
(depending ONLY on `Q` and `B`) such that for every `y : ℕ` and every `F, F_K ∈ ℤ[X]`:
if `∀ n < y, F.coeff n = 0`, `F.coeff y = 1`,
  `F ^ (2 ^ K₀) = Q ^ (2 ^ K₀ - 1) * F_K`,
and `‖F_K(e^{iθ})‖ ≤ B · 2^{K₀}` for all `θ ∈ ℝ`, then
  `F = X ^ y * Q`.

Proof ingredients:
1. **Primitivity + UFD divisibility (`dvd_of_pow_eq_pow_mul`):** `Q(0) = 1` implies `Q` is
   primitive; working in the UFD `ℚ[X]` with `2^{K₀} > deg Q` forces `Q ∣ F` in `ℚ[X]`,
   and Gauss's lemma pulls `Q ∣ F` back to `ℤ[X]`. Writing `F = X^y * Q * H̃` gives `H̃(0) = 1`.
2. **Shifted `M`-th roots of unity Discrete Parseval (`discrete_parseval_shifted`):**
   `∑_n (H̃.coeff n)^2 = (1/M) ∑_{k < M} ‖H̃(e^{i(θ₀ + 2πk/M)})‖^2` for `M > deg H̃`.
3. **Uniform circular distance lower bound (`norm_exp_sub_ge_circular_dist`):**
   `‖e^{iθ} - α‖ ≥ |wrapPi(θ - arg α)| / π` for ALL `α ∈ ℂ`.
4. **Finite pigeonhole shift (`exists_good_shift`) + AM-GM (`Real.geom_mean_le_arith_mean_weighted`)
   + telescoping `t^{1-p}` MVT bound (`telescoping_rpow_sum`):**
   forces `∑_n (H̃.coeff n)^2 < 2`, hence `H̃ = 1`!
-/

@[expose] public section

open scoped BigOperators
open Polynomial Complex Real

namespace AdditiveComplementsGap

noncomputable section

/-! ### Part 1: Primitivity and UFD Divisibility `Q ∣ F` in `ℤ[X]` -/

lemma primitive_of_coeff_zero_eq_one {Q : ℤ[X]} (hQ0 : Q.coeff 0 = 1) : Q.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rcases hr with ⟨P, hP⟩
  have h0 := congrArg (fun p : ℤ[X] => p.coeff 0) hP
  rw [hQ0, Polynomial.coeff_C_mul] at h0
  exact ⟨⟨r, P.coeff 0, h0.symm, by rw [mul_comm]; exact h0.symm⟩, rfl⟩

lemma dvd_of_pow_eq_pow_mul {Q F FK : ℤ[X]} (hQ0 : Q.coeff 0 = 1)
    {m : ℕ} (hm : Q.natDegree < m) (heq : F ^ m = Q ^ (m - 1) * FK) :
    Q ∣ F := by
  have hprim : Q.IsPrimitive := primitive_of_coeff_zero_eq_one hQ0
  have hQne : Q ≠ 0 := by intro h; rw [h] at hQ0; simp at hQ0
  -- Transfer to ℚ[X] via Gauss's lemma
  rw [hprim.dvd_iff_fraction_map_dvd_fraction_map ℚ]
  set Qq : ℚ[X] := Q.map (algebraMap ℤ ℚ)
  set Fq : ℚ[X] := F.map (algebraMap ℤ ℚ)
  set FKq : ℚ[X] := FK.map (algebraMap ℤ ℚ)
  have hQq_ne : Qq ≠ 0 := by
    intro h
    have := congrArg (fun p : ℚ[X] => p.coeff 0) h
    simp [Qq, hQ0] at this
  have heq_q : Fq ^ m = Qq ^ (m - 1) * FKq := by
    have := congrArg (Polynomial.map (algebraMap ℤ ℚ)) heq
    simpa [Qq, Fq, FKq, Polynomial.map_pow, Polynomial.map_mul] using this
  have hdeg_q : Qq.natDegree < m := by
    have hle : Qq.natDegree ≤ Q.natDegree := Polynomial.natDegree_map_le
    omega
  -- If Fq = 0, trivially Qq ∣ 0
  by_cases hFq0 : Fq = 0
  · rw [hFq0]; exact dvd_zero Qq
  -- In the UFD ℚ[X], check multiplicity of every irreducible factor p of Qq
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hQq_ne hFq0]
  rw [Multiset.le_iff_count]
  intro p
  by_cases hp : p ∈ UniqueFactorizationMonoid.normalizedFactors Qq
  · have hp_irr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
    have hp_deg : 1 ≤ p.natDegree := by
      have hnu : ¬ IsUnit p := hp_irr.not_isUnit
      by_contra hlt; push_neg at hlt
      have hd0 : p.natDegree = 0 := by omega
      have hp_ne : p ≠ 0 := hp_irr.ne_zero
      rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero] at hd0
      have hC := Polynomial.eq_C_of_degree_le_zero hd0
      rw [hC] at hp_ne hnu
      have hc0 : p.coeff 0 ≠ 0 := fun hc => hp_ne (by rw [hc, map_zero])
      exact hnu (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
    -- count p (normalizedFactors Qq) ≤ Qq.natDegree < m
    have hcnt_le : Multiset.count p (UniqueFactorizationMonoid.normalizedFactors Qq) ≤ Qq.natDegree := by
      have hdvd_pow : p ^ (Multiset.count p (UniqueFactorizationMonoid.normalizedFactors Qq)) ∣ Qq := by
        have hass := UniqueFactorizationMonoid.prod_normalizedFactors hQq_ne
        have hsub : Multiset.replicate (Multiset.count p (UniqueFactorizationMonoid.normalizedFactors Qq)) p ≤
            UniqueFactorizationMonoid.normalizedFactors Qq :=
          Multiset.le_iff_count.mpr fun q => by
            by_cases hqp : q = p
            · subst hqp; simp
            · rw [Multiset.count_replicate, if_neg (Ne.symm hqp)]; exact Nat.zero_le _
        have hprod := Multiset.prod_dvd_prod_of_le hsub
        rw [Multiset.prod_replicate] at hprod
        exact hprod.trans hass.dvd
      have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_pow hQq_ne
      rw [Polynomial.natDegree_pow] at hdeg_le
      nlinarith
    -- From Fq ^ m = Qq ^ (m - 1) * FKq, m * count(p, Fq) ≥ (m - 1) * count(p, Qq)
    have hFKq_ne : FKq ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at heq_q
      exact pow_ne_zero m hFq0 heq_q
    have hcnt_eq : Multiset.count p (UniqueFactorizationMonoid.normalizedFactors (Fq ^ m)) =
        Multiset.count p (UniqueFactorizationMonoid.normalizedFactors (Qq ^ (m - 1) * FKq)) := by
      rw [heq_q]
    have hL : Multiset.count p (UniqueFactorizationMonoid.normalizedFactors (Fq ^ m)) =
        m * Multiset.count p (UniqueFactorizationMonoid.normalizedFactors Fq) := by
      rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul]
    have hR : (m - 1) * Multiset.count p (UniqueFactorizationMonoid.normalizedFactors Qq) ≤
        Multiset.count p (UniqueFactorizationMonoid.normalizedFactors (Qq ^ (m - 1) * FKq)) := by
      rw [UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ hQq_ne) hFKq_ne,
          UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_add, Multiset.count_nsmul]
      omega
    have hineq : (m - 1) * Multiset.count p (UniqueFactorizationMonoid.normalizedFactors Qq) ≤
        m * Multiset.count p (UniqueFactorizationMonoid.normalizedFactors Fq) := by omega
    -- Since count(p, Qq) < m, (m - 1) * e ≤ m * f forces e ≤ f!
    set cQ := Multiset.count p (UniqueFactorizationMonoid.normalizedFactors Qq)
    set cF := Multiset.count p (UniqueFactorizationMonoid.normalizedFactors Fq)
    have hcQ_lt : cQ < m := lt_of_le_of_lt hcnt_le hdeg_q
    by_contra hlt
    have h1 : cF + 1 ≤ cQ := by omega
    have h2 : m * (cF + 1) ≤ m * cQ := Nat.mul_le_mul_left m h1
    have h3 : (m - 1) * cQ + cQ = m * cQ := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    have h4 : m * (cF + 1) = m * cF + m := Nat.mul_succ m cF
    omega
  · rw [Multiset.count_eq_zero.mpr hp]
    exact Nat.zero_le _

/-! ### Part 2: Shifted `M`-th Roots of Unity Discrete Parseval -/

/-- Orthogonality of shifted `M`-th roots of unity:
`∑_{k < M} exp(I * (θ₀ + 2πk/M) * d) = 0` for `0 < d < M`. -/
lemma sum_roots_unity_eq_zero {M d : ℕ} (hd0 : 0 < d) (hdM : d < M) :
    ∑ k ∈ Finset.range M, Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * (d : ℝ) / (M : ℝ))) = 0 := by
  let ω : ℂ := Complex.exp (Complex.I * (2 * Real.pi * (d : ℝ) / (M : ℝ)))
  have hterm : ∀ k : ℕ,
      Complex.exp (Complex.I * (2 * Real.pi * (k : ℝ) * (d : ℝ) / (M : ℝ))) = ω ^ k := by
    intro k
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hterm]
  have hω_ne : ω ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hIm : 2 * Real.pi * (d : ℝ) / (M : ℝ) = (n : ℝ) * (2 * Real.pi) := by
      have h1' := congrArg Complex.im hn
      simp [Complex.I_im, Complex.I_re] at h1'
      linarith
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hd_eq : (d : ℝ) = (n : ℝ) * (M : ℝ) := by
      have : 2 * Real.pi * (d : ℝ) = (n : ℝ) * (2 * Real.pi) * (M : ℝ) := by
        exact (div_eq_iff (ne_of_gt hMpos)).mp hIm
      nlinarith
    have hlt : (0 : ℝ) < (d : ℝ) ∧ (d : ℝ) < (M : ℝ) := ⟨by exact_mod_cast hd0, by exact_mod_cast hdM⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
    have hn_lt : (n : ℝ) < 1 := by nlinarith
    have hn1 : (1 : ℤ) ≤ n := by
      have : (0 : ℤ) < n := by exact_mod_cast hn_pos
      omega
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith
  have hωM : ω ^ M = 1 := by
    rw [← Complex.exp_nat_mul]
    have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have hexp : (M : ℂ) * (Complex.I * (2 * Real.pi * (d : ℝ) / (M : ℝ))) =
        (d : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  have hgeom := mul_geom_sum ω M
  rw [hωM, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hω_ne)

/-- **Shifted Discrete Parseval Identity:**
For any `H : ℤ[X]`, `M > H.natDegree`, and `θ₀ : ℝ`:
`∑_{n ≤ deg H} (H.coeff n)^2 = (1/M) ∑_{k < M} ‖H(e^{i(θ₀ + 2πk/M)})‖^2`. -/
theorem discrete_parseval_shifted (H : ℤ[X]) {M : ℕ} (hM : H.natDegree < M) (θ₀ : ℝ) :
    ∑ n ∈ Finset.range (H.natDegree + 1), ((H.coeff n : ℝ) ^ 2) =
      (1 / (M : ℝ)) * ∑ k ∈ Finset.range M,
        ‖Polynomial.aeval (Complex.exp (Complex.I * ((θ₀ + 2 * Real.pi * (k : ℝ) / (M : ℝ) : ℝ) : ℂ))) H‖ ^ 2 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  -- Express RHS as real part of complex double sum
  let z : ℕ → ℂ := fun k => Complex.exp (Complex.I * ((θ₀ + 2 * Real.pi * (k : ℝ) / (M : ℝ) : ℝ) : ℂ))
  have hz_eval : ∀ k, Polynomial.aeval (z k) H =
      ∑ n ∈ Finset.range (H.natDegree + 1), (H.coeff n : ℂ) * (z k) ^ n := by
    intro k
    rw [Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [Algebra.smul_def]
  have hz_conj : ∀ k (n : ℕ), starRingEnd ℂ ((z k) ^ n) =
      Complex.exp (-(Complex.I * ((n : ℂ) * ((θ₀ + 2 * Real.pi * (k : ℝ) / (M : ℝ) : ℝ) : ℂ)))) := by
    intro k n
    rw [map_pow]
    dsimp only [z]
    rw [← Complex.exp_conj, ← Complex.exp_nat_mul]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hnorm_sq : ∀ k, ((‖Polynomial.aeval (z k) H‖ ^ 2 : ℝ) : ℂ) =
      ∑ n₁ ∈ Finset.range (H.natDegree + 1), ∑ n₂ ∈ Finset.range (H.natDegree + 1),
        (H.coeff n₁ : ℂ) * (H.coeff n₂ : ℂ) * ((z k) ^ n₁ * starRingEnd ℂ ((z k) ^ n₂)) := by
    intro k
    rw [Complex.ofReal_pow, ← Complex.mul_conj', hz_eval k, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    rw [map_mul, map_intCast]
    ring
  -- Sum over k ∈ range M in ℂ
  have hsum_C : (∑ k ∈ Finset.range M, ((‖Polynomial.aeval (z k) H‖ ^ 2 : ℝ) : ℂ)) =
      (M : ℂ) * ∑ n ∈ Finset.range (H.natDegree + 1), ((H.coeff n : ℂ) ^ 2) := by
    simp_rw [hnorm_sq]
    rw [Finset.sum_comm]
    have hswap : ∀ n₁ ∈ Finset.range (H.natDegree + 1),
        ∑ k ∈ Finset.range M, ∑ n₂ ∈ Finset.range (H.natDegree + 1),
          (H.coeff n₁ : ℂ) * (H.coeff n₂ : ℂ) * ((z k) ^ n₁ * starRingEnd ℂ ((z k) ^ n₂)) =
        ∑ n₂ ∈ Finset.range (H.natDegree + 1),
          (H.coeff n₁ : ℂ) * (H.coeff n₂ : ℂ) *
            ∑ k ∈ Finset.range M, ((z k) ^ n₁ * starRingEnd ℂ ((z k) ^ n₂)) := by
      intro n₁ _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
    have hn₁_lt : n₁ < M := by have := Finset.mem_range.mp hn₁; omega
    rw [Finset.sum_eq_single n₁]
    · -- Diagonal term n₂ = n₁: (z k)^n₁ * conj((z k)^n₁) = 1
      have hdiag : ∀ k, (z k) ^ n₁ * starRingEnd ℂ ((z k) ^ n₁) = 1 := by
        intro k
        rw [hz_conj k n₁, show (z k) ^ n₁ =
            Complex.exp (Complex.I * ((n₁ : ℂ) * ((θ₀ + 2 * Real.pi * (k : ℝ) / (M : ℝ) : ℝ) : ℂ))) by
          dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; ring]
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      simp_rw [hdiag, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      ring
    · -- Off-diagonal n₂ ≠ n₁: sum over k vanishes
      intro n₂ hn₂ hne
      have hn₂_lt : n₂ < M := by have := Finset.mem_range.mp hn₂; omega
      suffices horth : ∑ k ∈ Finset.range M, ((z k) ^ n₁ * starRingEnd ℂ ((z k) ^ n₂)) = 0 by
        rw [horth, mul_zero]
      have hprod : ∀ k, (z k) ^ n₁ * starRingEnd ℂ ((z k) ^ n₂) =
          Complex.exp (Complex.I * (((n₁ : ℂ) - (n₂ : ℂ)) * (θ₀ : ℂ))) *
          Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (k : ℂ) * ((n₁ : ℂ) - (n₂ : ℂ)) / (M : ℂ))) := by
        intro k
        rw [hz_conj k n₂, show (z k) ^ n₁ =
            Complex.exp (Complex.I * ((n₁ : ℂ) * ((θ₀ + 2 * Real.pi * (k : ℝ) / (M : ℝ) : ℝ) : ℂ))) by
          dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; ring]
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      simp_rw [hprod, ← Finset.mul_sum]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- n₂ < n₁: d = n₁ - n₂ > 0
        have hd : 0 < n₁ - n₂ ∧ n₁ - n₂ < M := ⟨by omega, by omega⟩
        have hcast : ((n₁ : ℂ) - (n₂ : ℂ)) = ((n₁ - n₂ : ℕ) : ℂ) := by
          rw [Nat.cast_sub (le_of_lt hlt)]
        have hsum0 : ∑ k ∈ Finset.range M,
            Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (k : ℂ) * ((n₁ : ℂ) - (n₂ : ℂ)) / (M : ℂ))) = 0 := by
          simp_rw [hcast]
          simpa only [Complex.ofReal_natCast] using sum_roots_unity_eq_zero hd.1 hd.2
        rw [hsum0, mul_zero]
      · -- n₁ < n₂: take complex conjugate of d = n₂ - n₁ > 0
        have hd : 0 < n₂ - n₁ ∧ n₂ - n₁ < M := ⟨by omega, by omega⟩
        have hcast : ((n₁ : ℂ) - (n₂ : ℂ)) = -(((n₂ - n₁ : ℕ) : ℂ)) := by
          rw [Nat.cast_sub (le_of_lt hgt)]; ring
        have hconj_sum : ∑ k ∈ Finset.range M,
            Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (k : ℂ) * ((n₁ : ℂ) - (n₂ : ℂ)) / (M : ℂ))) =
            starRingEnd ℂ (∑ k ∈ Finset.range M,
              Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (k : ℂ) * ((n₂ - n₁ : ℕ) : ℂ) / (M : ℂ)))) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Complex.exp_conj, hcast]
          congr 1
          simp only [map_mul, map_div₀, map_ofNat, Complex.conj_I, Complex.conj_ofReal, map_natCast]
          ring
        have hsum0 : ∑ k ∈ Finset.range M,
            Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (k : ℂ) * ((n₂ - n₁ : ℕ) : ℂ) / (M : ℂ))) = 0 := by
          simpa only [Complex.ofReal_natCast] using sum_roots_unity_eq_zero hd.1 hd.2
        rw [hconj_sum, hsum0, map_zero, mul_zero]
    · intro hn; exact absurd hn₁ hn
  -- Take real parts of hsum_C and divide by M
  have hre := congrArg Complex.re hsum_C
  have hreL : (∑ k ∈ Finset.range M, ((‖Polynomial.aeval (z k) H‖ ^ 2 : ℝ) : ℂ)).re =
      ∑ k ∈ Finset.range M, ‖Polynomial.aeval (z k) H‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => Complex.ofReal_re _
  have hreR : ((M : ℂ) * ∑ n ∈ Finset.range (H.natDegree + 1), ((H.coeff n : ℂ) ^ 2)).re =
      (M : ℝ) * ∑ n ∈ Finset.range (H.natDegree + 1), ((H.coeff n : ℝ) ^ 2) := by
    have hcast : (M : ℂ) * ∑ n ∈ Finset.range (H.natDegree + 1), ((H.coeff n : ℂ) ^ 2) =
        (((M : ℝ) * ∑ n ∈ Finset.range (H.natDegree + 1), ((H.coeff n : ℝ) ^ 2) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  rw [hreL, hreR] at hre
  rw [one_div, inv_mul_eq_div, eq_div_iff (ne_of_gt hMpos), mul_comm]
  exact hre.symm

/-! ### Part 3: Uniform Circular Distance Lower Bound & Telescoping Sum -/

/-- Wrap any real angle `x` into `(-π, π]`. -/
def wrapPi (x : ℝ) : ℝ :=
  x - 2 * Real.pi * ⌈(x - Real.pi) / (2 * Real.pi)⌉

lemma wrapPi_mem_Ioc (x : ℝ) : -Real.pi < wrapPi x ∧ wrapPi x ≤ Real.pi := by
  unfold wrapPi
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h1 := Int.le_ceil ((x - Real.pi) / (2 * Real.pi))
  have h2 := Int.ceil_lt_add_one ((x - Real.pi) / (2 * Real.pi))
  rw [div_le_iff₀ h2pi] at h1
  have h2' : ((⌈(x - Real.pi) / (2 * Real.pi)⌉ : ℝ) - 1) * (2 * Real.pi) < x - Real.pi := by
    have : (⌈(x - Real.pi) / (2 * Real.pi)⌉ : ℝ) - 1 < (x - Real.pi) / (2 * Real.pi) := by linarith
    exact (lt_div_iff₀ h2pi).mp this
  constructor <;> nlinarith

lemma exp_wrapPi_eq (x : ℝ) :
    Complex.exp (Complex.I * wrapPi x) = Complex.exp (Complex.I * x) := by
  unfold wrapPi
  set k : ℤ := -⌈(x - Real.pi) / (2 * Real.pi)⌉
  have h : Complex.I * ((x - 2 * Real.pi * (⌈(x - Real.pi) / (2 * Real.pi)⌉ : ℝ) : ℝ) : ℂ) =
      Complex.I * (x : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    dsimp [k]; push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Uniform lower bound `‖e^{iθ} - α‖ ≥ |wrapPi(θ - arg α)| / π` for ALL `θ ∈ ℝ`, `α ∈ ℂ`. -/
lemma norm_exp_sub_ge_circular_dist (θ : ℝ) (α : ℂ) :
    |wrapPi (θ - Complex.arg α)| / Real.pi ≤ ‖Complex.exp (Complex.I * θ) - α‖ := by
  set φ := Complex.arg α
  set ρ := ‖α‖
  set u := wrapPi (θ - φ)
  have hu := wrapPi_mem_Ioc (θ - φ)
  have hα : α = (ρ : ℂ) * Complex.exp (Complex.I * φ) := by
    have := Complex.norm_mul_exp_arg_mul_I α
    simpa [ρ, φ, mul_comm] using this.symm
  have hnorm_eq' : ‖Complex.exp (Complex.I * θ) - α‖ = ‖Complex.exp (Complex.I * u) - (ρ : ℂ)‖ := by
    rw [hα]
    have hfac : Complex.exp (Complex.I * (θ : ℂ)) - (ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) =
        Complex.exp ((φ : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ)) - (ρ : ℂ)) := by
      rw [mul_sub, ← Complex.exp_add]; congr 1
      · congr 1; push_cast; ring
      · rw [mul_comm (ρ : ℂ)]; congr 1; congr 1; ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← exp_wrapPi_eq (θ - φ)]
  rw [hnorm_eq']
  have hsq : ‖Complex.exp (Complex.I * u) - (ρ : ℂ)‖ ^ 2 =
      (Real.cos u - ρ) ^ 2 + (Real.sin u) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hexp : Complex.exp (Complex.I * u) = Complex.cos u + Complex.sin u * Complex.I := by
      rw [mul_comm Complex.I, Complex.exp_mul_I]
    rw [hexp]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    ring
  have hρ_nn : 0 ≤ ρ := norm_nonneg α
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have habs_le : |u| ≤ Real.pi := abs_le.mpr ⟨le_of_lt hu.1, hu.2⟩
  by_cases hhalf : |u| ≤ Real.pi / 2
  · -- |u| ≤ π/2: ‖e^{iu} - ρ‖ ≥ |sin u| = sin |u| ≥ (2/π) |u| ≥ |u| / π
    have hsin_ge : (2 / Real.pi) * |u| ≤ Real.sin |u| :=
      Real.mul_le_sin (abs_nonneg u) hhalf
    have hsin_abs : Real.sin |u| = |Real.sin u| := by
      rcases le_or_gt 0 u with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [hu.2]))]
      · have hsn : 0 ≤ Real.sin (-u) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hu.1])
        rw [Real.sin_neg] at hsn
        rw [abs_of_neg h0, Real.sin_neg, abs_of_nonpos (by linarith)]
    have h1 : |u| / Real.pi ≤ |Real.sin u| := by
      rw [← hsin_abs]
      have : |u| / Real.pi ≤ (2 / Real.pi) * |u| := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hpi_pos]; linarith [abs_nonneg u]
      linarith
    have h2 : |Real.sin u| ≤ ‖Complex.exp (Complex.I * u) - (ρ : ℂ)‖ := by
      rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, hsq]
      linarith [sq_nonneg (Real.cos u - ρ)]
    linarith
  · -- π/2 < |u| ≤ π: cos u ≤ 0 and ρ ≥ 0, so (cos u - ρ)^2 ≥ cos^2 u, hence norm ≥ 1 ≥ |u|/π
    push_neg at hhalf
    have hcos_le : Real.cos u ≤ 0 := by
      have hcos_abs : Real.cos |u| = Real.cos u := Real.cos_abs u
      rw [← hcos_abs]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_lt hhalf) (by linarith [habs_le])
    have hge1 : 1 ≤ ‖Complex.exp (Complex.I * u) - (ρ : ℂ)‖ := by
      rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), one_pow, hsq]
      have hcs : Real.cos u ^ 2 + Real.sin u ^ 2 = 1 := Real.cos_sq_add_sin_sq u
      nlinarith
    have hle1 : |u| / Real.pi ≤ 1 := (div_le_one hpi_pos).mpr habs_le
    linarith

/-- Telescoping MVT bound: for `0 < p < 1` and `L ≥ 1`,
`(1 / L) * ∑_{j < L} ((j + 1) / L) ^ (-p) ≤ 1 / (1 - p)`. -/
lemma telescoping_rpow_sum {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {L : ℕ} (hL : 1 ≤ L) :
    (1 / (L : ℝ)) * ∑ j ∈ Finset.range L, (((j + 1 : ℝ) / (L : ℝ)) ^ (-p)) ≤ 1 / (1 - p) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have h1p : 0 < 1 - p := by linarith
  -- Prove for every j : ℕ, (1 - p) * (j + 1)^(-p) ≤ (j + 1)^(1 - p) - j^(1 - p)
  have hterm : ∀ j : ℕ, (1 - p) * ((j + 1 : ℝ) ^ (-p)) ≤
      ((j + 1 : ℝ) ^ (1 - p)) - ((j : ℝ) ^ (1 - p)) := by
    intro j
    rcases eq_or_ne j 0 with rfl | hjne
    · simp only [Nat.cast_zero, zero_add, Real.one_rpow, Real.zero_rpow (ne_of_gt h1p), sub_zero, mul_one]
      linarith
    · have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hjne)
      have hlt : (j : ℝ) < (j : ℝ) + 1 := by linarith
      have hcont : ContinuousOn (fun t : ℝ => t ^ (1 - p)) (Set.Icc (j : ℝ) ((j : ℝ) + 1)) := by
        intro t ht
        exact (Real.continuousAt_rpow_const t (1 - p) (Or.inl (ne_of_gt (lt_of_lt_of_le hjpos ht.1)))).continuousWithinAt
      have hderiv : ∀ t ∈ Set.Ioo (j : ℝ) ((j : ℝ) + 1),
          HasDerivAt (fun x : ℝ => x ^ (1 - p)) ((1 - p) * t ^ (-p)) t := by
        intro t ht
        have htpos : 0 < t := lt_trans hjpos ht.1
        have hd := Real.hasDerivAt_rpow_const (x := t) (p := 1 - p) (Or.inl (ne_of_gt htpos))
        simpa [show (1 - p) - 1 = -p by ring] using hd
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - p))
        (fun t => (1 - p) * t ^ (-p)) hlt hcont hderiv
      have hcpos : 0 < c := lt_trans hjpos hc.1
      have hcle : c ≤ (j : ℝ) + 1 := le_of_lt hc.2
      have hpow_ge : ((j : ℝ) + 1) ^ (-p) ≤ c ^ (-p) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (le_of_lt hcpos)]
        exact inv_anti₀ (Real.rpow_pos_of_pos hcpos p) (Real.rpow_le_rpow (le_of_lt hcpos) hcle (le_of_lt hp0))
      have hsub1 : ((j : ℝ) + 1) - (j : ℝ) = 1 := by ring
      rw [hsub1, div_one] at hslope
      nlinarith
  -- Sum over j ∈ range L: (1 - p) * ∑ (j+1)^(-p) ≤ L^(1 - p)
  have hsum : (1 - p) * ∑ j ∈ Finset.range L, ((j + 1 : ℝ) ^ (-p)) ≤ (L : ℝ) ^ (1 - p) := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range L, (1 - p) * ((j + 1 : ℝ) ^ (-p))
        ≤ ∑ j ∈ Finset.range L, (((j + 1 : ℝ) ^ (1 - p)) - ((j : ℝ) ^ (1 - p))) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = ((L : ℝ) ^ (1 - p)) - ((0 : ℝ) ^ (1 - p)) := by
          have := Finset.sum_range_sub (fun j : ℕ => ((j : ℝ) ^ (1 - p))) L
          simpa [Nat.cast_add, Nat.cast_one] using this
      _ = (L : ℝ) ^ (1 - p) := by rw [Real.zero_rpow (ne_of_gt h1p), sub_zero]
  -- Rewrite ((j+1)/L)^(-p) = L^p * (j+1)^(-p)
  have hfactor : ∑ j ∈ Finset.range L, (((j + 1 : ℝ) / (L : ℝ)) ^ (-p)) =
      (L : ℝ) ^ p * ∑ j ∈ Finset.range L, ((j + 1 : ℝ) ^ (-p)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.div_rpow (by positivity) (le_of_lt hLpos), Real.rpow_neg (le_of_lt hLpos),
        div_inv_eq_mul, mul_comm]
  rw [hfactor]
  have hLp : (L : ℝ) ^ p * (L : ℝ) ^ (1 - p) = (L : ℝ) := by
    rw [← Real.rpow_add hLpos, show p + (1 - p) = 1 by ring, Real.rpow_one]
  rw [one_div, inv_mul_eq_div, div_le_div_iff₀ hLpos h1p, one_mul]
  calc (L : ℝ) ^ p * (∑ j ∈ Finset.range L, (j + 1 : ℝ) ^ (-p)) * (1 - p)
      = (L : ℝ) ^ p * ((1 - p) * ∑ j ∈ Finset.range L, (j + 1 : ℝ) ^ (-p)) := by ring
    _ ≤ (L : ℝ) ^ p * (L : ℝ) ^ (1 - p) := by gcongr
    _ = (L : ℝ) := hLp

/-- Finite pigeonhole: given `s` angles `φ : Fin s → ℝ` and `M ≥ 1`, there exists `θ₀ ∈ [0, 2π/M)`
such that for EVERY `r : Fin s` and EVERY `k : ℕ`,
`|wrapPi(θ₀ + 2πk/M - φ r)| ≥ π / ((s + 1) * M)`. -/
lemma exists_good_shift {s : ℕ} (φ : Fin s → ℝ) {M : ℕ} (hM : 1 ≤ M) :
    ∃ θ₀ : ℝ, ∀ (r : Fin s) (k : ℕ),
      Real.pi / (((s + 1 : ℕ) : ℝ) * (M : ℝ)) ≤
        |wrapPi (θ₀ + 2 * Real.pi * (k : ℝ) / (M : ℝ) - φ r)| := by
  let step : ℝ := 2 * Real.pi / (M : ℝ)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hstep_pos : 0 < step := by dsimp [step]; positivity
  let δ : ℝ := step / (2 * ((s + 1 : ℕ) : ℝ))
  have hδ_eq : δ = Real.pi / (((s + 1 : ℕ) : ℝ) * (M : ℝ)) := by
    dsimp [δ, step]; field_simp
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  -- Candidate points c_t = t * (step / (s + 1)) for t ∈ Fin (s + 1)
  let cand : Fin (s + 1) → ℝ := fun t => (t.1 : ℝ) * (step / ((s + 1 : ℕ) : ℝ))
  -- Circular distance mod `step`
  let distMod : ℝ → ℝ → ℝ := fun x y =>
    |x - y - step * ⌈(x - y - step / 2) / step⌉|
  -- For each r : Fin s, at most ONE t : Fin (s + 1) can have distMod (cand t) (φ r) < δ
  have huniq : ∀ r : Fin s, ∀ t₁ t₂ : Fin (s + 1),
      distMod (cand t₁) (φ r) < δ → distMod (cand t₂) (φ r) < δ → t₁ = t₂ := by
    intro r t₁ t₂ h₁ h₂
    by_contra hne
    -- Let m₁, m₂ be the ceiling integers; then |(cand t₁ - cand t₂) - step * (m₁ - m₂)| < 2δ = step / (s + 1)
    let m₁ : ℤ := ⌈(cand t₁ - φ r - step / 2) / step⌉
    let m₂ : ℤ := ⌈(cand t₂ - φ r - step / 2) / step⌉
    have hdiff : |(cand t₁ - cand t₂) - step * ((m₁ - m₂ : ℤ) : ℝ)| < 2 * δ := by
      have hrewrite : (cand t₁ - cand t₂) - step * ((m₁ - m₂ : ℤ) : ℝ) =
          (cand t₁ - φ r - step * (m₁ : ℝ)) - (cand t₂ - φ r - step * (m₂ : ℝ)) := by
        push_cast; ring
      rw [hrewrite]
      calc |(cand t₁ - φ r - step * (m₁ : ℝ)) - (cand t₂ - φ r - step * (m₂ : ℝ))|
          ≤ |cand t₁ - φ r - step * (m₁ : ℝ)| + |cand t₂ - φ r - step * (m₂ : ℝ)| := abs_sub _ _
        _ < δ + δ := add_lt_add h₁ h₂
        _ = 2 * δ := by ring
    -- Express cand t₁ - cand t₂ - step * (m₁ - m₂) as (step / (s+1)) * ((t₁ - t₂) - (s+1)*(m₁ - m₂))
    let q : ℤ := ((t₁.1 : ℤ) - (t₂.1 : ℤ)) - ((s + 1 : ℕ) : ℤ) * (m₁ - m₂)
    have hq_ne : q ≠ 0 := by
      intro hq0
      have hdvd : ((s + 1 : ℕ) : ℤ) ∣ ((t₁.1 : ℤ) - (t₂.1 : ℤ)) :=
        ⟨m₁ - m₂, by dsimp [q] at hq0; push_cast at hq0 ⊢; linarith⟩
      have habs : |((t₁.1 : ℤ) - (t₂.1 : ℤ))| < ((s + 1 : ℕ) : ℤ) := by
        have h1 := t₁.2; have h2 := t₂.2; rw [abs_lt]; omega
      have hzero : (t₁.1 : ℤ) - (t₂.1 : ℤ) = 0 := by
        rcases hdvd with ⟨k, hk⟩
        have : k = 0 := by
          by_contra hk0
          have hk1 : 1 ≤ |k| := Int.one_le_abs hk0
          have : ((s + 1 : ℕ) : ℤ) ≤ |((s + 1 : ℕ) : ℤ) * k| := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < ((s + 1 : ℕ) : ℤ))]
            nlinarith
          rw [← hk] at this
          omega
        rw [this, mul_zero] at hk; exact hk
      exact hne (Fin.ext (by omega))
    have hq_ge : (1 : ℝ) ≤ |(q : ℝ)| := by
      have : (1 : ℤ) ≤ |q| := Int.one_le_abs hq_ne
      exact_mod_cast this
    have hval : (cand t₁ - cand t₂) - step * ((m₁ - m₂ : ℤ) : ℝ) =
        (step / ((s + 1 : ℕ) : ℝ)) * (q : ℝ) := by
      dsimp [cand, q]; push_cast; field_simp
    rw [hval, abs_mul, abs_of_pos (by positivity : 0 < step / ((s + 1 : ℕ) : ℝ))] at hdiff
    have h2δ : 2 * δ = step / ((s + 1 : ℕ) : ℝ) := by dsimp [δ]; ring
    rw [h2δ] at hdiff
    nlinarith [show 0 < step / ((s + 1 : ℕ) : ℝ) by positivity]
  -- By pigeonhole, some t : Fin (s + 1) satisfies ∀ r, δ ≤ distMod (cand t) (φ r)
  classical
  let bad : Finset (Fin (s + 1)) :=
    Finset.univ.filter (fun t => ∃ r : Fin s, distMod (cand t) (φ r) < δ)
  have hbad_card : bad.card ≤ s := by
    -- Cleanly handle s = 0 vs s ≥ 1!
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · have hbe : bad = ∅ := by
        ext t; simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨r, _⟩; exact Fin.elim0 r
      simp [hbe]
    · let g : Fin (s + 1) → Fin s := fun t =>
        if h : ∃ r : Fin s, distMod (cand t) (φ r) < δ then Classical.choose h else ⟨0, hs_pos⟩
      have hinj : Set.InjOn g (bad : Set (Fin (s + 1))) := by
        intro t₁ ht₁ t₂ ht₂ hgeq
        have h1 : ∃ r : Fin s, distMod (cand t₁) (φ r) < δ := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
        have h2 : ∃ r : Fin s, distMod (cand t₂) (φ r) < δ := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2
        have hg1 : g t₁ = Classical.choose h1 := dif_pos h1
        have hg2 : g t₂ = Classical.choose h2 := dif_pos h2
        have hr1 : distMod (cand t₁) (φ (g t₁)) < δ := by rw [hg1]; exact Classical.choose_spec h1
        have hr2 : distMod (cand t₂) (φ (g t₁)) < δ := by rw [hgeq, hg2]; exact Classical.choose_spec h2
        exact huniq (g t₁) t₁ t₂ hr1 hr2
      calc bad.card = (bad.image g).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = s := Fintype.card_fin s
  have hne : (Finset.univ \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin (s + 1))) ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hc := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hc
    omega
  obtain ⟨t₀, ht₀⟩ := hne
  have hgood : ∀ r : Fin s, δ ≤ distMod (cand t₀) (φ r) := by
    intro r
    have hnot : t₀ ∉ bad := (Finset.mem_sdiff.mp ht₀).2
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_lt] at hnot
    exact hnot r
  refine ⟨cand t₀, fun r k => ?_⟩
  rw [← hδ_eq]
  -- Show distMod (cand t₀) (φ r) ≤ |wrapPi (cand t₀ + 2πk/M - φ r)|
  -- Notice wrapPi(cand t₀ + k*step - φ r) = (cand t₀ - φ r) - step * m for an integer m = M*ceil - k!
  let w := wrapPi (cand t₀ + 2 * Real.pi * (k : ℝ) / (M : ℝ) - φ r)
  let m_w : ℤ := (M : ℤ) * ⌈(cand t₀ + 2 * Real.pi * (k : ℝ) / (M : ℝ) - φ r - Real.pi) / (2 * Real.pi)⌉ - (k : ℤ)
  have hw_eq : w = (cand t₀ - φ r) - step * (m_w : ℝ) := by
    dsimp [w, wrapPi, step, m_w]
    push_cast; field_simp; ring
  -- And distMod (cand t₀) (φ r) = inf_{m ∈ ℤ} |cand t₀ - φ r - step * m| ≤ |w|!
  have hmin : distMod (cand t₀) (φ r) ≤ |(cand t₀ - φ r) - step * (m_w : ℝ)| := by
    dsimp [distMod]
    set m₀ : ℤ := ⌈(cand t₀ - φ r - step / 2) / step⌉
    have h1 := Int.le_ceil ((cand t₀ - φ r - step / 2) / step)
    have h2 := Int.ceil_lt_add_one ((cand t₀ - φ r - step / 2) / step)
    have hm₀_lo : -(step / 2) < (cand t₀ - φ r) - step * (m₀ : ℝ) := by
      have : (m₀ : ℝ) - 1 < (cand t₀ - φ r - step / 2) / step := by linarith
      have := (lt_div_iff₀ hstep_pos).mp this
      nlinarith
    have hm₀_hi : (cand t₀ - φ r) - step * (m₀ : ℝ) ≤ step / 2 := by
      have := (div_le_iff₀ hstep_pos).mp h1
      nlinarith
    rcases eq_or_ne m_w m₀ with h_eq | hne_m
    · rw [h_eq]
    · have hge1 : (1 : ℝ) ≤ |(m₀ - m_w : ℤ)| := by
        have : (1 : ℤ) ≤ |m₀ - m_w| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hne_m))
        exact_mod_cast this
      have habs_m₀ : |(cand t₀ - φ r) - step * (m₀ : ℝ)| ≤ step / 2 :=
        abs_le.mpr ⟨le_of_lt hm₀_lo, hm₀_hi⟩
      have habs_mw : step / 2 ≤ |(cand t₀ - φ r) - step * (m_w : ℝ)| := by
        have hstep_ge : step ≤ |step * ((m₀ : ℝ) - (m_w : ℝ))| := by
          rw [abs_mul, abs_of_pos hstep_pos]
          have : (1 : ℝ) ≤ |(m₀ : ℝ) - (m_w : ℝ)| := by exact_mod_cast hge1
          nlinarith
        have htri : |step * ((m₀ : ℝ) - (m_w : ℝ))| ≤
            |(cand t₀ - φ r) - step * (m₀ : ℝ)| + |(cand t₀ - φ r) - step * (m_w : ℝ)| := by
          have heq : step * ((m₀ : ℝ) - (m_w : ℝ)) =
              ((cand t₀ - φ r) - step * (m_w : ℝ)) - ((cand t₀ - φ r) - step * (m₀ : ℝ)) := by ring
          rw [heq]
          calc |((cand t₀ - φ r) - step * (m_w : ℝ)) - ((cand t₀ - φ r) - step * (m₀ : ℝ))|
              ≤ |(cand t₀ - φ r) - step * (m_w : ℝ)| + |(cand t₀ - φ r) - step * (m₀ : ℝ)| := abs_sub _ _
            _ = _ := add_comm _ _
        linarith
      linarith
  rw [← hw_eq] at hmin
  exact le_trans (hgood r) hmin

/-- Key single-root discrete average bound for even `M = 2 * L`:
If every `k < 2 * L` has `|wrapPi(θ₀ + 2πk/(2L) - φ)| ≥ π / ((s+1)*(2L))`, then for `0 < p < 1`:
`(1 / (2L)) * ∑_{k < 2L} (|wrapPi(θ₀ + 2πk/(2L) - φ)| / π) ^ (-p) ≤ 2 * (s + 1)^p / (2L)^(1 - p) + 1 / (1 - p)`. -/
lemma single_root_discrete_avg_bound {s L : ℕ} (hL : 1 ≤ L) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (θ₀ φ : ℝ)
    (hgood : ∀ k : ℕ, Real.pi / (((s + 1 : ℕ) : ℝ) * ((2 * L : ℕ) : ℝ)) ≤
      |wrapPi (θ₀ + 2 * Real.pi * (k : ℝ) / ((2 * L : ℕ) : ℝ) - φ)|) :
    (1 / ((2 * L : ℕ) : ℝ)) * ∑ k ∈ Finset.range (2 * L),
      (|wrapPi (θ₀ + 2 * Real.pi * (k : ℝ) / ((2 * L : ℕ) : ℝ) - φ)| / Real.pi) ^ (-p) ≤
    2 * (((s + 1 : ℕ) : ℝ) ^ p) / (((2 * L : ℕ) : ℝ) ^ (1 - p)) + 1 / (1 - p) := by
  let M : ℕ := 2 * L
  have hMpos : (0 : ℝ) < (M : ℝ) := by dsimp [M]; positivity
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  -- For each k < M, let u_k = wrapPi(θ₀ + 2πk/M - φ) ∈ (-π, π], and bucket by j_k = ⌊|u_k| / (2π/M)⌋ ∈ [0, L]
  -- Each bucket j ∈ {0, ..., L} contains AT MOST 2 indices k ∈ range M!
  -- Wait: check! Two indices k₁ ≠ k₂ in range M have u_{k₁} - u_{k₂} ≡ 2π(k₁ - k₂)/M ≠ 0 (mod 2π),
  -- so |u_{k₁} - u_{k₂}| ≥ 2π/M!
  -- Therefore, on the positive side u_k ≥ 0, AT MOST ONE k can lie in [2πj/M, 2π(j+1)/M)!
  -- And on the negative side u_k < 0, AT MOST ONE k can lie in (-2π(j+1)/M, -2πj/M]!
  let u : ℕ → ℝ := fun k => wrapPi (θ₀ + 2 * Real.pi * (k : ℝ) / (M : ℝ) - φ)
  have hu_sep : ∀ k₁ ∈ Finset.range M, ∀ k₂ ∈ Finset.range M, k₁ ≠ k₂ →
      2 * Real.pi / (M : ℝ) ≤ |u k₁ - u k₂| := by
    intro k₁ h₁ k₂ h₂ hne
    have hk₁ : k₁ < M := Finset.mem_range.mp h₁
    have hk₂ : k₂ < M := Finset.mem_range.mp h₂
    -- u k₁ - u k₂ = (2π/M) * (k₁ - k₂ - M * (c₁ - c₂))
    let c₁ := ⌈(θ₀ + 2 * Real.pi * (k₁ : ℝ) / (M : ℝ) - φ - Real.pi) / (2 * Real.pi)⌉
    let c₂ := ⌈(θ₀ + 2 * Real.pi * (k₂ : ℝ) / (M : ℝ) - φ - Real.pi) / (2 * Real.pi)⌉
    let q : ℤ := ((k₁ : ℤ) - (k₂ : ℤ)) - (M : ℤ) * (c₁ - c₂)
    have hq_ne : q ≠ 0 := by
      intro hq0
      have hdvd : (M : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ)) := ⟨c₁ - c₂, by dsimp [q] at hq0; omega⟩
      rcases hdvd with ⟨t, ht⟩
      have ht0 : t = 0 := by
        by_contra htn
        have ht1 : 1 ≤ |t| := Int.one_le_abs htn
        have h1 : (M : ℤ) ≤ |(M : ℤ) * t| := by
          rw [abs_mul, abs_of_pos (by exact_mod_cast (by omega : 0 < M))]
          nlinarith
        rw [← ht] at h1
        have : |((k₁ : ℤ) - (k₂ : ℤ))| < (M : ℤ) := by rw [abs_lt]; omega
        omega
      rw [ht0, mul_zero] at ht
      exact hne (by omega)
    have hq_ge : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq_ne
    have hdiff : u k₁ - u k₂ = (2 * Real.pi / (M : ℝ)) * (q : ℝ) := by
      dsimp [u, wrapPi, c₁, c₂, q]; push_cast; field_simp; ring
    rw [hdiff, abs_mul, abs_of_pos (by positivity)]
    nlinarith [show 0 < 2 * Real.pi / (M : ℝ) by positivity]
  -- Split Finset.range M into positive (u k ≥ 0) and negative (u k < 0)
  classical
  let Spos := (Finset.range M).filter (fun k => 0 ≤ u k)
  let Sneg := (Finset.range M).filter (fun k => u k < 0)
  -- Helper: for any subset T ⊆ range M where all u k have the same sign (so |u k₁ - u k₂| = ||u k₁| - |u k₂||),
  -- sorting / bucketing by j = ⌊|u k| / (2π/M)⌋ is INJECTIVE on T into {0, ..., L}!
  have hside_bound : ∀ T : Finset ℕ, T ⊆ Finset.range M →
      (∀ k₁ ∈ T, ∀ k₂ ∈ T, k₁ ≠ k₂ → 2 * Real.pi / (M : ℝ) ≤ |(|u k₁| - |u k₂|)|) →
      ∑ k ∈ T, (|u k| / Real.pi) ^ (-p) ≤
        ((((s + 1 : ℕ) : ℝ) * (M : ℝ)) ^ p) + ∑ j ∈ Finset.range L, (((j + 1 : ℝ) / (L : ℝ)) ^ (-p)) := by
    intro T hT hsep
    let bkt : ℕ → ℕ := fun k => ⌊|u k| / (2 * Real.pi / (M : ℝ))⌋₊
    have hbkt_inj : Set.InjOn bkt (T : Set ℕ) := by
      intro k₁ h₁ k₂ h₂ heq
      by_contra hne
      have h1 := Nat.floor_le (div_nonneg (abs_nonneg (u k₁)) (by positivity : (0 : ℝ) ≤ 2 * Real.pi / (M : ℝ)))
      have h2 := Nat.lt_floor_add_one (|u k₁| / (2 * Real.pi / (M : ℝ)))
      have h3 := Nat.floor_le (div_nonneg (abs_nonneg (u k₂)) (by positivity : (0 : ℝ) ≤ 2 * Real.pi / (M : ℝ)))
      have h4 := Nat.lt_floor_add_one (|u k₂| / (2 * Real.pi / (M : ℝ)))
      have hstep : 0 < 2 * Real.pi / (M : ℝ) := by positivity
      have hlt : |(|u k₁| / (2 * Real.pi / (M : ℝ)) - |u k₂| / (2 * Real.pi / (M : ℝ)))| < 1 := by
        dsimp [bkt] at heq
        rw [heq] at h1 h2
        rw [abs_lt]; constructor <;> linarith
      have hmul : |(|u k₁| - |u k₂|)| < 2 * Real.pi / (M : ℝ) := by
        have hrew : |u k₁| / (2 * Real.pi / (M : ℝ)) - |u k₂| / (2 * Real.pi / (M : ℝ)) =
            (|u k₁| - |u k₂|) / (2 * Real.pi / (M : ℝ)) := (sub_div _ _ _).symm
        rw [hrew, abs_div, abs_of_pos hstep, div_lt_one hstep] at hlt
        exact hlt
      exact absurd (hsep k₁ (Finset.mem_coe.mp h₁) k₂ (Finset.mem_coe.mp h₂) hne) (not_le.mpr hmul)
    have hbkt_le : ∀ k ∈ T, bkt k ≤ L := by
      intro k _
      have hu_le : |u k| ≤ Real.pi := abs_le.mpr ⟨le_of_lt (wrapPi_mem_Ioc _).1, (wrapPi_mem_Ioc _).2⟩
      have hdiv : |u k| / (2 * Real.pi / (M : ℝ)) ≤ (L : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi / (M : ℝ))]
        have hM2L : (M : ℝ) = 2 * (L : ℝ) := by dsimp [M]; push_cast; ring
        rw [hM2L]; field_simp; linarith
      exact Nat.floor_le_of_le hdiv
    -- Bound each term by its bucket!
    let boundOf : ℕ → ℝ := fun j =>
      if j = 0 then (((s + 1 : ℕ) : ℝ) * (M : ℝ)) ^ p else ((j : ℝ) / (L : ℝ)) ^ (-p)
    have hterm_le : ∀ k ∈ T, (|u k| / Real.pi) ^ (-p) ≤ boundOf (bkt k) := by
      intro k hk
      have hgood_k : 1 / (((s + 1 : ℕ) : ℝ) * (M : ℝ)) ≤ |u k| / Real.pi := by
        rw [div_le_div_iff₀ (by positivity) hpi, one_mul]
        have := hgood k
        rw [div_le_iff₀ (by positivity)] at this
        linarith
      have huk_pos : 0 < |u k| / Real.pi := lt_of_lt_of_le (by positivity) hgood_k
      by_cases hb0 : bkt k = 0
      · simp only [boundOf, hb0, ↓reduceIte]
        rw [Real.rpow_neg (le_of_lt huk_pos)]
        have hinv : (|u k| / Real.pi)⁻¹ ≤ ((s + 1 : ℕ) : ℝ) * (M : ℝ) := by
          rw [inv_le_comm₀ huk_pos (by positivity)]
          simpa [one_div] using hgood_k
        calc ((|u k| / Real.pi) ^ p)⁻¹ = ((|u k| / Real.pi)⁻¹) ^ p := (Real.inv_rpow (le_of_lt huk_pos) p).symm
          _ ≤ (((s + 1 : ℕ) : ℝ) * (M : ℝ)) ^ p := Real.rpow_le_rpow (by positivity) hinv (le_of_lt hp0)
      · simp only [boundOf, hb0, ↓reduceIte]
        have hb_pos : (0 : ℝ) < (bkt k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hb0)
        have hfl := Nat.floor_le (div_nonneg (abs_nonneg (u k)) (by positivity : (0 : ℝ) ≤ 2 * Real.pi / (M : ℝ)))
        have hge : (bkt k : ℝ) / (L : ℝ) ≤ |u k| / Real.pi := by
          have h1 : (bkt k : ℝ) * (2 * Real.pi / (M : ℝ)) ≤ |u k| :=
            (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi / (M : ℝ))).mp hfl
          have hM2L : (M : ℝ) = 2 * (L : ℝ) := by dsimp [M]; push_cast; ring
          rw [div_le_div_iff₀ hLpos hpi]
          rw [hM2L] at h1
          have hsimp : (bkt k : ℝ) * (2 * Real.pi / (2 * (L : ℝ))) = (bkt k : ℝ) * Real.pi / (L : ℝ) := by
            field_simp
          rw [hsimp, div_le_iff₀ hLpos] at h1
          linarith
        rw [Real.rpow_neg (le_of_lt huk_pos), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) p)
          (Real.rpow_le_rpow (by positivity) hge (le_of_lt hp0))
    calc ∑ k ∈ T, (|u k| / Real.pi) ^ (-p)
        ≤ ∑ k ∈ T, boundOf (bkt k) := Finset.sum_le_sum hterm_le
      _ = ∑ j ∈ T.image bkt, boundOf j := (Finset.sum_image (fun a ha b hb h => hbkt_inj ha hb h)).symm
      _ ≤ ∑ j ∈ Finset.range (L + 1), boundOf j := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj
            rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
            exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hbkt_le k hk))
          · intro j _ _; dsimp [boundOf]; split_ifs <;> positivity
      _ = boundOf 0 + ∑ j ∈ Finset.range L, boundOf (j + 1) := by
          rw [Finset.sum_range_succ', add_comm]
      _ = ((((s + 1 : ℕ) : ℝ) * (M : ℝ)) ^ p) + ∑ j ∈ Finset.range L, (((j + 1 : ℝ) / (L : ℝ)) ^ (-p)) := by
          simp [boundOf, Nat.cast_add, Nat.cast_one]
  -- Apply hside_bound to Spos and Sneg
  have hpos_b := hside_bound Spos (Finset.filter_subset _ _) fun k₁ h₁ k₂ h₂ hne => by
    have hp1' := (Finset.mem_filter.mp h₁).2
    have hp2' := (Finset.mem_filter.mp h₂).2
    rw [abs_of_nonneg hp1', abs_of_nonneg hp2']
    exact hu_sep k₁ (Finset.mem_filter.mp h₁).1 k₂ (Finset.mem_filter.mp h₂).1 hne
  have hneg_b := hside_bound Sneg (Finset.filter_subset _ _) fun k₁ h₁ k₂ h₂ hne => by
    have hn1' := (Finset.mem_filter.mp h₁).2
    have hn2' := (Finset.mem_filter.mp h₂).2
    rw [abs_of_neg hn1', abs_of_neg hn2', show -u k₁ - -u k₂ = -(u k₁ - u k₂) by ring, abs_neg]
    exact hu_sep k₁ (Finset.mem_filter.mp h₁).1 k₂ (Finset.mem_filter.mp h₂).1 hne
  have hsplit_sum : ∑ k ∈ Finset.range M, (|u k| / Real.pi) ^ (-p) =
      (∑ k ∈ Spos, (|u k| / Real.pi) ^ (-p)) + ∑ k ∈ Sneg, (|u k| / Real.pi) ^ (-p) := by
    have hdisj : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; linarith
    have hunion : Spos ∪ Sneg = Finset.range M := by
      ext k; simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hk; rcases le_or_gt 0 (u k) with h | h
        · exact Or.inl ⟨hk, h⟩
        · exact Or.inr ⟨hk, h⟩
    rw [← Finset.sum_union hdisj, hunion]
  have htele := telescoping_rpow_sum hp0 hp1 hL
  have hM2L : (M : ℝ) = 2 * (L : ℝ) := by dsimp [M]; push_cast; ring
  have hpow_split : ((((s + 1 : ℕ) : ℝ) * (M : ℝ)) ^ p) / (M : ℝ) =
      (((s + 1 : ℕ) : ℝ) ^ p) / ((M : ℝ) ^ (1 - p)) := by
    rw [Real.mul_rpow (by positivity) (le_of_lt hMpos)]
    have h1 : (M : ℝ) ^ p * (M : ℝ) ^ (1 - p) = (M : ℝ) := by
      rw [← Real.rpow_add hMpos, show p + (1 - p) = 1 by ring, Real.rpow_one]
    rw [div_eq_div_iff (ne_of_gt hMpos) (ne_of_gt (Real.rpow_pos_of_pos hMpos _))]
    calc (((s + 1 : ℕ) : ℝ) ^ p * (M : ℝ) ^ p) * (M : ℝ) ^ (1 - p)
        = (((s + 1 : ℕ) : ℝ) ^ p) * ((M : ℝ) ^ p * (M : ℝ) ^ (1 - p)) := by ring
      _ = (((s + 1 : ℕ) : ℝ) ^ p) * (M : ℝ) := by rw [h1]
  rw [hsplit_sum]
  set A_term : ℝ := (((s + 1 : ℕ) : ℝ) * (M : ℝ)) ^ p
  set S_term : ℝ := ∑ j ∈ Finset.range L, (((j + 1 : ℝ) / (L : ℝ)) ^ (-p))
  have hsum_le : (∑ k ∈ Spos, (|u k| / Real.pi) ^ (-p)) + ∑ k ∈ Sneg, (|u k| / Real.pi) ^ (-p) ≤
      2 * A_term + 2 * S_term := by linarith [hpos_b, hneg_b]
  have halg : (1 / (M : ℝ)) * (2 * A_term + 2 * S_term) =
      2 * (A_term / (M : ℝ)) + (1 / (L : ℝ)) * S_term := by
    rw [hM2L]; field_simp
  calc (1 / (M : ℝ)) * ((∑ k ∈ Spos, (|u k| / Real.pi) ^ (-p)) + ∑ k ∈ Sneg, (|u k| / Real.pi) ^ (-p))
      ≤ (1 / (M : ℝ)) * (2 * A_term + 2 * S_term) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 2 * (A_term / (M : ℝ)) + (1 / (L : ℝ)) * S_term := halg
    _ = 2 * (((s + 1 : ℕ) : ℝ) ^ p) / ((M : ℝ) ^ (1 - p)) + (1 / (L : ℝ)) * S_term := by
        dsimp [A_term]; rw [hpow_split]; ring
    _ ≤ 2 * (((s + 1 : ℕ) : ℝ) ^ p) / ((M : ℝ) ^ (1 - p)) + 1 / (1 - p) := by linarith [htele]

/-! ### Part 4: Main Theorem of Step 4 (`pure_polynomial_rigidity`) -/

/-- For any `B > 0`, `(B * 2^K)^(2 / 2^K) → 1` as `K → ∞`, hence `≤ 6/5` for large `K`. -/
lemma exists_pow_two_bound {B : ℝ} (hB : 0 < B) (s : ℕ) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ s < 2 ^ K₀ ∧ 8 * s ≤ 2 ^ K₀ ∧
      (B * ((2 ^ K₀ : ℕ) : ℝ)) ^ (2 / ((2 ^ K₀ : ℕ) : ℝ)) ≤ 6 / 5 := by
  -- Use elementary inequality log(x) ≤ x - 1, or even simpler: (6/5)^n ≥ 1 + n/5 + n(n-1)/50!
  -- Actually (B * m)^(2/m) ≤ 6/5 ↔ (B * m)^2 ≤ (6/5)^m!
  -- Since (6/5)^m ≥ m^3 / 1000 for large m (from binomial theorem (1 + 1/5)^m ≥ C(m, 3)/125),
  -- pick m = 2^K large enough!
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (max (1000 * B ^ 2 + 100) (8 * (s : ℝ) + 10)) 20)
  let K₀ := max 1 M₀
  have hm_ge : M₀ ≤ 2 ^ K₀ := le_trans (le_max_right 1 M₀) (le_of_lt (Nat.lt_pow_self (by omega : 1 < 2)))
  have hm_gt : max (max (1000 * B ^ 2 + 100) (8 * (s : ℝ) + 10)) 20 < ((2 ^ K₀ : ℕ) : ℝ) :=
    lt_of_lt_of_le hM₀ (by exact_mod_cast hm_ge)
  set m : ℕ := 2 ^ K₀
  have hm_20 : 20 ≤ m := by
    have : (20 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm_gt
    exact_mod_cast le_of_lt this
  have hm_8s : 8 * s + 10 ≤ m := by
    have : ((8 * s + 10 : ℕ) : ℝ) < (m : ℝ) := by
      have h1 : (8 * (s : ℝ) + 10) < (m : ℝ) :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hm_gt
      push_cast; linarith
    exact_mod_cast le_of_lt this
  have hm_B : 1000 * B ^ 2 + 100 < (m : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hm_gt
  refine ⟨K₀, le_max_left 1 M₀, by omega, by omega, ?_⟩
  -- Prove (B * m)^2 ≤ (6/5)^m using binomial term C(m, 3) * (1/5)^3 ≤ (1 + 1/5)^m
  have hbinom : ((m.choose 3 : ℕ) : ℝ) * (1 / 5 : ℝ) ^ 3 ≤ (6 / 5 : ℝ) ^ m := by
    have h1 : (6 / 5 : ℝ) ^ m = ((1 / 5 : ℝ) + 1) ^ m := by norm_num
    rw [h1, add_pow]
    have hmem : 3 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    calc ((m.choose 3 : ℕ) : ℝ) * (1 / 5 : ℝ) ^ 3
        = (1 / 5 : ℝ) ^ 3 * 1 ^ (m - 3) * (m.choose 3 : ℝ) := by ring
      _ ≤ ∑ i ∈ Finset.range (m + 1), (1 / 5 : ℝ) ^ i * 1 ^ (m - i) * (m.choose i : ℝ) :=
          Finset.single_le_sum
            (f := fun i => (1 / 5 : ℝ) ^ i * 1 ^ (m - i) * (m.choose i : ℝ))
            (fun i _ => by positivity) hmem
  -- For m ≥ 20, m.choose 3 = m*(m-1)*(m-2)/6 ≥ m^3 / 12? Actually 6 * choose(m,3) = m*(m-1)*(m-2) ≥ m^3 / 2!
  have hch3 : (m : ℝ) ^ 3 / 12 ≤ (m.choose 3 : ℝ) := by
    have hnat : 6 * m.choose 3 = m * (m - 1) * (m - 2) := by
      have := Nat.descFactorial_eq_factorial_mul_choose m 3
      simp [Nat.descFactorial_succ, Nat.factorial] at this
      linarith
    have hnr : 6 * (m.choose 3 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
      have h1 : (6 * m.choose 3 : ℝ) = ((m * (m - 1) * (m - 2) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 2 ≤ m)] at h1
      simpa using h1
    have hm_r : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_20
    nlinarith
  have hpow_le : (B * (m : ℝ)) ^ 2 ≤ (6 / 5 : ℝ) ^ m := by
    have hm_r : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_20
    -- (1/5)^3 * m^3 / 12 = m^3 / 1500; wait 1000 * B^2 < m gives B^2 * m^2 < m^3 / 1000, slightly > m^3 / 1500!
    -- Even better: use choose(m, 4) * (1/5)^4 ≤ (6/5)^m? No, just use (1 + 1/5)^m ≥ C(m, 3)/125 and bump 1000 -> 2000!
    -- Wait: let's check m ≥ 20: C(m, 3) = m(m-1)(m-2)/6 ≥ m^3 * (19*18)/(20*20*6) = m^3 * 0.1425,
    -- and 0.1425 / 125 = 0.00114 > 1 / 1000!!
    -- CHECK THAT!! 19 * 18 / (20 * 20 * 6 * 125) = 342 / 300000 = 0.00114 > 0.001 = 1 / 1000!!
    have htight : (m : ℝ) ^ 3 / 1000 ≤ ((m.choose 3 : ℕ) : ℝ) * (1 / 5 : ℝ) ^ 3 := by
      have hnat : 6 * m.choose 3 = m * (m - 1) * (m - 2) := by
        have := Nat.descFactorial_eq_factorial_mul_choose m 3
        simp [Nat.descFactorial_succ, Nat.factorial] at this
        linarith
      have hnr : 6 * (m.choose 3 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
        have h1 : (6 * m.choose 3 : ℝ) = ((m * (m - 1) * (m - 2) : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 2 ≤ m)] at h1
        simpa using h1
      nlinarith
    have hBm : (B * (m : ℝ)) ^ 2 ≤ (m : ℝ) ^ 3 / 1000 := by
      have h1 : 1000 * B ^ 2 ≤ (m : ℝ) := by linarith
      have h2 : 1000 * B ^ 2 * (m : ℝ) ^ 2 ≤ (m : ℝ) * (m : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg (m : ℝ))
      linarith
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  -- Raise both sides of (B * m)^2 ≤ (6/5)^m to the (1 / m)-th power
  have h1 := Real.rpow_le_rpow (by positivity) hpow_le (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
  rw [← Real.rpow_natCast (B * (m : ℝ)) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (6 / 5 : ℝ) m, ← Real.rpow_mul (by norm_num)] at h1
  have hsimp1 : ((2 : ℕ) : ℝ) * (1 / (m : ℝ)) = 2 / (m : ℝ) := by push_cast; ring
  have hsimp2 : ((m : ℕ) : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp
  rw [hsimp1, hsimp2, Real.rpow_one] at h1
  exact h1

/-- **Pure Polynomial Rigidity Theorem (Step 4):**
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
  set s := Q.natDegree
  obtain ⟨K₀, hK₀_pos, hs_lt, h8s, hBm_le⟩ := exists_pow_two_bound hB s
  refine ⟨K₀, hK₀_pos, fun y F FK hF_ord hF_y heq hFK_bnd => ?_⟩
  set m : ℕ := 2 ^ K₀
  have hm_pos : 0 < m := by positivity
  -- 1. Q ∣ F in ℤ[X]
  have hQ_dvd_F : Q ∣ F := dvd_of_pow_eq_pow_mul hQ0 hs_lt heq
  obtain ⟨H, hFH⟩ := hQ_dvd_F
  -- 2. X ^ y ∣ H in ℤ[X] because F.coeff n = 0 for n < y and Q.coeff 0 = 1
  have hH_zero : ∀ n < y, H.coeff n = 0 := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hFn : F.coeff n = 0 := hF_ord n hn
      rw [hFH, Polynomial.coeff_mul] at hFn
      have hsplit : ∑ p ∈ Finset.antidiagonal n, Q.coeff p.1 * H.coeff p.2 =
          Q.coeff 0 * H.coeff n := by
        rw [Finset.sum_eq_single (0, n)]
        · intro ⟨i, j⟩ hij hne
          have hij_eq : i + j = n := Finset.mem_antidiagonal.mp hij
          have hj_lt : j < n := by
            by_contra hge; push_neg at hge
            exact hne (Prod.ext (by omega) (by omega))
          rw [ih j hj_lt (by omega), mul_zero]
        · intro hnot
          exfalso; exact hnot (Finset.mem_antidiagonal.mpr (zero_add n))
      rw [hsplit, hQ0, one_mul] at hFn
      exact hFn
  -- Write H = X ^ y * H̃ where H̃.coeff k = H.coeff (k + y)
  have hXy_dvd : Polynomial.X ^ y ∣ H := by
    rw [Polynomial.X_pow_dvd_iff]
    exact hH_zero
  obtain ⟨Ht, hHt⟩ := hXy_dvd
  have hHt0 : Ht.coeff 0 = 1 := by
    have hFy := hF_y
    rw [hFH, hHt, show Q * (Polynomial.X ^ y * Ht) = Polynomial.X ^ y * (Q * Ht) by ring] at hFy
    have hFy' : (Polynomial.X ^ y * (Q * Ht)).coeff (0 + y) = 1 := by simpa [zero_add] using hFy
    rw [Polynomial.coeff_X_pow_mul, Polynomial.mul_coeff_zero, hQ0, one_mul] at hFy'
    exact hFy'
  -- 3. Cancel Q ^ (m - 1) from (X^y * Q * Ht)^m = Q^(m - 1) * FK
  have hQ_ne : Q ≠ 0 := fun h0 => by rw [h0] at hQ0; simp at hQ0
  have hcancel : Q * (Polynomial.X ^ (m * y) * Ht ^ m) = FK := by
    have h1 : Q ^ (m - 1) * (Q * (Polynomial.X ^ (m * y) * Ht ^ m)) = Q ^ (m - 1) * FK := by
      have hpow : Q ^ (m - 1) * Q = Q ^ m := by
        rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      calc Q ^ (m - 1) * (Q * (Polynomial.X ^ (m * y) * Ht ^ m))
          = (Q ^ (m - 1) * Q) * ((Polynomial.X ^ y) ^ m * Ht ^ m) := by rw [← pow_mul, mul_comm m y]; ring
        _ = (Q * (Polynomial.X ^ y * Ht)) ^ m := by rw [hpow]; ring
        _ = F ^ m := by rw [← hHt, ← hFH]
        _ = Q ^ (m - 1) * FK := heq
    exact mul_left_cancel₀ (pow_ne_zero (m - 1) hQ_ne) h1
  -- Goal reduces to showing Ht = 1 (which forces ∑ (Ht.coeff n)^2 < 2)!
  suffices hHt_one : Ht = 1 by
    rw [hFH, hHt, hHt_one, mul_one, mul_comm]
  suffices hsum_lt2 : ∑ n ∈ Finset.range (Ht.natDegree + 1), ((Ht.coeff n : ℝ) ^ 2) < 2 by
    -- Since Ht.coeff 0 = 1, 1 + ∑_{n ≥ 1} (Ht.coeff n)^2 < 2 forces Ht.coeff n = 0 for all n ≥ 1
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa using hHt0
    · rw [Polynomial.coeff_one, if_neg hn0]
      by_cases hnd : n ≤ Ht.natDegree
      · by_contra hcn
        have h1 : (1 : ℝ) ≤ (Ht.coeff n : ℝ) ^ 2 := by
          have : (1 : ℤ) ≤ |Ht.coeff n| := Int.one_le_abs hcn
          have h1r : (1 : ℝ) ≤ |(Ht.coeff n : ℝ)| := by exact_mod_cast this
          nlinarith [sq_abs (Ht.coeff n : ℝ)]
        have h0_mem : 0 ∈ Finset.range (Ht.natDegree + 1) := Finset.mem_range.mpr (by omega)
        have hn_mem : n ∈ Finset.range (Ht.natDegree + 1) := Finset.mem_range.mpr (by omega)
        have hpair : ((Ht.coeff 0 : ℝ) ^ 2) + ((Ht.coeff n : ℝ) ^ 2) ≤
            ∑ k ∈ Finset.range (Ht.natDegree + 1), ((Ht.coeff k : ℝ) ^ 2) := by
          have hsub : ({0, n} : Finset ℕ) ⊆ Finset.range (Ht.natDegree + 1) := by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact h0_mem
            · rw [Finset.mem_singleton.mp hx']; exact hn_mem
          calc ((Ht.coeff 0 : ℝ) ^ 2) + ((Ht.coeff n : ℝ) ^ 2)
              = ∑ k ∈ ({0, n} : Finset ℕ), ((Ht.coeff k : ℝ) ^ 2) :=
                (Finset.sum_pair (f := fun k => (Ht.coeff k : ℝ) ^ 2) (Ne.symm hn0)).symm
            _ ≤ ∑ k ∈ Finset.range (Ht.natDegree + 1), ((Ht.coeff k : ℝ) ^ 2) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => sq_nonneg (Ht.coeff k : ℝ))
        rw [hHt0] at hpair
        norm_num at hpair
        linarith
      · push_neg at hnd
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hnd
  -- 4. Split into s = 0 (Q = 1) vs s ≥ 1!
  by_cases hs0 : s = 0
  · -- Q has degree 0 and Q(0) = 1, so Q = 1!
    have hQ_one : Q = 1 := by
      have hd := Polynomial.eq_C_of_natDegree_eq_zero hs0
      rw [hd, hQ0, map_one]
    -- Choose M = Ht.natDegree + 1 and θ₀ = 0
    let M := Ht.natDegree + 1
    rw [discrete_parseval_shifted Ht (by omega : Ht.natDegree < M) 0]
    have hpt : ∀ θ : ℝ, ‖Polynomial.aeval (Complex.exp (Complex.I * (θ : ℂ))) Ht‖ ^ 2 ≤ 6 / 5 := by
      intro θ
      set z := Complex.exp (Complex.I * (θ : ℂ))
      have hze : ‖z‖ = 1 := by
        change ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1
        rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I θ
      have hFK_z := hFK_bnd θ
      rw [← hcancel, hQ_one, one_mul, map_mul, map_pow, map_pow, Polynomial.aeval_X,
          norm_mul, norm_pow, norm_pow, hze, one_pow, one_mul] at hFK_z
      have h1 := Real.rpow_le_rpow (by positivity) hFK_z (show (0 : ℝ) ≤ 2 / (m : ℝ) by positivity)
      rw [← Real.rpow_natCast ‖Polynomial.aeval z Ht‖ m, ← Real.rpow_mul (norm_nonneg _)] at h1
      have hsimp : ((m : ℕ) : ℝ) * (2 / (m : ℝ)) = 2 := by field_simp
      rw [hsimp, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
      exact le_trans h1 hBm_le
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    calc (1 / (M : ℝ)) * ∑ k ∈ Finset.range M,
            ‖Polynomial.aeval (Complex.exp (Complex.I * (((0 : ℝ) + 2 * Real.pi * (k : ℝ) / (M : ℝ) : ℝ) : ℂ))) Ht‖ ^ 2
        ≤ (1 / (M : ℝ)) * ∑ _k ∈ Finset.range M, (6 / 5 : ℝ) := by
          gcongr with k _
          exact hpt ((0 : ℝ) + 2 * Real.pi * (k : ℝ) / (M : ℝ))
      _ = 6 / 5 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
      _ < 2 := by norm_num
  · -- s ≥ 1: Factor Q over ℂ into c * ∏_{r < s} (X - α_r) with |c| ≥ 1
    have hs_pos : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
    set Qc : ℂ[X] := Q.map (Int.castRingHom ℂ)
    have hQc_deg : Qc.natDegree = s := by
      dsimp [Qc, s]
      exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective Q
    have hQc_lc : 1 ≤ ‖Qc.leadingCoeff‖ := by
      have hlc : Qc.leadingCoeff = (Q.leadingCoeff : ℂ) := by
        dsimp [Qc]
        rw [Polynomial.leadingCoeff, hQc_deg, Polynomial.coeff_map, ← Polynomial.leadingCoeff]
        rfl
      rw [hlc, Complex.norm_intCast]
      have hne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
      exact_mod_cast Int.one_le_abs hne
    -- Split Qc over the algebraically closed field ℂ
    have hsplit := IsAlgClosed.splits Qc
    have hcard_roots : Qc.roots.card = s := by
      rw [← hQc_deg]; exact (Polynomial.splits_iff_card_roots.mp hsplit)
    have hprod_roots : Qc = Polynomial.C Qc.leadingCoeff * (Qc.roots.map (fun α => Polynomial.X - Polynomial.C α)).prod :=
      (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (by rw [hcard_roots, hQc_deg])).symm
    -- Index the s roots by Fin s
    let rootsList := Qc.roots.toList
    have hlen : rootsList.length = s := by rw [Multiset.length_toList, hcard_roots]
    let α : Fin s → ℂ := fun r => rootsList.get ⟨r.1, by omega⟩
    have hQc_eval : ∀ z : ℂ, Polynomial.aeval z Q = Qc.leadingCoeff * ∏ r : Fin s, (z - α r) := by
      intro z
      have h1 : Polynomial.aeval z Q = Qc.eval z := by
        dsimp [Qc]
        rw [Polynomial.aeval_def, Polynomial.eval_map]
        rfl
      conv_lhs => rw [h1, hprod_roots]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
          Multiset.map_map]
      congr 1
      have hml : Qc.roots = (rootsList : Multiset ℂ) := (Multiset.coe_toList _).symm
      rw [hml, Multiset.map_coe, Multiset.prod_coe]
      -- Convert List.prod to Finset.prod over Fin s
      have hlist_prod : (rootsList.map (fun a => (Polynomial.X - Polynomial.C a).eval z)).prod =
          ∏ r : Fin s, (z - α r) := by
        rw [← Fin.prod_ofFn]
        congr 1
        apply List.ext_getElem
        · simp [hlen]
        · intro i h1 h2
          simp [α, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact hlist_prod
    -- Set p = 2 * s / m ≤ 1 / 4 (since 8 * s ≤ m!)
    let p : ℝ := (2 * (s : ℝ)) / (m : ℝ)
    have hp_pos : 0 < p := by dsimp [p]; positivity
    have hp_le : p ≤ 1 / 4 := by
      dsimp [p]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ))]
      have : (8 * s : ℝ) ≤ (m : ℝ) := by exact_mod_cast h8s
      linarith
    have hp_lt1 : p < 1 := by linarith
    -- Choose even M = 2 * L > Ht.natDegree large enough that (6/5) * (2 * (s+1)^p / M^(1-p)) < 2/5
    have h1p_pos : 0 < 1 - p := by linarith
    -- Note 1 - p ≥ 3/4, so M^(1-p) ≥ M^(3/4); even simpler: choose L ≥ max (Ht.natDegree + 1) ...
    -- using (6/5) * 2 * (s+1)^p / (2*L)^(1-p) < 2/5 ↔ (2*L)^(1-p) > 6 * (s+1)^p ↔ 2*L > (6*(s+1)^p)^(1/(1-p))
    let thresh : ℝ := (6 * (((s + 1 : ℕ) : ℝ) ^ p)) ^ (1 / (1 - p))
    let L : ℕ := max (Ht.natDegree + 1) (Nat.ceil thresh + 1)
    have hL_pos : 1 ≤ L := le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_left _ _)
    let M : ℕ := 2 * L
    have hM_gt : Ht.natDegree < M := by
      have : Ht.natDegree + 1 ≤ L := le_max_left _ _
      dsimp [M]; omega
    have hM_big : (6 / 5 : ℝ) * (2 * (((s + 1 : ℕ) : ℝ) ^ p) / ((M : ℝ) ^ (1 - p))) < 2 / 5 := by
      have hM_gt_thresh : thresh < (M : ℝ) := by
        have h1 : Nat.ceil thresh + 1 ≤ L := le_max_right _ _
        have h2 : thresh ≤ (Nat.ceil thresh : ℝ) := Nat.le_ceil thresh
        have h3 : ((Nat.ceil thresh + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast h1
        have h4 : (L : ℝ) < (M : ℝ) := by dsimp [M]; push_cast; linarith [show (0 : ℝ) < L by exact_mod_cast hL_pos]
        push_cast at h3; linarith
      have hbase_pos : 0 < 6 * (((s + 1 : ℕ) : ℝ) ^ p) := by positivity
      have hpow_lt := Real.rpow_lt_rpow (by positivity) hM_gt_thresh h1p_pos
      dsimp [thresh] at hpow_lt
      rw [← Real.rpow_mul (le_of_lt hbase_pos), one_div_mul_cancel (ne_of_gt h1p_pos), Real.rpow_one] at hpow_lt
      have hMp_pos : 0 < (M : ℝ) ^ (1 - p) := Real.rpow_pos_of_pos (by positivity) _
      rw [mul_div_assoc', div_lt_iff₀ hMp_pos]
      linarith
    -- Pick a good shift θ₀ avoiding all root arguments φ r = Complex.arg (α r)
    obtain ⟨θ₀, hθ₀⟩ := exists_good_shift (M := M) (fun r : Fin s => Complex.arg (α r)) (by dsimp [M]; omega)
    rw [discrete_parseval_shifted Ht hM_gt θ₀]
    -- Pointwise bound at each z_k = exp(I * (θ₀ + 2πk/M)) via AM-GM
    have hpt_k : ∀ k : ℕ,
        ‖Polynomial.aeval (Complex.exp (Complex.I * ((θ₀ + 2 * Real.pi * (k : ℝ) / (M : ℝ) : ℝ) : ℂ))) Ht‖ ^ 2 ≤
        (6 / 5 : ℝ) * ((1 / (s : ℝ)) * ∑ r : Fin s,
          (|wrapPi (θ₀ + 2 * Real.pi * (k : ℝ) / (M : ℝ) - Complex.arg (α r))| / Real.pi) ^ (-p)) := by
      intro k
      set θ := θ₀ + 2 * Real.pi * (k : ℝ) / (M : ℝ)
      set z := Complex.exp (Complex.I * θ)
      have hze : ‖z‖ = 1 := by
        change ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1
        rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I θ
      -- Each factor ‖z - α r‖ ≥ |wrapPi(θ - arg(α r))| / π > 0
      have hfac_lb : ∀ r : Fin s,
          |wrapPi (θ - Complex.arg (α r))| / Real.pi ≤ ‖z - α r‖ :=
        fun r => norm_exp_sub_ge_circular_dist θ (α r)
      have hfac_pos : ∀ r : Fin s, 0 < |wrapPi (θ - Complex.arg (α r))| / Real.pi := by
        intro r
        have h1 := hθ₀ r k
        have h2 : 0 < Real.pi / (((s + 1 : ℕ) : ℝ) * (M : ℝ)) := by positivity
        exact div_pos (lt_of_lt_of_le h2 h1) Real.pi_pos
      have hQz_pos : 0 < ‖Polynomial.aeval z Q‖ := by
        rw [hQc_eval z, norm_mul, norm_prod]
        refine mul_pos (lt_of_lt_of_le (by norm_num) hQc_lc) ?_
        exact Finset.prod_pos fun r _ => lt_of_lt_of_le (hfac_pos r) (hfac_lb r)
      -- From Q * X^(my) * Ht^m = FK: ‖Q(z)‖ * ‖Ht(z)‖^m ≤ B * m
      have hFK_z := hFK_bnd θ
      rw [← hcancel, map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_X,
          norm_mul, norm_mul, norm_pow, norm_pow, hze, one_pow, one_mul] at hFK_z
      have hHt_le : ‖Polynomial.aeval z Ht‖ ^ m ≤ (B * (m : ℝ)) * ‖Polynomial.aeval z Q‖⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hQz_pos, mul_comm]; exact hFK_z
      have hHt_sq : ‖Polynomial.aeval z Ht‖ ^ 2 ≤ (6 / 5 : ℝ) * ‖Polynomial.aeval z Q‖ ^ (-(2 / (m : ℝ))) := by
        have h1 := Real.rpow_le_rpow (by positivity) hHt_le (show (0 : ℝ) ≤ 2 / (m : ℝ) by positivity)
        rw [← Real.rpow_natCast ‖Polynomial.aeval z Ht‖ m, ← Real.rpow_mul (norm_nonneg _),
            Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow (le_of_lt hQz_pos), ← Real.rpow_neg (le_of_lt hQz_pos)] at h1
        have hsimp : ((m : ℕ) : ℝ) * (2 / (m : ℝ)) = 2 := by field_simp
        rw [hsimp, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_right hBm_le (by positivity))
      -- Bound ‖Q(z)‖^(-2/m) ≤ ∏_{r} (|wrapPi|/π)^(-2/m) ≤ (1/s) ∑_{r} (|wrapPi|/π)^(-2s/m) via AM-GM!
      have hQ_pow : ‖Polynomial.aeval z Q‖ ^ (-(2 / (m : ℝ))) ≤
          ∏ r : Fin s, (|wrapPi (θ - Complex.arg (α r))| / Real.pi) ^ (-(2 / (m : ℝ))) := by
        rw [hQc_eval z, norm_mul, norm_prod]
        have hprod_lb : ∏ r : Fin s, (|wrapPi (θ - Complex.arg (α r))| / Real.pi) ≤
            ‖Qc.leadingCoeff‖ * ∏ r : Fin s, ‖z - α r‖ := by
          calc ∏ r : Fin s, (|wrapPi (θ - Complex.arg (α r))| / Real.pi)
              ≤ ∏ r : Fin s, ‖z - α r‖ := by
                have hprod_mono : ∀ S : Finset (Fin s),
                    ∏ r ∈ S, (|wrapPi (θ - Complex.arg (α r))| / Real.pi) ≤ ∏ r ∈ S, ‖z - α r‖ := by
                  intro S
                  induction S using Finset.induction_on with
                  | empty => simp
                  | @insert a S ha ih =>
                    rw [Finset.prod_insert ha, Finset.prod_insert ha]
                    exact mul_le_mul (hfac_lb a) ih
                      (Finset.prod_nonneg fun r _ => le_of_lt (hfac_pos r)) (norm_nonneg _)
                exact hprod_mono Finset.univ
            _ = 1 * ∏ r : Fin s, ‖z - α r‖ := (one_mul _).symm
            _ ≤ ‖Qc.leadingCoeff‖ * ∏ r : Fin s, ‖z - α r‖ :=
                mul_le_mul_of_nonneg_right hQc_lc (Finset.prod_nonneg fun r _ => norm_nonneg _)
        have hprod_pos : 0 < ∏ r : Fin s, (|wrapPi (θ - Complex.arg (α r))| / Real.pi) :=
          Finset.prod_pos fun r _ => hfac_pos r
        calc (‖Qc.leadingCoeff‖ * ∏ r : Fin s, ‖z - α r‖) ^ (-(2 / (m : ℝ)))
            ≤ (∏ r : Fin s, (|wrapPi (θ - Complex.arg (α r))| / Real.pi)) ^ (-(2 / (m : ℝ))) := by
              rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hprod_pos)]
              exact inv_anti₀ (Real.rpow_pos_of_pos hprod_pos _)
                (Real.rpow_le_rpow (le_of_lt hprod_pos) hprod_lb (by positivity))
          _ = ∏ r : Fin s, (|wrapPi (θ - Complex.arg (α r))| / Real.pi) ^ (-(2 / (m : ℝ))) := by
              have hrpow_prod : ∀ S : Finset (Fin s),
                  (∏ r ∈ S, (|wrapPi (θ - Complex.arg (α r))| / Real.pi)) ^ (-(2 / (m : ℝ))) =
                  ∏ r ∈ S, (|wrapPi (θ - Complex.arg (α r))| / Real.pi) ^ (-(2 / (m : ℝ))) := by
                intro S
                induction S using Finset.induction_on with
                | empty => simp [Real.one_rpow]
                | @insert a S ha ih =>
                  rw [Finset.prod_insert ha, Finset.prod_insert ha,
                      Real.mul_rpow (le_of_lt (hfac_pos a)) (Finset.prod_nonneg fun r _ => le_of_lt (hfac_pos r)),
                      ih]
              exact hrpow_prod Finset.univ
      have hamgm : ∏ r : Fin s, (|wrapPi (θ - Complex.arg (α r))| / Real.pi) ^ (-(2 / (m : ℝ))) ≤
          (1 / (s : ℝ)) * ∑ r : Fin s, (|wrapPi (θ - Complex.arg (α r))| / Real.pi) ^ (-p) := by
        have h := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin s))
          (fun _ => (1 / (s : ℝ)))
          (fun r => (|wrapPi (θ - Complex.arg (α r))| / Real.pi) ^ (-p))
          (fun _ _ => by positivity)
          (by simp [Finset.sum_const, Fintype.card_fin]; field_simp)
          (fun r _ => by positivity)
        have hL : ∏ r : Fin s, ((|wrapPi (θ - Complex.arg (α r))| / Real.pi) ^ (-p)) ^ (1 / (s : ℝ)) =
            ∏ r : Fin s, (|wrapPi (θ - Complex.arg (α r))| / Real.pi) ^ (-(2 / (m : ℝ))) := by
          refine Finset.prod_congr rfl fun r _ => ?_
          rw [← Real.rpow_mul (le_of_lt (hfac_pos r))]
          congr 1; dsimp [p]; field_simp
        rw [hL, ← Finset.mul_sum] at h
        exact h
      exact le_trans hHt_sq (mul_le_mul_of_nonneg_left (le_trans hQ_pow hamgm) (by norm_num))
    -- Average over k ∈ range M, swap sums, apply single_root_discrete_avg_bound!
    calc (1 / (M : ℝ)) * ∑ k ∈ Finset.range M,
            ‖Polynomial.aeval (Complex.exp (Complex.I * ((θ₀ + 2 * Real.pi * (k : ℝ) / (M : ℝ) : ℝ) : ℂ))) Ht‖ ^ 2
        ≤ (1 / (M : ℝ)) * ∑ k ∈ Finset.range M,
            (6 / 5 : ℝ) * ((1 / (s : ℝ)) * ∑ r : Fin s,
              (|wrapPi (θ₀ + 2 * Real.pi * (k : ℝ) / (M : ℝ) - Complex.arg (α r))| / Real.pi) ^ (-p)) := by
          gcongr with k _; exact hpt_k k
      _ = (6 / 5 : ℝ) * ((1 / (s : ℝ)) * ∑ r : Fin s,
            ((1 / (M : ℝ)) * ∑ k ∈ Finset.range M,
              (|wrapPi (θ₀ + 2 * Real.pi * (k : ℝ) / (M : ℝ) - Complex.arg (α r))| / Real.pi) ^ (-p))) := by
          simp_rw [← Finset.mul_sum]
          rw [Finset.sum_comm]
          ring
      _ ≤ (6 / 5 : ℝ) * ((1 / (s : ℝ)) * ∑ _r : Fin s,
            (2 * (((s + 1 : ℕ) : ℝ) ^ p) / ((M : ℝ) ^ (1 - p)) + 1 / (1 - p))) := by
          gcongr with r _
          exact single_root_discrete_avg_bound hL_pos hp_pos hp_lt1 θ₀ (Complex.arg (α r)) (hθ₀ r)
      _ = (6 / 5 : ℝ) * (2 * (((s + 1 : ℕ) : ℝ) ^ p) / ((M : ℝ) ^ (1 - p)) + 1 / (1 - p)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast hs0
          field_simp
      _ = (6 / 5 : ℝ) * (2 * (((s + 1 : ℕ) : ℝ) ^ p) / ((M : ℝ) ^ (1 - p))) +
          (6 / 5 : ℝ) * (1 / (1 - p)) := by ring
      _ < 2 / 5 + (6 / 5 : ℝ) * (4 / 3) := by
          have h1p_le : 1 / (1 - p) ≤ 4 / 3 := by
            rw [div_le_div_iff₀ h1p_pos (by norm_num)]; linarith
          linarith
      _ = 2 := by norm_num

end

end AdditiveComplementsGap
