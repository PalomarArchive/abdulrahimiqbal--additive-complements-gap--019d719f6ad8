import AdditiveComplementsGap.Basic
import AdditiveComplementsGap.ZhangGap
import AdditiveComplementsGap.DiscreteParseval
import AdditiveComplementsGap.PolynomialDoubling
import AdditiveComplementsGap.BinaryLimit

/-!
# Step 5: Global Structural Rigidity, Exact Spectral Gap, and Main Theorem

This module synthesizes Steps 0–4 to prove the main theorems resolving
Conjecture 1.3 and the Section 5.1 Remark of van Doorn–Liu–Tang (`arXiv:2610.35027`):

1. `rigidity_at_large_level`: For normalized almost perfect additive complements
   `0 ∈ A ∩ B` with `upperRatio A B < 8/5`:
   * `minExcess A B = 1`,
   * `∀ n, rep A B n ≤ 1` (every nonnegative integer has at most one representation),
   * Beyond an effective threshold `Nstar ≥ n₀`, every level `N ≥ Nstar` attaining
     `A(N) B(N) - N = 1` exhibits exact polynomial rigidity `F_N = X^{N+1} Q` and
     exact alternating doubling at `N' = 2N + 1` (swapping Type B-double and
     Type A-double while preserving excess `1`).
2. `global_structural_rigidity_normalized`: Iterating alternating doubling from any
   minimal-excess level `N₀ ≥ Nstar` sets `M = N₀ + 1`, `C₀ = A ∩ [0, M)`, `D₀ = B ∩ [0, M)`,
   forces `IsModFactorization M C₀ D₀` (`C₀ ⊕ D₀ ≡ ℤ/Mℤ`), and yields (up to swap)
   `A = C₀ + 2M·E_bin`, `B = D₀ + M·E_bin`, and `upperRatio A B = 3/2`.
3. `main_theorem`: Removes the normalization `0 ∈ A ∩ B` via Step 0 shift normalization
   (`A' = A - a₀`, `B' = B - b₀`), proving all three assertions of the Main Theorem.
4. `spectral_gap_theorem`: For every almost perfect pair `(A, B)`,
   `upperRatio A B = 3/2 ∨ (8/5 ≤ upperRatio A B ∧ upperRatio A B ≤ 2)`.
5. `characterization_iff`: Exact `↔` characterization of almost perfect additive
   complements with `upperRatio A B < 8/5`.
-/

open scoped BigOperators
open Polynomial Complex Filter Set

namespace AdditiveComplementsGap

noncomputable section

/-! ### Helper Lemmas for `Ebin` Prefix Decomposition -/

private lemma Ebin_lt_pow_four_iff {e r : ℕ} :
    (e ∈ Ebin ∧ e < 4 ^ (r + 1)) ↔
      (e ∈ Ebin ∧ e < 4 ^ r) ∨ (4 ^ r ≤ e ∧ e - 4 ^ r ∈ Ebin ∧ e - 4 ^ r < 4 ^ r) := by
  have h4r_pos : 0 < 4 ^ r := by positivity
  constructor
  · rintro ⟨he, hlt⟩
    by_cases h1 : e < 4 ^ r
    · exact Or.inl ⟨he, h1⟩
    · push_neg at h1
      right
      have hdiv_lt : e / 4 ^ r < 4 := by
        rw [Nat.div_lt_iff_lt_mul h4r_pos]
        rw [pow_succ, mul_comm] at hlt
        exact hlt
      have hdig : (e / 4 ^ r) % 4 < 2 := he r
      rw [Nat.mod_eq_of_lt hdiv_lt] at hdig
      have hdiv_ge : 1 ≤ e / 4 ^ r := (Nat.le_div_iff_mul_le h4r_pos).mpr (by simpa using h1)
      have hdiv_eq : e / 4 ^ r = 1 := by omega
      have he_lt2 : e < 2 * 4 ^ r := by
        have hdm := Nat.div_add_mod e (4 ^ r)
        have hmod := Nat.mod_lt e h4r_pos
        rw [hdiv_eq, mul_one] at hdm
        omega
      refine ⟨h1, ?_, by omega⟩
      intro k
      by_cases hkr : k < r
      · -- 4^k ∣ 4^r and 4^(k+1) ∣ 4^r, so subtracting 4^r does not change base-4 digit k!
        have h4k_pos : 0 < 4 ^ k := by positivity
        have hpow_split : 4 ^ r = 4 ^ k * 4 ^ (r - k) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hkr)]
        have hdiv_sub : (e - 4 ^ r) / 4 ^ k + 4 ^ (r - k) = e / 4 ^ k := by
          have hmul : 4 ^ k * 4 ^ (r - k) ≤ e := hpow_split ▸ h1
          have h1' : (e - 4 ^ r) + 4 ^ k * 4 ^ (r - k) = e := by omega
          conv_rhs => rw [← h1']
          rw [Nat.add_mul_div_left _ _ h4k_pos]
        have h4_dvd : 4 ∣ 4 ^ (r - k) := by
          have hge1 : 1 ≤ r - k := by omega
          have : 4 ^ (r - k) = 4 * 4 ^ (r - k - 1) := by
            conv_lhs => rw [show r - k = (r - k - 1) + 1 by omega, pow_succ']
          exact ⟨4 ^ (r - k - 1), this⟩
        have hmod_eq : ((e - 4 ^ r) / 4 ^ k) % 4 = (e / 4 ^ k) % 4 := by
          rcases h4_dvd with ⟨t, ht⟩
          rw [← hdiv_sub, ht, Nat.add_mul_mod_self_left]
        rw [hmod_eq]
        exact he k
      · push_neg at hkr
        have hlt_pow : e - 4 ^ r < 4 ^ k := by
          have : 4 ^ r ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) hkr
          omega
        rw [Nat.div_eq_of_lt hlt_pow]
        norm_num
  · rintro (⟨he, hlt⟩ | ⟨hge, hsub, hlt⟩)
    · refine ⟨he, lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_succ r))⟩
    · refine ⟨?_, by rw [pow_succ]; omega⟩
      intro k
      by_cases hkr : k < r
      · have h4k_pos : 0 < 4 ^ k := by positivity
        have hpow_split : 4 ^ r = 4 ^ k * 4 ^ (r - k) := by
          rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hkr)]
        have hdiv_add : e / 4 ^ k = (e - 4 ^ r) / 4 ^ k + 4 ^ (r - k) := by
          have h1' : (e - 4 ^ r) + 4 ^ k * 4 ^ (r - k) = e := by omega
          conv_lhs => rw [← h1']
          rw [Nat.add_mul_div_left _ _ h4k_pos]
        have h4_dvd : 4 ∣ 4 ^ (r - k) := by
          have : 4 ^ (r - k) = 4 * 4 ^ (r - k - 1) := by
            conv_lhs => rw [show r - k = (r - k - 1) + 1 by omega, pow_succ']
          exact ⟨4 ^ (r - k - 1), this⟩
        rcases h4_dvd with ⟨t, ht⟩
        rw [hdiv_add, ht, Nat.add_mul_mod_self_left]
        exact hsub k
      · push Not at hkr
        rcases eq_or_lt_of_le hkr with rfl | hgt
        · have hdiv : e / 4 ^ r = 1 := by
            have h2' : 1 * 4 ^ r ≤ e := by omega
            have h3' : e < 2 * 4 ^ r := by omega
            exact Nat.eq_of_le_of_lt_succ ((Nat.le_div_iff_mul_le h4r_pos).mpr h2')
              ((Nat.div_lt_iff_lt_mul h4r_pos).mpr h3')
          rw [hdiv]; norm_num
        · have h4r_lt : 2 * 4 ^ r ≤ 4 ^ k := by
            have h1' : 4 ^ (r + 1) ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
            rw [pow_succ] at h1'; omega
          rw [Nat.div_eq_of_lt (by omega : e < 4 ^ k)]
          norm_num

private lemma one_mem_Ebin : 1 ∈ Ebin := by
  intro k
  cases k with
  | zero => norm_num
  | succ m =>
    have h4 : 1 < 4 ^ (m + 1) := by
      have : 4 ≤ 4 ^ (m + 1) := by
        calc 4 = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [Nat.div_eq_of_lt h4]
    norm_num

/-! ### Step 4–5a: Local Polynomial & Doubling Rigidity Beyond `Nstar` -/

set_option maxHeartbeats 800000 in
/-- **Combined Step 4 Local Rigidity (`rigidity_at_large_level`):**
Let `0 ∈ A ∩ B` be normalized almost perfect additive complements with `upperRatio A B < 8/5`.
Then:
1. `minExcess A B = 1`,
2. `∀ n, rep A B n ≤ 1`,
3. There exists `Nstar` such that for every `N ≥ Nstar` with `(count A N * count B N : ℤ) - N = 1`,
   one of two mutually exclusive alternating doubling regimes holds:
   * **Type B-double** (`maxBelow B N ≤ N / 2`):
     - `∀ a ≤ 2 * N + 1, a ∈ A ↔ a ≤ N ∧ a ∈ A`,
     - `∀ b ≤ 2 * N + 1, b ∈ B ↔ (b ≤ N ∧ b ∈ B) ∨ (N + 1 ≤ b ∧ b - (N + 1) ∈ B)`,
     - `(count A (2 * N + 1) * count B (2 * N + 1) : ℤ) - (2 * N + 1) = 1`,
     - `maxBelow A (2 * N + 1) ≤ (2 * N + 1) / 2` (Type A-double at `2 * N + 1`).
   * **Type A-double** (`maxBelow A N ≤ N / 2`):
     - `∀ b ≤ 2 * N + 1, b ∈ B ↔ b ≤ N ∧ b ∈ B`,
     - `∀ a ≤ 2 * N + 1, a ∈ A ↔ (a ≤ N ∧ a ∈ A) ∨ (N + 1 ≤ a ∧ a - (N + 1) ∈ A)`,
     - `(count A (2 * N + 1) * count B (2 * N + 1) : ℤ) - (2 * N + 1) = 1`,
     - `maxBelow B (2 * N + 1) ≤ (2 * N + 1) / 2` (Type B-double at `2 * N + 1`). -/
theorem rigidity_at_large_level {A B : Set ℕ} (h : IsAlmostPerfect A B)
    (h0A : 0 ∈ A) (h0B : 0 ∈ B) (hΛ : upperRatio A B < 8 / 5) :
    minExcess A B = 1 ∧
    (∀ n : ℕ, rep A B n ≤ 1) ∧
    ∃ Nstar : ℕ, ∀ N ≥ Nstar,
      (count A N * count B N : ℤ) - N = 1 →
      (maxBelow B N ≤ N / 2 ∨ maxBelow A N ≤ N / 2) ∧
      (maxBelow B N ≤ N / 2 →
        (∀ a ≤ 2 * N + 1, a ∈ A ↔ a ≤ N ∧ a ∈ A) ∧
        (∀ b ≤ 2 * N + 1, b ∈ B ↔ (b ≤ N ∧ b ∈ B) ∨ (N + 1 ≤ b ∧ b - (N + 1) ∈ B)) ∧
        (count A (2 * N + 1) * count B (2 * N + 1) : ℤ) - (2 * N + 1) = 1 ∧
        maxBelow A (2 * N + 1) ≤ (2 * N + 1) / 2) ∧
      (maxBelow A N ≤ N / 2 →
        (∀ b ≤ 2 * N + 1, b ∈ B ↔ b ≤ N ∧ b ∈ B) ∧
        (∀ a ≤ 2 * N + 1, a ∈ A ↔ (a ≤ N ∧ a ∈ A) ∨ (N + 1 ≤ a ∧ a - (N + 1) ∈ A)) ∧
        (count A (2 * N + 1) * count B (2 * N + 1) : ℤ) - (2 * N + 1) = 1 ∧
        maxBelow B (2 * N + 1) ≤ (2 * N + 1) / 2) := by
  obtain ⟨n₀, hn₀, hr⟩ := eventual_unique_rep h
  obtain ⟨L, ⟨N_lb, hN_lb⟩, hL_io, hL_eq⟩ := exists_minExcess_spec h
  obtain ⟨κ, hΛ_lt_κ, hκ_lt, N_κ, hκ⟩ := exists_kappa_of_upperRatio_lt h hΛ
  -- Prove 1 < κ from 1 ≤ upperRatio A B
  have hκ_gt1 : 1 < κ := by
    have h1_le : 1 ≤ upperRatio A B := by
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      have hsub : 1 - δ ≤ upperRatio A B := by
        apply upperRatio_ge_of_frequently h
        intro N
        let m := max (max N N_lb) (Nat.ceil ((Int.natAbs L + 1 : ℝ) / δ) + 1)
        refine ⟨m, le_trans (le_max_left _ _) (le_max_left _ _), by omega, ?_⟩
        have hge := hN_lb m (le_trans (le_max_right _ _) (le_max_left _ _))
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        rw [le_div_iff₀ hm_pos]
        have hge_r : (L : ℝ) + (m : ℝ) ≤ ((count A m * count B m : ℕ) : ℝ) := by
          have : L + (m : ℤ) ≤ (count A m * count B m : ℤ) := by omega
          exact_mod_cast this
        have hL_le : -(Int.natAbs L : ℝ) ≤ (L : ℝ) := by
          have h1 : -|(L : ℝ)| ≤ (L : ℝ) := neg_abs_le (L : ℝ)
          rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h1
        have hm_big : (Int.natAbs L + 1 : ℝ) / δ ≤ (m : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil ((Int.natAbs L + 1 : ℝ) / δ) ≤ m by omega))
        have hδm : (Int.natAbs L + 1 : ℝ) ≤ δ * (m : ℝ) := by
          linarith [(div_le_iff₀ hδ).mp hm_big]
        nlinarith
      linarith
    linarith
  let C_const : ℕ := (L - 1 - ∑ k ∈ Finset.range n₀, ((rep A B k : ℤ) - 1)).toNat
  -- Coarse bounds for (A, B) and (B, A)
  obtain ⟨δA, _, ηA, hηA, NcA, hcoarseA⟩ :=
    coarse_endpoint_bounds h h0A h0B hn₀ hr hκ_gt1 hκ_lt hκ (Int.natAbs L) C_const
  obtain ⟨δB, _, ηB, hηB, NcB, hcoarseB⟩ :=
    coarse_endpoint_bounds h.symm h0B h0A hn₀
      (fun n hn => by rw [rep_comm]; exact hr n hn) hκ_gt1 hκ_lt
      (fun n hn => by simpa [mul_comm] using hκ n hn) (Int.natAbs L) C_const
  let η := min ηA ηB
  have hη_pos : 0 < η := lt_min hηA hηB
  -- Step 3b: First prove 1 ≤ L using minExcess_ge_one_of_doubling!
  have hL_ge1 : 1 ≤ L := by
    let ε₀ : ℝ := min (1 / 30 : ℝ) (η / 24)
    have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by linarith)
    obtain ⟨N_asym0, hN_asym0⟩ := exact_endpoint_asymptotics h h0A h0B hΛ ε₀ hε₀_pos
    apply minExcess_ge_one_of_doubling h h0A h0B hn₀ hr hη_pos ⟨N_lb, hN_lb⟩
    intro N₀
    obtain ⟨N, hN, hΔ⟩ := hL_io (max (max N₀ (max NcA NcB)) (max N_asym0 (max n₀ 200)))
    have hN_N₀ : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
    have hN_NcA : NcA ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hN
    have hN_asym : N_asym0 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hN_n0 : n₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
    have hN_200 : 200 ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
    have hΔ_abs : |(count A N * count B N : ℤ) - N| ≤ (Int.natAbs L : ℤ) := by
      rw [hΔ, Int.abs_eq_natAbs]
    have hcross : crossing A B N ≤ C_const := by
      have hc := crossing_eq_excess_sub hr hN_n0
      rw [hΔ] at hc; dsimp [C_const]; omega
    have hca := hcoarseA N hN_NcA hΔ_abs hcross
    have hasym := hN_asym0 N hN_asym (by rwa [hL_eq])
    refine ⟨N, hN_N₀, hΔ, ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hε₀_30 : ε₀ ≤ 1 / 30 := min_le_left _ _
    rcases hasym with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · left
      have hb_half : maxBelow B N ≤ N / 2 := by
        have h1 : (maxBelow B N : ℝ) < (1 / 3 + 1 / 30) * (N : ℝ) := by
          have := (abs_lt.mp hb).2; nlinarith
        have h2 : 2 * maxBelow B N < N := by
          have : (2 * maxBelow B N : ℝ) < (N : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      have hy_lt : (minAbove B N : ℝ) < (4 - η) * (maxBelow B N : ℝ) := by
        have h1 := (hca.2.2.1 hb_half).2.2
        have hη_le : η ≤ ηA := min_le_left _ _
        have : (0 : ℝ) ≤ (maxBelow B N : ℝ) := Nat.cast_nonneg _
        nlinarith
      exact ⟨ha, hb, hy_lt⟩
    · right
      have ha_half : maxBelow A N ≤ N / 2 := by
        have h1 : (maxBelow A N : ℝ) < (1 / 3 + 1 / 30) * (N : ℝ) := by
          have := (abs_lt.mp ha).2; nlinarith
        have h2 : 2 * maxBelow A N < N := by
          have : (2 * maxBelow A N : ℝ) < (N : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      have hy_lt : (minAbove A N : ℝ) < (4 - η) * (maxBelow A N : ℝ) := by
        have h1 := (hca.2.2.2 ha_half).2.2
        have hη_le : η ≤ ηA := min_le_left _ _
        have : (0 : ℝ) ≤ (maxBelow A N : ℝ) := Nat.cast_nonneg _
        nlinarith
      exact ⟨hb, ha, hy_lt⟩
  -- Now B_bound = 2*C_const + 2*L + 1 > 0, so apply pure_polynomial_rigidity!
  let B_bound : ℝ := ((2 * (C_const : ℤ) + 2 * L + 1 : ℤ) : ℝ)
  have hB_pos : 0 < B_bound := by
    dsimp [B_bound]; push_cast
    have hL1r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
    positivity
  obtain ⟨K₀, hK₀_pos, hpoly_rig⟩ :=
    pure_polynomial_rigidity (Q_poly A B n₀) (Q_poly_coeff_zero hn₀ h0A h0B)
      (Q_poly_eval_one A B n₀) hB_pos
  -- Obtain K₀-fold doubling thresholds for BOTH (A, B) and (B, A)
  obtain ⟨ε_KA, hε_KA, N_KA, hiterA⟩ :=
    iterated_polynomial_doubling h h0A h0B hn₀ hr hκ_gt1 hκ_lt hκ hL_eq hL_ge1 C_const K₀
  have hL_eq_BA : minExcess B A = L := by
    rw [← hL_eq]; unfold minExcess; congr 1; ext n; ring
  obtain ⟨ε_KB, hε_KB, N_KB, hiterB⟩ :=
    iterated_polynomial_doubling h.symm h0B h0A hn₀
      (fun n hn => by rw [rep_comm]; exact hr n hn) hκ_gt1 hκ_lt
      (fun n hn => by simpa [mul_comm] using hκ n hn) hL_eq_BA hL_ge1 C_const K₀
  -- Obtain 1-step polynomial doubling thresholds for BOTH (A, B) and (B, A)
  obtain ⟨N3A, hstep3A⟩ := step3_polynomial_doubling h h0A h0B hn₀ hr hη_pos (Int.natAbs L) C_const
  obtain ⟨N3B, hstep3B⟩ := step3_polynomial_doubling h.symm h0B h0A hn₀
    (fun n hn => by rw [rep_comm]; exact hr n hn) hη_pos (Int.natAbs L) C_const
  -- Obtain exact endpoint asymptotics at precision ε_fin
  let ε_fin : ℝ := min (min (1 / 30 : ℝ) (η / 24)) (min ε_KA ε_KB)
  have hε_fin_pos : 0 < ε_fin := lt_min (lt_min (by norm_num) (by linarith)) (lt_min hε_KA hε_KB)
  obtain ⟨N_asym, hN_asym⟩ := exact_endpoint_asymptotics h h0A h0B hΛ ε_fin hε_fin_pos
  let Nstar : ℕ := max (max (max NcA NcB) (max N3A N3B))
    (max (max (max N_KA N_KB) (max N_asym N_lb)) (max n₀ 200))
  -- Core one-sided Step 4 lemma for (X, Y) ∈ {(A, B), (B, A)} at any N ≥ Nstar with excess L and maxBelow Y N ≤ N/2
  have hone_side : ∀ (X Y : Set ℕ), ((X = A ∧ Y = B) ∨ (X = B ∧ Y = A)) →
      ∀ N ≥ Nstar,
        (count X N * count Y N : ℤ) - N = L →
        maxBelow Y N ≤ N / 2 →
        L = 1 ∧
        (∀ n : ℕ, rep X Y n ≤ 1) ∧
        (∀ a ≤ 2 * N + 1, a ∈ X ↔ a ≤ N ∧ a ∈ X) ∧
        (∀ b ≤ 2 * N + 1, b ∈ Y ↔ (b ≤ N ∧ b ∈ Y) ∨ (N + 1 ≤ b ∧ b - (N + 1) ∈ Y)) ∧
        (count X (2 * N + 1) * count Y (2 * N + 1) : ℤ) - (2 * N + 1) = 1 ∧
        maxBelow X (2 * N + 1) ≤ (2 * N + 1) / 2 := by
    intro X Y hXY N hN hΔ hY_half
    have hN_NcA : NcA ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hN
    have hN_NcB : NcB ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hN
    have hN_N3A : N3A ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hN
    have hN_N3B : N3B ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hN
    have hN_KA : N_KA ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hN
    have hN_KB : N_KB ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hN
    have hN_as : N_asym ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hN
    have hN_lb_ge : N_lb ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hN
    have hN_n0 : n₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
    have hN_200 : 200 ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hhrXY : ∀ n ≥ n₀, rep X Y n = 1 := by
      rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hr
      · intro n hn; rw [rep_comm]; exact hr n hn
    have h0X : 0 ∈ X := by rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have h0Y : 0 ∈ Y := by rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hΔ_AB : (count A N * count B N : ℤ) - N = L := by
      rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hΔ
      · simpa [mul_comm] using hΔ
    have hΔ_abs : |(count X N * count Y N : ℤ) - N| ≤ (Int.natAbs L : ℤ) := by
      rw [hΔ, Int.abs_eq_natAbs]
    have hcross_eq : crossing X Y N = C_const := by
      have hc := crossing_eq_excess_sub hhrXY hN_n0
      have hsum_eq : ∑ k ∈ Finset.range n₀, ((rep X Y k : ℤ) - 1) =
          ∑ k ∈ Finset.range n₀, ((rep A B k : ℤ) - 1) := by
        rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Finset.sum_congr rfl fun k _ => by rw [rep_comm]
      rw [hΔ, hsum_eq] at hc
      dsimp [C_const]; omega
    -- Deduce |maxBelow X N - 2/3 N| < ε_fin N and |maxBelow Y N - 1/3 N| < ε_fin N
    have hXY_close : |(maxBelow X N : ℝ) - (2 / 3 : ℝ) * N| < ε_fin * N ∧
        |(maxBelow Y N : ℝ) - (1 / 3 : ℝ) * N| < ε_fin * N := by
      have hasym := hN_asym N hN_as (by rwa [hL_eq])
      have hε_30 : ε_fin ≤ 1 / 30 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hY_le_half : (maxBelow Y N : ℝ) ≤ (N : ℝ) / 2 := by
        have h1 : 2 * maxBelow Y N ≤ N := by omega
        have h2 : (2 * maxBelow Y N : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
        linarith
      rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hasym with h1 | ⟨hb, _⟩
        · exact h1
        · exfalso; have := (abs_lt.mp hb).1; nlinarith
      · rcases hasym with ⟨ha, _⟩ | h2
        · exfalso; have := (abs_lt.mp ha).1; nlinarith
        · exact h2
    have hε_step3 : ε_fin ≤ min (1 / 30 : ℝ) (η / 24) := min_le_left _ _
    have hX_s3 : |(maxBelow X N : ℝ) - (2 / 3 : ℝ) * N| < min (1 / 30 : ℝ) (η / 24) * N :=
      lt_of_lt_of_le hXY_close.1 (mul_le_mul_of_nonneg_right hε_step3 (Nat.cast_nonneg N))
    have hY_s3 : |(maxBelow Y N : ℝ) - (1 / 3 : ℝ) * N| < min (1 / 30 : ℝ) (η / 24) * N :=
      lt_of_lt_of_le hXY_close.2 (mul_le_mul_of_nonneg_right hε_step3 (Nat.cast_nonneg N))
    -- Apply Step 3 and K₀-fold iteration to (X, Y)
    have h3_and_iter :
        let y := minAbove Y N
        let d := y - (N + 1)
        let N' := 2 * y - 1
        let B₁ := B1_poly Y y (N / 2)
        (N + 1 ≤ y ∧ y ≤ N + 1 + crossing X Y N) ∧
        (∀ n < y, (F_poly X Y n₀ N).coeff n = 0) ∧
        (F_poly X Y n₀ N).coeff y = 1 ∧
        Q_poly X Y n₀ * B₁ = B_poly Y N * F_poly X Y n₀ N ∧
        (∀ a ≤ N', a ∈ X ↔ a ≤ N ∧ a ∈ X) ∧
        (∀ b ≤ N', b ∈ Y ↔ (b ≤ N ∧ b ∈ Y) ∨ (y ≤ b ∧ b ≤ y + N / 2 ∧ b ∈ Y)) ∧
        (count X N' * count Y N' : ℤ) - N' = 2 * L - 1 - 2 * d ∧
        maxBelow X N' = maxBelow X N ∧
        ∃ FK : ℤ[X],
          (F_poly X Y n₀ N) ^ (2 ^ K₀) = (Q_poly X Y n₀) ^ (2 ^ K₀ - 1) * FK ∧
          (∀ θ : ℝ, ‖Polynomial.aeval (Complex.exp (Complex.I * θ)) FK‖ ≤ B_bound * ((2 ^ K₀ : ℕ) : ℝ)) := by
      rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hca := (hcoarseA N hN_NcA hΔ_abs (le_of_eq hcross_eq)).2.2.1 hY_half
        have hy_lt : (minAbove Y N : ℝ) < (4 - η) * (maxBelow Y N : ℝ) := by
          have hη_le : η ≤ ηA := min_le_left _ _
          have hnn : (0 : ℝ) ≤ (maxBelow Y N : ℝ) := Nat.cast_nonneg _
          nlinarith only [hca.2.2, hη_le, hnn]
        have hs := hstep3A N hN_N3A hΔ_abs (le_of_eq hcross_eq) hX_s3 hY_s3 hy_lt
        have hε_le : ε_fin ≤ ε_KA := le_trans (min_le_right _ _) (min_le_left _ _)
        have hX_it : |(maxBelow X N : ℝ) - (2 / 3 : ℝ) * N| < ε_KA * N :=
          lt_of_lt_of_le hXY_close.1 (mul_le_mul_of_nonneg_right hε_le (Nat.cast_nonneg N))
        have hY_it : |(maxBelow Y N : ℝ) - (1 / 3 : ℝ) * N| < ε_KA * N :=
          lt_of_lt_of_le hXY_close.2 (mul_le_mul_of_nonneg_right hε_le (Nat.cast_nonneg N))
        obtain ⟨FK, hpow, hnorm⟩ := hiterA N hN_KA hΔ hcross_eq hX_it hY_it
        refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, ?_,
                hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ⟨FK, hpow, hnorm⟩⟩
        rw [hs.2.2.2.2.2.2.2.2.2.2.2.1, hΔ]
      · have hcb := (hcoarseB N hN_NcB hΔ_abs (le_of_eq hcross_eq)).2.2.1 hY_half
        have hy_lt : (minAbove Y N : ℝ) < (4 - η) * (maxBelow Y N : ℝ) := by
          have hη_le : η ≤ ηB := min_le_right _ _
          have hnn : (0 : ℝ) ≤ (maxBelow Y N : ℝ) := Nat.cast_nonneg _
          nlinarith only [hcb.2.2, hη_le, hnn]
        have hs := hstep3B N hN_N3B hΔ_abs (le_of_eq hcross_eq) hX_s3 hY_s3 hy_lt
        have hε_le : ε_fin ≤ ε_KB := le_trans (min_le_right _ _) (min_le_right _ _)
        have hX_it : |(maxBelow X N : ℝ) - (2 / 3 : ℝ) * N| < ε_KB * N :=
          lt_of_lt_of_le hXY_close.1 (mul_le_mul_of_nonneg_right hε_le (Nat.cast_nonneg N))
        have hY_it : |(maxBelow Y N : ℝ) - (1 / 3 : ℝ) * N| < ε_KB * N :=
          lt_of_lt_of_le hXY_close.2 (mul_le_mul_of_nonneg_right hε_le (Nat.cast_nonneg N))
        obtain ⟨FK, hpow, hnorm⟩ := hiterB N hN_KB hΔ hcross_eq hX_it hY_it
        refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, ?_,
                hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ⟨FK, hpow, hnorm⟩⟩
        rw [hs.2.2.2.2.2.2.2.2.2.2.2.1, hΔ]
    rcases h3_and_iter with ⟨hy_bnd, hF_ord, hF_y, hQB1, hX_N', hY_N', hΔ', hmaxX', FK, hpow, hnorm⟩
    set y := minAbove Y N
    set d := y - (N + 1)
    set N' := 2 * y - 1
    set B₁ := B1_poly Y y (N / 2)
    -- Apply pure_polynomial_rigidity (note Q_poly X Y n₀ = Q_poly A B n₀!)
    have hQ_eq : Q_poly X Y n₀ = Q_poly A B n₀ := by
      rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Q_poly_comm _ _ n₀
    have hF_rigid : F_poly X Y n₀ N = Polynomial.X ^ y * Q_poly X Y n₀ := by
      rw [hQ_eq] at hpow ⊢
      exact hpoly_rig y (F_poly X Y n₀ N) FK hF_ord hF_y hpow hnorm
    -- Compare F_poly X Y n₀ N = X^(N+1) - (1-X) E_N with X^y * (1 + (1-X) P)
    have hF_expand := (F_poly_eq_X_pow_sub hhrXY hN_n0).2
    have hdiff_eq : (1 - Polynomial.X) * (E_poly X Y N + Polynomial.X ^ y * P_poly X Y n₀) =
        (1 - Polynomial.X) * (Polynomial.X ^ (N + 1) * ∑ k ∈ Finset.range d, Polynomial.X ^ k) := by
      have hy_eq : y = N + 1 + d := by dsimp [d]; omega
      have hgeom : (1 - Polynomial.X : ℤ[X]) * (∑ k ∈ Finset.range d, Polynomial.X ^ k) =
          1 - Polynomial.X ^ d := by
        have := mul_geom_sum (Polynomial.X : ℤ[X]) d
        have hneg : (1 - Polynomial.X : ℤ[X]) * (∑ k ∈ Finset.range d, Polynomial.X ^ k) =
            -((Polynomial.X - 1) * (∑ k ∈ Finset.range d, Polynomial.X ^ k)) := by ring
        rw [hneg, this]; ring
      have h1 : Polynomial.X ^ (N + 1) - Polynomial.X ^ y =
          (1 - Polynomial.X) * (E_poly X Y N + Polynomial.X ^ y * P_poly X Y n₀) := by
        have heq := hF_expand.symm.trans hF_rigid
        unfold Q_poly at heq
        linear_combination heq
      calc (1 - Polynomial.X) * (E_poly X Y N + Polynomial.X ^ y * P_poly X Y n₀)
          = Polynomial.X ^ (N + 1) - Polynomial.X ^ y := h1.symm
        _ = Polynomial.X ^ (N + 1) * (1 - Polynomial.X ^ d) := by rw [hy_eq, pow_add]; ring
        _ = Polynomial.X ^ (N + 1) * ((1 - Polynomial.X) * ∑ k ∈ Finset.range d, Polynomial.X ^ k) := by
            rw [← hgeom]
        _ = (1 - Polynomial.X) * (Polynomial.X ^ (N + 1) * ∑ k ∈ Finset.range d, Polynomial.X ^ k) := by ring
    have h1X_ne : (1 - Polynomial.X : ℤ[X]) ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval 0) h0
      simp at this
    have hEP_eq : E_poly X Y N + Polynomial.X ^ y * P_poly X Y n₀ =
        Polynomial.X ^ (N + 1) * ∑ k ∈ Finset.range d, Polynomial.X ^ k :=
      mul_left_cancel₀ h1X_ne hdiff_eq
    -- Evaluate at X = 1: crossing X Y N + ∑_{k < n₀} (rep X Y k - 1) = d, hence d = L - 1!
    have hd_eq : (d : ℤ) = L - 1 := by
      have hev := congrArg (Polynomial.eval 1) hEP_eq
      rw [Polynomial.eval_add, eval_one_E_poly, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, one_pow, one_mul, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, one_pow, one_mul, eval_finset_sum'] at hev
      have hP1 : (P_poly X Y n₀).eval 1 = ∑ k ∈ Finset.range n₀, ((rep X Y k : ℤ) - 1) := by
        simp [P_poly, eval_finset_sum']
      have hsum1 : ∑ k ∈ Finset.range d, (Polynomial.X ^ k : ℤ[X]).eval 1 = (d : ℤ) := by
        simp
      rw [hP1, hsum1] at hev
      have hc := crossing_eq_excess_sub hhrXY hN_n0
      rw [hΔ] at hc
      omega
    -- Lower bound at N' ≥ N_lb: L ≤ 2L - 1 - 2d, hence 2d ≤ L - 1 = d, so d = 0 and L = 1!
    have hL_le_N' : L ≤ (count X N' * count Y N' : ℤ) - N' := by
      have hge := hN_lb N' (by dsimp [N']; omega)
      rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hge
      · simpa [mul_comm] using hge
    have hd0 : d = 0 := by omega
    have hL1 : L = 1 := by omega
    have hy_eq : y = N + 1 := by dsimp [d] at hd0; omega
    have hN'_eq : N' = 2 * N + 1 := by dsimp [N']; omega
    -- Deduce ∀ n, rep X Y n ≤ 1 from E_poly + X^(N+1) * P_poly = 0!
    have hrep_le1 : ∀ n : ℕ, rep X Y n ≤ 1 := by
      rw [hd0, hy_eq, Finset.range_zero, Finset.sum_empty, mul_zero] at hEP_eq
      intro n
      by_cases hn : n < n₀
      · have hc := congrArg (fun p : ℤ[X] => p.coeff (N + 1 + n)) hEP_eq
        rw [Polynomial.coeff_add, Polynomial.coeff_zero,
            show N + 1 + n = (N + 1) + n by rfl,
            Polynomial.coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left,
            coeff_P_poly, if_pos hn] at hc
        have hnn := coeff_E_poly_nonneg X Y N (N + 1 + n)
        omega
      · rw [hhrXY n (by omega)]
    -- Deduce B₁ = X^(N+1) * B_poly Y N by cancelling Q ≠ 0!
    have hB1_eq : B₁ = Polynomial.X ^ (N + 1) * B_poly Y N := by
      have hQ_ne : Q_poly X Y n₀ ≠ 0 := by
        intro h0
        have := Q_poly_coeff_zero hn₀ h0X h0Y
        rw [h0, Polynomial.coeff_zero] at this; norm_num at this
      have hmul : Q_poly X Y n₀ * B₁ = Q_poly X Y n₀ * (Polynomial.X ^ (N + 1) * B_poly Y N) := by
        rw [hQB1, hF_rigid, hy_eq]; ring
      exact mul_left_cancel₀ hQ_ne hmul
    -- Extract exact doubling of X and Y on [0, 2N + 1]!
    have hX_dbl : ∀ a ≤ 2 * N + 1, a ∈ X ↔ a ≤ N ∧ a ∈ X := by
      rwa [hN'_eq] at hX_N'
    have hY_dbl : ∀ b ≤ 2 * N + 1, b ∈ Y ↔ (b ≤ N ∧ b ∈ Y) ∨ (N + 1 ≤ b ∧ b - (N + 1) ∈ Y) := by
      intro b hb
      rw [hN'_eq] at hY_N'
      conv_lhs => rw [hY_N' b hb]
      rw [hy_eq]
      constructor
      · rintro (h1 | ⟨hlo, hhi, hbY⟩)
        · exact Or.inl h1
        · right
          refine ⟨hlo, ?_⟩
          have hc := congrArg (fun p : ℤ[X] => p.coeff b) hB1_eq
          rw [show B₁ = B1_poly Y (N + 1) (N / 2) by dsimp [B₁]; rw [hy_eq],
              coeff_B1_poly, Polynomial.coeff_X_pow_mul',
              if_pos hlo, coeff_B_poly] at hc
          have hlhs : (if N + 1 ≤ b ∧ b ≤ N + 1 + N / 2 ∧ b ∈ Y then (1 : ℤ) else 0) = 1 :=
            if_pos ⟨hlo, hhi, hbY⟩
          rw [hlhs] at hc
          split_ifs at hc with hm
          · exact hm.2
          · norm_num at hc
      · rintro (h1 | ⟨hlo, hsub⟩)
        · exact Or.inl h1
        · right
          have hc := congrArg (fun p : ℤ[X] => p.coeff b) hB1_eq
          rw [show B₁ = B1_poly Y (N + 1) (N / 2) by dsimp [B₁]; rw [hy_eq],
              coeff_B1_poly, Polynomial.coeff_X_pow_mul',
              if_pos hlo, coeff_B_poly] at hc
          have hrhs : (if b - (N + 1) ≤ N ∧ b - (N + 1) ∈ Y then (1 : ℤ) else 0) = 1 :=
            if_pos ⟨by omega, hsub⟩
          rw [hrhs] at hc
          split_ifs at hc with hm
          · exact hm
          · norm_num at hc
    have hΔ_2N1 : (count X (2 * N + 1) * count Y (2 * N + 1) : ℤ) - (2 * N + 1) = 1 := by
      rw [hN'_eq, hL1, hd0] at hΔ'
      simpa using hΔ'
    have hX_half_next : maxBelow X (2 * N + 1) ≤ (2 * N + 1) / 2 := by
      rw [hN'_eq] at hmaxX'
      rw [hmaxX']
      have h1 : (maxBelow X N : ℝ) < (2 / 3 + 1 / 30) * (N : ℝ) := by
        have := (abs_lt.mp hXY_close.1).2
        have hε_30 : ε_fin ≤ 1 / 30 := le_trans (min_le_left _ _) (min_le_left _ _)
        nlinarith
      have h2 : maxBelow X N ≤ N := by
        have : (maxBelow X N : ℝ) < (N : ℝ) := by nlinarith
        exact le_of_lt (by exact_mod_cast this)
      omega
    exact ⟨hL1, hrep_le1, hX_dbl, hY_dbl, hΔ_2N1, hX_half_next⟩
  -- Pick ONE witness Nw ≥ Nstar with excess L to establish L = 1 and ∀ n, rep A B n ≤ 1 globally!
  obtain ⟨Nw, hNw_ge, hNw_Δ⟩ := hL_io Nstar
  have hNw_NcA : NcA ≤ Nw := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hNw_ge
  have hNw_n0 : n₀ ≤ Nw := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hNw_ge
  have hNw_abs : |(count A Nw * count B Nw : ℤ) - Nw| ≤ (Int.natAbs L : ℤ) := by
    rw [hNw_Δ, Int.abs_eq_natAbs]
  have hNw_cross : crossing A B Nw ≤ C_const := by
    have hc := crossing_eq_excess_sub hr hNw_n0
    rw [hNw_Δ] at hc; dsimp [C_const]; omega
  have hNw_side := (hcoarseA Nw hNw_NcA hNw_abs hNw_cross).1
  have ⟨hL1, hrep_all⟩ : L = 1 ∧ (∀ n : ℕ, rep A B n ≤ 1) := by
    rcases hNw_side with hB_half | hA_half
    · have h1 := hone_side A B (Or.inl ⟨rfl, rfl⟩) Nw hNw_ge hNw_Δ hB_half
      exact ⟨h1.1, h1.2.1⟩
    · have h1 := hone_side B A (Or.inr ⟨rfl, rfl⟩) Nw hNw_ge (by simpa [mul_comm] using hNw_Δ) hA_half
      exact ⟨h1.1, fun n => by rw [rep_comm]; exact h1.2.1 n⟩
  refine ⟨by rw [hL_eq, hL1], hrep_all, Nstar, fun N hN hΔ => ?_⟩
  have hΔ_L : (count A N * count B N : ℤ) - N = L := by omega
  have hN_NcA : NcA ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hN
  have hN_n0 : n₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hN_abs : |(count A N * count B N : ℤ) - N| ≤ (Int.natAbs L : ℤ) := by
    rw [hΔ_L, Int.abs_eq_natAbs]
  have hN_cross : crossing A B N ≤ C_const := by
    have hc := crossing_eq_excess_sub hr hN_n0
    rw [hΔ_L] at hc; dsimp [C_const]; omega
  refine ⟨(hcoarseA N hN_NcA hN_abs hN_cross).1, fun hB_half => ?_, fun hA_half => ?_⟩
  · have h1 := hone_side A B (Or.inl ⟨rfl, rfl⟩) N hN hΔ_L hB_half
    exact ⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2⟩
  · have h1 := hone_side B A (Or.inr ⟨rfl, rfl⟩) N hN (by simpa [mul_comm] using hΔ_L) hA_half
    exact ⟨h1.2.2.1, h1.2.2.2.1, by simpa [mul_comm] using h1.2.2.2.2.1, h1.2.2.2.2.2⟩

/-! ### Step 5b: Global Structural Rigidity (Normalized Case `0 ∈ A ∩ B`) -/

set_option maxHeartbeats 800000 in
/-- **Global Structural Rigidity for Normalized Pairs (`0 ∈ A ∩ B`):**
Every normalized almost perfect additive complement pair `(A, B)` with `upperRatio A B < 8/5`
has `minExcess A B = 1`, `∀ n, rep A B n ≤ 1`, `upperRatio A B = 3/2`, and admits an exact
modular binary factorization `C₀ ⊕ D₀ ≡ ℤ/Mℤ` with (up to swapping `A` and `B`)
`A = C₀ + 2M·E_bin` and `B = D₀ + M·E_bin`. -/
theorem global_structural_rigidity_normalized {A B : Set ℕ} (h : IsAlmostPerfect A B)
    (h0A : 0 ∈ A) (h0B : 0 ∈ B) (hΛ : upperRatio A B < 8 / 5) :
    minExcess A B = 1 ∧
    (∀ n : ℕ, rep A B n ≤ 1) ∧
    (∃ (M : ℕ) (C₀ D₀ : Finset ℕ),
      IsModFactorization M C₀ D₀ ∧
      ((A = modBinaryA 0 M C₀ ∧ B = modBinaryB 0 M D₀) ∨
       (B = modBinaryA 0 M C₀ ∧ A = modBinaryB 0 M D₀))) ∧
    upperRatio A B = 3 / 2 := by
  classical
  obtain ⟨hmin1, hrep1, Nstar, hrig⟩ := rigidity_at_large_level h h0A h0B hΛ
  obtain ⟨L, _, hL_io, hL_eq⟩ := exists_minExcess_spec h
  have hL1 : L = 1 := hL_eq.symm.trans hmin1
  obtain ⟨N₀, hN₀_ge, hN₀_Δ⟩ := hL_io Nstar
  rw [hL1] at hN₀_Δ
  have hside0 := (hrig N₀ hN₀_ge hN₀_Δ).1
  -- Helper proving the Type B-double case directly for a pair (X, Y)
  have hfrom_Bdouble : ∀ (X Y : Set ℕ),
      0 ∈ X → 0 ∈ Y →
      (∀ n, rep X Y n ≤ 1) →
      (∀ N ≥ Nstar, (count X N * count Y N : ℤ) - N = 1 →
        (maxBelow Y N ≤ N / 2 →
          (∀ a ≤ 2 * N + 1, a ∈ X ↔ a ≤ N ∧ a ∈ X) ∧
          (∀ b ≤ 2 * N + 1, b ∈ Y ↔ (b ≤ N ∧ b ∈ Y) ∨ (N + 1 ≤ b ∧ b - (N + 1) ∈ Y)) ∧
          (count X (2 * N + 1) * count Y (2 * N + 1) : ℤ) - (2 * N + 1) = 1 ∧
          maxBelow X (2 * N + 1) ≤ (2 * N + 1) / 2) ∧
        (maxBelow X N ≤ N / 2 →
          (∀ b ≤ 2 * N + 1, b ∈ Y ↔ b ≤ N ∧ b ∈ Y) ∧
          (∀ a ≤ 2 * N + 1, a ∈ X ↔ (a ≤ N ∧ a ∈ X) ∨ (N + 1 ≤ a ∧ a - (N + 1) ∈ X)) ∧
          (count X (2 * N + 1) * count Y (2 * N + 1) : ℤ) - (2 * N + 1) = 1 ∧
          maxBelow Y (2 * N + 1) ≤ (2 * N + 1) / 2)) →
      (count X N₀ * count Y N₀ : ℤ) - N₀ = 1 →
      maxBelow Y N₀ ≤ N₀ / 2 →
      ∃ (M : ℕ) (C₀ D₀ : Finset ℕ),
        IsModFactorization M C₀ D₀ ∧ X = modBinaryA 0 M C₀ ∧ Y = modBinaryB 0 M D₀ := by
    intro X Y h0X h0Y hrepXY hrigXY hΔ0 hY0_half
    let M : ℕ := N₀ + 1
    let C₀ : Finset ℕ := (Finset.range M).filter (· ∈ X)
    let D₀ : Finset ℕ := (Finset.range M).filter (· ∈ Y)
    have hM_pos : 1 ≤ M := by dsimp [M]; omega
    -- Induction on r : ℕ at level N_r = 4^r * M - 1!
    have hind : ∀ r : ℕ,
        let Nr := 4 ^ r * M - 1
        Nstar ≤ Nr ∧
        (count X Nr * count Y Nr : ℤ) - Nr = 1 ∧
        maxBelow Y Nr ≤ Nr / 2 ∧
        (∀ a ≤ Nr, a ∈ X ↔ ∃ c ∈ C₀, ∃ e ∈ Ebin, e < 4 ^ r ∧ a = c + 2 * M * e) ∧
        (∀ b ≤ Nr, b ∈ Y ↔ ∃ d ∈ D₀, ∃ e ∈ Ebin, e < 4 ^ r ∧ b = d + M * e) := by
      intro r
      induction r with
      | zero =>
        have hN0_eq : 4 ^ 0 * M - 1 = N₀ := by dsimp [M]; omega
        rw [hN0_eq]
        refine ⟨hN₀_ge, hΔ0, hY0_half, ?_, ?_⟩
        · intro a ha
          constructor
          · intro haX
            exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [M]; omega), haX⟩,
              0, zero_mem_Ebin, by norm_num, by omega⟩
          · rintro ⟨c, hc, e, _, he_lt, rfl⟩
            have he0 : e = 0 := by norm_num at he_lt; omega
            subst he0
            simpa using (Finset.mem_filter.mp hc).2
        · intro b hb
          constructor
          · intro hbY
            exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [M]; omega), hbY⟩,
              0, zero_mem_Ebin, by norm_num, by omega⟩
          · rintro ⟨d, hd, e, _, he_lt, rfl⟩
            have he0 : e = 0 := by norm_num at he_lt; omega
            subst he0
            simpa using (Finset.mem_filter.mp hd).2
      | succ r ih =>
        set Nr := 4 ^ r * M - 1
        have hNr_pos : 1 ≤ 4 ^ r * M := Nat.mul_pos (by positivity) hM_pos
        have hNr1 : Nr + 1 = 4 ^ r * M := by dsimp [Nr]; omega
        obtain ⟨hNr_ge, hNr_Δ, hNr_half, hNr_X, hNr_Y⟩ := ih
        -- Step 1 (Type B-double): Nr → Nr' = 2 * Nr + 1 = 2 * 4^r * M - 1
        obtain ⟨hX1, hY1, hΔ1, hX1_half⟩ := (hrigXY Nr hNr_ge hNr_Δ).1 hNr_half
        set Nr' := 2 * Nr + 1
        have hNr'_1 : Nr' + 1 = 2 * 4 ^ r * M := by
          have h1 : Nr' + 1 = 2 * (Nr + 1) := by dsimp [Nr']; omega
          rw [h1, hNr1]; ring
        have hNr'_eq : Nr' = 2 * 4 ^ r * M - 1 := by omega
        -- Step 2 (Type A-double): Nr' → N_{r+1} = 2 * Nr' + 1 = 4^(r+1) * M - 1
        have hNr'_ge : Nstar ≤ Nr' := by dsimp [Nr']; omega
        obtain ⟨hY2, hX2, hΔ2, hY2_half⟩ := (hrigXY Nr' hNr'_ge hΔ1).2 hX1_half
        have hNsucc_1 : (2 * Nr' + 1) + 1 = 4 ^ (r + 1) * M := by
          have h1 : (2 * Nr' + 1) + 1 = 2 * (Nr' + 1) := by omega
          rw [h1, hNr'_1, pow_succ]; ring
        have hNsucc_eq : 2 * Nr' + 1 = 4 ^ (r + 1) * M - 1 := by omega
        rw [← hNsucc_eq]
        refine ⟨by omega, hΔ2, hY2_half, ?_, ?_⟩
        · -- Characterize X on [0, 2 * Nr' + 1]
          intro a ha
          rw [hX2 a ha]
          constructor
          · rintro (⟨ha', haX⟩ | ⟨hlo, hsubX⟩)
            · have ha_le : a ≤ Nr := ((hX1 a ha').mp haX).1
              obtain ⟨c, hc, e, he, he_lt, rfl⟩ := (hNr_X a ha_le).mp haX
              exact ⟨c, hc, e, he, lt_of_lt_of_le he_lt (Nat.pow_le_pow_right (by omega) (Nat.le_succ r)), rfl⟩
            · have hsub_le' : a - (Nr' + 1) ≤ Nr' := by omega
              have hsub_le : a - (Nr' + 1) ≤ Nr := ((hX1 _ hsub_le').mp hsubX).1
              obtain ⟨c, hc, e, he, he_lt, hsub_eq⟩ := (hNr_X _ hsub_le).mp hsubX
              refine ⟨c, hc, e + 4 ^ r, ?_, ?_, ?_⟩
              · exact (Ebin_lt_pow_four_iff.mpr (Or.inr ⟨Nat.le_add_left _ _, by simpa using he, by simpa using he_lt⟩)).1
              · rw [pow_succ]; omega
              · have h1 : a = (a - (Nr' + 1)) + (Nr' + 1) := by omega
                rw [h1, hsub_eq, hNr'_1]; ring
          · rintro ⟨c, hc, e, he, he_lt, rfl⟩
            have hc_lt : c < M := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
            rcases Ebin_lt_pow_four_iff.mp ⟨he, he_lt⟩ with ⟨he', he'_lt⟩ | ⟨hge, hsub_e, hsub_lt⟩
            · left
              -- If e ∈ Ebin and e < 4^r, then 3 * e < 4^r, so 2 * e < 4^r, hence c + 2Me ≤ Nr ≤ Nr'
              have h2e_lt : 2 * e < 4 ^ r := by
                obtain ⟨v, rfl⟩ := binToFour_surj_Ebin he'
                have hv_lt : v < 2 ^ r := by
                  by_contra hge'; push Not at hge'
                  have := binToFour_strictMono.monotone hge'
                  rw [binToFour_pow_two] at this; omega
                have h3 := binToFour_le_div_three hv_lt
                omega
              have ha_Nr : c + 2 * M * e ≤ Nr := by
                have h1 : 2 * e + 1 ≤ 4 ^ r := by omega
                have h2 : M * (2 * e + 1) ≤ M * 4 ^ r := Nat.mul_le_mul_left M h1
                have h3 : M * 4 ^ r = 4 ^ r * M := Nat.mul_comm M (4 ^ r)
                have h4 : M * (2 * e + 1) = 2 * M * e + M := by ring
                omega
              have ha_le : c + 2 * M * e ≤ Nr' := by dsimp [Nr']; omega
              exact ⟨ha_le, (hX1 _ ha_le).mpr ⟨ha_Nr, (hNr_X _ ha_Nr).mpr ⟨c, hc, e, he', he'_lt, rfl⟩⟩⟩
            · right
              have hlo : Nr' + 1 ≤ c + 2 * M * e := by
                have h1 : 2 * M * 4 ^ r ≤ 2 * M * e := Nat.mul_le_mul_left (2 * M) hge
                have h2 : Nr' + 1 = 2 * M * 4 ^ r := by rw [hNr'_1]; ring
                omega
              refine ⟨hlo, ?_⟩
              have hsub_eq : c + 2 * M * e - (Nr' + 1) = c + 2 * M * (e - 4 ^ r) := by
                have h1 : c + 2 * M * (e - 4 ^ r) + (Nr' + 1) = c + 2 * M * e := by
                  rw [hNr'_1]
                  have he_split : e - 4 ^ r + 4 ^ r = e := Nat.sub_add_cancel hge
                  calc c + 2 * M * (e - 4 ^ r) + 2 * 4 ^ r * M
                      = c + 2 * M * (e - 4 ^ r + 4 ^ r) := by ring
                    _ = c + 2 * M * e := by rw [he_split]
                omega
              rw [hsub_eq]
              have h2e_lt : 2 * (e - 4 ^ r) < 4 ^ r := by
                obtain ⟨v, hv⟩ := binToFour_surj_Ebin hsub_e
                have hv_lt : v < 2 ^ r := by
                  by_contra hge'; push Not at hge'
                  have := binToFour_strictMono.monotone hge'
                  rw [binToFour_pow_two, hv] at this; omega
                have h3 := binToFour_le_div_three hv_lt
                rw [hv] at h3; omega
              have hsub_Nr : c + 2 * M * (e - 4 ^ r) ≤ Nr := by
                have h1 : 2 * (e - 4 ^ r) + 1 ≤ 4 ^ r := by omega
                have h2 : M * (2 * (e - 4 ^ r) + 1) ≤ M * 4 ^ r := Nat.mul_le_mul_left M h1
                have h3 : M * 4 ^ r = 4 ^ r * M := Nat.mul_comm M (4 ^ r)
                have h4 : M * (2 * (e - 4 ^ r) + 1) = 2 * M * (e - 4 ^ r) + M := by ring
                omega
              have hsub_Nr' : c + 2 * M * (e - 4 ^ r) ≤ Nr' := by dsimp [Nr']; omega
              exact (hX1 _ hsub_Nr').mpr ⟨hsub_Nr, (hNr_X _ hsub_Nr).mpr ⟨c, hc, e - 4 ^ r, hsub_e, hsub_lt, rfl⟩⟩
        · -- Characterize Y on [0, 2 * Nr' + 1]
          intro b hb
          rw [hY2 b hb]
          constructor
          · rintro ⟨hb', hbY⟩
            rcases (hY1 b hb').mp hbY with ⟨hb_le, hbY'⟩ | ⟨hlo, hsubY⟩
            · obtain ⟨d, hd, e, he, he_lt, rfl⟩ := (hNr_Y b hb_le).mp hbY'
              exact ⟨d, hd, e, he, lt_of_lt_of_le he_lt (Nat.pow_le_pow_right (by omega) (Nat.le_succ r)), rfl⟩
            · have hsub_le : b - (Nr + 1) ≤ Nr := by dsimp [Nr'] at hb'; omega
              obtain ⟨d, hd, e, he, he_lt, hsub_eq⟩ := (hNr_Y _ hsub_le).mp hsubY
              refine ⟨d, hd, e + 4 ^ r, ?_, ?_, ?_⟩
              · exact (Ebin_lt_pow_four_iff.mpr (Or.inr ⟨Nat.le_add_left _ _, by simpa using he, by simpa using he_lt⟩)).1
              · rw [pow_succ]; omega
              · have h1 : b = (b - (Nr + 1)) + (Nr + 1) := by omega
                rw [h1, hsub_eq, hNr1]; ring
          · rintro ⟨d, hd, e, he, he_lt, rfl⟩
            have hd_lt : d < M := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
            -- Any e ∈ Ebin with e < 4^(r+1) satisfies e < 2 * 4^r!
            have he_2r : e < 2 * 4 ^ r := by
              rcases Ebin_lt_pow_four_iff.mp ⟨he, he_lt⟩ with ⟨_, h1⟩ | ⟨_, _, h2⟩ <;> omega
            have hb_Nr' : d + M * e ≤ Nr' := by
              have h1 : e + 1 ≤ 2 * 4 ^ r := by omega
              have h2 : M * (e + 1) ≤ M * (2 * 4 ^ r) := Nat.mul_le_mul_left M h1
              have h3 : M * (2 * 4 ^ r) = 2 * 4 ^ r * M := by ring
              have h4 : M * (e + 1) = M * e + M := by ring
              omega
            refine ⟨hb_Nr', (hY1 _ hb_Nr').mpr ?_⟩
            rcases Ebin_lt_pow_four_iff.mp ⟨he, he_lt⟩ with ⟨he', he'_lt⟩ | ⟨hge, hsub_e, hsub_lt⟩
            · left
              have hb_Nr : d + M * e ≤ Nr := by
                have h1 : e + 1 ≤ 4 ^ r := by omega
                have h2 : M * (e + 1) ≤ M * 4 ^ r := Nat.mul_le_mul_left M h1
                have h3 : M * 4 ^ r = 4 ^ r * M := Nat.mul_comm M (4 ^ r)
                have h4 : M * (e + 1) = M * e + M := by ring
                omega
              exact ⟨hb_Nr, (hNr_Y _ hb_Nr).mpr ⟨d, hd, e, he', he'_lt, rfl⟩⟩
            · right
              have hlo : Nr + 1 ≤ d + M * e := by
                have h1 : M * 4 ^ r ≤ M * e := Nat.mul_le_mul_left M hge
                have h2 : Nr + 1 = M * 4 ^ r := by rw [hNr1]; ring
                omega
              refine ⟨hlo, ?_⟩
              have hsub_eq : d + M * e - (Nr + 1) = d + M * (e - 4 ^ r) := by
                have h1 : d + M * (e - 4 ^ r) + (Nr + 1) = d + M * e := by
                  rw [hNr1]
                  have he_split : e - 4 ^ r + 4 ^ r = e := Nat.sub_add_cancel hge
                  calc d + M * (e - 4 ^ r) + 4 ^ r * M
                      = d + M * (e - 4 ^ r + 4 ^ r) := by ring
                    _ = d + M * e := by rw [he_split]
                omega
              rw [hsub_eq]
              have hsub_Nr : d + M * (e - 4 ^ r) ≤ Nr := by
                have h1 : (e - 4 ^ r) + 1 ≤ 4 ^ r := by omega
                have h2 : M * ((e - 4 ^ r) + 1) ≤ M * 4 ^ r := Nat.mul_le_mul_left M h1
                have h3 : M * 4 ^ r = 4 ^ r * M := Nat.mul_comm M (4 ^ r)
                have h4 : M * ((e - 4 ^ r) + 1) = M * (e - 4 ^ r) + M := by ring
                omega
              exact (hNr_Y _ hsub_Nr).mpr ⟨d, hd, e - 4 ^ r, hsub_e, hsub_lt, rfl⟩
    -- Take union over all r to get X = modBinaryA 0 M C₀ and Y = modBinaryB 0 M D₀!
    have hX_eq : X = modBinaryA 0 M C₀ := by
      ext a
      have ha_le : a ≤ 4 ^ (a + 1) * M - 1 := by
        have h1 : a + 1 < 4 ^ (a + 1) := Nat.lt_pow_self (by omega : 1 < 4)
        have h2 : 4 ^ (a + 1) ≤ 4 ^ (a + 1) * M := Nat.le_mul_of_pos_right _ hM_pos
        omega
      rw [(hind (a + 1)).2.2.2.1 a ha_le]
      simp only [modBinaryA, Set.mem_setOf_eq, zero_add]
      constructor
      · rintro ⟨c, hc, e, he, _, rfl⟩; exact ⟨c, hc, e, he, rfl⟩
      · rintro ⟨c, hc, e, he, rfl⟩
        have he_lt : e < 4 ^ (c + 2 * M * e + 1) := by
          have h1 : c + 2 * M * e + 1 < 4 ^ (c + 2 * M * e + 1) := Nat.lt_pow_self (by omega : 1 < 4)
          have h2 : e ≤ 2 * M * e := Nat.le_mul_of_pos_left e (by omega)
          omega
        exact ⟨c, hc, e, he, he_lt, rfl⟩
    have hY_eq : Y = modBinaryB 0 M D₀ := by
      ext b
      have hb_le : b ≤ 4 ^ (b + 1) * M - 1 := by
        have h1 : b + 1 < 4 ^ (b + 1) := Nat.lt_pow_self (by omega : 1 < 4)
        have h2 : 4 ^ (b + 1) ≤ 4 ^ (b + 1) * M := Nat.le_mul_of_pos_right _ hM_pos
        omega
      rw [(hind (b + 1)).2.2.2.2 b hb_le]
      simp only [modBinaryB, Set.mem_setOf_eq, zero_add]
      constructor
      · rintro ⟨d, hd, e, he, _, rfl⟩; exact ⟨d, hd, e, he, rfl⟩
      · rintro ⟨d, hd, e, he, rfl⟩
        have he_lt : e < 4 ^ (d + M * e + 1) := by
          have h1 : d + M * e + 1 < 4 ^ (d + M * e + 1) := Nat.lt_pow_self (by omega : 1 < 4)
          have h2 : e ≤ M * e := Nat.le_mul_of_pos_left e hM_pos
          omega
        exact ⟨d, hd, e, he, he_lt, rfl⟩
    -- Prove IsModFactorization M C₀ D₀ in 12 lines!
    have hfac : IsModFactorization M C₀ D₀ := by
      refine ⟨hM_pos,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hM_pos, h0X⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hM_pos, h0Y⟩,
        fun c hc => Finset.mem_range.mp (Finset.mem_filter.mp hc).1,
        fun d hd => Finset.mem_range.mp (Finset.mem_filter.mp hd).1,
        ?_, ?_⟩
      · have hC : C₀.card = count X N₀ := by
          unfold C₀ count; dsimp [M]; congr 1; ext a; simp
        have hD : D₀.card = count Y N₀ := by
          unfold D₀ count; dsimp [M]; congr 1; ext b; simp
        rw [hC, hD]; dsimp [M]
        have h1 : ((count X N₀ * count Y N₀ : ℕ) : ℤ) = ((N₀ + 1 : ℕ) : ℤ) := by
          push_cast; linarith [hΔ0]
        exact_mod_cast h1
      · intro c₁ hc₁ c₂ hc₂ d₁ hd₁ d₂ hd₂ hmod
        have hc₁_lt : c₁ < M := Finset.mem_range.mp (Finset.mem_filter.mp hc₁).1
        have hc₂_lt : c₂ < M := Finset.mem_range.mp (Finset.mem_filter.mp hc₂).1
        have hd₁_lt : d₁ < M := Finset.mem_range.mp (Finset.mem_filter.mp hd₁).1
        have hd₂_lt : d₂ < M := Finset.mem_range.mp (Finset.mem_filter.mp hd₂).1
        have hc₁X : c₁ ∈ X := (Finset.mem_filter.mp hc₁).2
        have hc₂X : c₂ ∈ X := (Finset.mem_filter.mp hc₂).2
        have hd₁Y : d₁ ∈ Y := (Finset.mem_filter.mp hd₁).2
        have hd₂Y : d₂ ∈ Y := (Finset.mem_filter.mp hd₂).2
        -- Since c₁ + d₁ < 2M and c₂ + d₂ < 2M with equal mod M, they differ by 0 or ±M!
        have hcases : c₁ + d₁ = c₂ + d₂ ∨ c₁ + d₁ + M = c₂ + d₂ ∨ c₁ + d₁ = c₂ + d₂ + M := by
          have hq1 : (c₁ + d₁) / M = 0 ∨ (c₁ + d₁) / M = 1 := by
            have : (c₁ + d₁) / M < 2 := (Nat.div_lt_iff_lt_mul hM_pos).mpr (by omega)
            omega
          have hq2 : (c₂ + d₂) / M = 0 ∨ (c₂ + d₂) / M = 1 := by
            have : (c₂ + d₂) / M < 2 := (Nat.div_lt_iff_lt_mul hM_pos).mpr (by omega)
            omega
          have hd1 := Nat.div_add_mod (c₁ + d₁) M
          have hd2 := Nat.div_add_mod (c₂ + d₂) M
          rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2 <;>
            simp only [h1, h2, mul_zero, mul_one, zero_add] at hd1 hd2 <;> omega
        rcases hcases with heq | hplus | hminus
        · exact (rep_le_one_iff X Y (c₁ + d₁)).mp (hrepXY _) c₁ hc₁X d₁ hd₁Y c₂ hc₂X d₂ hd₂Y rfl heq.symm
        · -- d₁ + M ∈ Y since 1 ∈ Ebin!
          have hd1M : d₁ + M ∈ Y := by
            rw [hY_eq]; exact ⟨d₁, hd₁, 1, one_mem_Ebin, by ring⟩
          have hpair := (rep_le_one_iff X Y (c₂ + d₂)).mp (hrepXY _) c₁ hc₁X (d₁ + M) hd1M c₂ hc₂X d₂ hd₂Y (by omega) rfl
          omega
        · have hd2M : d₂ + M ∈ Y := by
            rw [hY_eq]; exact ⟨d₂, hd₂, 1, one_mem_Ebin, by ring⟩
          have hpair := (rep_le_one_iff X Y (c₁ + d₁)).mp (hrepXY _) c₁ hc₁X d₁ hd₁Y c₂ hc₂X (d₂ + M) hd2M rfl (by omega)
          omega
    exact ⟨M, C₀, D₀, hfac, hX_eq, hY_eq⟩
  -- Apply hfrom_Bdouble to (A, B) or (B, A) according to hside0!
  rcases hside0 with hB_half | hA_half
  · obtain ⟨M, C₀, D₀, hfac, hA_eq, hB_eq⟩ :=
      hfrom_Bdouble A B h0A h0B hrep1 (fun N hN hΔ => (hrig N hN hΔ).2) hN₀_Δ hB_half
    have hratio : upperRatio A B = 3 / 2 := by
      rw [hA_eq, hB_eq]; exact (modBinary_properties (a₀ := 0) (b₀ := 0) hfac).2.2.2
    exact ⟨hmin1, hrep1, ⟨M, C₀, D₀, hfac, Or.inl ⟨hA_eq, hB_eq⟩⟩, hratio⟩
  · obtain ⟨M, C₀, D₀, hfac, hB_eq, hA_eq⟩ :=
      hfrom_Bdouble B A h0B h0A (fun n => by rw [rep_comm]; exact hrep1 n)
        (fun N hN hΔ => by
          have hr' := (hrig N hN (by simpa [mul_comm] using hΔ)).2
          refine ⟨fun h1 => ?_, fun h2 => ?_⟩
          · obtain ⟨ha, hb, hΔ', hB'⟩ := hr'.2 h1
            exact ⟨ha, hb, by simpa [mul_comm] using hΔ', hB'⟩
          · obtain ⟨ha, hb, hΔ', hA'⟩ := hr'.1 h2
            exact ⟨ha, hb, by simpa [mul_comm] using hΔ', hA'⟩)
        (by simpa [mul_comm] using hN₀_Δ) hA_half
    have hratio : upperRatio A B = 3 / 2 := by
      rw [upperRatio_comm, hB_eq, hA_eq]
      exact (modBinary_properties (a₀ := 0) (b₀ := 0) hfac).2.2.2
    exact ⟨hmin1, hrep1, ⟨M, C₀, D₀, hfac, Or.inr ⟨hB_eq, hA_eq⟩⟩, hratio⟩

/-! ### Main Theorem, Spectral Gap Theorem, and Complete `↔` Characterization -/

/-- **Main Theorem (Spectral Gap and Exact Structural Rigidity):**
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
  intro a₀ b₀ A' B'
  obtain ⟨h0A', h0B', hAP'⟩ := shift_isAlmostPerfect h
  have hΛ' : upperRatio A' B' < 8 / 5 := by
    rwa [shift_upperRatio_eq h]
  obtain ⟨hmin1, hrep'1, ⟨M, C₀, D₀, hfac, hstruct'⟩, hratio'⟩ :=
    global_structural_rigidity_normalized hAP' h0A' h0B' hΛ'
  have ha₀_le : ∀ a ∈ A, a₀ ≤ a := fun a ha => Nat.sInf_le ha
  have hb₀_le : ∀ b ∈ B, b₀ ≤ b := fun b hb => Nat.sInf_le hb
  have hrep1 : ∀ n : ℕ, rep A B n ≤ 1 := by
    intro n
    by_cases hlt : n < a₀ + b₀
    · rw [rep_eq_zero_of_lt_min_add ha₀_le hb₀_le hlt]; omega
    · push_neg at hlt
      have heq : rep A B n = rep A' B' (n - (a₀ + b₀)) := by
        rw [rep_shiftSet A B a₀ b₀ _ ha₀_le hb₀_le]
        congr 1; omega
      rw [heq]; exact hrep'1 _
  have hliftA : ∀ (X : Set ℕ) (x₀ : ℕ) (S : Finset ℕ), (∀ x ∈ X, x₀ ≤ x) →
      shiftSet X x₀ = modBinaryA 0 M S → X = modBinaryA x₀ M S := by
    intro X x₀ S hx₀ heq
    ext x
    constructor
    · intro hx
      have hge := hx₀ x hx
      have hmem : x - x₀ ∈ shiftSet X x₀ := by
        simp only [shiftSet, Set.mem_setOf_eq, Nat.sub_add_cancel hge]; exact hx
      rw [heq] at hmem
      rcases hmem with ⟨c, hc, e, he, hval⟩
      exact ⟨c, hc, e, he, by omega⟩
    · rintro ⟨c, hc, e, he, rfl⟩
      have hmem : c + 2 * M * e ∈ shiftSet X x₀ := by
        rw [heq]; exact ⟨c, hc, e, he, by omega⟩
      simp only [shiftSet, Set.mem_setOf_eq] at hmem
      rwa [show x₀ + c + 2 * M * e = c + 2 * M * e + x₀ by omega]
  have hliftB : ∀ (X : Set ℕ) (x₀ : ℕ) (S : Finset ℕ), (∀ x ∈ X, x₀ ≤ x) →
      shiftSet X x₀ = modBinaryB 0 M S → X = modBinaryB x₀ M S := by
    intro X x₀ S hx₀ heq
    ext x
    constructor
    · intro hx
      have hge := hx₀ x hx
      have hmem : x - x₀ ∈ shiftSet X x₀ := by
        simp only [shiftSet, Set.mem_setOf_eq, Nat.sub_add_cancel hge]; exact hx
      rw [heq] at hmem
      rcases hmem with ⟨d, hd, e, he, hval⟩
      exact ⟨d, hd, e, he, by omega⟩
    · rintro ⟨d, hd, e, he, rfl⟩
      have hmem : d + M * e ∈ shiftSet X x₀ := by
        rw [heq]; exact ⟨d, hd, e, he, by omega⟩
      simp only [shiftSet, Set.mem_setOf_eq] at hmem
      rwa [show x₀ + d + M * e = d + M * e + x₀ by omega]
  have hstruct : (A = modBinaryA a₀ M C₀ ∧ B = modBinaryB b₀ M D₀) ∨
      (B = modBinaryA b₀ M C₀ ∧ A = modBinaryB a₀ M D₀) := by
    rcases hstruct' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hliftA A a₀ C₀ ha₀_le h1, hliftB B b₀ D₀ hb₀_le h2⟩
    · exact Or.inr ⟨hliftA B b₀ C₀ hb₀_le h1, hliftB A a₀ D₀ ha₀_le h2⟩
  have hratio : upperRatio A B = 3 / 2 := by
    rw [← shift_upperRatio_eq h]; exact hratio'
  exact ⟨hmin1, hrep1, ⟨M, C₀, D₀, hfac, hstruct⟩, hratio⟩

/-- **Exact Spectral Gap Theorem:**
For every infinite almost perfect additive complement pair `(A, B)`:
`upperRatio A B ∈ {3/2} ∪ [8/5, 2]`. -/
theorem spectral_gap_theorem {A B : Set ℕ} (h : IsAlmostPerfect A B) :
    upperRatio A B = 3 / 2 ∨ (8 / 5 ≤ upperRatio A B ∧ upperRatio A B ≤ 2) := by
  by_cases hlt : upperRatio A B < 8 / 5
  · exact Or.inl (main_theorem h hlt).2.2.2
  · exact Or.inr ⟨not_lt.mp hlt, upperRatio_le_two h⟩

/-- **Complete Characterization (`↔`):**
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
  constructor
  · rintro ⟨hAP, hΛ⟩
    obtain ⟨_, _, ⟨M, C₀, D₀, hfac, hstruct⟩, _⟩ := main_theorem hAP hΛ
    exact ⟨sInf A, sInf B, M, C₀, D₀, hfac, hstruct⟩
  · rintro ⟨a₀, b₀, M, C₀, D₀, hfac, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · obtain ⟨hAP, _, _, hratio⟩ := modBinary_properties (a₀ := a₀) (b₀ := b₀) hfac
      exact ⟨hAP, by rw [hratio]; norm_num⟩
    · obtain ⟨hAP, _, _, hratio⟩ := modBinary_properties (a₀ := b₀) (b₀ := a₀) hfac
      exact ⟨hAP.symm, by rw [upperRatio_comm, hratio]; norm_num⟩

end

end AdditiveComplementsGap
