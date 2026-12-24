module

public import AdditiveComplementsGap.ZhangGap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic

/-!
# Steps 2 & 3: Quantitative Differences, Exact Polynomial Doubling, and `K`-Fold Iteration

This module formalizes:
1. **Quantitative Difference Lemma at arbitrary level `N ≥ n₀` (`diff_exceptional_bound`):**
   With `Δ = A(N)B(N) - N`, `C' = crossing A B N`, and `S₂ = ∑_{n < n₀} r(n)(r(n) - 1)`,
   the number of residues `r ∈ [0, N)` not representable as `b - a ≡ r (mod N)` with
   `(a, b) ∈ (A ∩ [0, N)) × (B ∩ [0, N))` is at most `|Δ| + S₂ + 2 n₀ (C' + 1)`.
2. **Step 2 (`step2_gap_and_y_bound`):** At any large Type B-double level `N`
   (`|a_N/N - 2/3| < ε`, `|b_N/N - 1/3| < ε`, `y < (4 - η) b_N`):
   * `A ∩ (N, y + ⌊N/2⌋] = ∅`,
   * `N + 1 ≤ y ≤ N + 1 + C'`,
   * `|B(y + t) - B(N) - B(t)| ≤ ‖P‖₁ + C'` for every `0 ≤ t ≤ ⌊N/2⌋`.
3. **Step 3 (`step3_polynomial_doubling`):** Defining `F_N = Q - (1 - X) A_N B_N` and
   `F_N^(1) = Q - (1 - X) A_N (B_N + B_N^(1))` directly in `ℤ[X]`, disjointness of degree
   supports forces the exact polynomial identities:
   `Q B_N^(1) = B_N F_N`, `F_N B_N^(1) = B_N F_N^(1)`, and `F_N^2 = Q F_N^(1)`.
   Setting `N' = 2 y - 1` (`d = y - (N + 1)`) gives `A(N') = A(N)`, `B(N') = 2 B(N)`,
   `F_{N'} = F_N^(1)`, `Δ' = 2 Δ - 1 - 2 d`, `C'' = C' + (Δ - 1) - 2 d`, and swaps
   Type B-double to Type A-double while shrinking endpoint errors!
4. **Ruling out `L ≤ 0` and `K`-fold iteration (`iterated_polynomial_doubling`):**
   Applying one doubling step gives `L ≥ 2 d + 1 ≥ 1` (hence `B = 2C + 2L + 1 > 0`), and
   `K`-fold iteration yields `F_N^(2^K) = Q^(2^K - 1) F_K` with `‖F_K(e^{iθ})‖ ≤ (2C + 2L + 1) · 2^K`.
-/

@[expose] public section

open scoped BigOperators
open Polynomial Complex Filter Set

namespace AdditiveComplementsGap

noncomputable section

/-! ### Part 1: Quantitative Difference Lemma at Arbitrary Level `N ≥ n₀` -/

/-- **Quantitative Difference Lemma at arbitrary level `N ≥ n₀`:**
If `∀ n ≥ n₀, rep A B n = 1`, `N ≥ n₀`, and `N ∉ A`, `N ∉ B`, then the number of
residues `r ∈ [0, N)` with NO representation `b - a ≡ r (mod N)` (`a ∈ A ∩ [0, N)`,
`b ∈ B ∩ [0, N)`) is at most `|A(N)B(N) - N| + S₂ + 2 n₀ (C(N) + 1)`. -/
theorem diff_exceptional_bound {A B : Set ℕ} {n₀ N : ℕ}
    (hn₀ : 1 ≤ n₀) (hr : ∀ n ≥ n₀, rep A B n = 1) (hN : n₀ ≤ N)
    (hNA : N ∉ A) (hNB : N ∉ B) :
    letI := Classical.decPred (· ∈ A)
    letI := Classical.decPred (· ∈ B)
    let S₂ : ℕ := ∑ n ∈ Finset.range n₀, rep A B n * (rep A B n - 1)
    let SA := (Finset.range N).filter (· ∈ A)
    let SB := (Finset.range N).filter (· ∈ B)
    ((Finset.range N).filter (fun r =>
      ∀ a ∈ SA, ∀ b ∈ SB, (b + N - a) % N ≠ r)).card ≤
    Int.natAbs ((count A N * count B N : ℤ) - N) + S₂ + 2 * n₀ * (crossing A B N + 1) := by
  classical
  intro S₂ SA SB
  have hSA_eq : SA = (Finset.range (N + 1)).filter (· ∈ A) := by
    ext a; simp only [SA, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlt, ha⟩; exact ⟨by omega, ha⟩
    · rintro ⟨hlt, ha⟩
      have hne : a ≠ N := fun h => hNA (h ▸ ha)
      exact ⟨by omega, ha⟩
  have hSB_eq : SB = (Finset.range (N + 1)).filter (· ∈ B) := by
    ext b; simp only [SB, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlt, hb⟩; exact ⟨by omega, hb⟩
    · rintro ⟨hlt, hb⟩
      have hne : b ≠ N := fun h => hNB (h ▸ hb)
      exact ⟨by omega, hb⟩
  have hSA_card : SA.card = count A N := by rw [hSA_eq]; rfl
  have hSB_card : SB.card = count B N := by rw [hSB_eq]; rfl
  let R : ℕ → ℕ := fun r => ((SA ×ˢ SB).filter (fun p => (p.1 + p.2) % N = r)).card
  let D : ℕ → ℕ := fun r => ((SA ×ˢ SB).filter (fun p => (p.2 + N - p.1) % N = r)).card
  have hN_pos : 0 < N := by omega
  -- 1. First moments: ∑ R = ∑ D = A(N) * B(N)
  have hsum_R : ∑ r ∈ Finset.range N, R r = count A N * count B N := by
    rw [← hSA_card, ← hSB_card, ← Finset.card_product]
    symm
    exact Finset.card_eq_sum_card_fiberwise (fun p _ => by simp [Nat.mod_lt _ hN_pos])
  have hsum_D : ∑ r ∈ Finset.range N, D r = count A N * count B N := by
    rw [← hSA_card, ← hSB_card, ← Finset.card_product]
    symm
    exact Finset.card_eq_sum_card_fiberwise (fun p _ => by simp [Nat.mod_lt _ hN_pos])
  -- 2. Second moments (additive energy): ∑ R(r)^2 = ∑ D(r)^2
  have hsum_sq : ∑ r ∈ Finset.range N, R r * R r = ∑ r ∈ Finset.range N, D r * D r := by
    have hR2 : ∑ r ∈ Finset.range N, R r * R r =
        (((SA ×ˢ SB) ×ˢ (SA ×ˢ SB)).filter
          (fun q => (q.1.1 + q.1.2) % N = (q.2.1 + q.2.2) % N)).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := ((SA ×ˢ SB) ×ˢ (SA ×ˢ SB)).filter (fun q => (q.1.1 + q.1.2) % N = (q.2.1 + q.2.2) % N))
        (t := Finset.range N) (f := fun q => (q.1.1 + q.1.2) % N)
        (fun q _ => by simp [Nat.mod_lt _ hN_pos])
      rw [hfib]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [R]
      rw [← Finset.card_product]
      congr 1; ext ⟨p₁, p₂⟩
      simp only [Finset.mem_product, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, e1⟩, ⟨h2, e2⟩⟩; exact ⟨⟨⟨h1, h2⟩, e1.trans e2.symm⟩, e1⟩
      · rintro ⟨⟨⟨h1, h2⟩, heq⟩, e1⟩; exact ⟨⟨h1, e1⟩, ⟨h2, heq.symm.trans e1⟩⟩
    have hD2 : ∑ r ∈ Finset.range N, D r * D r =
        (((SA ×ˢ SB) ×ˢ (SA ×ˢ SB)).filter
          (fun q => (q.1.2 + N - q.1.1) % N = (q.2.2 + N - q.2.1) % N)).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := ((SA ×ˢ SB) ×ˢ (SA ×ˢ SB)).filter
          (fun q => (q.1.2 + N - q.1.1) % N = (q.2.2 + N - q.2.1) % N))
        (t := Finset.range N) (f := fun q => (q.1.2 + N - q.1.1) % N)
        (fun q _ => by simp [Nat.mod_lt _ hN_pos])
      rw [hfib]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [D]
      rw [← Finset.card_product]
      congr 1; ext ⟨p₁, p₂⟩
      simp only [Finset.mem_product, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, e1⟩, ⟨h2, e2⟩⟩; exact ⟨⟨⟨h1, h2⟩, e1.trans e2.symm⟩, e1⟩
      · rintro ⟨⟨⟨h1, h2⟩, heq⟩, e1⟩; exact ⟨⟨h1, e1⟩, ⟨h2, heq.symm.trans e1⟩⟩
    rw [hR2, hD2]
    -- Bijection ((a₁, b₁), (a₂, b₂)) ↦ ((a₁, b₂), (a₂, b₁))
    refine Finset.card_bij (fun q _ => ((q.1.1, q.2.2), (q.2.1, q.1.2))) ?_ ?_ ?_
    · intro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product, SA, SB, Finset.mem_range] at hq ⊢
      refine ⟨⟨⟨⟨hq.1.1.1.1, hq.1.1.1.2⟩, ⟨hq.1.2.2.1, hq.1.2.2.2⟩⟩,
               ⟨⟨hq.1.2.1.1, hq.1.2.1.2⟩, ⟨hq.1.1.2.1, hq.1.1.2.2⟩⟩⟩, ?_⟩
      -- (a₁ + b₁) % N = (a₂ + b₂) % N → (b₂ + N - a₁) % N = (b₁ + N - a₂) % N
      have hmod := hq.2
      have ha₁ : a₁ < N := hq.1.1.1.1
      have ha₂ : a₂ < N := hq.1.2.1.1
      -- Both sides + (a₁ + a₂) are congruent to (a₂ + b₂ + N) and (a₁ + b₁ + N) mod N!
      have h1 : ((b₂ + N - a₁) + (a₁ + a₂)) % N = (a₂ + b₂) % N := by
        have : b₂ + N - a₁ + (a₁ + a₂) = (a₂ + b₂) + N := by omega
        rw [this, Nat.add_mod_right]
      have h2 : ((b₁ + N - a₂) + (a₁ + a₂)) % N = (a₁ + b₁) % N := by
        have : b₁ + N - a₂ + (a₁ + a₂) = (a₁ + b₁) + N := by omega
        rw [this, Nat.add_mod_right]
      -- Use ZMod or elementary mod cancellation!
      have h3 : (((b₂ + N - a₁) % N) + (a₁ + a₂)) % N = (((b₁ + N - a₂) % N) + (a₁ + a₂)) % N := by
        rw [Nat.mod_add_mod, Nat.mod_add_mod, h1, h2, hmod]
      -- If x < N, y < N and (x + c) % N = (y + c) % N then x = y
      have hcancel : ∀ x y c : ℕ, x < N → y < N → (x + c) % N = (y + c) % N → x = y := by
        intro x y c hx hy heq
        have hsub : ((x + c : ℤ) - (y + c : ℤ)) % (N : ℤ) = 0 := by
          have : ((x + c : ℤ) % (N : ℤ)) = ((y + c : ℤ) % (N : ℤ)) := by exact_mod_cast heq
          rw [Int.sub_emod, this, sub_self, Int.zero_emod]
        have hxy : ((x : ℤ) - (y : ℤ)) % (N : ℤ) = 0 := by simpa using hsub
        have hdvd : (N : ℤ) ∣ ((x : ℤ) - (y : ℤ)) := Int.dvd_of_emod_eq_zero hxy
        rcases hdvd with ⟨k, hk⟩
        have hk0 : k = 0 := by
          by_contra hne
          have h1' : 1 ≤ |k| := Int.one_le_abs hne
          have : (N : ℤ) ≤ |(N : ℤ) * k| := by
            rw [abs_mul, abs_of_pos (by exact_mod_cast hN_pos)]; nlinarith
          rw [← hk] at this
          have : |(x : ℤ) - (y : ℤ)| < (N : ℤ) := by rw [abs_lt]; omega
          omega
        rw [hk0, mul_zero] at hk
        omega
      exact hcancel _ _ (a₁ + a₂) (Nat.mod_lt _ hN_pos) (Nat.mod_lt _ hN_pos) h3
    · intro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ _ ⟨⟨a₁', b₁'⟩, ⟨a₂', b₂'⟩⟩ _ h
      have h1 := Prod.mk.inj h
      have h11 := Prod.mk.inj h1.1
      have h12 := Prod.mk.inj h1.2
      exact Prod.ext (Prod.ext h11.1 h12.2) (Prod.ext h12.1 h11.2)
    · intro ⟨⟨a₁, b₂⟩, ⟨a₂, b₁⟩⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product, SA, SB, Finset.mem_range] at hq ⊢
      refine ⟨((a₁, b₁), (a₂, b₂)), ⟨⟨⟨⟨hq.1.1.1.1, hq.1.1.1.2⟩, ⟨hq.1.2.2.1, hq.1.2.2.2⟩⟩,
               ⟨⟨hq.1.2.1.1, hq.1.2.1.2⟩, ⟨hq.1.1.2.1, hq.1.1.2.2⟩⟩⟩, ?_⟩, rfl⟩
      have hmod := hq.2
      have ha₁ : a₁ < N := hq.1.1.1.1
      have ha₂ : a₂ < N := hq.1.2.1.1
      have h1 : (a₁ + b₁ + N) % N = ((b₁ + N - a₂) + (a₁ + a₂)) % N := by
        congr 1; omega
      have h2 : (a₂ + b₂ + N) % N = ((b₂ + N - a₁) + (a₁ + a₂)) % N := by
        congr 1; omega
      calc (a₁ + b₁) % N = (a₁ + b₁ + N) % N := (Nat.add_mod_right _ _).symm
        _ = ((b₁ + N - a₂) + (a₁ + a₂)) % N := h1
        _ = ((b₁ + N - a₂) % N + (a₁ + a₂)) % N := (Nat.mod_add_mod _ _ _).symm
        _ = ((b₂ + N - a₁) % N + (a₁ + a₂)) % N := by rw [← hmod]
        _ = ((b₂ + N - a₁) + (a₁ + a₂)) % N := Nat.mod_add_mod _ _ _
        _ = (a₂ + b₂ + N) % N := h2.symm
        _ = (a₂ + b₂) % N := Nat.add_mod_right _ _
  -- 3. Bound ∑ R(r) * (R(r) - 1) ≤ S₂ + 2 * n₀ * (crossing A B N + 1)
  have hsum_R_fact : ∑ r ∈ Finset.range N, R r * (R r - 1) ≤ S₂ + 2 * n₀ * (crossing A B N + 1) := by
    let rj : ℕ → ℕ := fun n => ((SA ×ˢ SB).filter (fun p => p.1 + p.2 = n)).card
    have hrj_le : ∀ n, rj n ≤ rep A B n := by
      intro n; rw [rep_eq_card_pairs]
      apply Finset.card_le_card
      intro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, SA, SB, Finset.mem_range] at hp ⊢
      exact ⟨⟨⟨by omega, hp.1.1.2⟩, ⟨by omega, hp.1.2.2⟩⟩, hp.2⟩
    have hR_split : ∀ r ∈ Finset.range N, R r = rj r + rj (r + N) := by
      intro r hr_mem
      have hr_lt : r < N := Finset.mem_range.mp hr_mem
      dsimp [R, rj]
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext ⟨a, b⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, SA, SB, Finset.mem_range]
        constructor
        · rintro ⟨⟨⟨ha, haA⟩, ⟨hb, hbB⟩⟩, hmod⟩
          by_cases hlt : a + b < N
          · left; exact ⟨⟨⟨ha, haA⟩, ⟨hb, hbB⟩⟩, by rwa [Nat.mod_eq_of_lt hlt] at hmod⟩
          · right
            have heq : a + b = r + N := by
              have h1 : (a + b - N) < N := by omega
              have h2 : (a + b) % N = a + b - N := by
                conv_lhs => rw [show a + b = (a + b - N) + N by omega]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt h1]
              omega
            exact ⟨⟨⟨ha, haA⟩, ⟨hb, hbB⟩⟩, heq⟩
        · rintro (⟨h1, heq⟩ | ⟨h1, heq⟩)
          · exact ⟨h1, by rw [heq, Nat.mod_eq_of_lt hr_lt]⟩
          · exact ⟨h1, by rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]⟩
      · rw [Finset.disjoint_left]; intro p h1 h2
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        omega
    have hrj_hi_le1 : ∀ r ∈ Finset.range N, rj (r + N) ≤ 1 := by
      intro r _
      exact le_trans (hrj_le (r + N)) (by rw [hr (r + N) (by omega)])
    have hrj_lo_le : ∀ r ∈ Finset.range N, rj r ≤ n₀ := by
      intro r _
      by_cases hlt : r < n₀
      · exact le_trans (hrj_le r) (le_trans (rep_le_succ A B r) (by omega))
      · exact le_trans (hrj_le r) (by rw [hr r (by omega)]; omega)
    have hsum_hi : ∑ r ∈ Finset.range N, rj (r + N) ≤ crossing A B N + 1 := by
      -- r = 0 gives rj N ≤ 1; r ≥ 1 gives pairs with N < p.1 + p.2 ≤ 2N - 2, which inject into crossing A B N!
      have hsplit0 : ∑ r ∈ Finset.range N, rj (r + N) =
          rj N + ∑ r ∈ Finset.Ico 1 N, rj (r + N) := by
        rw [← Finset.sum_range_add_sum_Ico _ hN_pos]
        simp
      rw [hsplit0]
      have h0 : rj N ≤ 1 := by simpa using hrj_hi_le1 0 (Finset.mem_range.mpr hN_pos)
      have htail : ∑ r ∈ Finset.Ico 1 N, rj (r + N) ≤ crossing A B N := by
        unfold crossing
        rw [← hSA_eq, ← hSB_eq]
        have hfib := Finset.card_eq_sum_card_fiberwise
          (s := (SA ×ˢ SB).filter (fun p => N < p.1 + p.2))
          (t := Finset.Ico 1 N) (f := fun p => p.1 + p.2 - N)
          (fun p hp => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, SA, SB, Finset.mem_range, Finset.mem_Ico] at hp ⊢
            omega)
        rw [hfib]
        apply Finset.sum_le_sum fun r hr_mem => ?_
        dsimp [rj]
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_Ico] at hp hr_mem ⊢
        exact ⟨⟨hp.1, by omega⟩, by omega⟩
      omega
    -- Expand R(r)*(R(r) - 1) = rj(r)*(rj(r) - 1) + 2*rj(r)*rj(r + N) (since rj(r+N) ≤ 1!)
    have hterm : ∀ r ∈ Finset.range N,
        R r * (R r - 1) ≤ rj r * (rj r - 1) + 2 * n₀ * rj (r + N) := by
      intro r hr_mem
      rw [hR_split r hr_mem]
      have h1 := hrj_hi_le1 r hr_mem
      have h2 := hrj_lo_le r hr_mem
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h1'
      · rw [h0]; simp
      · rw [h1']
        rcases eq_or_ne (rj r) 0 with hr0 | hrne
        · rw [hr0]; simp
        · have : (rj r + 1) * (rj r + 1 - 1) = rj r * (rj r - 1) + 2 * rj r := by
            rw [Nat.add_sub_cancel]
            have hge : 1 ≤ rj r := Nat.one_le_iff_ne_zero.mpr hrne
            zify [hge]; ring
          rw [this, mul_one]
          nlinarith
    have hsum_lo : ∑ r ∈ Finset.range N, rj r * (rj r - 1) ≤ S₂ := by
      rw [← Finset.sum_range_add_sum_Ico _ hN]
      have htail0 : ∑ r ∈ Finset.Ico n₀ N, rj r * (rj r - 1) = 0 := by
        refine Finset.sum_eq_zero fun r hr_mem => ?_
        have hle1 : rj r ≤ 1 := le_trans (hrj_le r) (by rw [hr r (Finset.mem_Ico.mp hr_mem).1])
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [htail0, add_zero]
      refine Finset.sum_le_sum fun r _ => ?_
      have hle := hrj_le r
      exact Nat.mul_le_mul hle (Nat.sub_le_sub_right hle 1)
    calc ∑ r ∈ Finset.range N, R r * (R r - 1)
        ≤ ∑ r ∈ Finset.range N, (rj r * (rj r - 1) + 2 * n₀ * rj (r + N)) :=
          Finset.sum_le_sum hterm
      _ = (∑ r ∈ Finset.range N, rj r * (rj r - 1)) + 2 * n₀ * ∑ r ∈ Finset.range N, rj (r + N) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ S₂ + 2 * n₀ * (crossing A B N + 1) :=
          Nat.add_le_add hsum_lo (Nat.mul_le_mul_left _ hsum_hi)
  -- 4. Combine via 1_{D(r)=0} ≤ 1 - D(r) + D(r)*(D(r)-1) in ℤ!
  have hfact_eq : (∑ r ∈ Finset.range N, ((D r * (D r - 1) : ℕ) : ℤ)) =
      ∑ r ∈ Finset.range N, ((R r * (R r - 1) : ℕ) : ℤ) := by
    have hD_rew : ∀ r, ((D r * (D r - 1) : ℕ) : ℤ) = (D r : ℤ) * (D r : ℤ) - (D r : ℤ) := by
      intro r; rcases eq_or_ne (D r) 0 with h0 | hne
      · simp [h0]
      · have : 1 ≤ D r := Nat.one_le_iff_ne_zero.mpr hne; push_cast [Nat.cast_sub this]; ring
    have hR_rew : ∀ r, ((R r * (R r - 1) : ℕ) : ℤ) = (R r : ℤ) * (R r : ℤ) - (R r : ℤ) := by
      intro r; rcases eq_or_ne (R r) 0 with h0 | hne
      · simp [h0]
      · have : 1 ≤ R r := Nat.one_le_iff_ne_zero.mpr hne; push_cast [Nat.cast_sub this]; ring
    simp_rw [hD_rew, hR_rew, Finset.sum_sub_distrib]
    have h1 : (∑ r ∈ Finset.range N, (D r : ℤ) * (D r : ℤ)) =
        ∑ r ∈ Finset.range N, (R r : ℤ) * (R r : ℤ) := by
      exact_mod_cast hsum_sq.symm
    have h2 : (∑ r ∈ Finset.range N, (D r : ℤ)) = ∑ r ∈ Finset.range N, (R r : ℤ) := by
      have : ∑ r ∈ Finset.range N, D r = ∑ r ∈ Finset.range N, R r := by rw [hsum_D, hsum_R]
      exact_mod_cast this
    rw [h1, h2]
  have hzero_eq : ((Finset.range N).filter (fun r => ∀ a ∈ SA, ∀ b ∈ SB, (b + N - a) % N ≠ r)).card =
      ((Finset.range N).filter (fun r => D r = 0)).card := by
    congr 1; ext r
    simp only [Finset.mem_filter, D, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
      Finset.mem_product, Prod.forall]
    constructor
    · rintro ⟨hr_m, hall⟩; exact ⟨hr_m, fun a b ⟨⟨ha, hb⟩, heq⟩ => hall a ha b hb heq⟩
    · rintro ⟨hr_m, hall⟩; exact ⟨hr_m, fun a ha b hb heq => hall a b ⟨⟨ha, hb⟩, heq⟩⟩
  rw [hzero_eq]
  have hineq_z : (((Finset.range N).filter (fun r => D r = 0)).card : ℤ) ≤
      ∑ r ∈ Finset.range N, ((1 : ℤ) - (D r : ℤ) + (D r * (D r - 1) : ℕ)) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    have hsub : ∑ _r ∈ (Finset.range N).filter (fun r => D r = 0), ((1 : ℕ) : ℤ) =
        ∑ r ∈ Finset.range N, if D r = 0 then (1 : ℤ) else 0 := by
      simp [Finset.sum_filter]
    rw [hsub]
    refine Finset.sum_le_sum fun r _ => ?_
    split_ifs with h0
    · simp [h0]
    · have hge : 1 ≤ D r := Nat.one_le_iff_ne_zero.mpr h0
      zify [hge]
      nlinarith
  have hsum_eval : ∑ r ∈ Finset.range N, ((1 : ℤ) - (D r : ℤ) + ((D r * (D r - 1) : ℕ) : ℤ)) =
      ((N : ℤ) - (count A N * count B N : ℤ)) + ((∑ r ∈ Finset.range N, R r * (R r - 1) : ℕ) : ℤ) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    have hD1 : (∑ r ∈ Finset.range N, (D r : ℤ)) = (count A N * count B N : ℤ) := by
      exact_mod_cast hsum_D
    have hDR : (∑ r ∈ Finset.range N, ((D r * (D r - 1) : ℕ) : ℤ)) =
        ((∑ r ∈ Finset.range N, R r * (R r - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      exact hfact_eq
    rw [hD1, hDR]
  rw [hsum_eval] at hineq_z
  have hRf_z : ((∑ r ∈ Finset.range N, R r * (R r - 1) : ℕ) : ℤ) ≤
      (S₂ : ℤ) + 2 * (n₀ : ℤ) * ((crossing A B N : ℤ) + 1) := by
    exact_mod_cast hsum_R_fact
  have habs_Δ : (N : ℤ) - (count A N * count B N : ℤ) ≤
      (Int.natAbs ((count A N * count B N : ℤ) - N) : ℤ) := by
    have := neg_le_abs ((count A N * count B N : ℤ) - N)
    rw [Int.abs_eq_natAbs] at this
    linarith
  omega

/-! ### Part 2: Generating Polynomials & Exact Identity -/

def A_poly (A : Set ℕ) (N : ℕ) : ℤ[X] :=
  letI := Classical.decPred (· ∈ A)
  ∑ a ∈ (Finset.range (N + 1)).filter (· ∈ A), Polynomial.X ^ a

def B_poly (B : Set ℕ) (N : ℕ) : ℤ[X] :=
  letI := Classical.decPred (· ∈ B)
  ∑ b ∈ (Finset.range (N + 1)).filter (· ∈ B), Polynomial.X ^ b

def B1_poly (B : Set ℕ) (y T : ℕ) : ℤ[X] :=
  letI := Classical.decPred (· ∈ B)
  ∑ b ∈ (Finset.Icc y (y + T)).filter (· ∈ B), Polynomial.X ^ b

def P_poly (A B : Set ℕ) (n₀ : ℕ) : ℤ[X] :=
  ∑ n ∈ Finset.range n₀, Polynomial.C ((rep A B n : ℤ) - 1) * Polynomial.X ^ n

def Q_poly (A B : Set ℕ) (n₀ : ℕ) : ℤ[X] :=
  1 + (1 - Polynomial.X) * P_poly A B n₀

def E_poly (A B : Set ℕ) (N : ℕ) : ℤ[X] :=
  letI := Classical.decPred (· ∈ A)
  letI := Classical.decPred (· ∈ B)
  ∑ p ∈ ((((Finset.range (N + 1)).filter (· ∈ A)) ×ˢ
          ((Finset.range (N + 1)).filter (· ∈ B))).filter (fun p => N < p.1 + p.2)),
    Polynomial.X ^ (p.1 + p.2)

def F_poly (A B : Set ℕ) (n₀ N : ℕ) : ℤ[X] :=
  Q_poly A B n₀ - (1 - Polynomial.X) * A_poly A N * B_poly B N

lemma finset_sum_coeff' {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

lemma eval_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (x : ℤ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

lemma coeff_A_poly (A : Set ℕ) (N n : ℕ) :
    letI := Classical.decPred (· ∈ A)
    (A_poly A N).coeff n = if n ≤ N ∧ n ∈ A then 1 else 0 := by
  classical
  unfold A_poly
  rw [finset_sum_coeff']
  simp_rw [Polynomial.coeff_X_pow]
  by_cases h : n ≤ N ∧ n ∈ A
  · rw [if_pos h, Finset.sum_eq_single n]
    · simp
    · intro a _ hne; simp [hne.symm]
    · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h.2⟩)
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    have hne : n ≠ a := fun heq => h ⟨by omega, heq ▸ ha.2⟩
    simp [hne]

lemma coeff_B_poly (B : Set ℕ) (N n : ℕ) :
    letI := Classical.decPred (· ∈ B)
    (B_poly B N).coeff n = if n ≤ N ∧ n ∈ B then 1 else 0 := coeff_A_poly B N n

lemma coeff_B1_poly (B : Set ℕ) (y T n : ℕ) :
    letI := Classical.decPred (· ∈ B)
    (B1_poly B y T).coeff n = if y ≤ n ∧ n ≤ y + T ∧ n ∈ B then 1 else 0 := by
  classical
  unfold B1_poly
  rw [finset_sum_coeff']
  simp_rw [Polynomial.coeff_X_pow]
  by_cases h : y ≤ n ∧ n ≤ y + T ∧ n ∈ B
  · rw [if_pos h, Finset.sum_eq_single n]
    · simp
    · intro b _ hne; simp [hne.symm]
    · intro hnot; exfalso
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩, h.2.2⟩)
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb
    have hne : n ≠ b := fun heq => h ⟨by omega, by omega, heq ▸ hb.2⟩
    simp [hne]

lemma coeff_P_poly (A B : Set ℕ) (n₀ n : ℕ) :
    (P_poly A B n₀).coeff n = if n < n₀ then (rep A B n : ℤ) - 1 else 0 := by
  unfold P_poly
  rw [finset_sum_coeff']
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases h : n < n₀
  · rw [if_pos h, Finset.sum_eq_single n]
    · simp
    · intro k _ hne; simp [hne.symm]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr h)
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_lt : k < n₀ := Finset.mem_range.mp hk
    have hne : n ≠ k := by omega
    simp [hne]

lemma Q_poly_coeff_zero {A B : Set ℕ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (h0A : 0 ∈ A) (h0B : 0 ∈ B) :
    (Q_poly A B n₀).coeff 0 = 1 := by
  unfold Q_poly
  rw [Polynomial.coeff_add, Polynomial.coeff_one_zero, Polynomial.mul_coeff_zero]
  have h1 : (1 - Polynomial.X : ℤ[X]).coeff 0 = 1 := by simp
  have hrep0 : rep A B 0 = 1 := by
    apply le_antisymm
    · exact rep_le_succ A B 0
    · exact (rep_pos_iff A B 0).mpr ⟨0, h0A, 0, h0B, rfl⟩
  rw [h1, coeff_P_poly, if_pos (by omega), hrep0]
  norm_num

lemma Q_poly_eval_one (A B : Set ℕ) (n₀ : ℕ) :
    (Q_poly A B n₀).eval 1 = 1 := by
  simp [Q_poly]

lemma Q_poly_natDegree_le (A B : Set ℕ) (n₀ : ℕ) :
    (Q_poly A B n₀).natDegree ≤ n₀ := by
  unfold Q_poly
  have hP_deg : ∀ n ≥ n₀, (P_poly A B n₀).coeff n = 0 := by
    intro n hn; rw [coeff_P_poly, if_neg (by omega)]
  have hQ_zero : ∀ n > n₀, (1 + (1 - Polynomial.X) * P_poly A B n₀).coeff n = 0 := by
    intro n hn
    rw [Polynomial.coeff_add, Polynomial.coeff_one, if_neg (by omega), zero_add,
        sub_mul, one_mul, Polynomial.coeff_sub, hP_deg n (by omega), zero_sub]
    rcases n with _ | m
    · omega
    · rw [Polynomial.coeff_X_mul, hP_deg m (by omega), neg_zero]
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  exact hQ_zero

lemma eval_one_A_poly (A : Set ℕ) (N : ℕ) :
    (A_poly A N).eval 1 = (count A N : ℤ) := by
  classical
  simp [A_poly, count, eval_finset_sum']

lemma eval_one_B_poly (B : Set ℕ) (N : ℕ) :
    (B_poly B N).eval 1 = (count B N : ℤ) := eval_one_A_poly B N

lemma eval_one_E_poly (A B : Set ℕ) (N : ℕ) :
    (E_poly A B N).eval 1 = (crossing A B N : ℤ) := by
  classical
  simp [E_poly, crossing, eval_finset_sum']

lemma coeff_E_poly_nonneg (A B : Set ℕ) (N n : ℕ) :
    0 ≤ (E_poly A B N).coeff n := by
  classical
  unfold E_poly
  rw [finset_sum_coeff']
  refine Finset.sum_nonneg fun p _ => ?_
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> norm_num

lemma coeff_E_poly_eq_zero_of_le (A B : Set ℕ) (N n : ℕ) (hn : n ≤ N) :
    (E_poly A B N).coeff n = 0 := by
  classical
  unfold E_poly
  rw [finset_sum_coeff']
  refine Finset.sum_eq_zero fun p hp => ?_
  have hgt : N < p.1 + p.2 := (Finset.mem_filter.mp hp).2
  rw [Polynomial.coeff_X_pow, if_neg (by omega)]

lemma coeff_E_poly_eq_zero_of_gt (A B : Set ℕ) (N n : ℕ)
    (h0A : 0 ∈ A) (h0B : 0 ∈ B) (hn : maxBelow A N + maxBelow B N < n) :
    (E_poly A B N).coeff n = 0 := by
  classical
  unfold E_poly
  rw [finset_sum_coeff']
  refine Finset.sum_eq_zero fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
  have ha := le_maxBelow hp.1.1.2 (by omega : p.1 ≤ N)
  have hb := le_maxBelow hp.1.2.2 (by omega : p.2 ≤ N)
  rw [Polynomial.coeff_X_pow, if_neg (by omega)]

lemma coeff_E_poly_eq_card (A B : Set ℕ) (N n : ℕ) (hn : N < n) :
    letI := Classical.decPred (· ∈ A)
    letI := Classical.decPred (· ∈ B)
    (E_poly A B N).coeff n =
      ((((Finset.range (N + 1)).filter (· ∈ A)) ×ˢ
        ((Finset.range (N + 1)).filter (· ∈ B))).filter (fun p => p.1 + p.2 = n)).card := by
  classical
  unfold E_poly
  rw [finset_sum_coeff']
  simp_rw [Polynomial.coeff_X_pow]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hp, _⟩, heq⟩; exact ⟨hp, heq.symm⟩
  · rintro ⟨hp, heq⟩; exact ⟨⟨hp, by omega⟩, heq.symm⟩

/-- Exact polynomial identity at level `N ≥ n₀`:
`A_N(X) B_N(X) = ∑_{n ≤ N} X^n + P(X) + E_N(X)` and
`F_N(X) = Q(X) - (1 - X) A_N(X) B_N(X) = X^{N+1} - (1 - X) E_N(X)`. -/
theorem F_poly_eq_X_pow_sub {A B : Set ℕ} {n₀ N : ℕ}
    (hr : ∀ n ≥ n₀, rep A B n = 1) (hN : n₀ ≤ N) :
    A_poly A N * B_poly B N =
      (∑ n ∈ Finset.range (N + 1), Polynomial.X ^ n) + P_poly A B n₀ + E_poly A B N ∧
    F_poly A B n₀ N = Polynomial.X ^ (N + 1) - (1 - Polynomial.X) * E_poly A B N := by
  classical
  have hmul : A_poly A N * B_poly B N =
      (∑ n ∈ Finset.range (N + 1), Polynomial.X ^ n) + P_poly A B n₀ + E_poly A B N := by
    ext n
    -- Expand coeff n of A_poly * B_poly as card of pairs summing to n
    have hlhs : (A_poly A N * B_poly B N).coeff n =
        ((((Finset.range (N + 1)).filter (· ∈ A)) ×ˢ
          ((Finset.range (N + 1)).filter (· ∈ B))).filter (fun p => p.1 + p.2 = n)).card := by
      unfold A_poly B_poly
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, ← pow_add]
      rw [← Finset.sum_product', finset_sum_coeff']
      simp_rw [Polynomial.coeff_X_pow]
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp only [Finset.mem_filter]; constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩)
    rw [hlhs, Polynomial.coeff_add, Polynomial.coeff_add, finset_sum_coeff']
    simp_rw [Polynomial.coeff_X_pow]
    by_cases hnN : n ≤ N
    · -- For n ≤ N: pairs with a, b ≤ N and a+b = n equal ALL pairs with a+b = n, i.e., rep A B n!
      have hcard_rep : ((((Finset.range (N + 1)).filter (· ∈ A)) ×ˢ
          ((Finset.range (N + 1)).filter (· ∈ B))).filter (fun p => p.1 + p.2 = n)).card = rep A B n := by
        rw [rep_eq_card_pairs]
        congr 1; ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        constructor
        · rintro ⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, hab⟩; exact ⟨⟨⟨by omega, ha⟩, ⟨by omega, hb⟩⟩, hab⟩
        · rintro ⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, hab⟩; exact ⟨⟨⟨by omega, ha⟩, ⟨by omega, hb⟩⟩, hab⟩
      have hgeom : ∑ k ∈ Finset.range (N + 1), (if n = k then (1 : ℤ) else 0) = 1 := by
        rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hne; simp [hne.symm]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      rw [hcard_rep, hgeom, coeff_P_poly, coeff_E_poly_eq_zero_of_le A B N n hnN, add_zero]
      split_ifs with hlt
      · ring
      · rw [hr n (by omega)]; ring
    · push_neg at hnN
      have hgeom : ∑ k ∈ Finset.range (N + 1), (if n = k then (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have := Finset.mem_range.mp hk; simp [show n ≠ k by omega]
      rw [hgeom, coeff_P_poly, if_neg (by omega), coeff_E_poly_eq_card A B N n hnN]
      ring
  refine ⟨hmul, ?_⟩
  unfold F_poly Q_poly
  rw [mul_assoc, hmul]
  have hgeom_mul : (1 - Polynomial.X : ℤ[X]) * (∑ n ∈ Finset.range (N + 1), Polynomial.X ^ n) =
      1 - Polynomial.X ^ (N + 1) := by
    have := mul_geom_sum (Polynomial.X : ℤ[X]) (N + 1)
    have hneg : (1 - Polynomial.X : ℤ[X]) * (∑ n ∈ Finset.range (N + 1), Polynomial.X ^ n) =
        -((Polynomial.X - 1) * (∑ n ∈ Finset.range (N + 1), Polynomial.X ^ n)) := by ring
    rw [hneg, this]
    ring
  rw [mul_add, mul_add, hgeom_mul]
  ring

/-- Unit-circle modulus bound on `F_poly`: `‖F_N(e^{iθ})‖ ≤ 1 + 2 * crossing A B N`. -/
lemma norm_aeval_F_poly_le {A B : Set ℕ} {n₀ N : ℕ}
    (hr : ∀ n ≥ n₀, rep A B n = 1) (hN : n₀ ≤ N) (θ : ℝ) :
    ‖Polynomial.aeval (Complex.exp (Complex.I * θ)) (F_poly A B n₀ N)‖ ≤
      1 + 2 * (crossing A B N : ℝ) := by
  classical
  rw [(F_poly_eq_X_pow_sub hr hN).2]
  set z := Complex.exp (Complex.I * θ)
  have hz : ‖z‖ = 1 := by dsimp [z]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I θ
  have h1z : ‖(1 : ℂ) - z‖ ≤ 2 := by
    calc ‖(1 : ℂ) - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, hz]; norm_num
  have hE : ‖Polynomial.aeval z (E_poly A B N)‖ ≤ (crossing A B N : ℝ) := by
    let S := (((Finset.range (N + 1)).filter (· ∈ A)) ×ˢ
      ((Finset.range (N + 1)).filter (· ∈ B))).filter (fun p => N < p.1 + p.2)
    have hE_def : E_poly A B N = ∑ p ∈ S, Polynomial.X ^ (p.1 + p.2) := rfl
    have hc_def : crossing A B N = S.card := rfl
    rw [hE_def, hc_def, map_sum]
    calc ‖∑ p ∈ S, Polynomial.aeval z (Polynomial.X ^ (p.1 + p.2))‖
        ≤ ∑ p ∈ S, ‖Polynomial.aeval z (Polynomial.X ^ (p.1 + p.2))‖ := norm_sum_le _ _
      _ = ∑ _p ∈ S, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [map_pow, Polynomial.aeval_X, norm_pow, hz, one_pow]
      _ = (S.card : ℝ) := by simp
  rw [map_sub, map_pow, map_mul, map_sub, map_one, Polynomial.aeval_X]
  calc ‖z ^ (N + 1) - (1 - z) * Polynomial.aeval z (E_poly A B N)‖
      ≤ ‖z ^ (N + 1)‖ + ‖(1 - z) * Polynomial.aeval z (E_poly A B N)‖ := norm_sub_le _ _
    _ = 1 + ‖1 - z‖ * ‖Polynomial.aeval z (E_poly A B N)‖ := by rw [norm_pow, hz, one_pow, norm_mul]
    _ ≤ 1 + 2 * (crossing A B N : ℝ) := by gcongr

/-! ### Part 3: Step 2 (Gap Beyond `N`, `y = N + 1 + d`, and Approximate Doubling) -/

set_option maxHeartbeats 1200000 in
/-- **Step 2 (`step2_gap_and_y_bound`):**
At any large level `N ≥ n₀` with `|Δ| ≤ Δ_max`, `C' ≤ C_max`, `maxBelow A N ≈ 2/3 N`,
`maxBelow B N ≈ 1/3 N`, and `y := minAbove B N < (4 - η) * maxBelow B N`:
1. `A ∩ (N, y + ⌊N/2⌋] = ∅`,
2. `N + 1 ≤ y ≤ N + 1 + crossing A B N`,
3. For all `0 ≤ t ≤ N / 2`, `|(B(y + t) - B(N)) - B(t)| ≤ ‖P‖₁ + crossing A B N`. -/
theorem step2_gap_and_y_bound {A B : Set ℕ} (h : IsAlmostPerfect A B)
    (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (hr : ∀ n ≥ n₀, rep A B n = 1)
    {η : ℝ} (hη : 0 < η) (Δ_max C_max : ℕ) :
    let ε := min (1 / 30 : ℝ) (η / 24)
    ∃ N₂ : ℕ, ∀ N ≥ N₂,
      |(count A N * count B N : ℤ) - N| ≤ Δ_max →
      crossing A B N ≤ C_max →
      |(maxBelow A N : ℝ) - (2 / 3 : ℝ) * N| < ε * N →
      |(maxBelow B N : ℝ) - (1 / 3 : ℝ) * N| < ε * N →
      (minAbove B N : ℝ) < (4 - η) * (maxBelow B N : ℝ) →
      let y := minAbove B N
      (∀ a ∈ A, ¬ (N < a ∧ a ≤ y + N / 2)) ∧
      (N + 1 ≤ y ∧ y ≤ N + 1 + crossing A B N) ∧
      (∀ t ≤ N / 2,
        |((count B (y + t) : ℤ) - count B N - count B t)| ≤
          (∑ n ∈ Finset.range n₀, Int.natAbs ((rep A B n : ℤ) - 1)) + crossing A B N) := by
  classical
  intro ε
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  let S₂ : ℕ := ∑ n ∈ Finset.range n₀, rep A B n * (rep A B n - 1)
  let Ediff : ℕ := Δ_max + S₂ + 2 * n₀ * (C_max + 1)
  -- Need (Ediff + 1) * (A(N) + B(N)) < (1/10) * N, plus C_max + 2 < min(A(N), B(N))
  obtain ⟨M_cnt, hM_cnt⟩ := exists_nat_gt (max (40 * ((Ediff + C_max + 2 : ℕ) : ℝ)) (C_max + 10 : ℝ))
  obtain ⟨NA, hNA⟩ := (tendsto_atTop_atTop.mp (count_tendsto_atTop h.A_inf)) M_cnt
  obtain ⟨NB, hNB⟩ := (tendsto_atTop_atTop.mp (count_tendsto_atTop h.B_inf)) M_cnt
  let N₂ := max (max NA NB) (max (10 * (n₀ + Δ_max + C_max + Ediff + 20)) 100)
  refine ⟨N₂, fun N hN hΔ hcross ha_est hb_est hy_est => ?_⟩
  intro y
  have hN_NA : NA ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_NB : NB ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_big : 10 * (n₀ + Δ_max + C_max + Ediff + 20) ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_100 : 100 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hA_big : M_cnt ≤ count A N := hNA N hN_NA
  have hB_big : M_cnt ≤ count B N := hNB N hN_NB
  have hM_gt_C : C_max + 1 < M_cnt := by
    have : (C_max + 10 : ℝ) < (M_cnt : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM_cnt
    have : C_max + 10 < M_cnt := by exact_mod_cast this
    omega
  obtain ⟨hNA_not, hNB_not⟩ := not_mem_of_crossing_le hcross (by omega) (by omega)
  have hdiff := diff_exceptional_bound hn₀ hr (by omega : n₀ ≤ N) hNA_not hNB_not
  -- Notice Ediff bounds the exceptional residue set at level N
  set SA := (Finset.range N).filter (· ∈ A)
  set SB := (Finset.range N).filter (· ∈ B)
  have hSA_card : SA.card = count A N := by
    unfold count; congr 1; ext x
    simp only [SA, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by have : x ≠ N := fun e => hNA_not (e ▸ h2); omega, h2⟩⟩
  have hSB_card : SB.card = count B N := by
    unfold count; congr 1; ext x
    simp only [SB, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by have : x ≠ N := fun e => hNB_not (e ▸ h2); omega, h2⟩⟩
  have hSA_sub : ∀ a ∈ SA, a ≤ maxBelow A N ∧ a ∈ A := fun a ha => by
    simp only [SA, Finset.mem_filter, Finset.mem_range] at ha
    exact ⟨le_maxBelow ha.2 (by omega), ha.2⟩
  have hSB_sub : ∀ b ∈ SB, b ≤ maxBelow B N ∧ b ∈ B := fun b hb => by
    simp only [SB, Finset.mem_filter, Finset.mem_range] at hb
    exact ⟨le_maxBelow hb.2 (by omega), hb.2⟩
  have hdiff_le : ((Finset.range N).filter (fun r => ∀ a ∈ SA, ∀ b ∈ SB, (b + N - a) % N ≠ r)).card ≤ Ediff := by
    have hΔ_nat : Int.natAbs ((count A N * count B N : ℤ) - N) ≤ Δ_max := by
      have := Int.abs_eq_natAbs ((count A N * count B N : ℤ) - N)
      omega
    have hmul_le : 2 * n₀ * (crossing A B N + 1) ≤ 2 * n₀ * (C_max + 1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hcross 1)
    exact le_trans hdiff (by dsimp [Ediff, S₂]; omega)
  set aN := maxBelow A N
  set bN := maxBelow B N
  obtain ⟨hy_mem, hN_lt_y, hy_min⟩ := minAbove_spec h.B_inf N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hε_le30 : ε ≤ 1 / 30 := min_le_left _ _
  have hε_leη : ε ≤ η / 24 := min_le_right _ _
  have ha_lo : (2 / 3 - ε) * (N : ℝ) < (aN : ℝ) := by linarith [(abs_lt.mp ha_est).1]
  have ha_hi : (aN : ℝ) < (2 / 3 + ε) * (N : ℝ) := by linarith [(abs_lt.mp ha_est).2]
  have hb_lo : (1 / 3 - ε) * (N : ℝ) < (bN : ℝ) := by linarith [(abs_lt.mp hb_est).1]
  have hb_hi : (bN : ℝ) < (1 / 3 + ε) * (N : ℝ) := by linarith [(abs_lt.mp hb_est).2]
  -- Key helper: any d ∈ ℤ with bN - N < d < N - aN and (d mod N) representable as b' - a' CANNOT equal b - a
  -- for any (a, b) ∈ A × B with max(a, b) > N!
  have hforbid_diff : ∀ a ∈ A, ∀ b ∈ B, N < a ∨ N < b →
      (bN : ℤ) - N < (b : ℤ) - a → (b : ℤ) - a < (N : ℤ) - aN →
      Int.toNat (((b : ℤ) - a) % (N : ℤ)) ∈
        (Finset.range N).filter (fun r => ∀ a' ∈ SA, ∀ b' ∈ SB, (b' + N - a') % N ≠ r) := by
    intro a ha b hb hgt hlo hhi
    set r := Int.toNat (((b : ℤ) - a) % (N : ℤ))
    have hrem_nn : 0 ≤ ((b : ℤ) - a) % (N : ℤ) := Int.emod_nonneg _ (by omega)
    have hrem_lt : ((b : ℤ) - a) % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hr_lt : r < N := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, fun a' ha' b' hb' hmod => ?_⟩
    obtain ⟨ha'_le, ha'_A⟩ := hSA_sub a' ha'
    obtain ⟨hb'_le, hb'_B⟩ := hSB_sub b' hb'
    -- Compare (b' : ℤ) - a' and (b : ℤ) - a mod N; since both lie in (-N + bN, N - aN) ∪ [-aN, bN], their difference is < N!
    have hdiff_mod : ((b' : ℤ) - a') % (N : ℤ) = ((b : ℤ) - a) % (N : ℤ) := by
      have h1 : ((b' + N - a' : ℕ) : ℤ) = (b' : ℤ) - a' + N := by
        have : a' < N := (Finset.mem_range.mp (Finset.mem_filter.mp ha').1)
        omega
      have h2 : (((b' + N - a') % N : ℕ) : ℤ) = (r : ℤ) := by exact_mod_cast hmod
      have h3 : (r : ℤ) = ((b : ℤ) - a) % (N : ℤ) := Int.toNat_of_nonneg hrem_nn
      rw [← h3, ← h2]
      have h4 : (((b' + N - a') % N : ℕ) : ℤ) = ((b' + N - a' : ℕ) : ℤ) % (N : ℤ) := by
        exact_mod_cast Int.natCast_emod _ _
      rw [h4, h1, Int.add_emod_right]
    have hdvd : (N : ℤ) ∣ (((b : ℤ) - a) - ((b' : ℤ) - a')) :=
      Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hdiff_mod, sub_self, Int.zero_emod])
    have hbound : |((b : ℤ) - a) - ((b' : ℤ) - a')| < (N : ℤ) := by
      rw [abs_lt]; constructor <;> omega
    have heq_diff : (b : ℤ) - a = (b' : ℤ) - a' := by
      rcases hdvd with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hne
        have h1 : 1 ≤ |k| := Int.one_le_abs hne
        have : (N : ℤ) ≤ |(N : ℤ) * k| := by
          rw [abs_mul, abs_of_pos (by omega)]; nlinarith
        rw [← hk] at this; omega
      rw [hk0, mul_zero] at hk; omega
    have hne_pair : (a, b) ≠ (a', b') := by
      intro hpeq
      have h1 := (Prod.mk.inj hpeq).1
      have h2 := (Prod.mk.inj hpeq).2
      have ha'lt : a' < N := (Finset.mem_range.mp (Finset.mem_filter.mp ha').1)
      have hb'lt : b' < N := (Finset.mem_range.mp (Finset.mem_filter.mp hb').1)
      omega
    have hlt := lem_differences hr ha hb ha'_A hb'_B hne_pair heq_diff
    omega
  -- Prove Claim 1: A ∩ (N, y + N / 2] = ∅!
  have hA_gap : ∀ a ∈ A, ¬ (N < a ∧ a ≤ y + N / 2) := by
    intro a₀ ha₀ ⟨ha₀_lo, ha₀_hi⟩
    -- 1. Bound #{a ∈ A ∩ (N, 2N - aN - 1]} ≤ Ediff (comparing against y ∈ B!)
    -- Note y < (4 - η) bN < (4 - η)(1/3 + ε) N < (4/3 - η/6) N, so y + aN - N < N!
    have hy_lt : (y : ℝ) < (4 / 3 - η / 6) * (N : ℝ) := by
      have hη_le : η ≤ 4 := by
        -- Since y > N and y < (4 - η) bN with bN > 0, 4 - η > 0!
        have hb_pos : (0 : ℝ) < (bN : ℝ) := by nlinarith only [hb_lo, hε_le30, hN_pos]
        have h1 : (N : ℝ) < (4 - η) * (bN : ℝ) := lt_trans (by exact_mod_cast hN_lt_y) hy_est
        nlinarith only [h1, hb_pos, hN_pos]
      calc (y : ℝ) < (4 - η) * (bN : ℝ) := hy_est
        _ ≤ (4 - η) * ((1 / 3 + ε) * (N : ℝ)) := by nlinarith only [hb_hi, hη_le]
        _ = (4 / 3 - η / 3 + (4 - η) * ε) * (N : ℝ) := by ring
        _ ≤ (4 / 3 - η / 6) * (N : ℝ) := by
          have hcoeff : 4 / 3 - η / 3 + (4 - η) * ε ≤ 4 / 3 - η / 6 := by
            nlinarith only [hε_pos, hε_leη, hη, hη_le]
          nlinarith only [hcoeff, hN_pos]
    -- Every a ∈ A ∩ (N, 2N - aN - 1] has bN - N < y - a < N - aN!
    set A_mid := (Finset.Ioc N (2 * N - aN - 1)).filter (· ∈ A)
    set B_mid := (Finset.Ioc N (2 * N - aN - 1)).filter (· ∈ B)
    have hA_mid_le : A_mid.card ≤ Ediff := by
      -- Map a ↦ Int.toNat ((y - a) % N): injective on A_mid since width of A_mid < N!
      let f : ℕ → ℕ := fun a => Int.toNat (((y : ℤ) - a) % (N : ℤ))
      have hsub : A_mid.image f ⊆
          (Finset.range N).filter (fun r => ∀ a' ∈ SA, ∀ b' ∈ SB, (b' + N - a') % N ≠ r) := by
        intro r hr_mem
        rcases Finset.mem_image.mp hr_mem with ⟨a, ha, rfl⟩
        simp only [A_mid, Finset.mem_filter, Finset.mem_Ioc] at ha
        have hlo : (bN : ℤ) - N < (y : ℤ) - a := by
          have ha_r : (a : ℝ) ≤ 2 * (N : ℝ) - (aN : ℝ) - 1 := by
            have : a + aN + 1 ≤ 2 * N := by omega
            have : (a : ℝ) + (aN : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast this
            linarith
          have hy_r : (N : ℝ) < (y : ℝ) := by exact_mod_cast hN_lt_y
          have : (bN : ℝ) - (N : ℝ) < (y : ℝ) - (a : ℝ) := by nlinarith
          exact_mod_cast this
        have hhi : (y : ℤ) - a < (N : ℤ) - aN := by
          have ha_r : (N : ℝ) < (a : ℝ) := by exact_mod_cast ha.1.1
          have : (y : ℝ) - (a : ℝ) < (N : ℝ) - (aN : ℝ) := by nlinarith
          exact_mod_cast this
        exact hforbid_diff a ha.2 y hy_mem (Or.inl ha.1.1) hlo hhi
      have hinj : Set.InjOn f (A_mid : Set ℕ) := by
        intro a₁ h₁ a₂ h₂ heq
        simp only [Finset.mem_coe, A_mid, Finset.mem_filter, Finset.mem_Ioc] at h₁ h₂
        have hmod : ((y : ℤ) - a₁) % (N : ℤ) = ((y : ℤ) - a₂) % (N : ℤ) := by
          have hn1 : 0 ≤ ((y : ℤ) - a₁) % (N : ℤ) := Int.emod_nonneg _ (by omega)
          have hn2 : 0 ≤ ((y : ℤ) - a₂) % (N : ℤ) := Int.emod_nonneg _ (by omega)
          have h1' : (f a₁ : ℤ) = ((y : ℤ) - a₁) % (N : ℤ) := Int.toNat_of_nonneg hn1
          have h2' : (f a₂ : ℤ) = ((y : ℤ) - a₂) % (N : ℤ) := Int.toNat_of_nonneg hn2
          have : (f a₁ : ℤ) = (f a₂ : ℤ) := by exact_mod_cast heq
          linarith
        have hdvd : (N : ℤ) ∣ ((a₂ : ℤ) - a₁) := by
          have : (((y : ℤ) - a₁) - ((y : ℤ) - a₂)) % (N : ℤ) = 0 := by
            rw [Int.sub_emod, hmod, sub_self, Int.zero_emod]
          exact Int.dvd_of_emod_eq_zero (by simpa using this)
        have hlt : |(a₂ : ℤ) - a₁| < (N : ℤ) := by
          have haN_gt : (N : ℝ) / 2 < (aN : ℝ) := by nlinarith
          have : N / 2 < aN := by
            have : (N : ℝ) < 2 * (aN : ℝ) := by linarith
            have : N < 2 * aN := by exact_mod_cast this
            omega
          rw [abs_lt]; omega
        rcases hdvd with ⟨k, hk⟩
        have hk0 : k = 0 := by
          by_contra hne
          have h1' : 1 ≤ |k| := Int.one_le_abs hne
          have : (N : ℤ) ≤ |(N : ℤ) * k| := by rw [abs_mul, abs_of_pos (by omega)]; nlinarith
          rw [← hk] at this; omega
        rw [hk0, mul_zero] at hk; omega
      calc A_mid.card = (A_mid.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ Ediff := hdiff_le
    -- 2. Using a₀ ∈ A ∩ (N, y + N/2], bound #{b ∈ B ∩ (N, 2N - aN - 1]} ≤ Ediff!
    have hB_mid_le : B_mid.card ≤ Ediff := by
      let f : ℕ → ℕ := fun b => Int.toNat (((b : ℤ) - a₀) % (N : ℤ))
      have hsub : B_mid.image f ⊆
          (Finset.range N).filter (fun r => ∀ a' ∈ SA, ∀ b' ∈ SB, (b' + N - a') % N ≠ r) := by
        intro r hr_mem
        rcases Finset.mem_image.mp hr_mem with ⟨b, hb, rfl⟩
        simp only [B_mid, Finset.mem_filter, Finset.mem_Ioc] at hb
        have hy_le_b : y ≤ b := hy_min b hb.2 hb.1.1
        have hlo : (bN : ℤ) - N < (b : ℤ) - a₀ := by
          have hba : -((N / 2 : ℕ) : ℝ) ≤ (b : ℝ) - (a₀ : ℝ) := by
            have : y ≤ b := hy_le_b
            have : a₀ ≤ y + N / 2 := ha₀_hi
            have h1 : (b : ℝ) + (N / 2 : ℕ) ≥ (a₀ : ℝ) := by exact_mod_cast (by omega : a₀ ≤ b + N / 2)
            linarith
          have hhalf : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
            have : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
            have : 2 * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
            linarith
          have : (bN : ℝ) - (N : ℝ) < (b : ℝ) - (a₀ : ℝ) := by nlinarith
          exact_mod_cast this
        have hhi : (b : ℤ) - a₀ < (N : ℤ) - aN := by
          have hb_le : b ≤ 2 * N - aN - 1 := hb.1.2
          have : aN ≤ N := maxBelow_le A N
          omega
        exact hforbid_diff a₀ ha₀ b hb.2 (Or.inl ha₀_lo) hlo hhi
      have hinj : Set.InjOn f (B_mid : Set ℕ) := by
        intro b₁ h₁ b₂ h₂ heq
        simp only [Finset.mem_coe, B_mid, Finset.mem_filter, Finset.mem_Ioc] at h₁ h₂
        have hmod : ((b₁ : ℤ) - a₀) % (N : ℤ) = ((b₂ : ℤ) - a₀) % (N : ℤ) := by
          have hn1 : 0 ≤ ((b₁ : ℤ) - a₀) % (N : ℤ) := Int.emod_nonneg _ (by omega)
          have hn2 : 0 ≤ ((b₂ : ℤ) - a₀) % (N : ℤ) := Int.emod_nonneg _ (by omega)
          have h1' : (f b₁ : ℤ) = ((b₁ : ℤ) - a₀) % (N : ℤ) := Int.toNat_of_nonneg hn1
          have h2' : (f b₂ : ℤ) = ((b₂ : ℤ) - a₀) % (N : ℤ) := Int.toNat_of_nonneg hn2
          have : (f b₁ : ℤ) = (f b₂ : ℤ) := by exact_mod_cast heq
          linarith
        have hdvd : (N : ℤ) ∣ ((b₁ : ℤ) - b₂) := by
          have : (((b₁ : ℤ) - a₀) - ((b₂ : ℤ) - a₀)) % (N : ℤ) = 0 := by
            rw [Int.sub_emod, hmod, sub_self, Int.zero_emod]
          exact Int.dvd_of_emod_eq_zero (by simpa using this)
        have hlt : |(b₁ : ℤ) - b₂| < (N : ℤ) := by
          have haN_gt : (N : ℝ) / 2 < (aN : ℝ) := by nlinarith
          have : N < 2 * aN := by exact_mod_cast (by linarith : (N : ℝ) < 2 * (aN : ℝ))
          rw [abs_lt]; omega
        rcases hdvd with ⟨k, hk⟩
        have hk0 : k = 0 := by
          by_contra hne
          have h1' : 1 ≤ |k| := Int.one_le_abs hne
          have : (N : ℤ) ≤ |(N : ℤ) * k| := by rw [abs_mul, abs_of_pos (by omega)]; nlinarith
          rw [← hk] at this; omega
        rw [hk0, mul_zero] at hk; omega
      calc B_mid.card = (B_mid.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ Ediff := hdiff_le
    -- 3. Count representations on I = Icc (aN + bN + 1) (2N - aN - 1): |I| ≤ Ediff * (A(N) + B(N)), contradiction!
    set I := Finset.Icc (aN + bN + 1) (2 * N - aN - 1)
    have hI_sub : I ⊆ ((A_mid ×ˢ SB).image (fun p => p.1 + p.2)) ∪
        ((SA ×ˢ B_mid).image (fun p => p.1 + p.2)) := by
      intro n hn
      simp only [I, Finset.mem_Icc] at hn
      have hn_gt_N : N < n := by
        have := (sum_maxBelow_bounds h0A h0B hr (by omega) hcross).1; omega
      obtain ⟨a, ha, b, hb, hab⟩ := (rep_pos_iff A B n).mp (by rw [hr n (by omega)])
      rw [Finset.mem_union]
      by_cases haN : N < a
      · left; rw [Finset.mem_image]
        have hbN : b < N := by
          have haN_gt : N < 2 * aN := by exact_mod_cast (by nlinarith : (N : ℝ) < 2 * (aN : ℝ))
          omega
        exact ⟨(a, b), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨haN, by omega⟩, ha⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbN, hb⟩⟩, hab⟩
      · right; rw [Finset.mem_image]
        have ha_le : a ≤ aN := le_maxBelow ha (by omega)
        have hb_gt : N < b := by
          by_contra hble; push_neg at hble
          have := le_maxBelow hb hble; omega
        have ha_lt : a < N := by
          have : a ≠ N := fun heq => hNA_not (heq ▸ ha); omega
        exact ⟨(a, b), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, ha⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hb_gt, by omega⟩, hb⟩⟩, hab⟩
    have hI_le : I.card ≤ Ediff * (count A N + count B N) := by
      calc I.card
          ≤ (((A_mid ×ˢ SB).image (fun p => p.1 + p.2)) ∪
              ((SA ×ˢ B_mid).image (fun p => p.1 + p.2))).card := Finset.card_le_card hI_sub
        _ ≤ ((A_mid ×ˢ SB).image (fun p => p.1 + p.2)).card +
            ((SA ×ˢ B_mid).image (fun p => p.1 + p.2)).card := Finset.card_union_le _ _
        _ ≤ (A_mid ×ˢ SB).card + (SA ×ˢ B_mid).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = A_mid.card * count B N + count A N * B_mid.card := by
            rw [Finset.card_product, Finset.card_product, hSA_card, hSB_card]
        _ ≤ Ediff * count B N + count A N * Ediff :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hA_mid_le) (Nat.mul_le_mul_left _ hB_mid_le)
        _ = Ediff * (count A N + count B N) := by ring
    -- Meanwhile |I| ≥ (1/3 - 3ε) N - 1 > N / 5, while Ediff * (A(N) + B(N)) < N / 10!
    have hI_card : (I.card : ℝ) ≥ (1 / 3 - 3 * ε) * (N : ℝ) - 2 := by
      have hcard_eq : I.card = 2 * N - aN - 1 + 1 - (aN + bN + 1) := Nat.card_Icc _ _
      have hge_real : (2 : ℝ) * N - 2 * aN - bN - 1 ≥ (1 / 3 - 3 * ε) * N - 1 := by nlinarith
      have hN100r : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_100
      have hpos_int : aN + bN + 1 ≤ 2 * N - aN - 1 := by
        have h1 : (aN : ℝ) + (bN : ℝ) + 1 < 2 * (N : ℝ) - (aN : ℝ) - 1 := by
          nlinarith only [hge_real, hε_le30, hN100r]
        have h2 : aN + bN + 1 + aN + 1 < 2 * N := by
          exact_mod_cast (by push_cast; linarith : ((aN + bN + 1 + aN + 1 : ℕ) : ℝ) < (2 * N : ℝ))
        omega
      have hcast : (I.card : ℝ) = 2 * (N : ℝ) - 2 * (aN : ℝ) - (bN : ℝ) - 1 := by
        have hnat : I.card + (aN + bN + 1) + aN = 2 * N := by omega
        have hr' : ((I.card + (aN + bN + 1) + aN : ℕ) : ℝ) = (2 * N : ℝ) := by
          exact_mod_cast hnat
        push_cast at hr'; linarith
      linarith
    have hAB_hi : (count A N : ℝ) * (count B N : ℝ) ≤ (N : ℝ) + Δ_max := by
      have h1 := (abs_le.mp hΔ).2
      have h1r : ((count A N * count B N : ℕ) : ℝ) - (N : ℝ) ≤ (Δ_max : ℝ) := by exact_mod_cast h1
      push_cast at h1r; linarith
    have hEdiff_AB : (Ediff : ℝ) * ((count A N : ℝ) + (count B N : ℝ)) ≤ (N : ℝ) / 10 := by
      have hM_gt : 40 * ((Ediff + C_max + 2 : ℕ) : ℝ) < (M_cnt : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_cnt
      have hA_r : (M_cnt : ℝ) ≤ (count A N : ℝ) := by exact_mod_cast hA_big
      have hB_r : (M_cnt : ℝ) ≤ (count B N : ℝ) := by exact_mod_cast hB_big
      have hΔ_sm : (Δ_max : ℝ) ≤ (N : ℝ) / 10 := by
        have : 10 * Δ_max ≤ N := by omega
        have : 10 * (Δ_max : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
        linarith
      have hE_le : (Ediff : ℝ) ≤ ((Ediff + C_max + 2 : ℕ) : ℝ) := by push_cast; linarith
      have h1 : 40 * (Ediff : ℝ) * (count A N : ℝ) ≤ (N : ℝ) + Δ_max := by
        nlinarith only [hM_gt, hB_r, hAB_hi, hE_le, Nat.cast_nonneg (α := ℝ) (count A N)]
      have h2 : 40 * (Ediff : ℝ) * (count B N : ℝ) ≤ (N : ℝ) + Δ_max := by
        nlinarith only [hM_gt, hA_r, hAB_hi, hE_le, Nat.cast_nonneg (α := ℝ) (count B N)]
      nlinarith only [h1, h2, hΔ_sm]
    have hI_le_r : (I.card : ℝ) ≤ (Ediff : ℝ) * ((count A N : ℝ) + (count B N : ℝ)) := by exact_mod_cast hI_le
    have hN100r : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_100
    nlinarith only [hI_card, hI_le_r, hEdiff_AB, hε_le30, hN100r]
  -- Prove Claim 2: N + 1 ≤ y ≤ N + 1 + crossing A B N
  have hy_bound : N + 1 ≤ y ∧ y ≤ N + 1 + crossing A B N := by
    refine ⟨by omega, ?_⟩
    -- Every n ∈ Ico (N + 1) y has a unique rep (a, b) with a ≤ N, b ≤ N, hence a crossing pair!
    set J := Finset.Ico (N + 1) y
    have hcard : J.card ≤ crossing A B N := by
      unfold crossing
      have hsub : J ⊆ ((((Finset.range (N + 1)).filter (· ∈ A)) ×ˢ
          ((Finset.range (N + 1)).filter (· ∈ B))).filter (fun p => N < p.1 + p.2)).image
            (fun p => p.1 + p.2) := by
        intro n hn
        simp only [J, Finset.mem_Ico] at hn
        obtain ⟨a, ha, b, hb, hab⟩ := (rep_pos_iff A B n).mp (by rw [hr n (by omega)])
        have haN : a ≤ N := by
          by_contra hgt; push_neg at hgt
          exact hA_gap a ha ⟨hgt, by omega⟩
        have hbN : b ≤ N := by
          by_contra hgt; push_neg at hgt
          have := hy_min b hb hgt; omega
        rw [Finset.mem_image]
        exact ⟨(a, b), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ha⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hb⟩⟩, by omega⟩, hab⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    rw [Nat.card_Ico] at hcard
    omega
  -- Prove Claim 3: |B(y + t) - B(N) - B(t)| ≤ ‖P‖₁ + crossing A B N for all 0 ≤ t ≤ N / 2!
  have hB_approx : ∀ t ≤ N / 2,
      |((count B (y + t) : ℤ) - count B N - count B t)| ≤
        (∑ n ∈ Finset.range n₀, Int.natAbs ((rep A B n : ℤ) - 1)) + crossing A B N := by
    intro t ht
    let f : ℕ → ℤ := fun n => if n ≤ N ∧ n ∈ A then 1 else 0
    let g : ℕ → ℤ := fun n => if n ≤ N ∧ n ∈ B then 1 else 0
    let g₁ : ℕ → ℤ := fun n => if y + n ∈ B then 1 else 0
    let h1 : ℕ → ℤ := fun _ => 1
    let p : ℕ → ℤ := fun n => if n < n₀ then (rep A B n : ℤ) - 1 else 0
    let etilde : ℕ → ℤ := fun n => (E_poly A B N).coeff (y + n)
    -- On [0, t]: (f * g)(m) = 1 + p(m)
    have hfg : ∀ m ≤ t, conv f g m = 1 + p m := by
      intro m hm
      have hc : conv f g m = conv (indZ A) (indZ B) m :=
        conv_congr_le (fun k hk => by simp [f, indZ, show k ≤ N by omega])
          (fun k hk => by simp [g, indZ, show k ≤ N by omega])
      rw [hc, conv_indZ_eq_rep]
      dsimp [p]; split_ifs with hlt
      · ring
      · rw [hr m (by omega)]; ring
    -- On [0, t]: (f * g₁)(m) = 1 - etilde(m)
    have hfg₁ : ∀ m ≤ t, conv f g₁ m = 1 - etilde m := by
      intro m hm
      have hrm := hr (y + m) (by omega)
      -- Split all pairs (a, b) ∈ A × B with a + b = y + m: since A ∩ (N, y + N/2] = ∅, MUST have a ≤ N!
      -- Then either b ≤ N (counted by E_poly.coeff (y + m)) OR b ≥ y (counted by (f * g₁)(m))!
      have hconv_card : conv f g₁ m =
          ((((Finset.range (N + 1)).filter (· ∈ A)) ×ˢ
            ((Finset.Icc y (y + m)).filter (· ∈ B))).filter (fun q => q.1 + q.2 = y + m)).card := by
        unfold conv
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        have hrew : ∑ j ∈ Finset.range (m + 1), f j * g₁ (m - j) =
            ∑ j ∈ (Finset.range (m + 1)).filter (fun j => j ∈ A ∧ y + (m - j) ∈ B), (1 : ℤ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          simp only [f, g₁, show j ≤ N by omega, true_and]
          by_cases hA : j ∈ A <;> by_cases hB : y + (m - j) ∈ B <;> simp [hA, hB]
        rw [hrew]
        refine Finset.sum_bij (fun j _ => (j, y + (m - j))) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product, Finset.mem_Icc] at hj ⊢
          exact ⟨⟨⟨by omega, hj.2.1⟩, ⟨⟨by omega, by omega⟩, hj.2.2⟩⟩, by omega⟩
        · intro j₁ _ j₂ _ heq; exact (Prod.mk.inj heq).1
        · intro ⟨a, b⟩ hab
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hab ⊢
          refine ⟨a, ⟨by omega, hab.1.1.2, ?_⟩, Prod.ext rfl (by omega)⟩
          have : y + (m - a) = b := by omega
          rw [this]; exact hab.1.2.2
        · intro _ _; rfl
      have hEt_card := coeff_E_poly_eq_card A B N (y + m) (by omega)
      have htotal : ((((Finset.range (N + 1)).filter (· ∈ A)) ×ˢ
          ((Finset.Icc y (y + m)).filter (· ∈ B))).filter (fun q => q.1 + q.2 = y + m)).card +
          ((((Finset.range (N + 1)).filter (· ∈ A)) ×ˢ
          ((Finset.range (N + 1)).filter (· ∈ B))).filter (fun q => q.1 + q.2 = y + m)).card =
          rep A B (y + m) := by
        rw [rep_eq_card_pairs, ← Finset.card_union_of_disjoint]
        · congr 1; ext ⟨a, b⟩
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
          constructor
          · rintro (⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, hab⟩ | ⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, hab⟩)
            · exact ⟨⟨⟨by omega, ha⟩, ⟨by omega, hb⟩⟩, hab⟩
            · exact ⟨⟨⟨by omega, ha⟩, ⟨by omega, hb⟩⟩, hab⟩
          · rintro ⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, hab⟩
            have haN : a ≤ N := by
              by_contra hgt; push_neg at hgt
              exact hA_gap a ha ⟨hgt, by omega⟩
            by_cases hbN : b ≤ N
            · right; exact ⟨⟨⟨by omega, ha⟩, ⟨by omega, hb⟩⟩, hab⟩
            · left
              have hby : y ≤ b := hy_min b hb (by omega)
              exact ⟨⟨⟨by omega, ha⟩, ⟨⟨hby, by omega⟩, hb⟩⟩, hab⟩
        · rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at h1 h2
          omega
      dsimp [etilde]
      rw [hconv_card, hEt_card]
      have htz : ((((Finset.range (N + 1)).filter (· ∈ A)) ×ˢ
          ((Finset.Icc y (y + m)).filter (· ∈ B))).filter (fun q => q.1 + q.2 = y + m)).card +
          ((((Finset.range (N + 1)).filter (· ∈ A)) ×ˢ
          ((Finset.range (N + 1)).filter (· ∈ B))).filter (fun q => q.1 + q.2 = y + m)).card = 1 := by
        rw [htotal, hrm]
      omega
    -- Convolution identity: (g₁ - g) * h1 = -(g * etilde) - (g₁ * p)
    have hident : conv (fun k => g₁ k - g k) h1 t = -conv g etilde t - conv g₁ p t := by
      have hassoc : conv g₁ (conv f g) t = conv g (conv f g₁) t := by
        rw [← conv_assoc, conv_comm_fun g₁ f, conv_comm (conv f g₁) g]
      have h2' : conv g₁ (conv f g) t = conv g₁ (fun k => h1 k + p k) t :=
        conv_congr_le (fun _ _ => rfl) (fun k hk => hfg k (by omega))
      have h3' : conv g (conv f g₁) t = conv g (fun k => h1 k - etilde k) t :=
        conv_congr_le (fun _ _ => rfl) (fun k hk => hfg₁ k (by omega))
      rw [h2', h3', conv_add_right, conv_sub_right] at hassoc
      rw [conv_sub_left]
      linarith
    -- Identify (g₁ - g) * h1 at t as (count B (y + t) - count B N) - count B t
    have hlhs : conv (fun k => g₁ k - g k) h1 t = (count B (y + t) : ℤ) - count B N - count B t := by
      rw [conv_sub_left]
      have hgh : conv g h1 t = (count B t : ℤ) := by
        rw [← conv_indZ_one]
        exact conv_congr_le (fun k hk => by simp [g, indZ, show k ≤ N by omega]) (fun _ _ => rfl)
      have hg₁h : conv g₁ h1 t = (count B (y + t) : ℤ) - count B N := by
        unfold conv count
        simp only [h1, mul_one]
        have hpart : (Finset.range (y + t + 1)).filter (· ∈ B) =
            ((Finset.range (N + 1)).filter (· ∈ B)) ∪ ((Finset.Icc y (y + t)).filter (· ∈ B)) := by
          ext b; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
          constructor
          · rintro ⟨hlt, hb⟩
            by_cases hbN : b ≤ N
            · left; exact ⟨by omega, hb⟩
            · right; exact ⟨⟨hy_min b hb (by omega), by omega⟩, hb⟩
          · rintro (⟨hlt, hb⟩ | ⟨⟨_, hle⟩, hb⟩)
            · exact ⟨by omega, hb⟩
            · exact ⟨by omega, hb⟩
        have hdisj : Disjoint ((Finset.range (N + 1)).filter (· ∈ B)) ((Finset.Icc y (y + t)).filter (· ∈ B)) := by
          rw [Finset.disjoint_left]; intro b h1 h2
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
        have hcard : ((Finset.range (y + t + 1)).filter (· ∈ B)).card =
            ((Finset.range (N + 1)).filter (· ∈ B)).card + ((Finset.Icc y (y + t)).filter (· ∈ B)).card := by
          rw [hpart, Finset.card_union_of_disjoint hdisj]
        have hsum_Icc : ∑ j ∈ Finset.range (t + 1), g₁ j =
            (((Finset.Icc y (y + t)).filter (· ∈ B)).card : ℤ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          refine Finset.sum_bij (fun j _ => y + j) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
          · intro j₁ _ j₂ _ heq; omega
          · intro b hb; simp only [Finset.mem_Icc, Finset.mem_range] at hb ⊢
            exact ⟨b - y, by omega, by omega⟩
          · intro j _; simp [g₁]
        rw [hsum_Icc]
        have hcz : (((Finset.range (y + t + 1)).filter (· ∈ B)).card : ℤ) =
            (((Finset.range (N + 1)).filter (· ∈ B)).card : ℤ) +
            (((Finset.Icc y (y + t)).filter (· ∈ B)).card : ℤ) := by exact_mod_cast hcard
        linarith
      rw [hg₁h, hgh]
    -- Bound |conv g etilde t| ≤ crossing A B N and |conv g₁ p t| ≤ ‖P‖₁
    have hbg : |conv g etilde t| ≤ (crossing A B N : ℤ) := by
      calc |conv g etilde t|
          ≤ ∑ j ∈ Finset.range (t + 1), |g j * etilde (t - j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (t + 1), etilde (t - j) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (coeff_E_poly_nonneg A B N _)]
            have hgj : |g j| ≤ 1 := by dsimp [g]; split_ifs <;> norm_num
            have hnn := coeff_E_poly_nonneg A B N (y + (t - j))
            nlinarith only [hgj, hnn]
        _ = ∑ k ∈ Finset.range (t + 1), (E_poly A B N).coeff (y + k) := by
            refine Finset.sum_bij (fun j _ => t - j) ?_ ?_ ?_ ?_
            · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
            · intro j₁ h₁ j₂ h₂ heq
              have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega
            · intro k hk
              have := Finset.mem_range.mp hk
              exact ⟨t - k, Finset.mem_range.mpr (by omega), by omega⟩
            · intro _ _; rfl
        _ ≤ (E_poly A B N).eval 1 := by
            -- ∑_{k ≤ t} coeff(y+k) ≤ ∑_{n ≤ deg E} coeff(n) = E.eval 1
            have heval : (E_poly A B N).eval 1 =
                ∑ n ∈ Finset.range (max ((E_poly A B N).natDegree + 1) (y + t + 1)), (E_poly A B N).coeff n := by
              rw [Polynomial.eval_eq_sum_range' (n := max ((E_poly A B N).natDegree + 1) (y + t + 1))
                (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))]
              simp only [one_pow, mul_one]
            rw [heval]
            have hshift : ∑ k ∈ Finset.range (t + 1), (E_poly A B N).coeff (y + k) =
                ∑ n ∈ Finset.Icc y (y + t), (E_poly A B N).coeff n := by
              refine Finset.sum_bij (fun k _ => y + k) ?_ ?_ ?_ ?_
              · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
              · intro k₁ _ k₂ _ heq; omega
              · intro n hn; simp only [Finset.mem_range, Finset.mem_Icc] at hn ⊢
                exact ⟨n - y, by omega, by omega⟩
              · intro _ _; rfl
            rw [hshift]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro n hn
              simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢
              exact lt_of_lt_of_le (by omega) (le_max_right _ _)
            · intro n _ _; exact coeff_E_poly_nonneg A B N n
        _ = (crossing A B N : ℤ) := eval_one_E_poly A B N
    have hbp : |conv g₁ p t| ≤ ∑ n ∈ Finset.range n₀, Int.natAbs ((rep A B n : ℤ) - 1) := by
      calc |conv g₁ p t|
          ≤ ∑ j ∈ Finset.range (t + 1), |g₁ j * p (t - j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (t + 1), |p (t - j)| := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            have hg1 : |g₁ j| ≤ 1 := by dsimp [g₁]; split_ifs <;> norm_num
            nlinarith only [hg1, abs_nonneg (p (t - j))]
        _ = ∑ k ∈ Finset.range (t + 1), |p k| := by
            refine Finset.sum_bij (fun j _ => t - j) ?_ ?_ ?_ ?_
            · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
            · intro j₁ h₁ j₂ h₂ heq
              have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega
            · intro k hk
              have := Finset.mem_range.mp hk
              exact ⟨t - k, Finset.mem_range.mpr (by omega), by omega⟩
            · intro _ _; rfl
        _ ≤ ∑ k ∈ Finset.range n₀, |p k| := by
            by_cases htn : t + 1 ≤ n₀
            · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono htn)
              intro _ _ _; exact abs_nonneg _
            · push_neg at htn
              rw [← Finset.sum_range_add_sum_Ico _ (le_of_lt htn)]
              have htail : ∑ k ∈ Finset.Ico n₀ (t + 1), |p k| = 0 := by
                refine Finset.sum_eq_zero fun k hk => ?_
                have := (Finset.mem_Ico.mp hk).1
                simp [p, show ¬ k < n₀ by omega]
              omega
        _ = ∑ n ∈ Finset.range n₀, (Int.natAbs ((rep A B n : ℤ) - 1) : ℤ) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            simp only [p, Finset.mem_range.mp hn, ↓reduceIte]
            exact Int.abs_eq_natAbs _
        _ = ((∑ n ∈ Finset.range n₀, Int.natAbs ((rep A B n : ℤ) - 1) : ℕ) : ℤ) := by push_cast; rfl
    rw [← hlhs, hident]
    calc |-conv g etilde t - conv g₁ p t|
        = |-(conv g etilde t + conv g₁ p t)| := by congr 1; ring
      _ = |conv g etilde t + conv g₁ p t| := abs_neg _
      _ ≤ |conv g etilde t| + |conv g₁ p t| := abs_add_le _ _
      _ ≤ _ := by linarith only [hbg, hbp]
  exact ⟨hA_gap, hy_bound, hB_approx⟩

/-! ### Part 4: Step 3 (Exact Polynomial Doubling & `K`-Fold Iteration) -/

set_option maxHeartbeats 800000 in
/-- **Step 3 (`step3_polynomial_doubling`):**
At any large Type B-double level `N` satisfying the hypotheses of Step 2:
1. `F_N` has `ord₀(F_N) = y` with `[X^y] F_N = 1` (explicitly handling both `d = 0` and `d ≥ 1`).
2. `Q * B₁ = B_N * F_N` and `F_N * B₁ = B_N * F₁`, hence `F_N^2 = Q * F₁`.
3. Setting `N' = 2 * y - 1` and `d = y - (N + 1)`:
   - `A ∩ [0, N'] = A ∩ [0, N]`, `B ∩ [0, N'] = (B ∩ [0, N]) ∪ (B ∩ [y, y + N / 2])`,
   - `count A N' = count A N`, `count B N' = 2 * count B N`,
   - `F_poly A B n₀ N' = F₁`,
   - `(count A N' * count B N' : ℤ) - N' = 2 * Δ - 1 - 2 * d`,
   - `(crossing A B N' : ℤ) = C' + (Δ - 1) - 2 * d`. -/
theorem step3_polynomial_doubling {A B : Set ℕ} (h : IsAlmostPerfect A B)
    (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (hr : ∀ n ≥ n₀, rep A B n = 1)
    {η : ℝ} (hη : 0 < η) (Δ_max C_max : ℕ) :
    let ε := min (1 / 30 : ℝ) (η / 24)
    ∃ N₃ : ℕ, ∀ N ≥ N₃,
      |(count A N * count B N : ℤ) - N| ≤ Δ_max →
      crossing A B N ≤ C_max →
      |(maxBelow A N : ℝ) - (2 / 3 : ℝ) * N| < ε * N →
      |(maxBelow B N : ℝ) - (1 / 3 : ℝ) * N| < ε * N →
      (minAbove B N : ℝ) < (4 - η) * (maxBelow B N : ℝ) →
      let y := minAbove B N
      let d := y - (N + 1)
      let N' := 2 * y - 1
      let B₁ := B1_poly B y (N / 2)
      let F₁ := Q_poly A B n₀ - (1 - Polynomial.X) * A_poly A N * (B_poly B N + B₁)
      (N + 1 ≤ y ∧ y ≤ N + 1 + crossing A B N) ∧
      (∀ n < y, (F_poly A B n₀ N).coeff n = 0) ∧
      (F_poly A B n₀ N).coeff y = 1 ∧
      Q_poly A B n₀ * B₁ = B_poly B N * F_poly A B n₀ N ∧
      F_poly A B n₀ N * B₁ = B_poly B N * F₁ ∧
      (F_poly A B n₀ N) ^ 2 = Q_poly A B n₀ * F₁ ∧
      (∀ a ≤ N', a ∈ A ↔ a ≤ N ∧ a ∈ A) ∧
      (∀ b ≤ N', b ∈ B ↔ (b ≤ N ∧ b ∈ B) ∨ (y ≤ b ∧ b ≤ y + N / 2 ∧ b ∈ B)) ∧
      count A N' = count A N ∧
      count B N' = 2 * count B N ∧
      F_poly A B n₀ N' = F₁ ∧
      (count A N' * count B N' : ℤ) - N' = 2 * ((count A N * count B N : ℤ) - N) - 1 - 2 * d ∧
      (crossing A B N' : ℤ) = (crossing A B N : ℤ) + (((count A N * count B N : ℤ) - N) - 1) - 2 * d ∧
      maxBelow A N' = maxBelow A N ∧
      (y ≤ (F_poly A B n₀ N).natDegree ∧ (F_poly A B n₀ N).natDegree ≤ maxBelow A N + maxBelow B N + 1) ∧
      maxBelow B N' + (Q_poly A B n₀).natDegree = maxBelow B N + (F_poly A B n₀ N).natDegree := by
  classical
  intro ε
  obtain ⟨N₂, hN₂⟩ := step2_gap_and_y_bound h h0A h0B hn₀ hr hη Δ_max C_max
  let P1 : ℕ := ∑ n ∈ Finset.range n₀, Int.natAbs ((rep A B n : ℤ) - 1)
  let K_B : ℕ := 2 * (P1 + C_max)
  let N₃ := max N₂ (max (30 * (n₀ + C_max + (K_B + 1) * n₀ + 20)) 200)
  refine ⟨N₃, fun N hN hΔ hcross ha_est hb_est hy_est => ?_⟩
  intro y d N' B₁ F₁
  have hN_ge2 : N₂ ≤ N := le_trans (le_max_left _ _) hN
  have hN_big : 30 * (n₀ + C_max + (K_B + 1) * n₀ + 20) ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_200 : 200 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨hA_gap, hy_bnd, hB_approx⟩ := hN₂ N hN_ge2 hΔ hcross ha_est hb_est hy_est
  obtain ⟨hy_mem, hN_lt_y, hy_min⟩ := minAbove_spec h.B_inf N
  set aN := maxBelow A N
  set bN := maxBelow B N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hε_le : ε ≤ 1 / 30 := min_le_left _ _
  have ha_hi : (aN : ℝ) < (2 / 3 + ε) * (N : ℝ) := by linarith [(abs_lt.mp ha_est).2]
  have hb_hi : (bN : ℝ) < (1 / 3 + ε) * (N : ℝ) := by linarith [(abs_lt.mp hb_est).2]
  -- 1. Order of vanishing of F_N at 0 is y, with [X^y] F_N = 1 (handling d = 0 and d ≥ 1 explicitly!)
  have hF_eq := (F_poly_eq_X_pow_sub hr (by omega : n₀ ≤ N)).2
  have hE_exact : ∀ n, N + 1 ≤ n → n < y → (E_poly A B N).coeff n = 1 := by
    intro n hn_lo hn_hi
    rw [coeff_E_poly_eq_card A B N n (by omega)]
    have hcard : ((((Finset.range (N + 1)).filter (· ∈ A)) ×ˢ
        ((Finset.range (N + 1)).filter (· ∈ B))).filter (fun p => p.1 + p.2 = n)).card = rep A B n := by
      rw [rep_eq_card_pairs]
      congr 1; ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      constructor
      · rintro ⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, hab⟩; exact ⟨⟨⟨by omega, ha⟩, ⟨by omega, hb⟩⟩, hab⟩
      · rintro ⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, hab⟩
        have haN : a ≤ N := by
          by_contra hgt; push_neg at hgt
          exact hA_gap a ha ⟨hgt, by omega⟩
        have hbN : b ≤ N := by
          by_contra hgt; push_neg at hgt
          have := hy_min b hb hgt; omega
        exact ⟨⟨⟨by omega, ha⟩, ⟨by omega, hb⟩⟩, hab⟩
    rw [hcard, hr n (by omega)]; norm_num
  have hE_at_y : (E_poly A B N).coeff y = 0 := by
    rw [coeff_E_poly_eq_card A B N y (by omega)]
    suffices hemp : ((((Finset.range (N + 1)).filter (· ∈ A)) ×ˢ
        ((Finset.range (N + 1)).filter (· ∈ B))).filter (fun p => p.1 + p.2 = y)) = ∅ by
      rw [hemp]; simp
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.notMem_empty, iff_false]
    rintro ⟨⟨⟨_, ha⟩, ⟨hbN, hb⟩⟩, hab⟩
    have huniq := (rep_le_one_iff A B y).mp (le_of_eq (hr y (by omega)))
    have := huniq a ha b hb 0 h0A y hy_mem hab (zero_add y)
    omega
  have hF_ord : (∀ n < y, (F_poly A B n₀ N).coeff n = 0) ∧ (F_poly A B n₀ N).coeff y = 1 := by
    have hcoeff_F : ∀ n, (F_poly A B n₀ N).coeff n =
        (if n = N + 1 then (1 : ℤ) else 0) - (E_poly A B N).coeff n +
        (if n = 0 then 0 else (E_poly A B N).coeff (n - 1)) := by
      intro n
      rw [hF_eq, Polynomial.coeff_sub, Polynomial.coeff_X_pow, sub_mul, one_mul, Polynomial.coeff_sub]
      rcases n with _ | m
      · simp
      · simp [Polynomial.coeff_X_mul]; ring
    constructor
    · intro n hn
      rw [hcoeff_F n]
      by_cases hleN : n ≤ N
      · rw [if_neg (by omega), coeff_E_poly_eq_zero_of_le A B N n hleN]
        rcases n with _ | m
        · simp
        · rw [if_neg (by omega), Nat.add_sub_cancel, coeff_E_poly_eq_zero_of_le A B N m (by omega)]; ring
      · push_neg at hleN
        by_cases hEq : n = N + 1
        · subst hEq
          rw [if_pos rfl, hE_exact (N + 1) (le_refl _) hn, if_neg (by omega),
              show N + 1 - 1 = N by omega, coeff_E_poly_eq_zero_of_le A B N N (le_refl _)]
          ring
        · rw [if_neg hEq, hE_exact n (by omega) hn, if_neg (by omega),
              hE_exact (n - 1) (by omega) (by omega)]
          ring
    · rw [hcoeff_F y, hE_at_y]
      by_cases hd0 : d = 0
      · -- Explicit d = 0 case (y = N + 1)!
        have hy_eq : y = N + 1 := by dsimp [d] at hd0; omega
        rw [if_pos hy_eq, if_neg (by omega), show y - 1 = N by omega,
            coeff_E_poly_eq_zero_of_le A B N N (le_refl _)]
        ring
      · -- Explicit d ≥ 1 case (y > N + 1)!
        have hy_gt : N + 1 < y := by dsimp [d] at hd0; omega
        rw [if_neg (by omega), if_neg (by omega), hE_exact (y - 1) (by omega) (by omega)]
        ring
  -- 2. Degree bounds on F_N and F₁
  have hF_deg_lo : y ≤ (F_poly A B n₀ N).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hF_ord.2]; norm_num)
  have hF_deg_hi : (F_poly A B n₀ N).natDegree ≤ aN + bN + 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [hF_eq, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    have hN_le : N ≤ aN + bN := (sum_maxBelow_bounds h0A h0B hr (by omega) hcross).1
    rw [if_neg (by omega), zero_sub, sub_mul, one_mul, Polynomial.coeff_sub,
        coeff_E_poly_eq_zero_of_gt A B N n h0A h0B (by omega)]
    rcases n with _ | m
    · omega
    · rw [Polynomial.coeff_X_mul, coeff_E_poly_eq_zero_of_gt A B N m h0A h0B (by omega)]; ring
  -- Minimum degree of F₁: every coeff of F₁ below y + N / 2 + 1 is ZERO!
  have hF1_ord : ∀ n ≤ y + N / 2, F₁.coeff n = 0 := by
    intro n hn
    -- Compare A_N * (B_N + B₁) with ∑_{k ≤ y + N/2} X^k + P on degrees ≤ y + N/2!
    have hprod_coeff : ∀ k ≤ y + N / 2,
        (A_poly A N * (B_poly B N + B₁)).coeff k = (rep A B k : ℤ) := by
      intro k hk
      -- A_N has coeffs 1_{a ≤ N ∧ a ∈ A}; B_N + B₁ has coeffs 1_{b ≤ y + N/2 ∧ b ∈ B}
      have hBsum : ∀ b ≤ y + N / 2, (B_poly B N + B₁).coeff b = if b ∈ B then 1 else 0 := by
        intro b hb
        rw [Polynomial.coeff_add, coeff_B_poly, coeff_B1_poly]
        by_cases hbN : b ≤ N
        · have hnot : ¬ (y ≤ b ∧ b ≤ y + N / 2 ∧ b ∈ B) := by omega
          rw [if_neg hnot, add_zero]; simp [hbN]
        · push_neg at hbN
          have hnot : ¬ (b ≤ N ∧ b ∈ B) := by omega
          rw [if_neg hnot, zero_add]
          by_cases hbB : b ∈ B
          · have hby : y ≤ b := hy_min b hbB hbN
            simp [hby, hb, hbB]
          · simp [hbB]
      rw [Polynomial.coeff_mul, ← conv_indZ_eq_rep]
      unfold conv
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (A_poly A N).coeff i * (B_poly B N + B₁).coeff j)]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hale : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [coeff_A_poly, hBsum (k - a) (by omega)]
      dsimp [indZ]
      by_cases haA : a ∈ A
      · have haN : a ≤ N := by
          by_contra hgt; push_neg at hgt
          exact hA_gap a haA ⟨hgt, by omega⟩
        simp [haA, haN]
      · simp [haA]
    -- Now compute coeff n of F₁ = 1 + (1 - X) * (P - A_N * (B_N + B₁))
    have hF1_rew : F₁ = 1 + (1 - Polynomial.X) * (P_poly A B n₀ - A_poly A N * (B_poly B N + B₁)) := by
      dsimp [F₁, Q_poly]; ring
    rw [hF1_rew, Polynomial.coeff_add, sub_mul, one_mul, Polynomial.coeff_sub]
    have hdiff_k : ∀ k ≤ y + N / 2,
        (P_poly A B n₀ - A_poly A N * (B_poly B N + B₁)).coeff k = -1 := by
      intro k hk
      rw [Polynomial.coeff_sub, coeff_P_poly, hprod_coeff k hk]
      split_ifs with hlt
      · ring
      · rw [hr k (by omega)]; ring
    rcases n with _ | m
    · rw [Polynomial.coeff_one_zero, hdiff_k 0 (by omega), Polynomial.coeff_X_mul_zero]; ring
    · rw [Polynomial.coeff_one, if_neg (by omega), zero_add, hdiff_k (m + 1) hn,
          Polynomial.coeff_X_mul, hdiff_k m (by omega)]
      ring
  -- 3. Core polynomial identity: Q * B₁ - B_N * F_N = F_N * B₁ - B_N * F₁
  have halg : Q_poly A B n₀ * B₁ - B_poly B N * F_poly A B n₀ N =
      F_poly A B n₀ N * B₁ - B_poly B N * F₁ := by
    dsimp [F₁, F_poly]; ring
  -- Check degree separation: deg(B_N * F_N) ≤ aN + 2*bN + 1, while ord₀(RHS) ≥ y + N / 2 + 1!
  have hB_deg : (B_poly B N).natDegree ≤ bN := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn; rw [coeff_B_poly, if_neg]; rintro ⟨hle, hb⟩
    have := le_maxBelow hb hle; omega
  have hBF_deg : ∀ n > aN + 2 * bN + 1, (B_poly B N * F_poly A B n₀ N).coeff n = 0 := by
    intro n hn
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc (B_poly B N * F_poly A B n₀ N).natDegree
        ≤ (B_poly B N).natDegree + (F_poly A B n₀ N).natDegree := Polynomial.natDegree_mul_le
      _ ≤ bN + (aN + bN + 1) := Nat.add_le_add hB_deg hF_deg_hi
      _ < n := by omega
  have hRHS_ord : ∀ n ≤ y + N / 2, (F_poly A B n₀ N * B₁ - B_poly B N * F₁).coeff n = 0 := by
    intro n hn
    rw [Polynomial.coeff_sub]
    have h1 : (F_poly A B n₀ N * B₁).coeff n = 0 := by
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp_eq := Finset.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 < y
      · rw [hF_ord.1 p.1 hp1, zero_mul]
      · have hp2 : p.2 < y := by omega
        rw [coeff_B1_poly, if_neg (by omega), mul_zero]
    have h2 : (B_poly B N * F₁).coeff n = 0 := by
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp_eq := Finset.mem_antidiagonal.mp hp
      rw [hF1_ord p.2 (by omega), mul_zero]
    rw [h1, h2, sub_self]
  -- Hence (Q * B₁).coeff n = 0 for all aN + 2*bN + 1 < n ≤ y + N / 2!
  -- Using Step 2(3), #(B ∩ (y + bN, y + N/2]) ≤ K_B = 2 * (P1 + C_max).
  -- By pigeonhole over K_B + 1 disjoint blocks of length n₀ inside (M₀, y + N/2],
  -- there exists T₀ ≥ M₀ with T₀ + n₀ ≤ y + N/2 and B ∩ (T₀, T₀ + n₀] = ∅!
  -- Strong induction upwards on m > T₀ then forces B₁.coeff m = 0 for ALL m > T₀!
  set M₀ : ℕ := max (aN + 2 * bN + 1) (y + bN)
  have hM0_room : M₀ + (K_B + 1) * n₀ ≤ y + N / 2 := by
    have h1 : (M₀ : ℝ) + (((K_B + 1) * n₀ : ℕ) : ℝ) < (y : ℝ) + ((N / 2 : ℕ) : ℝ) := by
      have hy_r : (N : ℝ) < (y : ℝ) := by exact_mod_cast hN_lt_y
      have hy_hi_r : (y : ℝ) ≤ (N : ℝ) + 1 + (C_max : ℝ) := by
        exact_mod_cast (le_trans hy_bnd.2 (by omega : N + 1 + crossing A B N ≤ N + 1 + C_max))
      have hhalf : (N : ℝ) / 2 - 1 ≤ ((N / 2 : ℕ) : ℝ) := by
        have : N ≤ 2 * (N / 2) + 1 := by omega
        have : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hbig_r : 30 * ((n₀ : ℝ) + (C_max : ℝ) + (((K_B + 1) * n₀ : ℕ) : ℝ) + 20) ≤ (N : ℝ) := by
        exact_mod_cast hN_big
      have hM0_le : (M₀ : ℝ) ≤ max ((aN : ℝ) + 2 * (bN : ℝ) + 1) ((y : ℝ) + (bN : ℝ)) := by
        dsimp [M₀]; rcases le_total (aN + 2 * bN + 1) (y + bN) with hle | hle
        · rw [max_eq_right hle]; exact le_trans (by push_cast; rfl) (le_max_right _ _)
        · rw [max_eq_left hle]; exact le_trans (by push_cast; rfl) (le_max_left _ _)
      have hn0_nn : (0 : ℝ) ≤ (n₀ : ℝ) := Nat.cast_nonneg _
      have hC_nn : (0 : ℝ) ≤ (C_max : ℝ) := Nat.cast_nonneg _
      have hbr1 : (aN : ℝ) + 2 * (bN : ℝ) + 1 + (((K_B + 1) * n₀ : ℕ) : ℝ) < (y : ℝ) + ((N / 2 : ℕ) : ℝ) := by
        nlinarith only [ha_hi, hb_hi, hy_r, hhalf, hbig_r, hε_le, hN_pos, hn0_nn, hC_nn]
      have hbr2 : (y : ℝ) + (bN : ℝ) + (((K_B + 1) * n₀ : ℕ) : ℝ) < (y : ℝ) + ((N / 2 : ℕ) : ℝ) := by
        nlinarith only [hb_hi, hy_hi_r, hhalf, hbig_r, hε_le, hN_pos, hn0_nn, hC_nn]
      rcases max_cases ((aN : ℝ) + 2 * (bN : ℝ) + 1) ((y : ℝ) + (bN : ℝ)) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
    exact le_of_lt (by exact_mod_cast h1)
  have hbN_le_half : bN ≤ N / 2 := by
    have h1 : 2 * (bN : ℝ) < (N : ℝ) := by nlinarith only [hb_hi, hε_le, hN_pos]
    have h2 : 2 * bN < N := by exact_mod_cast h1
    omega
  have hB_count_tail : ((Finset.Ioc M₀ (M₀ + (K_B + 1) * n₀)).filter (· ∈ B)).card ≤ K_B := by
    have hcount_eq : ∀ t, bN ≤ t → t ≤ N → count B t = count B N := by
      intro t ht1 ht2
      unfold count; congr 1; ext b
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by have := le_maxBelow h2 (by omega : b ≤ N); omega, h2⟩⟩
    have happrox1 := hB_approx bN hbN_le_half
    have happrox2 := hB_approx (N / 2) (le_refl _)
    rw [hcount_eq bN (le_refl _) (maxBelow_le B N)] at happrox1
    rw [hcount_eq (N / 2) hbN_le_half (Nat.div_le_self N 2)] at happrox2
    have hdiff_KB : count B (y + N / 2) - count B (y + bN) ≤ K_B := by
      have h1 := (abs_le.mp happrox1).1
      have h2 := (abs_le.mp happrox2).2
      have h3 : (count B (y + N / 2) : ℤ) - (count B (y + bN) : ℤ) ≤ 2 * ((P1 : ℤ) + (C_max : ℤ)) := by
        dsimp only [y, P1] at *; omega
      dsimp [K_B]; omega
    have hsub_Ioc : (Finset.Ioc M₀ (M₀ + (K_B + 1) * n₀)).filter (· ∈ B) ⊆
        (Finset.Ioc (y + bN) (y + N / 2)).filter (· ∈ B) := by
      intro b hb; simp only [Finset.mem_filter, Finset.mem_Ioc] at hb ⊢
      have hyb : y + bN ≤ M₀ := le_max_right _ _
      exact ⟨⟨by omega, by omega⟩, hb.2⟩
    have hpart_B : ((Finset.range (y + bN + 1)).filter (· ∈ B)).card +
        ((Finset.Ioc (y + bN) (y + N / 2)).filter (· ∈ B)).card =
        ((Finset.range (y + N / 2 + 1)).filter (· ∈ B)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext b
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
        exact ⟨fun h => by rcases h with ⟨h1, h2⟩ | ⟨⟨_, h1⟩, h2⟩ <;> exact ⟨by omega, h2⟩,
               fun ⟨h1, h2⟩ => by by_cases hb : b ≤ y + bN; exact Or.inl ⟨by omega, h2⟩; exact Or.inr ⟨⟨by omega, by omega⟩, h2⟩⟩
      · rw [Finset.disjoint_left]; intro b h1 h2
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
    have hcard_Ioc : ((Finset.Ioc (y + bN) (y + N / 2)).filter (· ∈ B)).card ≤ K_B := by
      unfold count at hdiff_KB; omega
    exact le_trans (Finset.card_le_card hsub_Ioc) hcard_Ioc
  -- Pigeonhole: some block (M₀ + r*n₀, M₀ + (r+1)*n₀] with r ≤ K_B contains ZERO elements of B!
  have hex_gap : ∃ T₀ : ℕ, M₀ ≤ T₀ ∧ T₀ + n₀ ≤ y + N / 2 ∧
      ∀ m, T₀ < m → m ≤ T₀ + n₀ → m ∉ B := by
    let blk : ℕ → Finset ℕ := fun r => (Finset.Ioc (M₀ + r * n₀) (M₀ + (r + 1) * n₀)).filter (· ∈ B)
    have hex_r : ∃ r ∈ Finset.range (K_B + 1), (blk r).card = 0 := by
      by_contra hall; push_neg at hall
      have hge1 : ∀ r ∈ Finset.range (K_B + 1), 1 ≤ (blk r).card := fun r hr_m =>
        Nat.one_le_iff_ne_zero.mpr (hall r hr_m)
      have hdisj : Set.PairwiseDisjoint (Finset.range (K_B + 1) : Set ℕ) blk := by
        intro r₁ _ r₂ _ hne
        change Disjoint (blk r₁) (blk r₂)
        rw [Finset.disjoint_left]; intro x hx₁ hx₂
        simp only [blk, Finset.mem_filter, Finset.mem_Ioc] at hx₁ hx₂
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have : (r₁ + 1) * n₀ ≤ r₂ * n₀ := Nat.mul_le_mul_right n₀ hlt
          omega
        · have : (r₂ + 1) * n₀ ≤ r₁ * n₀ := Nat.mul_le_mul_right n₀ hlt
          omega
      have hsub_u : (Finset.range (K_B + 1)).biUnion blk ⊆
          (Finset.Ioc M₀ (M₀ + (K_B + 1) * n₀)).filter (· ∈ B) := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨r, hr_m, hxr⟩
        have hr_lt : r < K_B + 1 := Finset.mem_range.mp hr_m
        simp only [blk, Finset.mem_filter, Finset.mem_Ioc] at hxr ⊢
        have : (r + 1) * n₀ ≤ (K_B + 1) * n₀ := Nat.mul_le_mul_right n₀ hr_lt
        exact ⟨⟨by omega, by omega⟩, hxr.2⟩
      have hsum_le : K_B + 1 ≤ K_B := calc
        K_B + 1 = ∑ _r ∈ Finset.range (K_B + 1), 1 := by simp
        _ ≤ ∑ r ∈ Finset.range (K_B + 1), (blk r).card := Finset.sum_le_sum hge1
        _ = ((Finset.range (K_B + 1)).biUnion blk).card := (Finset.card_biUnion hdisj).symm
        _ ≤ ((Finset.Ioc M₀ (M₀ + (K_B + 1) * n₀)).filter (· ∈ B)).card := Finset.card_le_card hsub_u
        _ ≤ K_B := hB_count_tail
      omega
    obtain ⟨r, hr_m, hr0⟩ := hex_r
    have hr_lt : r < K_B + 1 := Finset.mem_range.mp hr_m
    have hmul_le : (r + 1) * n₀ ≤ (K_B + 1) * n₀ := Nat.mul_le_mul_right n₀ hr_lt
    refine ⟨M₀ + r * n₀, by omega, by rw [add_assoc, ← add_one_mul]; omega, fun m hm1 hm2 hmB => ?_⟩
    have hmem : m ∈ blk r := by
      simp only [blk, Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨hm1, ?_⟩, hmB⟩
      rw [add_assoc, ← add_one_mul] at hm2; exact hm2
    have hne : (blk r).Nonempty := ⟨m, hmem⟩
    exact absurd hr0 (Finset.card_pos.mpr hne).ne'
  obtain ⟨T₀, hT0_ge, hT0_hi, hT0_gap⟩ := hex_gap
  -- Strong induction upwards on m > T₀: B₁.coeff m = 0 for ALL m > T₀!
  have hB1_deg : ∀ m > T₀, B₁.coeff m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      by_cases hm_gap : m ≤ T₀ + n₀
      · rw [coeff_B1_poly, if_neg]; rintro ⟨_, _, hmB⟩; exact hT0_gap m hm hm_gap hmB
      · by_cases hm_le : m ≤ y + N / 2
        · -- Compute (Q * B₁).coeff m = 0 (since m > T₀ ≥ M₀ ≥ aN + 2*bN + 1 and m ≤ y + N / 2!)
          have hQB0 : (Q_poly A B n₀ * B₁).coeff m = 0 := by
            have h1 := congrArg (fun P : ℤ[X] => P.coeff m) halg
            have hm_gt_BF : aN + 2 * bN + 1 < m := lt_of_le_of_lt (le_trans (le_max_left _ _) hT0_ge) hm
            rw [Polynomial.coeff_sub, hBF_deg m hm_gt_BF, sub_zero, hRHS_ord m hm_le] at h1
            exact h1
          rw [Polynomial.coeff_mul] at hQB0
          have hsplit : ∑ p ∈ Finset.antidiagonal m, (Q_poly A B n₀).coeff p.1 * B₁.coeff p.2 =
              (Q_poly A B n₀).coeff 0 * B₁.coeff m := by
            rw [Finset.sum_eq_single (0, m)]
            · intro ⟨i, j⟩ hij hne
              have hij_eq := Finset.mem_antidiagonal.mp hij
              by_cases hi_gt : n₀ < i
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Q_poly_natDegree_le A B n₀) hi_gt), zero_mul]
              · have hi_pos : 0 < i := by
                  by_contra hi0; exact hne (Prod.ext (by omega) (by omega))
                rw [ih j (by omega) (by omega), mul_zero]
            · intro hnot; exfalso; exact hnot (Finset.mem_antidiagonal.mpr (zero_add m))
          rw [hsplit, Q_poly_coeff_zero hn₀ h0A h0B, one_mul] at hQB0
          exact hQB0
        · rw [coeff_B1_poly, if_neg (by omega)]
  -- Now LHS has ALL coeffs zero above y + N / 2, and RHS has ALL coeffs zero on [0, y + N / 2]!
  -- Hence BOTH SIDES ARE IDENTICALLY ZERO!!
  have hQB1_eq : Q_poly A B n₀ * B₁ = B_poly B N * F_poly A B n₀ N := by
    rw [← sub_eq_zero]
    ext n
    by_cases hn : n ≤ y + N / 2
    · rw [halg, hRHS_ord n hn, Polynomial.coeff_zero]
    · push_neg at hn
      have hn_gt_BF : aN + 2 * bN + 1 < n := by
        have h1 : aN + 2 * bN + 1 ≤ M₀ := le_max_left _ _
        omega
      rw [Polynomial.coeff_sub, hBF_deg n hn_gt_BF, sub_zero, Polynomial.coeff_zero]
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      calc (Q_poly A B n₀ * B₁).natDegree
          ≤ (Q_poly A B n₀).natDegree + B₁.natDegree := Polynomial.natDegree_mul_le
        _ ≤ n₀ + T₀ := Nat.add_le_add (Q_poly_natDegree_le A B n₀)
            (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hB1_deg)
        _ < n := by omega
  have hFB1_eq : F_poly A B n₀ N * B₁ = B_poly B N * F₁ := by
    have h1 := halg
    rw [hQB1_eq, sub_self] at h1
    exact (sub_eq_zero.mp h1.symm)
  have hB_ne : B_poly B N ≠ 0 := by
    intro h0
    have := congrArg (fun p : ℤ[X] => p.coeff 0) h0
    rw [coeff_B_poly, if_pos ⟨Nat.zero_le N, h0B⟩] at this
    simp at this
  have hF_sq : (F_poly A B n₀ N) ^ 2 = Q_poly A B n₀ * F₁ := by
    apply mul_left_cancel₀ hB_ne
    calc B_poly B N * (F_poly A B n₀ N) ^ 2
        = (B_poly B N * F_poly A B n₀ N) * F_poly A B n₀ N := by ring
      _ = (Q_poly A B n₀ * B₁) * F_poly A B n₀ N := by rw [← hQB1_eq]
      _ = Q_poly A B n₀ * (F_poly A B n₀ N * B₁) := by ring
      _ = Q_poly A B n₀ * (B_poly B N * F₁) := by rw [hFB1_eq]
      _ = B_poly B N * (Q_poly A B n₀ * F₁) := by ring
  -- 4. Order of vanishing of F₁ is 2 * y (from F_N^2 = Q * F₁ and Q(0) = 1)!
  have hF1_zero_below : ∀ n < 2 * y, F₁.coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have hsq_n : ((F_poly A B n₀ N) ^ 2).coeff n = 0 := by
        rw [sq, Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp_eq := Finset.mem_antidiagonal.mp hp
        by_cases h1 : p.1 < y
        · rw [hF_ord.1 p.1 h1, zero_mul]
        · rw [hF_ord.1 p.2 (by omega), mul_zero]
      rw [hF_sq, Polynomial.coeff_mul] at hsq_n
      have hsplit : ∑ p ∈ Finset.antidiagonal n, (Q_poly A B n₀).coeff p.1 * F₁.coeff p.2 =
          (Q_poly A B n₀).coeff 0 * F₁.coeff n := by
        rw [Finset.sum_eq_single (0, n)]
        · intro ⟨i, j⟩ hij hne
          have hij_eq := Finset.mem_antidiagonal.mp hij
          have hj_lt : j < n := by
            by_contra hge; exact hne (Prod.ext (by omega) (by omega))
          rw [ih j hj_lt (by omega), mul_zero]
        · intro hnot; exfalso; exact hnot (Finset.mem_antidiagonal.mpr (zero_add n))
      rw [hsplit, Q_poly_coeff_zero hn₀ h0A h0B, one_mul] at hsq_n
      exact hsq_n
  -- 5. Since F₁ = 1 + (1 - X)*(P - A_N*(B_N + B₁)) vanishes below 2y = N' + 1,
  -- A_N*(B_N + B₁) already represents EVERY integer in [n₀, N'] uniquely!
  have hrep_AB1 : ∀ n ≤ N', (A_poly A N * (B_poly B N + B₁)).coeff n = (rep A B n : ℤ) := by
    intro n hn
    -- From F₁ = 1 + (1 - X)*(P - A_N*(B_N + B₁)) and F₁.coeff k = 0 for k ≤ N':
    -- by induction on k ≤ N', (P - A_N*(B_N + B₁)).coeff k = -1!
    have hdiff_neg1 : ∀ k ≤ N', (P_poly A B n₀ - A_poly A N * (B_poly B N + B₁)).coeff k = -1 := by
      intro k
      induction k with
      | zero =>
        intro _
        have h0 := hF1_zero_below 0 (by omega)
        have hrew : F₁ = 1 + (1 - Polynomial.X) * (P_poly A B n₀ - A_poly A N * (B_poly B N + B₁)) := by
          dsimp [F₁, Q_poly]; ring
        rw [hrew, Polynomial.coeff_add, Polynomial.coeff_one_zero, sub_mul, one_mul,
            Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero] at h0
        omega
      | succ m ihm =>
        intro hm
        have hm1 := hF1_zero_below (m + 1) (by omega)
        have hrew : F₁ = 1 + (1 - Polynomial.X) * (P_poly A B n₀ - A_poly A N * (B_poly B N + B₁)) := by
          dsimp [F₁, Q_poly]; ring
        rw [hrew, Polynomial.coeff_add, Polynomial.coeff_one, if_neg (by omega), zero_add,
            sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, ihm (by omega)] at hm1
        omega
    have hkn := hdiff_neg1 n hn
    rw [Polynomial.coeff_sub, coeff_P_poly] at hkn
    split_ifs at hkn with hlt
    · omega
    · rw [hr n (by omega)]; omega
  -- Conclude A ∩ [0, N'] = A ∩ [0, N] and B ∩ [0, N'] = (B ∩ [0, N]) ∪ (B ∩ [y, y + N/2])!
  have hA_N' : ∀ a ≤ N', a ∈ A ↔ a ≤ N ∧ a ∈ A := by
    intro a ha
    constructor
    · intro haA
      refine ⟨?_, haA⟩
      by_contra hgt; push_neg at hgt
      -- Since a > N ≥ n₀, rep A B a = 1, and (A_N*(B_N + B₁)).coeff a = 1 produces a pair (a', b') with a' ≤ N < a!
      have h1 := hrep_AB1 a ha
      rw [hr a (by omega)] at h1
      -- Extract (a', b') from (A_N * (B_N + B₁)).coeff a = 1
      rw [Polynomial.coeff_mul] at h1
      have hex : ∃ p ∈ Finset.antidiagonal a, (A_poly A N).coeff p.1 * (B_poly B N + B₁).coeff p.2 ≠ 0 := by
        by_contra hall; push_neg at hall
        rw [Finset.sum_eq_zero hall] at h1; norm_num at h1
      obtain ⟨⟨a', b'⟩, hp, hne⟩ := hex
      have hab : a' + b' = a := Finset.mem_antidiagonal.mp hp
      have ha'_ne : (A_poly A N).coeff a' ≠ 0 := left_ne_zero_of_mul hne
      have hb'_ne : (B_poly B N + B₁).coeff b' ≠ 0 := right_ne_zero_of_mul hne
      rw [coeff_A_poly] at ha'_ne
      have ha'N : a' ≤ N ∧ a' ∈ A := by by_contra hnot; exact ha'_ne (if_neg hnot)
      have hb'B : b' ∈ B := by
        rw [Polynomial.coeff_add, coeff_B_poly, coeff_B1_poly] at hb'_ne
        by_contra hnot; simp [hnot] at hb'_ne
      have huniq := (rep_le_one_iff A B a).mp (le_of_eq (hr a (by omega)))
      have := huniq a haA 0 h0B a' ha'N.2 b' hb'B (add_zero a) hab
      omega
    · rintro ⟨_, haA⟩; exact haA
  have hB_N' : ∀ b ≤ N', b ∈ B ↔ (b ≤ N ∧ b ∈ B) ∨ (y ≤ b ∧ b ≤ y + N / 2 ∧ b ∈ B) := by
    intro b hb
    constructor
    · intro hbB
      by_cases hbN : b ≤ N
      · exact Or.inl ⟨hbN, hbB⟩
      · right
        have hby : y ≤ b := hy_min b hbB (by omega)
        refine ⟨hby, ?_, hbB⟩
        by_contra hgt; push_neg at hgt
        -- b > y + N/2 > N ≥ n₀: (A_N * (B_N + B₁)).coeff b = 1 gives a pair (a', b') with b' ≤ y + N/2 < b!
        have h1 := hrep_AB1 b hb
        rw [hr b (by omega)] at h1
        rw [Polynomial.coeff_mul] at h1
        have hex : ∃ p ∈ Finset.antidiagonal b, (A_poly A N).coeff p.1 * (B_poly B N + B₁).coeff p.2 ≠ 0 := by
          by_contra hall; push_neg at hall
          rw [Finset.sum_eq_zero hall] at h1; norm_num at h1
        obtain ⟨⟨a', b'⟩, hp, hne⟩ := hex
        have hab : a' + b' = b := Finset.mem_antidiagonal.mp hp
        have ha'_ne : (A_poly A N).coeff a' ≠ 0 := left_ne_zero_of_mul hne
        have hb'_ne : (B_poly B N + B₁).coeff b' ≠ 0 := right_ne_zero_of_mul hne
        rw [coeff_A_poly] at ha'_ne
        have ha'A : a' ∈ A := by by_contra hnot; simp [hnot] at ha'_ne
        have hb'info : b' ≤ y + N / 2 ∧ b' ∈ B := by
          rw [Polynomial.coeff_add, coeff_B_poly, coeff_B1_poly] at hb'_ne
          by_cases h1' : b' ≤ N ∧ b' ∈ B
          · exact ⟨by omega, h1'.2⟩
          · rw [if_neg h1', zero_add] at hb'_ne
            by_cases h2' : y ≤ b' ∧ b' ≤ y + N / 2 ∧ b' ∈ B
            · exact ⟨h2'.2.1, h2'.2.2⟩
            · exact absurd (if_neg h2') hb'_ne
        have huniq := (rep_le_one_iff A B b).mp (le_of_eq (hr b (by omega)))
        have := huniq 0 h0A b hbB a' ha'A b' hb'info.2 (zero_add b) hab
        omega
    · rintro (⟨_, hbB⟩ | ⟨_, _, hbB⟩) <;> exact hbB
  -- Polynomial equalities A_poly A N' = A_poly A N and B_poly B N' = B_poly B N + B₁
  have hApoly_eq : A_poly A N' = A_poly A N := by
    ext n; rw [coeff_A_poly, coeff_A_poly]
    by_cases hn : n ≤ N'
    · by_cases ha : n ∈ A
      · have haN : n ≤ N := ((hA_N' n hn).mp ha).1
        simp [hn, ha, haN]
      · simp [ha]
    · simp [hn, show ¬ n ≤ N by omega]
  have hBpoly_eq : B_poly B N' = B_poly B N + B₁ := by
    ext n; rw [Polynomial.coeff_add, coeff_B_poly, coeff_B_poly, coeff_B1_poly]
    by_cases hn : n ≤ N'
    · by_cases hbB : n ∈ B
      · have hdisj := (hB_N' n hn).mp hbB
        rw [if_pos ⟨hn, hbB⟩]
        rcases hdisj with ⟨h1, _⟩ | ⟨h1, h2, _⟩
        · have hnot : ¬ (y ≤ n ∧ n ≤ y + N / 2 ∧ n ∈ B) := by omega
          rw [if_pos ⟨h1, hbB⟩, if_neg hnot]; ring
        · have hnot : ¬ (n ≤ N ∧ n ∈ B) := by omega
          rw [if_neg hnot, if_pos ⟨h1, h2, hbB⟩]; ring
      · have h0 : ¬ (n ≤ N' ∧ n ∈ B) := fun h => hbB h.2
        have h1 : ¬ (n ≤ N ∧ n ∈ B) := fun h => hbB h.2
        have h2 : ¬ (y ≤ n ∧ n ≤ y + N / 2 ∧ n ∈ B) := fun h => hbB h.2.2
        rw [if_neg h0, if_neg h1, if_neg h2]; ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
  have hF_N'_eq : F_poly A B n₀ N' = F₁ := by
    dsimp [F_poly, F₁]; rw [hApoly_eq, hBpoly_eq]
  -- Evaluate Q * B₁ = B_N * F_N at X = 1 to get B₁(1) = B_N(1)!
  have hB1_eval : B₁.eval 1 = (count B N : ℤ) := by
    have h1 := congrArg (Polynomial.eval 1) hQB1_eq
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Q_poly_eval_one, one_mul, eval_one_B_poly] at h1
    have hF1_eval : (F_poly A B n₀ N).eval 1 = 1 := by
      rw [hF_eq]; simp
    rw [hF1_eval, mul_one] at h1
    exact h1
  have hcountA' : count A N' = count A N := by
    have h1 := congrArg (Polynomial.eval 1) hApoly_eq
    rw [eval_one_A_poly, eval_one_A_poly] at h1
    exact_mod_cast h1
  have hcountB' : count B N' = 2 * count B N := by
    have h1 := congrArg (Polynomial.eval 1) hBpoly_eq
    rw [eval_one_B_poly, Polynomial.eval_add, eval_one_B_poly, hB1_eval] at h1
    omega
  have hΔ' : (count A N' * count B N' : ℤ) - N' =
      2 * ((count A N * count B N : ℤ) - N) - 1 - 2 * d := by
    rw [hcountA', hcountB']
    dsimp [N', d]
    have hy1 : N + 1 ≤ y := hy_bnd.1
    push_cast [Nat.cast_sub hy1, Nat.cast_sub (show 1 ≤ 2 * y by omega)]
    ring
  have hcross' : (crossing A B N' : ℤ) =
      (crossing A B N : ℤ) + (((count A N * count B N : ℤ) - N) - 1) - 2 * d := by
    rw [crossing_eq_excess_sub hr (by omega : n₀ ≤ N'),
        crossing_eq_excess_sub hr (by omega : n₀ ≤ N), hΔ']
    ring
  have hmaxA' : maxBelow A N' = maxBelow A N := by
    apply le_antisymm
    · have hm := maxBelow_mem (S := A) (N := N') h0A
      have hle := maxBelow_le A N'
      exact le_maxBelow hm ((hA_N' _ hle).mp hm).1
    · exact le_maxBelow (maxBelow_mem h0A) (le_trans (maxBelow_le A N) (by omega))
  -- Exact degree formula for maxBelow B N': from Q * B₁ = B_N * F_N!
  have hmaxB' : maxBelow B N' + (Q_poly A B n₀).natDegree =
      maxBelow B N + (F_poly A B n₀ N).natDegree := by
    have hB1_ne : B₁ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.eval_zero] at hB1_eval
      have := count_pos_of_mem h0B (Nat.zero_le N)
      omega
    have hQ_ne : Q_poly A B n₀ ≠ 0 := by
      intro h0
      have := Q_poly_coeff_zero hn₀ h0A h0B
      rw [h0, Polynomial.coeff_zero] at this; norm_num at this
    have hF_ne : F_poly A B n₀ N ≠ 0 := by
      intro h0
      have := hF_ord.2
      rw [h0, Polynomial.coeff_zero] at this; norm_num at this
    have hdeg_eq : (Q_poly A B n₀).natDegree + B₁.natDegree =
        (B_poly B N).natDegree + (F_poly A B n₀ N).natDegree := by
      rw [← Polynomial.natDegree_mul hQ_ne hB1_ne, ← Polynomial.natDegree_mul hB_ne hF_ne, hQB1_eq]
    have hdeg_BN : (B_poly B N).natDegree = maxBelow B N := by
      apply le_antisymm hB_deg
      exact Polynomial.le_natDegree_of_ne_zero (by rw [coeff_B_poly, if_pos ⟨maxBelow_le B N, maxBelow_mem h0B⟩]; norm_num)
    have hdeg_B1 : B₁.natDegree = maxBelow B N' := by
      have hmem_B1 : ∀ b, B₁.coeff b ≠ 0 ↔ y ≤ b ∧ b ≤ y + N / 2 ∧ b ∈ B := by
        intro b; rw [coeff_B1_poly]; split_ifs with h <;> simp [h]
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro n hn; by_contra hne
        have hb := (hmem_B1 n).mp hne
        have hle := le_maxBelow hb.2.2 (by omega : n ≤ N')
        omega
      · have hm := maxBelow_mem (S := B) (N := N') h0B
        have hle := maxBelow_le B N'
        have hy_le : y ≤ maxBelow B N' := le_maxBelow hy_mem (by omega)
        have hb1 := ((hB_N' _ hle).mp hm).resolve_left (by omega)
        exact Polynomial.le_natDegree_of_ne_zero ((hmem_B1 _).mpr hb1)
    rw [hdeg_BN, hdeg_B1] at hdeg_eq
    omega
  exact ⟨hy_bnd, hF_ord.1, hF_ord.2, hQB1_eq, hFB1_eq, hF_sq, hA_N', hB_N',
         hcountA', hcountB', hF_N'_eq, hΔ', hcross', hmaxA', ⟨hF_deg_lo, hF_deg_hi⟩, hmaxB'⟩

/-! ### Part 5: `K`-Fold Iteration (`F_N^(2^K) = Q^(2^K - 1) * F_K`) & Ruling Out `L ≤ 0` -/

/-- **One-step excess lower bound:** If `L = minExcess A B` and Step 3 applies at arbitrarily large
levels `N` with excess `L`, then `L ≥ 2 * d + 1 ≥ 1` (in particular `L ≥ 1` and `2C + 2L + 1 > 0`). -/
theorem minExcess_ge_one_of_doubling {A B : Set ℕ} (h : IsAlmostPerfect A B)
    (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (hr : ∀ n ≥ n₀, rep A B n = 1)
    {η : ℝ} (hη : 0 < η) {L : ℤ}
    (hL_ge : ∃ N₁ : ℕ, ∀ n ≥ N₁, L ≤ (count A n * count B n : ℤ) - n)
    (hL_ex : ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (count A N * count B N : ℤ) - N = L ∧
      ((|(maxBelow A N : ℝ) - (2 / 3 : ℝ) * N| < min (1 / 30 : ℝ) (η / 24) * N ∧
        |(maxBelow B N : ℝ) - (1 / 3 : ℝ) * N| < min (1 / 30 : ℝ) (η / 24) * N ∧
        (minAbove B N : ℝ) < (4 - η) * (maxBelow B N : ℝ)) ∨
       (|(maxBelow B N : ℝ) - (2 / 3 : ℝ) * N| < min (1 / 30 : ℝ) (η / 24) * N ∧
        |(maxBelow A N : ℝ) - (1 / 3 : ℝ) * N| < min (1 / 30 : ℝ) (η / 24) * N ∧
        (minAbove A N : ℝ) < (4 - η) * (maxBelow A N : ℝ)))) :
    1 ≤ L := by
  let C_const : ℕ := (L - 1 - ∑ k ∈ Finset.range n₀, ((rep A B k : ℤ) - 1)).toNat
  obtain ⟨N₁, hN₁⟩ := hL_ge
  obtain ⟨N₃A, hN₃A⟩ := step3_polynomial_doubling h h0A h0B hn₀ hr hη (Int.natAbs L) C_const
  obtain ⟨N₃B, hN₃B⟩ := step3_polynomial_doubling h.symm h0B h0A hn₀
    (fun n hn => by rw [rep_comm]; exact hr n hn) hη (Int.natAbs L) C_const
  obtain ⟨N, hN, hΔ, hcases⟩ := hL_ex (max (max N₁ n₀) (max N₃A N₃B))
  have hcross_eq : (crossing A B N : ℤ) = L - 1 - ∑ k ∈ Finset.range n₀, ((rep A B k : ℤ) - 1) := by
    rw [crossing_eq_excess_sub hr (by omega), hΔ]
  have hcross_le : crossing A B N ≤ C_const := by dsimp [C_const]; omega
  have hΔ_abs : |(count A N * count B N : ℤ) - N| ≤ (Int.natAbs L : ℤ) := by
    rw [hΔ, Int.abs_eq_natAbs]
  rcases hcases with ⟨ha, hb, hy⟩ | ⟨hb, ha, hy⟩
  · have h3 := hN₃A N (by omega) hΔ_abs hcross_le ha hb hy
    have hN'_ge : N₁ ≤ 2 * minAbove B N - 1 := by
      have := h3.1.1; omega
    have hge := hN₁ (2 * minAbove B N - 1) hN'_ge
    have hΔ' := h3.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hΔ] at hΔ'
    omega
  · have hΔ_BA : |(count B N * count A N : ℤ) - N| ≤ (Int.natAbs L : ℤ) := by
      simpa [mul_comm] using hΔ_abs
    have hcross_BA : crossing B A N ≤ C_const := by rwa [crossing_comm]
    have h3 := hN₃B N (by omega) hΔ_BA hcross_BA hb ha hy
    have hN'_ge : N₁ ≤ 2 * minAbove A N - 1 := by
      have := h3.1.1; omega
    have hge := hN₁ (2 * minAbove A N - 1) hN'_ge
    have hΔ' := h3.2.2.2.2.2.2.2.2.2.2.2.1
    have hΔ_swap : (count B N * count A N : ℤ) - N = L := by simpa [mul_comm] using hΔ
    rw [hΔ_swap] at hΔ'
    have hge_swap : L ≤ (count B (2 * minAbove A N - 1) * count A (2 * minAbove A N - 1) : ℤ) -
        (2 * minAbove A N - 1 : ℕ) := by simpa [mul_comm] using hge
    omega

lemma Q_poly_comm (A B : Set ℕ) (n₀ : ℕ) : Q_poly B A n₀ = Q_poly A B n₀ := by
  unfold Q_poly P_poly
  congr 2
  exact Finset.sum_congr rfl fun n _ => by rw [rep_comm]

lemma F_poly_comm (A B : Set ℕ) (n₀ N : ℕ) : F_poly B A n₀ N = F_poly A B n₀ N := by
  unfold F_poly A_poly B_poly
  rw [Q_poly_comm]
  ring

set_option maxHeartbeats 800000 in
/-- **`K`-Fold Polynomial Doubling Iteration (`iterated_polynomial_doubling`):**
Assume `L = minExcess A B ≥ 1` and `C ≥ 0`. Fix `K ≥ 1`. Then for every sufficiently large
Type B-double level `N` with `excess = L`, `crossing = C`, and endpoint errors `< ε_K`,
iterating Step 3 `K` times (alternating `(A, B)` and `(B, A)`) produces `F_K ∈ ℤ[X]` such that:
1. `(F_poly A B n₀ N) ^ (2 ^ K) = (Q_poly A B n₀) ^ (2 ^ K - 1) * F_K`,
2. `∀ θ : ℝ, ‖aeval (exp (I * θ)) F_K‖ ≤ (2 * C + 2 * L + 1 : ℝ) * (2 ^ K : ℝ)`. -/
theorem iterated_polynomial_doubling {A B : Set ℕ} (h : IsAlmostPerfect A B)
    (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (hr : ∀ n ≥ n₀, rep A B n = 1)
    {κ : ℝ} (hκ_gt : 1 < κ) (hκ_lt : κ < 8 / 5)
    {N_κ : ℕ} (hκ : ∀ n ≥ N_κ, ((count A n * count B n : ℕ) : ℝ) ≤ κ * n)
    {L : ℤ} (hL_min : minExcess A B = L) (hL1 : 1 ≤ L) (C : ℕ) (K : ℕ) :
    ∃ ε_K : ℝ, 0 < ε_K ∧ ∃ N_K : ℕ, ∀ N ≥ N_K,
      (count A N * count B N : ℤ) - N = L →
      crossing A B N = C →
      |(maxBelow A N : ℝ) - (2 / 3 : ℝ) * N| < ε_K * N →
      |(maxBelow B N : ℝ) - (1 / 3 : ℝ) * N| < ε_K * N →
      ∃ FK : ℤ[X],
        (F_poly A B n₀ N) ^ (2 ^ K) = (Q_poly A B n₀) ^ (2 ^ K - 1) * FK ∧
        (∀ θ : ℝ, ‖Polynomial.aeval (Complex.exp (Complex.I * θ)) FK‖ ≤
          ((2 * (C : ℤ) + 2 * L + 1 : ℤ) : ℝ) * ((2 ^ K : ℕ) : ℝ)) := by
  obtain ⟨L', ⟨N_lb, hN_lb⟩, _, hL'_eq⟩ := exists_minExcess_spec h
  have hLL' : L' = L := hL'_eq.symm.trans hL_min
  rw [hLL'] at hN_lb
  have hlb_AB : ∀ n ≥ N_lb, (1 : ℤ) ≤ (count A n * count B n : ℤ) - n :=
    fun n hn => le_trans hL1 (hN_lb n hn)
  -- Prove general K-step induction alternating (X, Y) ∈ {(A, B), (B, A)}
  suffices hgen : ∀ (k : ℕ) (Δ_max : ℕ), 1 ≤ Δ_max → ∀ (C_max : ℕ),
      ∃ ε_k : ℝ, 0 < ε_k ∧ ∃ N_k : ℕ,
      ∀ (X Y : Set ℕ),
        ((X = A ∧ Y = B) ∨ (X = B ∧ Y = A)) →
        ∀ N ≥ N_k,
          1 ≤ (count X N * count Y N : ℤ) - N →
          (count X N * count Y N : ℤ) - N ≤ Δ_max →
          crossing X Y N ≤ C_max →
          |(maxBelow X N : ℝ) - (2 / 3 : ℝ) * N| < ε_k * N →
          |(maxBelow Y N : ℝ) - (1 / 3 : ℝ) * N| < ε_k * N →
          ∃ N_end ≥ N,
            (F_poly X Y n₀ N) ^ (2 ^ k) = (Q_poly X Y n₀) ^ (2 ^ k - 1) * F_poly X Y n₀ N_end ∧
            crossing X Y N_end ≤ C_max + (2 ^ k - 1) * (Δ_max - 1) by
    have hL1_nat : 1 ≤ L.toNat := by omega
    obtain ⟨ε_K, hε_K, N_K, hK⟩ := hgen K L.toNat hL1_nat C
    refine ⟨ε_K, hε_K, max N_K n₀, fun N hN hΔ hcross ha hb => ?_⟩
    have hL_eq : (L.toNat : ℤ) = L := Int.toNat_of_nonneg (by omega)
    obtain ⟨N_end, hN_end_ge, hpow, hcross_end⟩ := hK A B (Or.inl ⟨rfl, rfl⟩) N
      (le_trans (le_max_left _ _) hN) (by omega) (by omega) (le_of_eq hcross) ha hb
    refine ⟨F_poly A B n₀ N_end, hpow, fun θ => ?_⟩
    have hnorm := norm_aeval_F_poly_le hr (by omega : n₀ ≤ N_end) θ
    have hc_r : (crossing A B N_end : ℝ) ≤ (C : ℝ) + ((2 ^ K - 1 : ℕ) : ℝ) * ((L.toNat - 1 : ℕ) : ℝ) := by
      exact_mod_cast hcross_end
    have h2K_ge1 : 1 ≤ 2 ^ K := Nat.one_le_pow K 2 (by omega)
    have hc_simp : (C : ℝ) + ((2 ^ K - 1 : ℕ) : ℝ) * ((L.toNat - 1 : ℕ) : ℝ) ≤
        (C : ℝ) + ((2 ^ K : ℕ) : ℝ) * ((L : ℝ) - 1) := by
      rw [Nat.cast_sub h2K_ge1, Nat.cast_sub hL1_nat, Nat.cast_one]
      have hLr : (L.toNat : ℝ) = (L : ℝ) := by exact_mod_cast hL_eq
      rw [hLr]
      have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      nlinarith only [hLge1]
    have h1le2K : (1 : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast h2K_ge1
    have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    push_cast at hc_simp h1le2K ⊢
    nlinarith only [hnorm, hc_r, hc_simp, h1le2K, hLge1, Nat.cast_nonneg (α := ℝ) C]
  -- Induction on k
  intro k
  induction k with
  | zero =>
    intro Δ_max _ C_max
    refine ⟨1 / 10, by norm_num, n₀, fun X Y _ N hN _ _ hcross _ _ => ?_⟩
    refine ⟨N, le_refl N, by simp, by simpa using hcross⟩
  | succ k ih =>
    intro Δ_max hΔ1 C_max
    let Δ_next : ℕ := 2 * Δ_max - 1
    let C_next : ℕ := C_max + (Δ_max - 1)
    have hΔ_next1 : 1 ≤ Δ_next := by dsimp [Δ_next]; omega
    obtain ⟨ε_next, hε_next, N_next, hnext⟩ := ih Δ_next hΔ_next1 C_next
    obtain ⟨δA, _, ηA, hηA, NcA, hcoarseA⟩ := coarse_endpoint_bounds h h0A h0B hn₀ hr hκ_gt hκ_lt hκ Δ_max C_max
    obtain ⟨δB, _, ηB, hηB, NcB, hcoarseB⟩ := coarse_endpoint_bounds h.symm h0B h0A hn₀
      (fun n hn => by rw [rep_comm]; exact hr n hn) hκ_gt hκ_lt
      (fun n hn => by simpa [mul_comm] using hκ n hn) Δ_max C_max
    let η := min ηA ηB
    have hη_pos : 0 < η := lt_min hηA hηB
    obtain ⟨N3A, hstep3A⟩ := step3_polynomial_doubling h h0A h0B hn₀ hr hη_pos Δ_max C_max
    obtain ⟨N3B, hstep3B⟩ := step3_polynomial_doubling h.symm h0B h0A hn₀
      (fun n hn => by rw [rep_comm]; exact hr n hn) hη_pos Δ_max C_max
    let ε_cur := min (min (1 / 30 : ℝ) (η / 24)) (ε_next / 2)
    have hε_cur_pos : 0 < ε_cur := lt_min (lt_min (by norm_num) (by linarith)) (by linarith)
    obtain ⟨M_cnt, hM_cnt⟩ := exists_nat_gt (100 * ((C_max + 2 : ℕ) : ℝ) / ε_next + 10)
    obtain ⟨NA, hNA⟩ := (tendsto_atTop_atTop.mp (count_tendsto_atTop h.A_inf)) M_cnt
    obtain ⟨NB, hNB⟩ := (tendsto_atTop_atTop.mp (count_tendsto_atTop h.B_inf)) M_cnt
    let N_cur := max (max (max NcA NcB) (max N3A N3B))
      (max (max (max N_next N_lb) (max NA NB)) (max (10 * (n₀ + Δ_max + C_max + 20))
        (Nat.ceil (100 * ((n₀ + Δ_max + C_max + 10 : ℕ) : ℝ) / ε_next) + 20)))
    refine ⟨ε_cur, hε_cur_pos, N_cur, fun X Y hXY N hN hΔ_lo hΔ_hi hcross ha hb => ?_⟩
    have hN_NcA : NcA ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hN
    have hN_NcB : NcB ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hN
    have hN_N3A : N3A ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hN
    have hN_N3B : N3B ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hN
    have hN_next : N_next ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hN
    have hN_lb_ge : N_lb ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hN
    have hN_NA : NA ≤ N := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hN
    have hN_NB : NB ≤ N := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hN
    have hN_big : 10 * (n₀ + Δ_max + C_max + 20) ≤ N :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
    have hN_eps : 100 * ((n₀ + Δ_max + C_max + 10 : ℕ) : ℝ) / ε_next ≤ (N : ℝ) := by
      have h1 : Nat.ceil (100 * ((n₀ + Δ_max + C_max + 10 : ℕ) : ℝ) / ε_next) ≤ N := by
        have := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
        omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hΔ_abs : |(count X N * count Y N : ℤ) - N| ≤ Δ_max := by rw [abs_le]; omega
    have hε_le : ε_cur ≤ min (1 / 30 : ℝ) (η / 24) := min_le_left _ _
    have hε_half : ε_cur ≤ ε_next / 2 := min_le_right _ _
    have ha' : |(maxBelow X N : ℝ) - (2 / 3 : ℝ) * N| < min (1 / 30 : ℝ) (η / 24) * N :=
      lt_of_lt_of_le ha (mul_le_mul_of_nonneg_right hε_le (Nat.cast_nonneg N))
    have hb' : |(maxBelow Y N : ℝ) - (1 / 3 : ℝ) * N| < min (1 / 30 : ℝ) (η / 24) * N :=
      lt_of_lt_of_le hb (mul_le_mul_of_nonneg_right hε_le (Nat.cast_nonneg N))
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hb_half : maxBelow Y N ≤ N / 2 := by
      have h1 : (maxBelow Y N : ℝ) < (1 / 3 + 1 / 30) * (N : ℝ) := by
        have := (abs_lt.mp hb').2; have : min (1 / 30 : ℝ) (η / 24) ≤ 1 / 30 := min_le_left _ _
        nlinarith
      have h2 : 2 * maxBelow Y N ≤ N := by
        have : (2 * maxBelow Y N : ℝ) < (N : ℝ) := by push_cast; linarith
        exact le_of_lt (by exact_mod_cast this)
      omega
    -- Apply step3_polynomial_doubling to (X, Y)
    have hstep3 : let y := minAbove Y N
        let d := y - (N + 1)
        let N' := 2 * y - 1
        let B₁ := B1_poly Y y (N / 2)
        let F₁ := Q_poly X Y n₀ - (1 - Polynomial.X) * A_poly X N * (B_poly Y N + B₁)
        (N + 1 ≤ y ∧ y ≤ N + 1 + crossing X Y N) ∧
        (F_poly X Y n₀ N) ^ 2 = Q_poly X Y n₀ * F₁ ∧
        F_poly X Y n₀ N' = F₁ ∧
        (count X N' * count Y N' : ℤ) - N' = 2 * ((count X N * count Y N : ℤ) - N) - 1 - 2 * d ∧
        (crossing X Y N' : ℤ) = (crossing X Y N : ℤ) + (((count X N * count Y N : ℤ) - N) - 1) - 2 * d ∧
        maxBelow X N' = maxBelow X N ∧
        (y ≤ (F_poly X Y n₀ N).natDegree ∧ (F_poly X Y n₀ N).natDegree ≤ maxBelow X N + maxBelow Y N + 1) ∧
        maxBelow Y N' + (Q_poly X Y n₀).natDegree = maxBelow Y N + (F_poly X Y n₀ N).natDegree := by
      rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hc := (hcoarseA N hN_NcA hΔ_abs hcross).2.2.1 hb_half
        have hy_lt : (minAbove Y N : ℝ) < (4 - η) * (maxBelow Y N : ℝ) := by
          have hη_le : η ≤ ηA := min_le_left _ _
          have hnn : (0 : ℝ) ≤ (maxBelow Y N : ℝ) := Nat.cast_nonneg _
          nlinarith only [hc.2.2, hη_le, hnn]
        have hs := hstep3A N hN_N3A hΔ_abs hcross ha' hb' hy_lt
        exact ⟨hs.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1,
               hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
               hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      · have hc := (hcoarseB N hN_NcB hΔ_abs hcross).2.2.1 hb_half
        have hy_lt : (minAbove Y N : ℝ) < (4 - η) * (maxBelow Y N : ℝ) := by
          have hη_le : η ≤ ηB := min_le_right _ _
          have hnn : (0 : ℝ) ≤ (maxBelow Y N : ℝ) := Nat.cast_nonneg _
          nlinarith only [hc.2.2, hη_le, hnn]
        have hs := hstep3B N hN_N3B hΔ_abs hcross ha' hb' hy_lt
        exact ⟨hs.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1,
               hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
               hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    clear hcoarseA hcoarseB hstep3A hstep3B
    rcases hstep3 with ⟨hy_bnd, hF_sq, hFN'_eq, hΔ', hcross', hmaxX', hFdeg, hmaxY'⟩
    set y := minAbove Y N
    set d := y - (N + 1)
    set N' := 2 * y - 1
    have hN'_gt : 2 * N + 1 ≤ N' := by dsimp [N']; omega
    have hN'_hi : N' ≤ 2 * N + 1 + 2 * C_max := by dsimp [N']; omega
    have hN'_ge_next : N_next ≤ N' := by omega
    have hN'_ge_lb : N_lb ≤ N' := by omega
    -- Verify hypotheses for ih at (Y, X) and N'
    have hYX : (Y = A ∧ X = B) ∨ (Y = B ∧ X = A) := by
      rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    have hΔ'_lo : (1 : ℤ) ≤ (count Y N' * count X N' : ℤ) - N' := by
      rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [mul_comm] using hlb_AB N' hN'_ge_lb
      · exact hlb_AB N' hN'_ge_lb
    have hΔ'_hi : (count Y N' * count X N' : ℤ) - N' ≤ Δ_next := by
      have hcomm : (count Y N' * count X N' : ℤ) - N' = (count X N' * count Y N' : ℤ) - N' := by ring
      rw [hcomm, hΔ']
      dsimp [Δ_next]; omega
    have hcross'_le : crossing Y X N' ≤ C_next := by
      rw [crossing_comm]
      dsimp [C_next]; omega
    -- Check endpoint errors at N' (BOTH are < ε_next * N'!)
    have hsum_ab : maxBelow X N + maxBelow Y N ≤ N + C_max * (count X N + count Y N) + n₀ := by
      rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (sum_maxBelow_bounds h0A h0B hr (by omega) hcross).2
      · exact (sum_maxBelow_bounds h0B h0A (fun n hn => by rw [rep_comm]; exact hr n hn) (by omega) hcross).2
    have hC_AB_small : (C_max : ℝ) * ((count X N : ℝ) + (count Y N : ℝ)) ≤ (ε_next / 20) * (N : ℝ) := by
      have hA_big : M_cnt ≤ count A N := hNA N hN_NA
      have hB_big : M_cnt ≤ count B N := hNB N hN_NB
      have hX_big : (M_cnt : ℝ) ≤ (count X N : ℝ) := by
        rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact_mod_cast (by assumption)
      have hY_big : (M_cnt : ℝ) ≤ (count Y N : ℝ) := by
        rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact_mod_cast (by assumption)
      have hXY_hi : (count X N : ℝ) * (count Y N : ℝ) ≤ (N : ℝ) + Δ_max := by
        have : ((count X N * count Y N : ℕ) : ℝ) - (N : ℝ) ≤ (Δ_max : ℝ) := by exact_mod_cast hΔ_hi
        push_cast at this; linarith
      have hM_bound : 100 * ((C_max + 2 : ℕ) : ℝ) ≤ ε_next * (M_cnt : ℝ) := by
        have h1 : 100 * ((C_max + 2 : ℕ) : ℝ) / ε_next < (M_cnt : ℝ) := by linarith
        linarith [(div_lt_iff₀ hε_next).mp h1]
      have hΔN : (Δ_max : ℝ) ≤ (N : ℝ) / 10 := by
        have : 10 * Δ_max ≤ N := by omega
        have : 10 * (Δ_max : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
        linarith
      have hC_le : (C_max : ℝ) ≤ ((C_max + 2 : ℕ) : ℝ) := by push_cast; linarith
      have h100Y : 100 * (C_max : ℝ) ≤ ε_next * (count Y N : ℝ) := by
        nlinarith only [hM_bound, hY_big, hC_le, hε_next]
      have h100X : 100 * (C_max : ℝ) ≤ ε_next * (count X N : ℝ) := by
        nlinarith only [hM_bound, hX_big, hC_le, hε_next]
      have h1 : 100 * (C_max : ℝ) * (count X N : ℝ) ≤ ε_next * ((N : ℝ) + Δ_max) := by
        nlinarith only [h100Y, hXY_hi, hε_next, Nat.cast_nonneg (α := ℝ) (count X N)]
      have h2 : 100 * (C_max : ℝ) * (count Y N : ℝ) ≤ ε_next * ((N : ℝ) + Δ_max) := by
        nlinarith only [h100X, hXY_hi, hε_next, Nat.cast_nonneg (α := ℝ) (count Y N)]
      nlinarith only [h1, h2, hΔN, hε_next]
    have hconst_sm : ((n₀ + Δ_max + C_max + 10 : ℕ) : ℝ) ≤ (ε_next / 100) * (N : ℝ) := by
      have := (div_le_iff₀ hε_next).mp hN_eps
      linarith
    have hN'_r_lo : 2 * (N : ℝ) + 1 ≤ (N' : ℝ) := by exact_mod_cast hN'_gt
    have hN'_r_hi : (N' : ℝ) ≤ 2 * (N : ℝ) + 1 + 2 * (C_max : ℝ) := by exact_mod_cast hN'_hi
    have hX'_est : |(maxBelow X N' : ℝ) - (1 / 3 : ℝ) * (N' : ℝ)| < ε_next * (N' : ℝ) := by
      rw [hmaxX', abs_lt]
      have ha1 := (abs_lt.mp ha).1
      have ha2 := (abs_lt.mp ha).2
      have hCr : (C_max : ℝ) ≤ ((n₀ + Δ_max + C_max + 10 : ℕ) : ℝ) := by push_cast; linarith
      have h1r : (1 : ℝ) ≤ ((n₀ + Δ_max + C_max + 10 : ℕ) : ℝ) := by push_cast; linarith
      constructor <;> nlinarith only [ha1, ha2, hε_half, hN'_r_lo, hN'_r_hi, hconst_sm, hCr, h1r, hε_next, hN_pos]
    have hY'_est : |(maxBelow Y N' : ℝ) - (2 / 3 : ℝ) * (N' : ℝ)| < ε_next * (N' : ℝ) := by
      rw [abs_lt]
      have hb1 := (abs_lt.mp hb).1
      have hb2 := (abs_lt.mp hb).2
      have hQdeg : (Q_poly X Y n₀).natDegree ≤ n₀ := Q_poly_natDegree_le X Y n₀
      have hY'_lo : (maxBelow Y N : ℝ) + (N : ℝ) - (n₀ : ℝ) ≤ (maxBelow Y N' : ℝ) := by
        have hnat : maxBelow Y N + N ≤ maxBelow Y N' + n₀ := by omega
        have hr' : (maxBelow Y N : ℝ) + (N : ℝ) ≤ (maxBelow Y N' : ℝ) + (n₀ : ℝ) := by exact_mod_cast hnat
        linarith
      have hY'_hi : (maxBelow Y N' : ℝ) ≤ (maxBelow Y N : ℝ) + (N : ℝ) +
          (C_max : ℝ) * ((count X N : ℝ) + (count Y N : ℝ)) + (n₀ : ℝ) + 1 := by
        have hnat : maxBelow Y N' ≤ maxBelow Y N + (N + C_max * (count X N + count Y N) + n₀ + 1) := by omega
        have hr' : (maxBelow Y N' : ℝ) ≤ (maxBelow Y N : ℝ) + ((N + C_max * (count X N + count Y N) + n₀ + 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hr'; linarith
      have hCr : (C_max : ℝ) ≤ ((n₀ + Δ_max + C_max + 10 : ℕ) : ℝ) := by push_cast; linarith
      have hn0r : (n₀ : ℝ) ≤ ((n₀ + Δ_max + C_max + 10 : ℕ) : ℝ) := by push_cast; linarith
      have h1r : (1 : ℝ) ≤ ((n₀ + Δ_max + C_max + 10 : ℕ) : ℝ) := by push_cast; linarith
      constructor <;> nlinarith only [hb1, hb2, hε_half, hN'_r_lo, hN'_r_hi, hY'_lo, hY'_hi,
        hC_AB_small, hconst_sm, hCr, hn0r, h1r, hε_next, hN_pos]
    -- Apply induction hypothesis to (Y, X) at N'!
    obtain ⟨N_end, hN_end_ge, hpow_next, hcross_end⟩ :=
      hnext Y X hYX N' hN'_ge_next hΔ'_lo hΔ'_hi hcross'_le hY'_est hX'_est
    rw [F_poly_comm X Y n₀ N', Q_poly_comm X Y n₀, F_poly_comm X Y n₀ N_end] at hpow_next
    rw [crossing_comm Y X N_end] at hcross_end
    refine ⟨N_end, by omega, ?_, ?_⟩
    · -- Combine F_N^2 = Q * F_{N'} with F_{N'}^{2^k} = Q^{2^k - 1} * F_{N_end}!
      rw [← hFN'_eq] at hF_sq
      have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      calc (F_poly X Y n₀ N) ^ (2 ^ (k + 1))
          = ((F_poly X Y n₀ N) ^ 2) ^ (2 ^ k) := by rw [← pow_mul, mul_comm 2 (2 ^ k), ← pow_succ]
        _ = (Q_poly X Y n₀ * F_poly X Y n₀ N') ^ (2 ^ k) := by rw [hF_sq]
        _ = (Q_poly X Y n₀) ^ (2 ^ k) * (F_poly X Y n₀ N') ^ (2 ^ k) := mul_pow _ _ _
        _ = (Q_poly X Y n₀) ^ (2 ^ k) * ((Q_poly X Y n₀) ^ (2 ^ k - 1) * F_poly X Y n₀ N_end) := by
            rw [hpow_next]
        _ = (Q_poly X Y n₀) ^ (2 ^ k + (2 ^ k - 1)) * F_poly X Y n₀ N_end := by
            rw [← mul_assoc, ← pow_add]
        _ = (Q_poly X Y n₀) ^ (2 ^ (k + 1) - 1) * F_poly X Y n₀ N_end := by
            congr 2; rw [pow_succ]; omega
    · -- Exact crossing bound: C_next + (2^k - 1)*(Δ_next - 1) = C_max + (2^(k+1) - 1)*(Δ_max - 1)
      have hident : C_next + (2 ^ k - 1) * (Δ_next - 1) = C_max + (2 ^ (k + 1) - 1) * (Δ_max - 1) := by
        dsimp [C_next, Δ_next]
        have h2k_ge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        have h1 : 2 * Δ_max - 1 - 1 = 2 * (Δ_max - 1) := by omega
        rw [h1, pow_succ]
        zify [h2k_ge, hΔ1, show 1 ≤ 2 ^ k * 2 by omega]
        ring
      omega

end

end AdditiveComplementsGap
