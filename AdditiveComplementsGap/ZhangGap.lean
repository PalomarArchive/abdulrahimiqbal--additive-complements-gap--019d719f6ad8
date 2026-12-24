module

public import AdditiveComplementsGap.Basic

/-!
# Zhang's Gap Propagation, Quantitative Relations, and Coarse Endpoint Localization

This module formalizes:
1. Finite discrete convolution `conv u v n = ∑_{j ≤ n} u(j) v(n - j)` on `ℕ → ℤ`.
2. Difference uniqueness (`lem_differences`, Zhang Lemma 2.2).
3. Gap propagation (`zhang_gap_propagation`, Zhang Lemma 4.1): consecutive elements
   `x < y` of `B` with `x ≥ 2 n₀` and `y ≥ 3 x + n₀` force
   `A ∩ [y - x + n₀, y + x + n₀ - 1] = ∅`.
4. Quantitative counting relations (`zhang_relations`, Zhang Lemma 4.2):
   `|B(y + t) - B(x) - B(t)| ≤ C_zh` and `|B(x) A(y + t) - y| ≤ C_zh` for `0 ≤ t ≤ x`.
5. Elementary endpoint sum bound `N ≤ a_N + b_N ≤ N + C' (A(N) + B(N)) + n₀` and
   coarse localization (`coarse_endpoint_bounds`): under `Λ < 8/5`, for all large `N`
   with bounded excess and crossing count, up to swapping `A` and `B`,
   `b_N / N ∈ (1/4 + δ₀, 3/8 - δ₀)`, `a_N + b_N = N + o(N)`, and
   `minAbove B N < (4 - η) b_N`.
-/

@[expose] public section

open scoped BigOperators
open Filter Set

namespace AdditiveComplementsGap

noncomputable section

/-! ### Finite Convolution on `ℕ → ℤ` -/

def conv (u v : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), u j * v (n - j)

lemma conv_comm (u v : ℕ → ℤ) (n : ℕ) : conv u v n = conv v u n := by
  unfold conv
  refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
  · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
  · intro j₁ h₁ j₂ h₂ h
    have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega
  · intro k hk
    have := Finset.mem_range.mp hk
    exact ⟨n - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    have := Finset.mem_range.mp hj
    have : n - (n - j) = j := by omega
    rw [this, mul_comm]

lemma conv_comm_fun (u v : ℕ → ℤ) : conv u v = conv v u :=
  funext (conv_comm u v)

lemma conv_assoc (u v w : ℕ → ℤ) (n : ℕ) :
    conv (conv u v) w n = conv u (conv v w) n := by
  unfold conv
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨i, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ h
    simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
    have hfst : j₁ = j₂ := congrArg Sigma.fst h
    subst hfst
    have hsnd : i₁ - j₁ = i₂ - j₁ := by
      simpa using (Sigma.mk.inj h).2
    have hi1 : j₁ ≤ i₁ := Nat.lt_succ_iff.mp h₁.2
    have hi2 : j₁ ≤ i₂ := Nat.lt_succ_iff.mp h₂.2
    exact Sigma.ext (show i₁ = i₂ by omega) (heq_of_eq rfl)
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    refine ⟨⟨a + b, a⟩, ?_, ?_⟩
    · dsimp only; exact ⟨by omega, by omega⟩
    · exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
  · intro ⟨i, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    dsimp only at hp ⊢
    congr 1; congr 1; congr 1; omega

lemma conv_add_right (u v w : ℕ → ℤ) (n : ℕ) :
    conv u (fun k => v k + w k) n = conv u v n + conv u w n := by
  unfold conv
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma conv_sub_right (u v w : ℕ → ℤ) (n : ℕ) :
    conv u (fun k => v k - w k) n = conv u v n - conv u w n := by
  unfold conv
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma conv_sub_left (u v w : ℕ → ℤ) (n : ℕ) :
    conv (fun k => u k - v k) w n = conv u w n - conv v w n := by
  rw [conv_comm, conv_sub_right, conv_comm u w, conv_comm v w]

lemma conv_congr_le {u₁ u₂ v₁ v₂ : ℕ → ℤ} {n : ℕ}
    (hu : ∀ k ≤ n, u₁ k = u₂ k) (hv : ∀ k ≤ n, v₁ k = v₂ k) :
    conv u₁ v₁ n = conv u₂ v₂ n := by
  unfold conv
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hu j hjle, hv (n - j) (by omega)]

/-- Indicator function `ℕ → ℤ` of a set `S ⊆ ℕ`. -/
def indZ (S : Set ℕ) (n : ℕ) : ℤ :=
  letI := Classical.decPred (· ∈ S)
  if n ∈ S then 1 else 0

lemma conv_indZ_eq_rep (A B : Set ℕ) (n : ℕ) :
    conv (indZ A) (indZ B) n = (rep A B n : ℤ) := by
  classical
  unfold conv indZ rep
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.filter_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp_all

lemma conv_indZ_one (A : Set ℕ) (n : ℕ) :
    conv (indZ A) (fun _ => 1) n = (count A n : ℤ) := by
  classical
  unfold conv indZ count
  simp only [mul_one]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
  rfl

/-! ### Max below / Min above helpers -/

def maxBelow (S : Set ℕ) (N : ℕ) : ℕ :=
  letI := Classical.decPred (· ∈ S)
  ((Finset.range (N + 1)).filter (· ∈ S)).sup id

open Classical in
def minAbove (S : Set ℕ) (N : ℕ) : ℕ :=
  if h : ∃ s ∈ S, N < s then Nat.find h else N + 1

lemma maxBelow_le (S : Set ℕ) (N : ℕ) : maxBelow S N ≤ N := by
  classical
  unfold maxBelow
  rw [Finset.sup_le_iff]
  intro x hx
  have := (Finset.mem_filter.mp hx).1
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp this)

lemma le_maxBelow {S : Set ℕ} {N s : ℕ} (hs : s ∈ S) (hsN : s ≤ N) :
    s ≤ maxBelow S N := by
  classical
  unfold maxBelow
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs⟩)

lemma maxBelow_mem {S : Set ℕ} {N : ℕ} (h0 : 0 ∈ S) : maxBelow S N ∈ S := by
  classical
  set F := (Finset.range (N + 1)).filter (· ∈ S)
  have hne : F.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0⟩⟩
  obtain ⟨m, hmF, hmmax⟩ := Finset.exists_max_image F id hne
  have hsup : F.sup id = m := le_antisymm
    (Finset.sup_le fun x hx => hmmax x hx)
    (Finset.le_sup (f := id) hmF)
  simpa [maxBelow, F, hsup] using (Finset.mem_filter.mp hmF).2

lemma count_maxBelow_eq {S : Set ℕ} {N : ℕ} (h0 : 0 ∈ S) :
    count S (maxBelow S N) = count S N := by
  apply le_antisymm (count_mono S (maxBelow_le S N))
  classical
  unfold count
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
  exact ⟨Nat.lt_succ_iff.mpr (le_maxBelow hx.2 (Nat.lt_succ_iff.mp hx.1)), hx.2⟩

open Classical in
lemma minAbove_spec {S : Set ℕ} (hinf : S.Infinite) (N : ℕ) :
    minAbove S N ∈ S ∧ N < minAbove S N ∧ ∀ s ∈ S, N < s → minAbove S N ≤ s := by
  have hex : ∃ s ∈ S, N < s := by
    obtain ⟨s, hs, hgt⟩ := hinf.exists_gt N
    exact ⟨s, hs, hgt⟩
  unfold minAbove
  simp only [hex, ↓reduceDIte]
  obtain ⟨hm, hlt⟩ := Nat.find_spec hex
  exact ⟨hm, hlt, fun s hs hgt => Nat.find_min' hex ⟨hs, hgt⟩⟩

lemma consecutive_maxBelow_minAbove {S : Set ℕ} (h0 : 0 ∈ S) (hinf : S.Infinite) (N : ℕ) :
    maxBelow S N < minAbove S N ∧
    ∀ s ∈ S, maxBelow S N < s → minAbove S N ≤ s := by
  obtain ⟨_, hlt, hmin⟩ := minAbove_spec hinf N
  have hle := maxBelow_le S N
  refine ⟨by omega, fun s hs hgt => ?_⟩
  have hNlt : N < s := by
    by_contra hleN; push_neg at hleN
    have := le_maxBelow hs hleN
    omega
  exact hmin s hs hNlt

/-! ### Zhang Lemma 2.2: Eventual Uniqueness of Differences -/

lemma lem_differences {A B : Set ℕ} {n₀ : ℕ} (hr : ∀ n ≥ n₀, rep A B n = 1)
    {a₁ a₂ b₁ b₂ : ℕ} (ha₁ : a₁ ∈ A) (hb₁ : b₁ ∈ B) (ha₂ : a₂ ∈ A) (hb₂ : b₂ ∈ B)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) (hdiff : (b₁ : ℤ) - a₁ = (b₂ : ℤ) - a₂) :
    a₁ < n₀ ∧ a₂ < n₀ ∧ b₁ < n₀ ∧ b₂ < n₀ := by
  have hsum : a₁ + b₂ = a₂ + b₁ := by omega
  have hlt : a₁ + b₂ < n₀ := by
    by_contra hge; push_neg at hge
    have h1 := hr (a₁ + b₂) hge
    have hle := (rep_le_one_iff A B (a₁ + b₂)).mp (le_of_eq h1)
    obtain ⟨h1a, h1b⟩ := hle a₁ ha₁ b₂ hb₂ a₂ ha₂ b₁ hb₁ rfl hsum.symm
    exact hne (Prod.ext h1a h1b.symm)
  omega

/-! ### Zhang Lemma 4.1: Gap Propagation -/

/-- **Zhang Lemma 4.1 (`lem:gap-propagation`):**
If `r_{A, B}(n) = 1` for `n ≥ n₀` (`n₀ ≥ 1`) and `x < y` are consecutive elements of `A`
with `x ≥ 2 n₀` and `y ≥ 3 x + n₀`, then `B ∩ [y - x + n₀, y + x + n₀ - 1] = ∅`. -/
theorem zhang_gap_propagation {A B : Set ℕ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hr : ∀ n ≥ n₀, rep A B n = 1)
    {x y : ℕ} (hxA : x ∈ A) (hyA : y ∈ A)
    (hconsec : ∀ a ∈ A, x < a → y ≤ a)
    (hx_ge : 2 * n₀ ≤ x) (hy_ge : 3 * x + n₀ ≤ y) :
    ∀ b ∈ B, ¬ (y - x + n₀ ≤ b ∧ b ≤ y + x + n₀ - 1) := by
  classical
  let f : ℕ → ℤ := fun n => if n ≤ x ∧ n ∈ A then 1 else 0
  let ftilde : ℕ → ℤ := fun n => if n ≤ x then f (x - n) else 0
  let g : ℕ → ℤ := indZ B
  let h : ℕ → ℤ := fun _ => 1
  let δ : ℕ → ℤ := fun n => (rep A B n : ℤ) - 1
  let D : ℕ → ℤ := fun n => 1 - conv ftilde g n
  -- Key property 1: (f * g)(n) = h(n) + δ(n) for all n < y
  have hfg : ∀ n < y, conv f g n = 1 + δ n := by
    intro n hn
    have hcongr : conv f g n = conv (indZ A) g n := by
      refine conv_congr_le (fun k hk => ?_) (fun _ _ => rfl)
      by_cases hkx : k ≤ x
      · simp [f, indZ, hkx]
      · push_neg at hkx
        have hkA : k ∉ A := fun hm => by have := hconsec k hm hkx; omega
        simp [f, indZ, hkA]
    rw [hcongr, conv_indZ_eq_rep]
    dsimp [δ]; ring
  -- Key property 2: (f * D)(n) = ((f - ftilde) * h)(n) - (ftilde * δ)(n) for all n < y
  have hfD : ∀ n < y, conv f D n = conv (fun k => f k - ftilde k) h n - conv ftilde δ n := by
    intro n hn
    have h1 : conv f D n = conv f h n - conv f (conv ftilde g) n := conv_sub_right f h (conv ftilde g) n
    have h2 : conv f (conv ftilde g) n = conv ftilde (conv f g) n := by
      rw [← conv_assoc, conv_comm_fun f ftilde, conv_assoc]
    have h3 : conv ftilde (conv f g) n = conv ftilde (fun k => h k + δ k) n :=
      conv_congr_le (fun _ _ => rfl) (fun k hk => hfg k (by omega))
    rw [h1, h2, h3, conv_add_right, conv_sub_left]
    ring
  -- Key property 3: (f * D)(n) = 0 for x + n₀ ≤ n < y
  have hfD_zero : ∀ n, x + n₀ ≤ n → n < y → conv f D n = 0 := by
    intro n hn_lo hn_hi
    rw [hfD n hn_hi]
    -- (f * h)(n) = (ftilde * h)(n) for n ≥ x
    have hfh : conv (fun k => f k - ftilde k) h n = 0 := by
      rw [conv_sub_left]
      have h1 : conv f h n = ∑ j ∈ Finset.range (x + 1), f j := by
        unfold conv
        simp only [h, mul_one]
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : x + 1 ≤ n + 1)]
        have htail : ∑ j ∈ Finset.Ico (x + 1) (n + 1), f j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have := (Finset.mem_Ico.mp hj).1
          simp [f, show ¬ j ≤ x by omega]
        omega
      have h2 : conv ftilde h n = ∑ j ∈ Finset.range (x + 1), f j := by
        unfold conv
        simp only [h, mul_one]
        rw [← Finset.sum_range_add_sum_Ico _ (by omega : x + 1 ≤ n + 1)]
        have htail : ∑ j ∈ Finset.Ico (x + 1) (n + 1), ftilde j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have := (Finset.mem_Ico.mp hj).1
          simp [ftilde, show ¬ j ≤ x by omega]
        rw [htail, add_zero]
        refine Finset.sum_bij (fun j _ => x - j) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
        · intro j₁ h₁ j₂ h₂ heq
          have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega
        · intro k hk
          have := Finset.mem_range.mp hk
          exact ⟨x - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj
          have hjle : j ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          simp [ftilde, hjle]
      rw [h1, h2, sub_self]
    -- (ftilde * δ)(n) = 0 for n ≥ x + n₀
    have hfd : conv ftilde δ n = 0 := by
      unfold conv
      refine Finset.sum_eq_zero fun j hj => ?_
      by_cases hjx : j ≤ x
      · have hge : n - j ≥ n₀ := by omega
        have : δ (n - j) = 0 := by dsimp [δ]; rw [hr (n - j) hge]; norm_num
        rw [this, mul_zero]
      · simp [ftilde, hjx]
    rw [hfh, hfd, sub_self]
  -- Key property 4: (ftilde * g)(n) = #{(a, b) ∈ (A ∩ [0, x]) × B : b - a = n - x}
  have hftg_eq : ∀ n : ℕ, conv ftilde g n =
      ((((Finset.range (x + 1)).filter (· ∈ A)).filter (fun a => a + n ≥ x ∧ a + n - x ∈ B)).card : ℤ) := by
    intro n
    unfold conv
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    have hsum1 : ∑ j ∈ Finset.range (n + 1), ftilde j * g (n - j) =
        ∑ j ∈ Finset.range (min x n + 1), ftilde j * g (n - j) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : min x n + 1 ≤ n + 1)]
      have hzero : ∑ j ∈ Finset.Ico (min x n + 1) (n + 1), ftilde j * g (n - j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hgt : min x n + 1 ≤ j := (Finset.mem_Ico.mp hj).1
        have hjlt : j < n + 1 := (Finset.mem_Ico.mp hj).2
        have hnot : ¬ j ≤ x := by omega
        simp [ftilde, hnot]
      omega
    rw [hsum1]
    -- Biject j ∈ [0, min x n] with a = x - j ∈ [x - min x n, x]
    have hsum2 : ∑ j ∈ Finset.range (min x n + 1), ftilde j * g (n - j) =
        ∑ a ∈ Finset.range (x + 1), if a ∈ A ∧ a + n ≥ x ∧ a + n - x ∈ B then (1 : ℤ) else 0 := by
      symm
      rw [← Finset.sum_subset (s₁ := (Finset.range (min x n + 1)).image (fun j => x - j))]
      · rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hjle : j ≤ min x n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h1 : x - j + n ≥ x := by omega
          have h2 : x - j + n - x = n - j := by omega
          simp only [ftilde, f, g, indZ, show j ≤ x by omega, ↓reduceIte,
            show x - j ≤ x by omega, h1, h2, true_and]
          split_ifs <;> simp_all
        · intro j₁ h₁ j₂ h₂ heq
          dsimp only at heq
          have := Finset.mem_range.mp (Finset.mem_coe.mp h₁)
          have := Finset.mem_range.mp (Finset.mem_coe.mp h₂)
          omega
      · intro a ha
        rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
        exact Finset.mem_range.mpr (by omega)
      · intro a ha hnot
        have hale : a ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hlt : a + n < x := by
          by_contra hge; push_neg at hge
          apply hnot
          rw [Finset.mem_image]
          exact ⟨x - a, Finset.mem_range.mpr (by omega), by omega⟩
        simp [show ¬ a + n ≥ x by omega]
    rw [hsum2, ← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, and_assoc]
  -- Key property 5: D(n) ≥ 0 whenever n ≥ x + n₀ (by lem_differences!)
  have hD_nonneg : ∀ n ≥ x + n₀, 0 ≤ D n := by
    intro n hn
    dsimp [D]
    rw [hftg_eq n]
    suffices hle : (((Finset.range (x + 1)).filter (· ∈ A)).filter
        (fun a => a + n ≥ x ∧ a + n - x ∈ B)).card ≤ 1 by omega
    rw [Finset.card_le_one]
    intro a₁ h₁ a₂ h₂
    simp only [Finset.mem_filter, Finset.mem_range] at h₁ h₂
    by_contra hne
    have hdiff : ((a₁ + n - x : ℕ) : ℤ) - a₁ = ((a₂ + n - x : ℕ) : ℤ) - a₂ := by omega
    have hlt := lem_differences hr h₁.1.2 h₁.2.2 h₂.1.2 h₂.2.2
      (fun h => hne (Prod.mk.inj h).1) hdiff
    omega
  -- Key property 6: D(u) = 0 for x + n₀ ≤ u ≤ 2 * x + n₀ - 1
  have hD_right : ∀ u, x + n₀ ≤ u → u ≤ 2 * x + n₀ - 1 → D u = 0 := by
    intro u hu_lo hu_hi
    have h0 := hfD_zero (u + x) (by omega) (by omega)
    unfold conv at h0
    have hsplit : ∑ j ∈ Finset.range (u + x + 1), f j * D (u + x - j) =
        ∑ j ∈ Finset.range (x + 1), f j * D (u + x - j) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : x + 1 ≤ u + x + 1)]
      have htail : ∑ j ∈ Finset.Ico (x + 1) (u + x + 1), f j * D (u + x - j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have := (Finset.mem_Ico.mp hj).1
        simp [f, show ¬ j ≤ x by omega]
      omega
    rw [hsplit] at h0
    have hterms : ∀ j ∈ Finset.range (x + 1), 0 ≤ f j * D (u + x - j) := by
      intro j hj
      have hjle : j ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hDj : 0 ≤ D (u + x - j) := hD_nonneg (u + x - j) (by omega)
      have hfj : 0 ≤ f j := by dsimp [f]; split_ifs <;> norm_num
      exact mul_nonneg hfj hDj
    have hx_mem : x ∈ Finset.range (x + 1) := Finset.mem_range.mpr (by omega)
    have hx_zero : f x * D (u + x - x) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterms).mp h0 x hx_mem
    have hfx : f x = 1 := by simp [f, hxA]
    have hsub : u + x - x = u := by omega
    rw [hfx, one_mul, hsub] at hx_zero
    exact hx_zero
  -- Key property 7: D(n) = 0 for all n₀ ≤ n ≤ 2 * x + n₀ - 1 (downward induction!)
  have hD_full : ∀ n, n₀ ≤ n → n ≤ 2 * x + n₀ - 1 → D n = 0 := by
    intro n hn_lo hn_hi
    -- Prove by strong induction on (2 * x + n₀ - 1 - n)
    suffices h : ∀ k, ∀ m, n₀ ≤ m → m ≤ 2 * x + n₀ - 1 → 2 * x + n₀ - 1 - m = k → D m = 0 from
      h (2 * x + n₀ - 1 - n) n hn_lo hn_hi rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro m hm_lo hm_hi hmk
      by_cases hmr : x + n₀ ≤ m
      · exact hD_right m hmr hm_hi
      · push_neg at hmr
        have h0 := hfD_zero (x + m) (by omega) (by omega)
        unfold conv at h0
        have hsplit : ∑ j ∈ Finset.range (x + m + 1), f j * D (x + m - j) =
            ∑ j ∈ Finset.range (x + 1), f j * D (x + m - j) := by
          rw [← Finset.sum_range_add_sum_Ico _ (by omega : x + 1 ≤ x + m + 1)]
          have htail : ∑ j ∈ Finset.Ico (x + 1) (x + m + 1), f j * D (x + m - j) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have := (Finset.mem_Ico.mp hj).1
            simp [f, show ¬ j ≤ x by omega]
          omega
        rw [hsplit, Finset.sum_range_succ] at h0
        have hprev : ∑ j ∈ Finset.range x, f j * D (x + m - j) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjlt : j < x := Finset.mem_range.mp hj
          have hDj : D (x + m - j) = 0 := ih (2 * x + n₀ - 1 - (x + m - j)) (by omega)
            (x + m - j) (by omega) (by omega) rfl
          rw [hDj, mul_zero]
        have hfx : f x = 1 := by simp [f, hxA]
        have hsub : x + m - x = m := by omega
        rw [hprev, zero_add, hfx, one_mul, hsub] at h0
        exact h0
  -- Final step: rule out b ∈ B ∩ [y - x + n₀, y + x + n₀ - 1]
  intro b hb ⟨hb_lo, hb_hi⟩
  -- Let n = b + x - y; then n₀ ≤ n ≤ 2 * x + n₀ - 1, so D(n) = 0, i.e., (ftilde * g)(n) = 1
  let n := b + x - y
  have hn_lo : n₀ ≤ n := by omega
  have hn_hi : n ≤ 2 * x + n₀ - 1 := by omega
  have hDn : D n = 0 := hD_full n hn_lo hn_hi
  have hcard1 : (((Finset.range (x + 1)).filter (· ∈ A)).filter
      (fun a => a + n ≥ x ∧ a + n - x ∈ B)).card = 1 := by
    have := hftg_eq n
    dsimp [D] at hDn
    omega
  have hne : (((Finset.range (x + 1)).filter (· ∈ A)).filter
      (fun a => a + n ≥ x ∧ a + n - x ∈ B)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  simp only [Finset.mem_filter, Finset.mem_range] at ha
  have hdiff : ((a + n - x : ℕ) : ℤ) - a = (b : ℤ) - y := by dsimp [n]; omega
  have hne_pair : (a, a + n - x) ≠ (y, b) := fun h => by
    have := (Prod.mk.inj h).1; omega
  have hlt := lem_differences hr ha.1.2 ha.2.2 hyA hb hne_pair hdiff
  omega

/-! ### Zhang Lemma 4.2: Counting Function Relations -/

/-- **Zhang Lemma 4.2 (`lem:relations`):**
Under the assumptions of Lemma 4.1, let `C_zh = ∑_{n < n₀} |r(n) - 1| + n₀`.
Then for every `0 ≤ t ≤ x`:
1. `|A(y + t) - A(x) - A(t)| ≤ C_zh`,
2. `|A(x) B(y + t) - y| ≤ C_zh`. -/
theorem zhang_relations {A B : Set ℕ} {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (hr : ∀ n ≥ n₀, rep A B n = 1)
    {x y : ℕ} (hxA : x ∈ A) (hyA : y ∈ A)
    (hconsec : ∀ a ∈ A, x < a → y ≤ a)
    (hx_ge : 2 * n₀ ≤ x) (hy_ge : 3 * x + n₀ ≤ y) :
    let E : ℕ := ∑ n ∈ Finset.range n₀, Int.natAbs ((rep A B n : ℤ) - 1)
    let C_zh : ℕ := E + n₀
    ∀ t ≤ x,
      |((count A (y + t) : ℤ) - count A x - count A t)| ≤ C_zh ∧
      |((count A x * count B (y + t) : ℤ) - y)| ≤ C_zh := by
  classical
  intro E C_zh t ht
  have hBgap := zhang_gap_propagation hn₀ hr hxA hyA hconsec hx_ge hy_ge
  let c : ℤ := ∑ n ∈ Finset.range n₀, ((rep A B n : ℤ) - 1)
  have hc_abs : |c| ≤ E := by
    calc |c| ≤ ∑ n ∈ Finset.range n₀, |((rep A B n : ℤ) - 1)| := Finset.abs_sum_le_sum_abs _ _
      _ = E := by
          dsimp [E]; push_cast; rfl
  -- Step 1: B(y + t) = B(y - 1) since [y, y + x] ⊆ [y - x + n₀, y + x + n₀ - 1]
  have hB_const : count B (y + t) = count B (y - 1) := by
    apply le_antisymm
    · unfold count
      apply Finset.card_le_card
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢
      refine ⟨?_, hb.2⟩
      by_contra hge; push_neg at hge
      exact hBgap b hb.2 ⟨by omega, by omega⟩
    · exact count_mono B (by omega)
  -- Step 2: y + c ≤ A(x) B(y - 1) ≤ y + n₀ + c
  have hA_eq : count A (y - 1) = count A x := by
    apply le_antisymm
    · unfold count
      apply Finset.card_le_card
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
      refine ⟨?_, ha.2⟩
      by_contra hgt; push_neg at hgt
      have := hconsec a ha.2 (by omega)
      omega
    · exact count_mono A (by omega)
  have hsum_y1 : (∑ n ∈ Finset.range y, (rep A B n : ℤ)) = (y : ℤ) + c := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : n₀ ≤ y)]
    have htail : ∑ n ∈ Finset.Ico n₀ y, (rep A B n : ℤ) = ((y - n₀ : ℕ) : ℤ) := by
      have h1 : ∀ n ∈ Finset.Ico n₀ y, (rep A B n : ℤ) = 1 :=
        fun n hn => by rw [hr n (Finset.mem_Ico.mp hn).1]; rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have hhead : ∑ n ∈ Finset.range n₀, (rep A B n : ℤ) = (n₀ : ℤ) + c := by
      dsimp [c]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      ring
    rw [hhead, htail]; omega
  have hsum_yn : (∑ n ∈ Finset.range (y + n₀), (rep A B n : ℤ)) = (y : ℤ) + n₀ + c := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : y ≤ y + n₀), hsum_y1]
    have htail : ∑ n ∈ Finset.Ico y (y + n₀), (rep A B n : ℤ) = (n₀ : ℤ) := by
      have h1 : ∀ n ∈ Finset.Ico y (y + n₀), (rep A B n : ℤ) = 1 :=
        fun n hn => by rw [hr n (by have := (Finset.mem_Ico.mp hn).1; omega)]; rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      omega
    rw [htail]; ring
  have hrect_lo : ∑ n ∈ Finset.range y, rep A B n ≤ count A x * count B (y - 1) := by
    rw [← hA_eq]
    have := count_mul_eq_sum_rep_add_crossing A B (y - 1)
    have hy1 : y - 1 + 1 = y := by omega
    rw [hy1] at this
    omega
  have hrect_hi : count A x * count B (y - 1) ≤ ∑ n ∈ Finset.range (y + n₀), rep A B n := by
    have hB_shrink : count B (y - 1) = count B (y - x + n₀ - 1) := by
      apply le_antisymm
      · unfold count
        apply Finset.card_le_card
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_range] at hb ⊢
        refine ⟨?_, hb.2⟩
        by_contra hge; push_neg at hge
        exact hBgap b hb.2 ⟨by omega, by omega⟩
      · exact count_mono B (by omega)
    rw [hB_shrink]
    have hle := count_mul_le_sum_rep A B x (y - x + n₀ - 1)
    have heq : x + (y - x + n₀ - 1) + 1 = y + n₀ := by omega
    rwa [heq] at hle
  have hB_val : |((count A x * count B (y + t) : ℤ) - y)| ≤ C_zh := by
    rw [hB_const]
    have hlo : (y : ℤ) + c ≤ count A x * count B (y - 1) := by
      rw [← hsum_y1]; exact_mod_cast hrect_lo
    have hhi : (count A x * count B (y - 1) : ℤ) ≤ (y : ℤ) + n₀ + c := by
      rw [← hsum_yn]; exact_mod_cast hrect_hi
    rw [abs_le]
    have hc1 := (abs_le.mp hc_abs).1
    have hc2 := (abs_le.mp hc_abs).2
    dsimp [C_zh]; push_cast
    constructor <;> linarith
  -- Step 3: Compare A(y + t) - A(x) - A(t) via Zhang's convolution identity
  have hA_rep : |((count A (y + t) : ℤ) - count A x - count A t)| ≤ C_zh := by
    let f : ℕ → ℤ := fun n => if n ≤ x ∧ n ∈ A then 1 else 0
    let fy : ℕ → ℤ := fun n => if y + n ∈ A then 1 else 0
    let g : ℕ → ℤ := indZ B
    let h : ℕ → ℤ := fun _ => 1
    let δ : ℕ → ℤ := fun n => (rep A B n : ℤ) - 1
    let δy : ℕ → ℤ := fun n => conv fy g n - 1
    have hfg : ∀ n ≤ t, conv f g n = 1 + δ n := by
      intro n hn
      have hcongr : conv f g n = conv (indZ A) g n := by
        refine conv_congr_le (fun k hk => ?_) (fun _ _ => rfl)
        simp [f, indZ, show k ≤ x by omega]
      rw [hcongr, conv_indZ_eq_rep]; dsimp [δ]; ring
    have hfyg_eq : ∀ n, n₀ ≤ n → n ≤ x → conv fy g n = 1 := by
      intro n hn_lo hn_hi
      have hr1 := hr (y + n) (by omega)
      -- Count pairs (a, b) with a = y + j (j ≤ n) and b = n - j
      have hconv_le : conv fy g n ≤ (rep A B (y + n) : ℤ) := by
        rw [← conv_indZ_eq_rep]
        unfold conv
        have hsub : ∑ j ∈ Finset.range (n + 1), fy j * g (n - j) =
            ∑ a ∈ Finset.Ico y (y + n + 1), indZ A a * g (y + n - a) := by
          refine Finset.sum_bij (fun j _ => y + j) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
          · intro j₁ _ j₂ _ heq; omega
          · intro a ha; simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢
            exact ⟨a - y, by omega, by omega⟩
          · intro j _; simp only [fy, indZ, show y + n - (y + j) = n - j by omega]
        rw [hsub]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro a ha; simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢; omega
        · intro a _ _; dsimp [indZ, g]; split_ifs <;> norm_num
      have hconv_ge : 1 ≤ conv fy g n := by
        obtain ⟨a, ha, b, hb, hab⟩ := (rep_pos_iff A B (y + n)).mp (by omega : 1 ≤ rep A B (y + n))
        have ha_ge_y : y ≤ a := by
          by_contra hlt; push_neg at hlt
          have hax : a ≤ x := by
            by_contra hgt; push_neg at hgt
            have := hconsec a ha hgt; omega
          exact hBgap b hb ⟨by omega, by omega⟩
        unfold conv
        have hj_mem : a - y ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        calc (1 : ℤ) = fy (a - y) * g (n - (a - y)) := by
              have h1 : y + (a - y) = a := by omega
              have h2 : n - (a - y) = b := by omega
              simp [fy, g, indZ, h1, h2, ha, hb]
          _ ≤ ∑ j ∈ Finset.range (n + 1), fy j * g (n - j) := by
              apply Finset.single_le_sum (f := fun j => fy j * g (n - j))
                (fun j _ => by dsimp [fy, g, indZ]; split_ifs <;> norm_num) hj_mem
      omega
    have hδy_bound : ∀ n ≤ x, |δy n| ≤ if n < n₀ then 1 else 0 := by
      intro n hn
      by_cases hlt : n < n₀
      · simp only [hlt, ↓reduceIte, δy]
        have hnn : 0 ≤ conv fy g n := by
          unfold conv; apply Finset.sum_nonneg
          intro j _; dsimp [fy, g, indZ]; split_ifs <;> norm_num
        have hle1 : conv fy g n ≤ 1 := by
          have hr1 : (rep A B (y + n) : ℤ) = 1 := by exact_mod_cast hr (y + n) (by omega)
          rw [← hr1, ← conv_indZ_eq_rep]
          unfold conv
          have hsub : ∑ j ∈ Finset.range (n + 1), fy j * g (n - j) =
              ∑ a ∈ Finset.Ico y (y + n + 1), indZ A a * g (y + n - a) := by
            refine Finset.sum_bij (fun j _ => y + j) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
            · intro j₁ _ j₂ _ heq; omega
            · intro a ha; simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢
              exact ⟨a - y, by omega, by omega⟩
            · intro j _; simp only [fy, indZ, show y + n - (y + j) = n - j by omega]
          rw [hsub]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro a ha; simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢; omega
          · intro a _ _; dsimp [indZ, g]; split_ifs <;> norm_num
        rw [abs_le]; omega
      · simp only [hlt, ↓reduceIte, δy]
        rw [hfyg_eq n (by omega) hn]; simp
    -- Convolution identity: ((fy - f) * h)(t) = (f * δy)(t) - (fy * δ)(t)
    have hident : conv (fun k => fy k - f k) h t = conv f δy t - conv fy δ t := by
      have h1 : conv fy (conv f g) t = conv f (conv fy g) t := by
        rw [← conv_assoc, conv_comm_fun fy f, conv_assoc]
      have h2 : conv fy (conv f g) t = conv fy (fun k => h k + δ k) t :=
        conv_congr_le (fun _ _ => rfl) (fun k hk => hfg k (by omega))
      have h3 : conv f (conv fy g) t = conv f (fun k => h k + δy k) t :=
        conv_congr_le (fun _ _ => rfl) (fun k _ => by dsimp [h, δy]; ring)
      rw [h2, h3, conv_add_right, conv_add_right] at h1
      rw [conv_sub_left]
      linarith
    -- Identify ((fy - f) * h)(t) = A(y + t) - A(x) - A(t)
    have hlhs : conv (fun k => fy k - f k) h t = (count A (y + t) : ℤ) - count A x - count A t := by
      rw [conv_sub_left]
      have hfh : conv f h t = (count A t : ℤ) := by
        rw [← conv_indZ_one]
        exact conv_congr_le (fun k hk => by simp [f, indZ, show k ≤ x by omega]) (fun _ _ => rfl)
      have hfyh : conv fy h t = (count A (y + t) : ℤ) - count A x := by
        rw [← hA_eq]
        unfold conv count
        simp only [h, mul_one]
        have hpart : (Finset.range (y + t + 1)).filter (· ∈ A) =
            ((Finset.range y).filter (· ∈ A)) ∪ ((Finset.Ico y (y + t + 1)).filter (· ∈ A)) := by
          ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hy : a < y
            · exact Or.inl ⟨hy, h2⟩
            · exact Or.inr ⟨⟨by omega, h1⟩, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
            · exact ⟨by omega, h2⟩
            · exact ⟨by omega, h3⟩
        have hdisj : Disjoint ((Finset.range y).filter (· ∈ A)) ((Finset.Ico y (y + t + 1)).filter (· ∈ A)) := by
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ha1 ha2
          omega
        have hcard : ((Finset.range (y + t + 1)).filter (· ∈ A)).card =
            ((Finset.range y).filter (· ∈ A)).card + ((Finset.Ico y (y + t + 1)).filter (· ∈ A)).card := by
          rw [hpart, Finset.card_union_of_disjoint hdisj]
        have hy1 : y - 1 + 1 = y := by omega
        rw [hy1]
        have hsum_Ico : ∑ j ∈ Finset.range (t + 1), fy j =
            (((Finset.Ico y (y + t + 1)).filter (· ∈ A)).card : ℤ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          refine Finset.sum_bij (fun j _ => y + j) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
          · intro j₁ _ j₂ _ heq; omega
          · intro a ha; simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢
            exact ⟨a - y, by omega, by omega⟩
          · intro j _; simp [fy]
        rw [hsum_Ico]
        have hcz : (((Finset.range (y + t + 1)).filter (· ∈ A)).card : ℤ) =
            (((Finset.range y).filter (· ∈ A)).card : ℤ) +
            (((Finset.Ico y (y + t + 1)).filter (· ∈ A)).card : ℤ) := by exact_mod_cast hcard
        linarith
      rw [hfyh, hfh]
    -- Bound |(f * δy)(t)| ≤ n₀ and |(fy * δ)(t)| ≤ E
    have hb1 : |conv f δy t| ≤ n₀ := by
      calc |conv f δy t|
          ≤ ∑ j ∈ Finset.range (t + 1), |f j * δy (t - j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (t + 1), if t - j < n₀ then (1 : ℤ) else 0 := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [abs_mul]
            have hfj : |f j| ≤ 1 := by dsimp [f]; split_ifs <;> norm_num
            have hδj := hδy_bound (t - j) (by omega)
            calc |f j| * |δy (t - j)| ≤ 1 * |δy (t - j)| :=
                  mul_le_mul_of_nonneg_right hfj (abs_nonneg _)
              _ = |δy (t - j)| := one_mul _
              _ ≤ if t - j < n₀ then 1 else 0 := hδj
        _ = ∑ k ∈ Finset.range (t + 1), if k < n₀ then (1 : ℤ) else 0 := by
            refine Finset.sum_bij (fun j _ => t - j) ?_ ?_ ?_ ?_
            · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
            · intro j₁ h₁ j₂ h₂ heq
              have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega
            · intro k hk
              have := Finset.mem_range.mp hk
              exact ⟨t - k, Finset.mem_range.mpr (by omega), by omega⟩
            · intro _ _; rfl
        _ ≤ ∑ k ∈ Finset.range n₀, (1 : ℤ) := by
            rw [← Finset.sum_filter]
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
            · intro _ _ _; norm_num
        _ = n₀ := by simp
    have hb2 : |conv fy δ t| ≤ E := by
      calc |conv fy δ t|
          ≤ ∑ j ∈ Finset.range (t + 1), |fy j * δ (t - j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (t + 1), |δ (t - j)| := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            have hfy : |fy j| ≤ 1 := by dsimp [fy]; split_ifs <;> norm_num
            calc |fy j| * |δ (t - j)| ≤ 1 * |δ (t - j)| :=
                  mul_le_mul_of_nonneg_right hfy (abs_nonneg _)
              _ = |δ (t - j)| := one_mul _
        _ = ∑ k ∈ Finset.range (t + 1), |δ k| := by
            refine Finset.sum_bij (fun j _ => t - j) ?_ ?_ ?_ ?_
            · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
            · intro j₁ h₁ j₂ h₂ heq
              have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega
            · intro k hk
              have := Finset.mem_range.mp hk
              exact ⟨t - k, Finset.mem_range.mpr (by omega), by omega⟩
            · intro _ _; rfl
        _ ≤ ∑ k ∈ Finset.range n₀, |δ k| := by
            by_cases htn : t + 1 ≤ n₀
            · apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono htn)
              intro _ _ _; exact abs_nonneg _
            · push_neg at htn
              rw [← Finset.sum_range_add_sum_Ico _ (le_of_lt htn)]
              have htail : ∑ k ∈ Finset.Ico n₀ (t + 1), |δ k| = 0 := by
                refine Finset.sum_eq_zero fun k hk => ?_
                dsimp [δ]; rw [hr k (Finset.mem_Ico.mp hk).1]; simp
              omega
        _ = E := by
            dsimp [E, δ]; push_cast; rfl
    rw [← hlhs, hident]
    calc |conv f δy t - conv fy δ t|
        ≤ |conv f δy t| + |conv fy δ t| := abs_sub _ _
      _ ≤ n₀ + E := by linarith
      _ = C_zh := by dsimp [C_zh]; push_cast; ring
  exact ⟨hA_rep, hB_val⟩

/-! ### Elementary Endpoint Sum Bound & Coarse Localization (`Λ < 8/5`) -/

/-- For any `N ≥ n₀` with `0 ∈ A ∩ B` and `crossing A B N ≤ C'`:
`N ≤ a_N + b_N ≤ N + C' * (A(N) + B(N)) + n₀`. -/
theorem sum_maxBelow_bounds {A B : Set ℕ} {n₀ N C' : ℕ}
    (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    (hr : ∀ n ≥ n₀, rep A B n = 1) (hN : n₀ ≤ N)
    (hcross : crossing A B N ≤ C') :
    N ≤ maxBelow A N + maxBelow B N ∧
    maxBelow A N + maxBelow B N ≤ N + C' * (count A N + count B N) + n₀ := by
  classical
  set aN := maxBelow A N
  set bN := maxBelow B N
  have haN_mem : aN ∈ A := maxBelow_mem h0A
  have hbN_mem : bN ∈ B := maxBelow_mem h0B
  have haN_le : aN ≤ N := maxBelow_le A N
  have hbN_le : bN ≤ N := maxBelow_le B N
  constructor
  · -- Lower bound: N = a + b with a ≤ aN and b ≤ bN
    obtain ⟨a, ha, b, hb, hab⟩ := (rep_pos_iff A B N).mp (by rw [hr N hN])
    have := le_maxBelow ha (by omega : a ≤ N)
    have := le_maxBelow hb (by omega : b ≤ N)
    omega
  · -- Upper bound: every n ∈ (max n₀ (2N - aN - bN), N] uses A_top or B_top, each of size ≤ C'
    set Atop := (Finset.range (N + 1)).filter (fun a => a ∈ A ∧ N - bN < a)
    set Btop := (Finset.range (N + 1)).filter (fun b => b ∈ B ∧ N - aN < b)
    have hAtop_le : Atop.card ≤ C' := by
      have hinj : (Atop.image (fun a => (a, bN))).card ≤ crossing A B N := by
        unfold crossing
        apply Finset.card_le_card
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
        simp only [Atop, Finset.mem_filter, Finset.mem_range, Finset.mem_product] at ha ⊢
        exact ⟨⟨⟨ha.1, ha.2.1⟩, ⟨by omega, hbN_mem⟩⟩, by omega⟩
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)] at hinj
      omega
    have hBtop_le : Btop.card ≤ C' := by
      have hinj : (Btop.image (fun b => (aN, b))).card ≤ crossing A B N := by
        unfold crossing
        apply Finset.card_le_card
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨b, hb, rfl⟩
        simp only [Btop, Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hb ⊢
        exact ⟨⟨⟨by omega, haN_mem⟩, ⟨hb.1, hb.2.1⟩⟩, by omega⟩
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)] at hinj
      omega
    let lo := max n₀ (2 * N - aN - bN + 1)
    set I := Finset.Ico lo (N + 1)
    set SA := (Finset.range (N + 1)).filter (· ∈ A)
    set SB := (Finset.range (N + 1)).filter (· ∈ B)
    have hsub : I ⊆ ((Atop ×ˢ SB).image (fun p => p.1 + p.2)) ∪
        ((SA ×ˢ Btop).image (fun p => p.1 + p.2)) := by
      intro n hn
      simp only [I, Finset.mem_Ico] at hn
      obtain ⟨a, ha, b, hb, hab⟩ := (rep_pos_iff A B n).mp (by rw [hr n (by dsimp [lo] at hn; omega)])
      rw [Finset.mem_union]
      by_cases ha_hi : N - bN < a
      · left
        rw [Finset.mem_image]
        exact ⟨(a, b), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ha, ha_hi⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hb⟩⟩, hab⟩
      · right
        rw [Finset.mem_image]
        have hb_hi : N - aN < b := by dsimp [lo] at hn; omega
        exact ⟨(a, b), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ha⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hb, hb_hi⟩⟩, hab⟩
    have hcard_I : I.card ≤ C' * (count A N + count B N) := by
      calc I.card
          ≤ (((Atop ×ˢ SB).image (fun p => p.1 + p.2)) ∪
              ((SA ×ˢ Btop).image (fun p => p.1 + p.2))).card := Finset.card_le_card hsub
        _ ≤ ((Atop ×ˢ SB).image (fun p => p.1 + p.2)).card +
            ((SA ×ˢ Btop).image (fun p => p.1 + p.2)).card := Finset.card_union_le _ _
        _ ≤ (Atop ×ˢ SB).card + (SA ×ˢ Btop).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = Atop.card * count B N + count A N * Btop.card := by
            simp [Finset.card_product, count, SA, SB]
        _ ≤ C' * count B N + count A N * C' :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hAtop_le) (Nat.mul_le_mul_left _ hBtop_le)
        _ = C' * (count A N + count B N) := by ring
    have hI_val : I.card = N + 1 - lo := Nat.card_Ico _ _
    dsimp [lo] at hI_val
    omega

set_option maxHeartbeats 800000 in
/-- **Coarse Endpoint Localization (`coarse_endpoint_bounds`):**
Suppose `IsAlmostPerfect A B` (`0 ∈ A ∩ B`), `∀ n ≥ n₀, rep A B n = 1`, `κ < 8/5`,
and `A(n) B(n) ≤ κ n` for `n ≥ N_κ`. Fix `Δ_max, C_max : ℕ`.
Then there exist `δ₀ > 0`, `η > 0`, and `Nstar : ℕ` such that for every `N ≥ Nstar`
with `|A(N)B(N) - N| ≤ Δ_max` and `crossing A B N ≤ C_max`:
1. Either `maxBelow B N ≤ N / 2` or `maxBelow A N ≤ N / 2` (and not both).
2. If `maxBelow B N ≤ N / 2`, then:
   - `(1/4 + δ₀) * N < maxBelow B N < (3/8 - δ₀) * N`,
   - `minAbove B N < (4 - η) * maxBelow B N`.
(And symmetrically if `maxBelow A N ≤ N / 2`.) -/
theorem coarse_endpoint_bounds {A B : Set ℕ} (h : IsAlmostPerfect A B)
    (h0A : 0 ∈ A) (h0B : 0 ∈ B)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) (hr : ∀ n ≥ n₀, rep A B n = 1)
    {κ : ℝ} (hκ_gt : 1 < κ) (hκ_lt : κ < 8 / 5)
    {N_κ : ℕ} (hκ : ∀ n ≥ N_κ, ((count A n * count B n : ℕ) : ℝ) ≤ κ * n)
    (Δ_max C_max : ℕ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∃ η : ℝ, 0 < η ∧
    ∃ Nstar : ℕ, ∀ N ≥ Nstar,
      |(count A N * count B N : ℤ) - N| ≤ Δ_max →
      crossing A B N ≤ C_max →
      (maxBelow B N ≤ N / 2 ∨ maxBelow A N ≤ N / 2) ∧
      ¬ (maxBelow B N ≤ N / 2 ∧ maxBelow A N ≤ N / 2) ∧
      (maxBelow B N ≤ N / 2 →
        (1 / 4 + δ₀) * (N : ℝ) < (maxBelow B N : ℝ) ∧
        (maxBelow B N : ℝ) < (3 / 8 - δ₀) * (N : ℝ) ∧
        (minAbove B N : ℝ) < (4 - η) * (maxBelow B N : ℝ)) ∧
      (maxBelow A N ≤ N / 2 →
        (1 / 4 + δ₀) * (N : ℝ) < (maxBelow A N : ℝ) ∧
        (maxBelow A N : ℝ) < (3 / 8 - δ₀) * (N : ℝ) ∧
        (minAbove A N : ℝ) < (4 - η) * (maxBelow A N : ℝ)) := by
  -- Define explicit margins δ₀ > 0 and η > 0 from κ < 8/5
  have h1 : (κ - 1) / κ < 3 / 8 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have h2 : (1 : ℝ) / 4 < (2 - κ) / κ := by rw [lt_div_iff₀ (by linarith)]; linarith
  have h3 : κ / (2 - κ) < 4 := by rw [div_lt_iff₀ (by linarith)]; linarith
  let δ₀ : ℝ := min (1 / 24) (min ((3 / 8 - (κ - 1) / κ) / 2) (((2 - κ) / κ - 1 / 4) / 2))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  let η : ℝ := min (1 / 2) ((4 - κ / (2 - κ)) / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  -- Auxiliary constant C_zh from Zhang Lemma 4.2
  let E : ℕ := ∑ n ∈ Finset.range n₀, Int.natAbs ((rep A B n : ℤ) - 1)
  let C_zh : ℕ := E + n₀
  -- Since count A n → ∞ and count B n → ∞, choose N₁ so counts are large enough
  have hA_inf := count_tendsto_atTop h.A_inf
  have hB_inf := count_tendsto_atTop h.B_inf
  -- Margin ε_small > 0 to absorb o(1) terms everywhere
  let ε₁ : ℝ := min (min (2 - κ) δ₀) (min (1 / 100) (((2 * (4 - η) / (5 - η)) - κ) / 10))
  have h245 : κ < 2 * (4 - η) / (5 - η) := by
    have hη_le : η ≤ (4 - κ / (2 - κ)) / 2 := min_le_right _ _
    have hη_half : η ≤ 1 / 2 := min_le_left _ _
    have h5_pos : 0 < 5 - η := by linarith
    -- Show κ < 2 * (4 - η₀) / (5 - η₀) ≤ 2 * (4 - η) / (5 - η) where η₀ = (4 - κ/(2-κ))/2
    let η₀ := (4 - κ / (2 - κ)) / 2
    have hη₀_lt : η₀ < 4 := by
      dsimp [η₀]
      have : 0 < κ / (2 - κ) := div_pos (by linarith) (by linarith)
      linarith
    have h5₀_pos : 0 < 5 - η₀ := by linarith
    have hmono : 2 * (4 - η₀) / (5 - η₀) ≤ 2 * (4 - η) / (5 - η) := by
      rw [div_le_div_iff₀ h5₀_pos h5_pos]
      have hη_le₀ : η ≤ η₀ := hη_le
      nlinarith only [hη_le₀]
    have hstrict : κ < 2 * (4 - η₀) / (5 - η₀) := by
      rw [lt_div_iff₀ h5₀_pos]
      have hclear : κ * (6 * (2 - κ) + κ) < 2 * (4 * (2 - κ) + κ) := by nlinarith only [hκ_gt, hκ_lt]
      have h2κ : (2 - κ) ≠ 0 := by linarith
      have hL : κ * (5 - η₀) = κ * (6 * (2 - κ) + κ) / (2 * (2 - κ)) := by
        dsimp [η₀]; field_simp [h2κ]; ring
      have hR : 2 * (4 - η₀) = 2 * (4 * (2 - κ) + κ) / (2 * (2 - κ)) := by
        dsimp [η₀]; field_simp [h2κ]; ring
      rw [hL, hR]
      exact div_lt_div_of_pos_right hclear (by linarith)
    exact lt_of_lt_of_le hstrict hmono
  have hε₁_pos : 0 < ε₁ := by
    dsimp [ε₁]
    exact lt_min (lt_min (by linarith) hδ₀_pos) (lt_min (by norm_num) (by linarith))
  -- Choose threshold M_cnt so that 1/M_cnt is tiny compared to ε₁ and C_max, C_zh
  obtain ⟨M_cnt, hM_cnt⟩ := exists_nat_gt
    (max (100 * ((C_max + C_zh + Δ_max + 2 : ℕ) : ℝ) / ε₁) (10 * ((C_max + C_zh + 2 : ℕ) : ℝ)))
  obtain ⟨NA, hNA⟩ := (tendsto_atTop_atTop.mp hA_inf) M_cnt
  obtain ⟨NB, hNB⟩ := (tendsto_atTop_atTop.mp hB_inf) M_cnt
  let Nstar := max (max (max (max NA NB) (max (4 * N_κ + 10) (16 * n₀ + 20))) (20 * (Δ_max + C_max + C_zh + 10)))
    (Nat.ceil (200 * ((Δ_max + C_max + C_zh + 10 : ℕ) : ℝ) / ε₁) + 20)
  refine ⟨δ₀, hδ₀_pos, η, hη_pos, Nstar, fun N hN hΔ hcross => ?_⟩
  have hN_NA : NA ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_trans (le_max_left _ _) hN)
  have hN_NB : NB ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) (le_trans (le_max_left _ _) hN)
  have hN_4Nκ : 4 * N_κ + 10 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN))
  have hN_n0 : 16 * n₀ + 20 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN))
  have hN_big : 20 * (Δ_max + C_max + C_zh + 10) ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN_eps : 200 * ((Δ_max + C_max + C_zh + 10 : ℕ) : ℝ) / ε₁ ≤ (N : ℝ) := by
    have h1 : Nat.ceil (200 * ((Δ_max + C_max + C_zh + 10 : ℕ) : ℝ) / ε₁) ≤ N := by
      have := le_trans (le_max_right _ _) hN; omega
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hA_big : M_cnt ≤ count A N := hNA N hN_NA
  have hB_big : M_cnt ≤ count B N := hNB N hN_NB
  have hAB_lo : (N : ℝ) - Δ_max ≤ (count A N : ℝ) * (count B N : ℝ) := by
    have h1 := (abs_le.mp hΔ).1
    have h1r : - (Δ_max : ℝ) ≤ ((count A N * count B N : ℕ) : ℝ) - (N : ℝ) := by exact_mod_cast h1
    push_cast at h1r; linarith
  have hAB_hi : (count A N : ℝ) * (count B N : ℝ) ≤ (N : ℝ) + Δ_max := by
    have h1 := (abs_le.mp hΔ).2
    have h1r : ((count A N * count B N : ℕ) : ℝ) - (N : ℝ) ≤ (Δ_max : ℝ) := by exact_mod_cast h1
    push_cast at h1r; linarith
  have hN_pos_all : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hA_small : ((C_max + 2 : ℕ) : ℝ) * (count A N : ℝ) ≤ (ε₁ / 40) * (N : ℝ) := by
    have hB_r : (M_cnt : ℝ) ≤ (count B N : ℝ) := by exact_mod_cast hB_big
    have h1 : (count A N : ℝ) * (M_cnt : ℝ) ≤ (N : ℝ) + Δ_max :=
      le_trans (mul_le_mul_of_nonneg_left hB_r (Nat.cast_nonneg _)) hAB_hi
    have h2 : 100 * ((C_max + C_zh + Δ_max + 2 : ℕ) : ℝ) ≤ ε₁ * (M_cnt : ℝ) := by
      have hlt := lt_of_le_of_lt (le_max_left _ _) hM_cnt
      linarith [(div_lt_iff₀ hε₁_pos).mp hlt]
    have hΔN : (Δ_max : ℝ) ≤ (N : ℝ) / 20 := by
      have : 20 * Δ_max ≤ N := by omega
      have : 20 * (Δ_max : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
      linarith
    have hC_le : ((C_max + 2 : ℕ) : ℝ) ≤ ((C_max + C_zh + Δ_max + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : C_max + 2 ≤ C_max + C_zh + Δ_max + 2)
    have hstep : 100 * ((C_max + 2 : ℕ) : ℝ) * (count A N : ℝ) ≤ ε₁ * ((N : ℝ) + Δ_max) := by
      calc 100 * ((C_max + 2 : ℕ) : ℝ) * (count A N : ℝ)
          ≤ 100 * ((C_max + C_zh + Δ_max + 2 : ℕ) : ℝ) * (count A N : ℝ) := by gcongr
        _ ≤ (ε₁ * (M_cnt : ℝ)) * (count A N : ℝ) := by gcongr
        _ = ε₁ * ((count A N : ℝ) * (M_cnt : ℝ)) := by ring
        _ ≤ ε₁ * ((N : ℝ) + Δ_max) := by gcongr
    nlinarith only [hstep, hΔN, hε₁_pos, hN_pos_all]
  have hB_small : ((C_max + 2 : ℕ) : ℝ) * (count B N : ℝ) ≤ (ε₁ / 40) * (N : ℝ) := by
    have hA_r : (M_cnt : ℝ) ≤ (count A N : ℝ) := by exact_mod_cast hA_big
    have h1 : (M_cnt : ℝ) * (count B N : ℝ) ≤ (N : ℝ) + Δ_max :=
      le_trans (mul_le_mul_of_nonneg_right hA_r (Nat.cast_nonneg _)) hAB_hi
    have h2 : 100 * ((C_max + C_zh + Δ_max + 2 : ℕ) : ℝ) ≤ ε₁ * (M_cnt : ℝ) := by
      have hlt := lt_of_le_of_lt (le_max_left _ _) hM_cnt
      linarith [(div_lt_iff₀ hε₁_pos).mp hlt]
    have hΔN : (Δ_max : ℝ) ≤ (N : ℝ) / 20 := by
      have : 20 * Δ_max ≤ N := by omega
      have : 20 * (Δ_max : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
      linarith
    have hC_le : ((C_max + 2 : ℕ) : ℝ) ≤ ((C_max + C_zh + Δ_max + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : C_max + 2 ≤ C_max + C_zh + Δ_max + 2)
    have hstep : 100 * ((C_max + 2 : ℕ) : ℝ) * (count B N : ℝ) ≤ ε₁ * ((N : ℝ) + Δ_max) := by
      calc 100 * ((C_max + 2 : ℕ) : ℝ) * (count B N : ℝ)
          ≤ 100 * ((C_max + C_zh + Δ_max + 2 : ℕ) : ℝ) * (count B N : ℝ) := by gcongr
        _ ≤ (ε₁ * (M_cnt : ℝ)) * (count B N : ℝ) := by gcongr
        _ = ε₁ * ((M_cnt : ℝ) * (count B N : ℝ)) := by ring
        _ ≤ ε₁ * ((N : ℝ) + Δ_max) := by gcongr
    nlinarith only [hstep, hΔN, hε₁_pos, hN_pos_all]
  have hΔ_eps : ((Δ_max + C_max + C_zh + 10 : ℕ) : ℝ) ≤ (ε₁ / 200) * (N : ℝ) := by
    have := (div_le_iff₀ hε₁_pos).mp hN_eps
    linarith
  -- Claim 1: One of maxBelow B N, maxBelow A N is ≤ N / 2
  have hhalf_or : maxBelow B N ≤ N / 2 ∨ maxBelow A N ≤ N / 2 := by
    by_contra hboth
    push_neg at hboth
    let u := count A N - count A (N / 2)
    let v := count B N - count B (N / 2)
    have hu_pos : 1 ≤ u := by
      have hlt : count A (N / 2) < count A N := by
        classical
        unfold count
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢; exact ⟨by omega, hx.2⟩
        · have hm : maxBelow A N ∈ (Finset.range (N + 1)).filter (· ∈ A) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := maxBelow_le A N; omega), maxBelow_mem h0A⟩
          rw [← heq] at hm; simp only [Finset.mem_filter, Finset.mem_range] at hm; omega
      omega
    have hv_pos : 1 ≤ v := by
      have hlt : count B (N / 2) < count B N := by
        classical
        unfold count
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢; exact ⟨by omega, hx.2⟩
        · have hm : maxBelow B N ∈ (Finset.range (N + 1)).filter (· ∈ B) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := maxBelow_le B N; omega), maxBelow_mem h0B⟩
          rw [← heq] at hm; simp only [Finset.mem_filter, Finset.mem_range] at hm; omega
      omega
    have huv_le : u * v ≤ C_max := by
      classical
      set SA_hi := (Finset.Ico (N / 2 + 1) (N + 1)).filter (· ∈ A)
      set SB_hi := (Finset.Ico (N / 2 + 1) (N + 1)).filter (· ∈ B)
      have hu_eq : u = SA_hi.card := by
        have hpart : (Finset.range (N + 1)).filter (· ∈ A) =
            ((Finset.range (N / 2 + 1)).filter (· ∈ A)) ∪ SA_hi := by
          ext x; simp only [SA_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hlt : x < N / 2 + 1
            · exact Or.inl ⟨hlt, h2⟩
            · exact Or.inr ⟨⟨by omega, h1⟩, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
            · exact ⟨by omega, h2⟩
            · exact ⟨by omega, h3⟩
        have hdisj : Disjoint ((Finset.range (N / 2 + 1)).filter (· ∈ A)) SA_hi := by
          rw [Finset.disjoint_left]; intro x h1 h2
          simp only [SA_hi, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        have hc : count A N = count A (N / 2) + SA_hi.card := by
          dsimp [count]; rw [hpart, Finset.card_union_of_disjoint hdisj]
        omega
      have hv_eq : v = SB_hi.card := by
        have hpart : (Finset.range (N + 1)).filter (· ∈ B) =
            ((Finset.range (N / 2 + 1)).filter (· ∈ B)) ∪ SB_hi := by
          ext x; simp only [SB_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hlt : x < N / 2 + 1
            · exact Or.inl ⟨hlt, h2⟩
            · exact Or.inr ⟨⟨by omega, h1⟩, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
            · exact ⟨by omega, h2⟩
            · exact ⟨by omega, h3⟩
        have hdisj : Disjoint ((Finset.range (N / 2 + 1)).filter (· ∈ B)) SB_hi := by
          rw [Finset.disjoint_left]; intro x h1 h2
          simp only [SB_hi, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        have hc : count B N = count B (N / 2) + SB_hi.card := by
          dsimp [count]; rw [hpart, Finset.card_union_of_disjoint hdisj]
        omega
      rw [hu_eq, hv_eq, ← Finset.card_product]
      have hsub : SA_hi ×ˢ SB_hi ⊆ (((Finset.range (N + 1)).filter (· ∈ A)) ×ˢ
          ((Finset.range (N + 1)).filter (· ∈ B))).filter (fun p => N < p.1 + p.2) := by
        intro p hp
        simp only [SA_hi, SB_hi, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hp ⊢
        exact ⟨⟨⟨by omega, hp.1.2⟩, ⟨by omega, hp.2.2⟩⟩, by omega⟩
      exact le_trans (Finset.card_le_card hsub) hcross
    have hu_le : u ≤ C_max := le_trans (Nat.le_mul_of_pos_right u hv_pos) huv_le
    have hv_le : v ≤ C_max := le_trans (Nat.le_mul_of_pos_left v hu_pos) huv_le
    have hhalf_ge : N_κ ≤ N / 2 := by omega
    have hκ_half := hκ (N / 2) hhalf_ge
    have hA_eq : (count A (N / 2) : ℝ) = (count A N : ℝ) - (u : ℝ) := by
      have : count A (N / 2) ≤ count A N := count_mono A (Nat.div_le_self _ _)
      dsimp [u]; rw [Nat.cast_sub this]; ring
    have hB_eq : (count B (N / 2) : ℝ) = (count B N : ℝ) - (v : ℝ) := by
      have : count B (N / 2) ≤ count B N := count_mono B (Nat.div_le_self _ _)
      dsimp [v]; rw [Nat.cast_sub this]; ring
    have hu_r : (u : ℝ) ≤ (C_max : ℝ) := by exact_mod_cast hu_le
    have hv_r : (v : ℝ) ≤ (C_max : ℝ) := by exact_mod_cast hv_le
    have hhalf_r : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
      have : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
      have : 2 * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
      linarith
    have hprod_lb : (N : ℝ) - (Δ_max : ℝ) - (C_max : ℝ) * ((count A N : ℝ) + (count B N : ℝ)) ≤
        ((count A (N / 2) * count B (N / 2) : ℕ) : ℝ) := by
      push_cast; rw [hA_eq, hB_eq]
      nlinarith only [hAB_lo, hu_r, hv_r,
        Nat.cast_nonneg (α := ℝ) (count A N), Nat.cast_nonneg (α := ℝ) (count B N),
        Nat.cast_nonneg (α := ℝ) u, Nat.cast_nonneg (α := ℝ) v]
    have hε_le : ε₁ ≤ 2 - κ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hC_r : (C_max : ℝ) ≤ ((C_max + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hΔ_r : (Δ_max : ℝ) ≤ ((Δ_max + C_max + C_zh + 10 : ℕ) : ℝ) := by push_cast; linarith
    have hCA : (C_max : ℝ) * (count A N : ℝ) ≤ (ε₁ / 40) * (N : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hC_r (Nat.cast_nonneg _)) hA_small
    have hCB : (C_max : ℝ) * (count B N : ℝ) ≤ (ε₁ / 40) * (N : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hC_r (Nat.cast_nonneg _)) hB_small
    nlinarith only [hprod_lb, hκ_half, hhalf_r, hκ_gt, hκ_lt, hCA, hCB, hΔ_r, hΔ_eps, hε_le, hN_pos_all]
  -- Claim 2: Cannot have BOTH ≤ N / 2 (since a_N + b_N ≥ N and N ≥ 20, wait: if N even, a_N = b_N = N/2!
  -- Wait: if maxBelow A N ≤ N/2 and maxBelow B N ≤ N/2, then a_N + b_N = N forces a_N = N/2, b_N = N/2,
  -- AND in fact we will prove maxBelow ≤ (3/8 - δ₀) N < N/2, so BOTH ≤ N/2 is impossible immediately!)
  -- Prove the one-sided lemma parameterized by (X, Y) so we apply it to BOTH (A, B) and (B, A)!
  have hone_side : ∀ (X Y : Set ℕ),
      0 ∈ X → 0 ∈ Y → Y.Infinite →
      (∀ n ≥ n₀, rep X Y n = 1) →
      (∀ n ≥ N_κ, ((count X n * count Y n : ℕ) : ℝ) ≤ κ * n) →
      crossing X Y N ≤ C_max →
      M_cnt ≤ count X N → M_cnt ≤ count Y N →
      (N : ℝ) - Δ_max ≤ (count X N : ℝ) * (count Y N : ℝ) →
      (count X N : ℝ) * (count Y N : ℝ) ≤ (N : ℝ) + Δ_max →
      ((C_max + 2 : ℕ) : ℝ) * (count X N : ℝ) ≤ (ε₁ / 40) * (N : ℝ) →
      ((C_max + 2 : ℕ) : ℝ) * (count Y N : ℝ) ≤ (ε₁ / 40) * (N : ℝ) →
      (∑ n ∈ Finset.range n₀, Int.natAbs ((rep X Y n : ℤ) - 1)) = E →
      maxBelow Y N ≤ N / 2 →
      (1 / 4 + δ₀) * (N : ℝ) < (maxBelow Y N : ℝ) ∧
      (maxBelow Y N : ℝ) < (3 / 8 - δ₀) * (N : ℝ) ∧
      (minAbove Y N : ℝ) < (4 - η) * (maxBelow Y N : ℝ) := by
    intro X Y h0X h0Y hYinf hrXY hκXY hcrossXY hXbig hYbig hXY_lo hXY_hi hX_sm hY_sm hEXY hy_half
    set x := maxBelow Y N
    set y := minAbove Y N
    -- Step A: Upper bound x < (3/8 - δ₀) N by comparing at N - x ≥ N / 2 ≥ N_κ
    have hNx_ge : N_κ ≤ N - x := by omega
    have hY_eq : count Y (N - x) = count Y N := by
      have hx_le : x ≤ N - x := by omega
      exact le_antisymm (count_mono Y (Nat.sub_le N x))
        (by rw [← count_maxBelow_eq h0Y]; exact count_mono Y hx_le)
    have hX_diff : count X N - count X (N - x) ≤ C_max := by
      classical
      set SX_hi := (Finset.Ico (N - x + 1) (N + 1)).filter (· ∈ X)
      have hdiff_eq : count X N - count X (N - x) = SX_hi.card := by
        have hpart : (Finset.range (N + 1)).filter (· ∈ X) =
            ((Finset.range (N - x + 1)).filter (· ∈ X)) ∪ SX_hi := by
          ext a; simp only [SX_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hlt : a < N - x + 1
            · exact Or.inl ⟨hlt, h2⟩
            · exact Or.inr ⟨⟨by omega, h1⟩, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
            · exact ⟨by omega, h2⟩
            · exact ⟨by omega, h3⟩
        have hdisj : Disjoint ((Finset.range (N - x + 1)).filter (· ∈ X)) SX_hi := by
          rw [Finset.disjoint_left]; intro a h1 h2
          simp only [SX_hi, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        have hc : count X N = count X (N - x) + SX_hi.card := by
          dsimp [count]; rw [hpart, Finset.card_union_of_disjoint hdisj]
        omega
      rw [hdiff_eq]
      have hinj : (SX_hi.image (fun a => (a, x))).card ≤ crossing X Y N := by
        unfold crossing
        apply Finset.card_le_card
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
        simp only [SX_hi, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, Finset.mem_product] at ha ⊢
        exact ⟨⟨⟨by omega, ha.2⟩, ⟨by omega, maxBelow_mem h0Y⟩⟩, by omega⟩
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)] at hinj
      exact le_trans hinj hcrossXY
    have hκ_Nx := hκXY (N - x) hNx_ge
    have hx_upper : (x : ℝ) < (3 / 8 - δ₀) * (N : ℝ) := by
      have hX_lb : (count X N : ℝ) - (C_max : ℝ) ≤ (count X (N - x) : ℝ) := by
        have hle : count X (N - x) ≤ count X N := count_mono X (Nat.sub_le N x)
        have : count X N - C_max ≤ count X (N - x) := by omega
        have h1 : (count X N : ℝ) - (count X (N - x) : ℝ) ≤ (C_max : ℝ) := by
          rw [← Nat.cast_sub hle]; exact_mod_cast hX_diff
        linarith
      have hprod_Nx : (N : ℝ) - (Δ_max : ℝ) - (C_max : ℝ) * (count Y N : ℝ) ≤
          κ * ((N : ℝ) - (x : ℝ)) := by
        have hcast : ((N - x : ℕ) : ℝ) = (N : ℝ) - (x : ℝ) := Nat.cast_sub (by omega)
        rw [hcast, hY_eq] at hκ_Nx
        push_cast at hκ_Nx
        nlinarith only [hκ_Nx, hX_lb, hXY_lo, Nat.cast_nonneg (α := ℝ) (count Y N)]
      have hδ_le : δ₀ ≤ (3 / 8 - (κ - 1) / κ) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hε_le : ε₁ ≤ δ₀ := le_trans (min_le_left _ _) (min_le_right _ _)
      have hC_r : (C_max : ℝ) ≤ ((C_max + 2 : ℕ) : ℝ) := by push_cast; linarith
      have hΔ_r : (Δ_max : ℝ) ≤ ((Δ_max + C_max + C_zh + 10 : ℕ) : ℝ) := by push_cast; linarith
      have hκ_pos : 0 < κ := by linarith
      have hCY : (C_max : ℝ) * (count Y N : ℝ) ≤ (ε₁ / 40) * (N : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right hC_r (Nat.cast_nonneg _)) hY_sm
      -- κ * x ≤ (κ - 1) * N + Δ_max + C_max * Y(N) ≤ (κ - 1) * N + (ε₁/20) * N
      have hκx : κ * (x : ℝ) ≤ (κ - 1) * (N : ℝ) + (ε₁ / 20) * (N : ℝ) := by
        nlinarith only [hprod_Nx, hCY, hΔ_r, hΔ_eps, hε₁_pos, hN_pos_all]
      have hdiv : (x : ℝ) ≤ ((κ - 1) / κ + ε₁ / (20 * κ)) * (N : ℝ) := by
        rw [← mul_le_mul_iff_right₀ hκ_pos]
        have hrew : ((κ - 1) / κ + ε₁ / (20 * κ)) * (N : ℝ) * κ =
            (κ - 1) * (N : ℝ) + (ε₁ / 20) * (N : ℝ) := by field_simp
        linarith
      have hgap : (κ - 1) / κ + ε₁ / (20 * κ) < 3 / 8 - δ₀ := by
        have h1' : ε₁ / (20 * κ) < δ₀ := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith only [hκ_gt, hε_le, hδ₀_pos]
        linarith
      nlinarith only [hdiv, hgap, hN_pos_all]
    -- Step B: Zhang's Lemma 4.2 gives y < (4 - η) * x (and hence x > (1/4 + δ₀) * N!)
    -- First show: if y ≥ 3 * x + n₀ AND x ≥ 2 * n₀, then y < (4 - η) * x AND y / (y + x) ≤ ...
    have hzh_bound : 2 * n₀ ≤ x → 3 * x + n₀ ≤ y → (y : ℝ) < (4 - η) * (x : ℝ) ∧
        (2 - κ) / κ * (N : ℝ) - (ε₁ / 2) * (N : ℝ) < (x : ℝ) := by
      intro hx_2n0 hy_3x
      obtain ⟨hy_mem, hN_lt_y, _⟩ := minAbove_spec hYinf N
      obtain ⟨_, hconsec⟩ := consecutive_maxBelow_minAbove h0Y hYinf N
      have hhrYX : ∀ n ≥ n₀, rep Y X n = 1 := fun n hn => by rw [rep_comm]; exact hrXY n hn
      have hrel := zhang_relations hn₀ hhrYX (maxBelow_mem h0Y) hy_mem hconsec hx_2n0 hy_3x x (le_refl x)
      have hE_YX : (∑ n ∈ Finset.range n₀, Int.natAbs ((rep Y X n : ℤ) - 1)) = E := by
        rw [← hEXY]; exact Finset.sum_congr rfl fun n _ => by rw [rep_comm]
      rw [hE_YX] at hrel
      -- From hrel: Y(y + x) ≥ 2 Y(x) - C_zh and Y(x) * X(y + x) ≥ y - C_zh
      have hY_yx : 2 * (count Y N : ℝ) - (C_zh : ℝ) ≤ (count Y (y + x) : ℝ) := by
        have h1 := (abs_le.mp hrel.1).1
        rw [count_maxBelow_eq h0Y] at h1
        have h1r : -(C_zh : ℝ) ≤ (count Y (y + x) : ℝ) - (count Y N : ℝ) - (count Y N : ℝ) := by
          have : -(C_zh : ℤ) ≤ (count Y (y + x) : ℤ) - count Y N - count Y N := h1
          exact_mod_cast this
        linarith
      have hX_yx : (y : ℝ) - (C_zh : ℝ) ≤ (count Y N : ℝ) * (count X (y + x) : ℝ) := by
        have h1 := (abs_le.mp hrel.2).1
        rw [count_maxBelow_eq h0Y] at h1
        have h1r : -(C_zh : ℝ) ≤ (count Y N : ℝ) * (count X (y + x) : ℝ) - (y : ℝ) := by
          have : -(C_zh : ℤ) ≤ (count Y N * count X (y + x) : ℤ) - y := h1
          exact_mod_cast this
        linarith
      -- Multiply by Y(N): (2 Y(N) - C_zh) * (y - C_zh) ≤ Y(N) * (X(y+x) * Y(y+x)) ≤ Y(N) * κ * (y + x)
      have hκ_yx := hκXY (y + x) (by omega)
      have hY_pos : (0 : ℝ) < (count Y N : ℝ) := by
        have : 1 ≤ count Y N := count_pos_of_mem h0Y (Nat.zero_le N)
        exact_mod_cast this
      have h2Y_pos : (0 : ℝ) ≤ 2 * (count Y N : ℝ) - (C_zh : ℝ) := by
        have hlt := lt_of_le_of_lt (le_max_right _ _) hM_cnt
        have : (M_cnt : ℝ) ≤ (count Y N : ℝ) := by exact_mod_cast hYbig
        push_cast at hlt; linarith
      have hy_pos : (0 : ℝ) ≤ (y : ℝ) - (C_zh : ℝ) := by
        have : C_zh ≤ N := by omega
        have : (C_zh : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
        have : (N : ℝ) < (y : ℝ) := by exact_mod_cast hN_lt_y
        linarith
      have hmul_ineq : (2 * (count Y N : ℝ) - (C_zh : ℝ)) * ((y : ℝ) - (C_zh : ℝ)) ≤
          (count Y N : ℝ) * (κ * ((y : ℝ) + (x : ℝ))) := by
        have h1 : (2 * (count Y N : ℝ) - (C_zh : ℝ)) * ((y : ℝ) - (C_zh : ℝ)) ≤
            (count Y (y + x) : ℝ) * ((count Y N : ℝ) * (count X (y + x) : ℝ)) :=
          mul_le_mul hY_yx hX_yx hy_pos (by positivity)
        have h2 : (count Y (y + x) : ℝ) * ((count Y N : ℝ) * (count X (y + x) : ℝ)) =
            (count Y N : ℝ) * ((count X (y + x) * count Y (y + x) : ℕ) : ℝ) := by push_cast; ring
        have h3 : ((count X (y + x) * count Y (y + x) : ℕ) : ℝ) ≤ κ * ((y : ℝ) + (x : ℝ)) := by
          simpa [Nat.cast_add] using hκ_yx
        rw [h2] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left h3 (le_of_lt hY_pos))
      -- Divide by Y(N): (2 - C_zh / Y(N)) * (y - C_zh) ≤ κ * (y + x)
      -- Note C_zh / Y(N) ≤ ε₁ / 100 and C_zh / y ≤ ε₁ / 200
      have hCzh_Y : (C_zh : ℝ) ≤ (ε₁ / 100) * (count Y N : ℝ) := by
        have hlt := lt_of_le_of_lt (le_max_left _ _) hM_cnt
        have h1 : 100 * ((C_max + C_zh + Δ_max + 2 : ℕ) : ℝ) ≤ ε₁ * (M_cnt : ℝ) := by
          linarith [(div_lt_iff₀ hε₁_pos).mp hlt]
        have hY_r : (M_cnt : ℝ) ≤ (count Y N : ℝ) := by exact_mod_cast hYbig
        have hCz_le : (C_zh : ℝ) ≤ ((C_max + C_zh + Δ_max + 2 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith only [h1, hY_r, hCz_le, hε₁_pos]
      have hCzh_y : (C_zh : ℝ) ≤ (ε₁ / 200) * (y : ℝ) := by
        have hCz_le : (C_zh : ℝ) ≤ ((Δ_max + C_max + C_zh + 10 : ℕ) : ℝ) := by push_cast; linarith
        have hN_lt_yr : (N : ℝ) < (y : ℝ) := by exact_mod_cast hN_lt_y
        nlinarith only [hCz_le, hΔ_eps, hN_lt_yr, hε₁_pos]
      have hratio : (2 - ε₁ / 50) * (y : ℝ) ≤ κ * ((y : ℝ) + (x : ℝ)) := by
        have hε_sm : ε₁ ≤ 1 / 100 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hy_nn : (0 : ℝ) ≤ (y : ℝ) := Nat.cast_nonneg y
        have h1 : (2 - ε₁ / 100) * (count Y N : ℝ) ≤ 2 * (count Y N : ℝ) - (C_zh : ℝ) := by linarith
        have h2 : (1 - ε₁ / 200) * (y : ℝ) ≤ (y : ℝ) - (C_zh : ℝ) := by linarith
        have h3 : (2 - ε₁ / 100) * (count Y N : ℝ) * ((1 - ε₁ / 200) * (y : ℝ)) ≤
            (count Y N : ℝ) * (κ * ((y : ℝ) + (x : ℝ))) :=
          le_trans (mul_le_mul h1 h2 (by nlinarith only [hε_sm, hy_nn]) h2Y_pos) hmul_ineq
        have h4 : (2 - ε₁ / 100) * (1 - ε₁ / 200) * (y : ℝ) ≤ κ * ((y : ℝ) + (x : ℝ)) := by
          nlinarith only [h3, hY_pos]
        have hcoef : 2 - ε₁ / 50 ≤ (2 - ε₁ / 100) * (1 - ε₁ / 200) := by nlinarith only [sq_nonneg ε₁]
        have h5 : (2 - ε₁ / 50) * (y : ℝ) ≤ (2 - ε₁ / 100) * (1 - ε₁ / 200) * (y : ℝ) :=
          mul_le_mul_of_nonneg_right hcoef hy_nn
        linarith
      -- From (2 - ε₁/50) y ≤ κ (y + x):
      constructor
      · -- Show y < (4 - η) * x
        by_contra hge; push_neg at hge
        have hε_245 : ε₁ ≤ (2 * (4 - η) / (5 - η) - κ) / 10 :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        have hη_lt : η < 4 := by have : η ≤ 1 / 2 := min_le_left _ _; linarith
        have h5_pos : 0 < 5 - η := by linarith
        -- Since (4 - η) x ≤ y, we have (y + x) ≤ (5 - η)/(4 - η) * y
        have h4_pos : 0 < 4 - η := by linarith
        have hy_pos' : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
        have hmul1 : (4 - η) * ((y : ℝ) + (x : ℝ)) ≤ (5 - η) * (y : ℝ) := by linarith
        have hmul2 : (2 - ε₁ / 50) * (4 - η) * (y : ℝ) ≤ κ * (5 - η) * (y : ℝ) := by
          nlinarith only [hratio, hmul1, h4_pos, hκ_gt]
        have hmul3 : (2 - ε₁ / 50) * (4 - η) ≤ κ * (5 - η) := by nlinarith only [hmul2, hy_pos']
        have hdiv : 2 * (4 - η) / (5 - η) - κ ≤ (ε₁ / 50) * (4 - η) / (5 - η) := by
          rw [sub_le_iff_le_add, div_le_iff₀ h5_pos]
          have hrew : (κ + ε₁ / 50 * (4 - η) / (5 - η)) * (5 - η) =
              κ * (5 - η) + (ε₁ / 50) * (4 - η) := by field_simp
          linarith
        have hfrac : (4 - η) / (5 - η) < 1 := (div_lt_one h5_pos).mpr (by linarith)
        have hrhs : (ε₁ / 50) * (4 - η) / (5 - η) < ε₁ := by
          rw [mul_div_assoc]; nlinarith only [hfrac, hε₁_pos]
        linarith
      · -- Show (2 - κ)/κ * N - (ε₁/2) * N < x
        have hN_lt_yr : (N : ℝ) < (y : ℝ) := by exact_mod_cast hN_lt_y
        have hκ_pos : 0 < κ := by linarith
        have hε_sm : ε₁ ≤ 1 / 100 := le_trans (min_le_right _ _) (min_le_left _ _)
        have h1' : (2 - κ - ε₁ / 50) * (N : ℝ) < κ * (x : ℝ) := by
          nlinarith only [hratio, hN_lt_yr, hε_sm, hκ_lt]
        have h2' : (2 - κ) / κ * (N : ℝ) - ε₁ / (50 * κ) * (N : ℝ) < (x : ℝ) := by
          rw [← mul_lt_mul_iff_right₀ hκ_pos]
          have hrew : ((2 - κ) / κ * (N : ℝ) - ε₁ / (50 * κ) * (N : ℝ)) * κ =
              (2 - κ - ε₁ / 50) * (N : ℝ) := by field_simp
          linarith
        have h3' : ε₁ / (50 * κ) < ε₁ / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hκ_gt, hε₁_pos]
        nlinarith only [h2', h3', hN_pos_all]
    -- Step C: Rule out x < 2 * n₀ (if x < 2 * n₀ then count Y N = count Y x ≤ 2 * n₀ < M_cnt, contradiction!)
    have hx_2n0 : 2 * n₀ ≤ x := by
      by_contra hlt; push_neg at hlt
      have hY_le : count Y N ≤ 2 * n₀ := by
        rw [← count_maxBelow_eq h0Y]
        change count Y x ≤ 2 * n₀
        have := count_le_succ Y x; omega
      have hM_gt : 2 * n₀ < M_cnt := by
        have h1 := lt_of_le_of_lt (le_max_right _ _) hM_cnt
        have h2 : (2 * n₀ : ℝ) < 10 * ((C_max + C_zh + 2 : ℕ) : ℝ) := by
          dsimp [C_zh]; push_cast; linarith
        exact_mod_cast lt_trans h2 h1
      omega
    -- Step D: Derive BOTH x > (1/4 + δ₀) N and y < (4 - η) x!
    have hx_lower : (1 / 4 + δ₀) * (N : ℝ) < (x : ℝ) := by
      by_cases h3x : 3 * x + n₀ ≤ y
      · have h1 := (hzh_bound hx_2n0 h3x).2
        have hδ_le : δ₀ ≤ ((2 - κ) / κ - 1 / 4) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        have hε_le : ε₁ ≤ δ₀ := le_trans (min_le_left _ _) (min_le_right _ _)
        nlinarith only [h1, hδ_le, hε_le, hN_pos_all, hδ₀_pos]
      · push_neg at h3x
        obtain ⟨_, hN_lt_y, _⟩ := minAbove_spec hYinf N
        have h3x_gt : N < 3 * x + n₀ := lt_trans hN_lt_y h3x
        have h3xr : (N : ℝ) < 3 * (x : ℝ) + (n₀ : ℝ) := by exact_mod_cast h3x_gt
        have hn0_sm : (n₀ : ℝ) ≤ (N : ℝ) / 16 := by
          have : 16 * n₀ ≤ N := by omega
          have : 16 * (n₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
          linarith
        have hδ_small : δ₀ ≤ 1 / 24 := min_le_left _ _
        nlinarith only [h3xr, hn0_sm, hδ_small, hN_pos_all]
    have hy_upper : (y : ℝ) < (4 - η) * (x : ℝ) := by
      by_cases h3x : 3 * x + n₀ ≤ y
      · exact (hzh_bound hx_2n0 h3x).1
      · push_neg at h3x
        have h3xr : (y : ℝ) < 3 * (x : ℝ) + (n₀ : ℝ) := by exact_mod_cast h3x
        have hη_le : η ≤ 1 / 2 := min_le_left _ _
        have hx_big : (2 * n₀ : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_2n0
        have hn0_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀
        nlinarith only [h3xr, hη_le, hx_big, hn0_pos]
    exact ⟨hx_lower, hx_upper, hy_upper⟩
  have hB_side : maxBelow B N ≤ N / 2 →
      (1 / 4 + δ₀) * (N : ℝ) < (maxBelow B N : ℝ) ∧
      (maxBelow B N : ℝ) < (3 / 8 - δ₀) * (N : ℝ) ∧
      (minAbove B N : ℝ) < (4 - η) * (maxBelow B N : ℝ) :=
    hone_side A B h0A h0B h.B_inf hr hκ hcross hA_big hB_big hAB_lo hAB_hi hA_small hB_small rfl
  have hA_side : maxBelow A N ≤ N / 2 →
      (1 / 4 + δ₀) * (N : ℝ) < (maxBelow A N : ℝ) ∧
      (maxBelow A N : ℝ) < (3 / 8 - δ₀) * (N : ℝ) ∧
      (minAbove A N : ℝ) < (4 - η) * (maxBelow A N : ℝ) :=
    hone_side B A h0B h0A h.A_inf
      (fun n hn => by rw [rep_comm]; exact hr n hn)
      (fun n hn => by simpa [mul_comm] using hκ n hn)
      (by rwa [crossing_comm])
      hB_big hA_big
      (by linarith) (by linarith) hB_small hA_small
      (Finset.sum_congr rfl fun n _ => by rw [rep_comm])
  have hnot_both : ¬ (maxBelow B N ≤ N / 2 ∧ maxBelow A N ≤ N / 2) := by
    rintro ⟨hB, hA⟩
    have h1 := (hB_side hB).2.1
    have h2 := (hA_side hA).2.1
    have hsum := (sum_maxBelow_bounds h0A h0B hr (by omega) hcross).1
    have hsum_r : (N : ℝ) ≤ (maxBelow A N : ℝ) + (maxBelow B N : ℝ) := by exact_mod_cast hsum
    nlinarith only [h1, h2, hsum_r, hN_pos_all, hδ₀_pos]
  exact ⟨hhalf_or, hnot_both, hB_side, hA_side⟩

end

end AdditiveComplementsGap
