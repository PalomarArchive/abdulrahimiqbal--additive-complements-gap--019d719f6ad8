import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# Basic Definitions, Shift Normalization, and Binary Model Sharpness

This module defines the core objects for almost perfect additive complements
`A, B ⊆ ℕ`:
* `count A n = #(A ∩ [0, n])`, `rep A B n = #{(a, b) ∈ A × B : a + b = n}`,
  and `crossing A B N = #{(a, b) ∈ A × B : a ≤ N, b ≤ N, a + b > N}`.
* `IsAlmostPerfect A B`, `upperRatio A B = limsup_{x → ∞} A(x)B(x)/x`, and
  `minExcess A B = liminf_{n → ∞} (A(n)B(n) - n)`.
* **Step 0 (Shift Normalization):** shifting `A' = A - a₀`, `B' = B - b₀` preserves
  `IsAlmostPerfect` (via `m = max a₀ b₀` and evaluating at `N_j - m`) and preserves
  `upperRatio` identically.
* **Basic Properties:** eventual uniqueness `r(n) = 1` (`n ≥ n₀`), crossing identity,
  `A(u)B(v) ≤ u + v + C₀`, `upperRatio A B ≤ 2`, and `A(N)/N → 0`.
* **Binary Model & Modular Lifts:** `Ebin`, `IsModFactorization M C₀ D₀`, Zhang's
  elementary proof of `upperRatio (2·Ebin) Ebin = 3/2`, and the 4-line squeeze
  establishing `upperRatio = 3/2`, `r(n) ≤ 1`, and `minExcess = 1` for every
  modular binary lift.
-/

open scoped BigOperators
open Filter Set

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

/-- Crossing pair count `C_{A, B}(N) = #{(a, b) ∈ A × B : a ≤ N, b ≤ N, a + b > N}`. -/
def crossing (A B : Set ℕ) (N : ℕ) : ℕ :=
  letI := Classical.decPred (· ∈ A)
  letI := Classical.decPred (· ∈ B)
  ((((Finset.range (N + 1)).filter (· ∈ A)) ×ˢ
    ((Finset.range (N + 1)).filter (· ∈ B))).filter (fun p => N < p.1 + p.2)).card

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

/-- Modular binary lift `a₀ + C₀ + 2M · E_bin` and `b₀ + D₀ + M · E_bin`. -/
def modBinaryA (a₀ M : ℕ) (C₀ : Finset ℕ) : Set ℕ :=
  {n | ∃ c ∈ C₀, ∃ e ∈ Ebin, n = a₀ + c + 2 * M * e}

def modBinaryB (b₀ M : ℕ) (D₀ : Finset ℕ) : Set ℕ :=
  {n | ∃ d ∈ D₀, ∃ e ∈ Ebin, n = b₀ + d + M * e}

/-! ### Basic properties of `count`, `rep`, `crossing` -/

lemma count_mono (A : Set ℕ) : Monotone (count A) := by
  intro m n hmn
  classical
  unfold count
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
  exact ⟨by omega, hx.2⟩

lemma count_le_succ (A : Set ℕ) (n : ℕ) : count A n ≤ n + 1 := by
  classical
  unfold count
  calc ((Finset.range (n + 1)).filter (· ∈ A)).card
      ≤ (Finset.range (n + 1)).card := Finset.card_filter_le _ _
    _ = n + 1 := Finset.card_range _

lemma count_succ (A : Set ℕ) (n : ℕ) [Decidable (n + 1 ∈ A)] :
    count A (n + 1) = count A n + if n + 1 ∈ A then 1 else 0 := by
  classical
  unfold count
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · omega

lemma count_pos_of_mem {A : Set ℕ} {a n : ℕ} (ha : a ∈ A) (han : a ≤ n) :
    0 < count A n := by
  classical
  unfold count
  rw [Finset.card_pos]
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ha⟩⟩

lemma count_tendsto_atTop {A : Set ℕ} (hA : A.Infinite) :
    Tendsto (count A) atTop atTop := by
  classical
  rw [tendsto_atTop_atTop]
  intro k
  obtain ⟨S, hSA, hSk⟩ := hA.exists_subset_card_eq k
  refine ⟨S.sup id, fun n hn => ?_⟩
  have hsub : S ⊆ (Finset.range (n + 1)).filter (· ∈ A) := by
    intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hSA hx⟩
    have hxle : x ≤ S.sup id := Finset.le_sup (f := id) hx
    omega
  simpa [count, hSk] using Finset.card_le_card hsub

lemma rep_eq_card_pairs (A B : Set ℕ) (n : ℕ) :
    rep A B n =
      (letI := Classical.decPred (· ∈ A)
       letI := Classical.decPred (· ∈ B)
       ((((Finset.range (n + 1)).filter (· ∈ A)) ×ˢ
         ((Finset.range (n + 1)).filter (· ∈ B))).filter (fun p => p.1 + p.2 = n)).card) := by
  classical
  unfold rep
  refine Finset.card_bij (fun a _ => (a, n - a)) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at ha ⊢
    exact ⟨⟨⟨ha.1.1, ha.1.2⟩, ⟨by omega, ha.2⟩⟩, by omega⟩
  · intro a₁ _ a₂ _ h
    exact (Prod.mk.inj h).1
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    refine ⟨p.1, ⟨⟨hp.1.1.1, hp.1.1.2⟩, ?_⟩, ?_⟩
    · convert hp.1.2.2 using 1; omega
    · exact Prod.ext rfl (by omega)

lemma rep_comm (A B : Set ℕ) (n : ℕ) : rep A B n = rep B A n := by
  classical
  rw [rep_eq_card_pairs, rep_eq_card_pairs]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩, rfl⟩

lemma rep_le_succ (A B : Set ℕ) (n : ℕ) : rep A B n ≤ n + 1 := by
  classical
  unfold rep
  calc (((Finset.range (n + 1)).filter (· ∈ A)).filter (fun a => n - a ∈ B)).card
      ≤ ((Finset.range (n + 1)).filter (· ∈ A)).card := Finset.card_filter_le _ _
    _ ≤ (Finset.range (n + 1)).card := Finset.card_filter_le _ _
    _ = n + 1 := Finset.card_range _

lemma rep_pos_iff (A B : Set ℕ) (n : ℕ) :
    1 ≤ rep A B n ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = n := by
  classical
  rw [rep_eq_card_pairs, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  constructor
  · rintro ⟨⟨a, b⟩, hp⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact ⟨a, hp.1.1.2, b, hp.1.2.2, hp.2⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨(a, b), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨⟨by omega, ha⟩, ⟨by omega, hb⟩⟩, hab⟩

lemma rep_le_one_iff (A B : Set ℕ) (n : ℕ) :
    rep A B n ≤ 1 ↔
      ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B,
        a₁ + b₁ = n → a₂ + b₂ = n → a₁ = a₂ ∧ b₁ = b₂ := by
  classical
  rw [rep_eq_card_pairs, Finset.card_le_one]
  constructor
  · intro h a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ h₁ h₂
    have hp₁ : (a₁, b₁) ∈ (((Finset.range (n + 1)).filter (· ∈ A)) ×ˢ
        ((Finset.range (n + 1)).filter (· ∈ B))).filter (fun p => p.1 + p.2 = n) := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨by omega, ha₁⟩, ⟨by omega, hb₁⟩⟩, h₁⟩
    have hp₂ : (a₂, b₂) ∈ (((Finset.range (n + 1)).filter (· ∈ A)) ×ˢ
        ((Finset.range (n + 1)).filter (· ∈ B))).filter (fun p => p.1 + p.2 = n) := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨by omega, ha₂⟩, ⟨by omega, hb₂⟩⟩, h₂⟩
    exact Prod.mk.inj (h (a₁, b₁) hp₁ (a₂, b₂) hp₂)
  · intro h p₁ hp₁ p₂ hp₂
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
    obtain ⟨h1, h2⟩ := h p₁.1 hp₁.1.1.2 p₁.2 hp₁.1.2.2 p₂.1 hp₂.1.1.2 p₂.2 hp₂.1.2.2 hp₁.2 hp₂.2
    exact Prod.ext h1 h2

lemma crossing_comm (A B : Set ℕ) (N : ℕ) : crossing A B N = crossing B A N := by
  classical
  unfold crossing
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩, rfl⟩

lemma IsAlmostPerfect.symm {A B : Set ℕ} (h : IsAlmostPerfect A B) : IsAlmostPerfect B A where
  A_inf := h.B_inf
  B_inf := h.A_inf
  complement := by
    obtain ⟨N₀, hN₀⟩ := h.complement
    exact ⟨N₀, fun n hn => by rw [rep_comm]; exact hN₀ n hn⟩
  excess_bdd := by
    obtain ⟨M, hM⟩ := h.excess_bdd
    refine ⟨M, fun N => ?_⟩
    obtain ⟨n, hn, hle⟩ := hM N
    exact ⟨n, hn, by simpa [mul_comm] using hle⟩

/-- Fundamental rectangle decomposition:
`A(N) B(N) = ∑_{n ≤ N} r(n) + C(N)`. -/
theorem count_mul_eq_sum_rep_add_crossing (A B : Set ℕ) (N : ℕ) :
    count A N * count B N = (∑ n ∈ Finset.range (N + 1), rep A B n) + crossing A B N := by
  classical
  set SA := (Finset.range (N + 1)).filter (· ∈ A)
  set SB := (Finset.range (N + 1)).filter (· ∈ B)
  have hcard : count A N * count B N = (SA ×ˢ SB).card := by
    simp [count, SA, SB, Finset.card_product]
  rw [hcard]
  have hsplit : (SA ×ˢ SB).card =
      ((SA ×ˢ SB).filter (fun p => p.1 + p.2 ≤ N)).card +
      ((SA ×ˢ SB).filter (fun p => N < p.1 + p.2)).card := by
    have := Finset.card_filter_add_card_filter_not (s := SA ×ˢ SB)
      (p := fun p => p.1 + p.2 ≤ N)
    simpa [not_le] using this.symm
  rw [hsplit]
  have hcross : ((SA ×ˢ SB).filter (fun p => N < p.1 + p.2)).card = crossing A B N := rfl
  rw [hcross]
  congr 1
  have hfiber : ((SA ×ˢ SB).filter (fun p => p.1 + p.2 ≤ N)).card =
      ∑ n ∈ Finset.range (N + 1),
        (((SA ×ˢ SB).filter (fun p => p.1 + p.2 ≤ N)).filter (fun p => p.1 + p.2 = n)).card :=
    Finset.card_eq_sum_card_fiberwise fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      omega
  rw [hfiber]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [rep_eq_card_pairs]
  have hnle : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, SA, SB]
  constructor
  · rintro ⟨⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, _⟩, hab⟩
    exact ⟨⟨⟨by omega, ha⟩, ⟨by omega, hb⟩⟩, hab⟩
  · rintro ⟨⟨⟨_, ha⟩, ⟨_, hb⟩⟩, hab⟩
    exact ⟨⟨⟨⟨by omega, ha⟩, ⟨by omega, hb⟩⟩, by omega⟩, hab⟩

/-- Rectangle upper bound `A(u) B(v) ≤ ∑_{n ≤ u+v} r(n)`. -/
lemma count_mul_le_sum_rep (A B : Set ℕ) (u v : ℕ) :
    count A u * count B v ≤ ∑ n ∈ Finset.range (u + v + 1), rep A B n := by
  classical
  set SA := (Finset.range (u + 1)).filter (· ∈ A)
  set SB := (Finset.range (v + 1)).filter (· ∈ B)
  have hcard : count A u * count B v = (SA ×ˢ SB).card := by
    simp [count, SA, SB, Finset.card_product]
  rw [hcard]
  have hfiber : (SA ×ˢ SB).card =
      ∑ n ∈ Finset.range (u + v + 1), ((SA ×ˢ SB).filter (fun p => p.1 + p.2 = n)).card :=
    Finset.card_eq_sum_card_fiberwise fun p hp => by
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range, SA, SB] at hp ⊢
      omega
  rw [hfiber]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [rep_eq_card_pairs]
  apply Finset.card_le_card
  intro ⟨a, b⟩ hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, SA, SB] at hp ⊢
  exact ⟨⟨⟨by omega, hp.1.1.2⟩, ⟨by omega, hp.1.2.2⟩⟩, hp.2⟩

/-- Eventual uniqueness of representations for almost perfect additive complements. -/
theorem eventual_unique_rep {A B : Set ℕ} (h : IsAlmostPerfect A B) :
    ∃ n₀ ≥ 1, ∀ n ≥ n₀, rep A B n = 1 := by
  obtain ⟨N₀, hN₀⟩ := h.complement
  obtain ⟨M, hM⟩ := h.excess_bdd
  -- For every N ≥ N₀, ∑_{k ∈ [N₀, N]} (r(k) - 1) ≤ A(N)B(N) - N + N₀ - 1
  have hpart : ∀ N ≥ N₀,
      ((∑ k ∈ Finset.Ico N₀ (N + 1), (rep A B k - 1) : ℕ) : ℤ) ≤
        ((count A N * count B N : ℤ) - N) + N₀ := by
    intro N hN
    have hrect := count_mul_eq_sum_rep_add_crossing A B N
    have hsum_split : ∑ k ∈ Finset.range (N + 1), rep A B k =
        (∑ k ∈ Finset.range N₀, rep A B k) + ∑ k ∈ Finset.Ico N₀ (N + 1), rep A B k := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : N₀ ≤ N + 1)]
    have hIco : ∑ k ∈ Finset.Ico N₀ (N + 1), rep A B k =
        (∑ k ∈ Finset.Ico N₀ (N + 1), (rep A B k - 1)) + (N + 1 - N₀) := by
      have h1 : ∀ k ∈ Finset.Ico N₀ (N + 1), rep A B k = (rep A B k - 1) + 1 := by
        intro k hk
        have := hN₀ k (Finset.mem_Ico.mp hk).1
        omega
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
          smul_eq_mul, mul_one]
    omega
  -- Hence the partial sums of (r(k) - 1) for k ≥ N₀ are uniformly bounded by (M + N₀).toNat
  have hbdd : ∀ N ≥ N₀, ∑ k ∈ Finset.Ico N₀ (N + 1), (rep A B k - 1) ≤ (M + N₀).toNat := by
    intro N hN
    obtain ⟨n, hn, hle⟩ := hM N
    have hmono : ∑ k ∈ Finset.Ico N₀ (N + 1), (rep A B k - 1) ≤
        ∑ k ∈ Finset.Ico N₀ (n + 1), (rep A B k - 1) := by
      apply Finset.sum_le_sum_of_subset
      intro k hk
      simp only [Finset.mem_Ico] at hk ⊢
      omega
    have hpn := hpart n (by omega)
    omega
  -- A nondecreasing sequence of naturals bounded above is eventually constant
  let S : ℕ → ℕ := fun m => ∑ k ∈ Finset.Ico N₀ (N₀ + m), (rep A B k - 1)
  have hS_mono : Monotone S := by
    intro a b hab
    apply Finset.sum_le_sum_of_subset
    intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  have hS_bdd : ∀ m, S m ≤ (M + N₀).toNat := by
    intro m
    rcases m with _ | m
    · simp [S]
    · simpa [S, Nat.add_assoc] using hbdd (N₀ + m) (by omega)
  have hmax : ∃ m₀, ∀ m ≥ m₀, S m = S m₀ := by
    have hne : (Set.range S).Nonempty := ⟨S 0, 0, rfl⟩
    have hfin : (Set.range S).Finite :=
      (Set.finite_Iic (M + N₀).toNat).subset (by rintro _ ⟨m, rfl⟩; exact hS_bdd m)
    obtain ⟨y, hy_mem, hy_max⟩ := hfin.toFinset.exists_max_image id (by simpa using hne)
    rw [Set.Finite.mem_toFinset] at hy_mem
    obtain ⟨m₀, rfl⟩ := hy_mem
    refine ⟨m₀, fun m hm => ?_⟩
    have h1 : S m₀ ≤ S m := hS_mono hm
    have h2 : S m ≤ S m₀ := hy_max (S m) (hfin.mem_toFinset.mpr ⟨m, rfl⟩)
    omega
  obtain ⟨m₀, hm₀⟩ := hmax
  refine ⟨max 1 (N₀ + m₀), le_max_left _ _, fun n hn => ?_⟩
  have hge : N₀ ≤ n := by omega
  have h1 := hN₀ n hge
  have hm : n - N₀ ≥ m₀ := by omega
  have hS1 := hm₀ (n - N₀) hm
  have hS2 := hm₀ (n - N₀ + 1) (by omega)
  have hstep : S (n - N₀ + 1) = S (n - N₀) + (rep A B n - 1) := by
    simp only [S]
    have heq : N₀ + (n - N₀ + 1) = (N₀ + (n - N₀)) + 1 := by omega
    rw [heq, Finset.sum_Ico_succ_top (by omega)]
    have heq2 : N₀ + (n - N₀) = n := by omega
    rw [heq2]
  omega

/-- Exact crossing-count formula for `N ≥ n₀`. -/
lemma crossing_eq_excess_sub {A B : Set ℕ} {n₀ : ℕ}
    (hr : ∀ n ≥ n₀, rep A B n = 1) {N : ℕ} (hN : n₀ ≤ N) :
    (crossing A B N : ℤ) =
      ((count A N * count B N : ℤ) - N) - 1 -
        ∑ k ∈ Finset.range n₀, ((rep A B k : ℤ) - 1) := by
  have hrect := count_mul_eq_sum_rep_add_crossing A B N
  have hsplit : ∑ k ∈ Finset.range (N + 1), rep A B k =
      (∑ k ∈ Finset.range n₀, rep A B k) + ∑ k ∈ Finset.Ico n₀ (N + 1), rep A B k := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : n₀ ≤ N + 1)]
  have htail : ∑ k ∈ Finset.Ico n₀ (N + 1), rep A B k = N + 1 - n₀ := by
    have h1 : ∀ k ∈ Finset.Ico n₀ (N + 1), rep A B k = 1 :=
      fun k hk => hr k (Finset.mem_Ico.mp hk).1
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  have hcast : (∑ k ∈ Finset.range n₀, ((rep A B k : ℤ) - 1)) =
      (∑ k ∈ Finset.range n₀, (rep A B k : ℤ)) - n₀ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hcast]
  have hrect_z : (count A N * count B N : ℤ) =
      (∑ k ∈ Finset.range n₀, (rep A B k : ℤ)) + (N + 1 - n₀ : ℕ) + (crossing A B N : ℤ) := by
    have := congrArg (fun t : ℕ => (t : ℤ)) hrect
    rw [hsplit, htail] at this
    push_cast at this
    exact this
  omega

/-- Linear upper bound `A(u) B(v) ≤ u + v + C₀`. -/
lemma count_mul_le_add_const {A B : Set ℕ} {n₀ : ℕ}
    (hr : ∀ n ≥ n₀, rep A B n = 1) :
    ∃ C₀ : ℕ, ∀ u v : ℕ, count A u * count B v ≤ u + v + C₀ := by
  refine ⟨(∑ k ∈ Finset.range n₀, rep A B k) + 1, fun u v => ?_⟩
  have h1 := count_mul_le_sum_rep A B u v
  by_cases huv : u + v + 1 ≤ n₀
  · have hsub : ∑ n ∈ Finset.range (u + v + 1), rep A B n ≤ ∑ k ∈ Finset.range n₀, rep A B k :=
      Finset.sum_le_sum_of_subset (Finset.range_mono huv)
    omega
  · push_neg at huv
    rw [← Finset.sum_range_add_sum_Ico _ (le_of_lt huv)] at h1
    have htail : ∑ k ∈ Finset.Ico n₀ (u + v + 1), rep A B k = u + v + 1 - n₀ := by
      have h2 : ∀ k ∈ Finset.Ico n₀ (u + v + 1), rep A B k = 1 :=
        fun k hk => hr k (Finset.mem_Ico.mp hk).1
      rw [Finset.sum_congr rfl h2, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    omega

/-- The excess `A(n)B(n) - n` is bounded below for additive complements, and attains its
exact integer `liminf` infinitely often. -/
theorem exists_minExcess_spec {A B : Set ℕ} (h : IsAlmostPerfect A B) :
    ∃ L : ℤ,
      (∃ N₁ : ℕ, ∀ n ≥ N₁, L ≤ (count A n * count B n : ℤ) - n) ∧
      (∀ N : ℕ, ∃ n ≥ N, (count A n * count B n : ℤ) - n = L) ∧
      minExcess A B = L := by
  obtain ⟨n₀, hn₀_pos, hr⟩ := eventual_unique_rep h
  obtain ⟨M, hM⟩ := h.excess_bdd
  -- Lower bound: for all n ≥ n₀, excess(n) ≥ 1 + ∑_{k < n₀} (r(k) - 1)
  let c₀ : ℤ := ∑ k ∈ Finset.range n₀, ((rep A B k : ℤ) - 1)
  have hlb : ∀ n ≥ n₀, 1 + c₀ ≤ (count A n * count B n : ℤ) - n := by
    intro n hn
    have hc := crossing_eq_excess_sub hr hn
    have hnn : (0 : ℤ) ≤ crossing A B n := Nat.cast_nonneg _
    dsimp [c₀]
    omega
  -- Look at the nonempty set of integers attained infinitely often or boundedly
  let P : ℤ → Prop := fun m => ∀ N : ℕ, ∃ n ≥ N, (count A n * count B n : ℤ) - n ≤ m
  have hP_M : P M := hM
  -- Translate to ℕ by subtracting (1 + c₀)
  let Q : ℕ → Prop := fun k => P (1 + c₀ + k)
  have hQ_ex : ∃ k : ℕ, Q k := by
    refine ⟨(M - (1 + c₀)).toNat, fun N => ?_⟩
    obtain ⟨n, hn, hle⟩ := hM N
    exact ⟨n, hn, by omega⟩
  classical
  let k₀ := Nat.find hQ_ex
  have hk₀ : Q k₀ := Nat.find_spec hQ_ex
  let L : ℤ := 1 + c₀ + k₀
  have hge : ∃ N₁ : ℕ, ∀ n ≥ N₁, L ≤ (count A n * count B n : ℤ) - n := by
    by_cases hk0 : k₀ = 0
    · exact ⟨n₀, fun n hn => by simpa [L, hk0] using hlb n hn⟩
    · have hnot : ¬ Q (k₀ - 1) := Nat.find_min hQ_ex (by omega)
      simp only [Q, P, not_forall, not_exists, not_and, not_le] at hnot
      obtain ⟨N₁, hN₁⟩ := hnot
      refine ⟨N₁, fun n hn => ?_⟩
      have := hN₁ n hn
      omega
  obtain ⟨N₁, hN₁⟩ := hge
  have hio : ∀ N : ℕ, ∃ n ≥ N, (count A n * count B n : ℤ) - n = L := by
    intro N
    obtain ⟨n, hn, hle⟩ := hk₀ (max N N₁)
    have hge_n := hN₁ n (le_trans (le_max_right _ _) hn)
    exact ⟨n, le_trans (le_max_left _ _) hn, le_antisymm hle hge_n⟩
  refine ⟨L, ⟨N₁, hN₁⟩, hio, ?_⟩
  -- Prove minExcess A B = L
  unfold minExcess
  apply le_antisymm
  · apply Filter.liminf_le_of_frequently_le
    · rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, hn, heq⟩ := hio N
      exact ⟨n, hn, le_of_eq heq⟩
    · refine ⟨1 + c₀, ?_⟩
      rw [Filter.eventually_map, Filter.eventually_atTop]
      exact ⟨n₀, hlb⟩
  · apply Filter.le_liminf_of_le
    · refine ⟨M, fun a ha => ?_⟩
      rw [Filter.eventually_map, Filter.eventually_atTop] at ha
      obtain ⟨N₂, hN₂⟩ := ha
      obtain ⟨m, hm, hle⟩ := hM N₂
      have h1 : a ≤ (count A m * count B m : ℤ) - m := hN₂ m hm
      omega
    · rw [Filter.eventually_atTop]
      exact ⟨N₁, hN₁⟩

/-- Real-variable `upperRatio` is bounded below by `0`. -/
lemma upperRatio_bddBelow (A B : Set ℕ) :
    IsCoboundedUnder (· ≤ ·) atTop
      (fun x : ℝ => ((count A ⌊x⌋₊ * count B ⌊x⌋₊ : ℕ) : ℝ) / x) := by
  refine ⟨0, fun a ha => ?_⟩
  rw [Filter.eventually_map, Filter.eventually_atTop] at ha
  obtain ⟨X, hX⟩ := ha
  have hx := hX (max 1 X) (le_max_right _ _)
  have hnn : (0 : ℝ) ≤ ((count A ⌊max 1 X⌋₊ * count B ⌊max 1 X⌋₊ : ℕ) : ℝ) / max 1 X := by
    have : (0 : ℝ) < max 1 X := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    positivity
  exact le_trans hnn hx

lemma upperRatio_bddAbove {A B : Set ℕ} (h : IsAlmostPerfect A B) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun x : ℝ => ((count A ⌊x⌋₊ * count B ⌊x⌋₊ : ℕ) : ℝ) / x) := by
  obtain ⟨n₀, _, hr⟩ := eventual_unique_rep h
  obtain ⟨C₀, hC₀⟩ := count_mul_le_add_const hr
  refine ⟨2 + C₀, ?_⟩
  rw [Filter.eventually_map, Filter.eventually_atTop]
  refine ⟨1, fun x hx => ?_⟩
  dsimp only
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hmul : ((count A ⌊x⌋₊ * count B ⌊x⌋₊ : ℕ) : ℝ) ≤ 2 * x + C₀ := by
    have hnat := hC₀ ⌊x⌋₊ ⌊x⌋₊
    have hcast : ((count A ⌊x⌋₊ * count B ⌊x⌋₊ : ℕ) : ℝ) ≤ ((⌊x⌋₊ + ⌊x⌋₊ + C₀ : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast ⊢
    linarith
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < x)]
  nlinarith

theorem upperRatio_le_two {A B : Set ℕ} (h : IsAlmostPerfect A B) :
    upperRatio A B ≤ 2 := by
  obtain ⟨n₀, _, hr⟩ := eventual_unique_rep h
  obtain ⟨C₀, hC₀⟩ := count_mul_le_add_const hr
  refine le_of_forall_pos_le_add fun ε hε => ?_
  unfold upperRatio
  apply Filter.limsup_le_of_le (upperRatio_bddBelow A B)
  rw [Filter.eventually_atTop]
  refine ⟨max 1 ((C₀ : ℝ) / ε), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (C₀ : ℝ) / ε ≤ x := le_trans (le_max_right _ _) hx
  have hfloor : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hnat := hC₀ ⌊x⌋₊ ⌊x⌋₊
  have hcast : ((count A ⌊x⌋₊ * count B ⌊x⌋₊ : ℕ) : ℝ) ≤ 2 * x + C₀ := by
    have : ((count A ⌊x⌋₊ * count B ⌊x⌋₊ : ℕ) : ℝ) ≤ ((⌊x⌋₊ + ⌊x⌋₊ + C₀ : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at this ⊢
    linarith
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < x)]
  have hC : (C₀ : ℝ) ≤ ε * x := by linarith [(div_le_iff₀ hε).mp hx2]
  linarith

lemma upperRatio_comm (A B : Set ℕ) : upperRatio A B = upperRatio B A := by
  unfold upperRatio
  congr 1
  ext x
  simp [mul_comm]

lemma exists_kappa_of_upperRatio_lt {A B : Set ℕ} (h : IsAlmostPerfect A B)
    {c : ℝ} (hc : upperRatio A B < c) :
    ∃ κ : ℝ, upperRatio A B < κ ∧ κ < c ∧
      ∃ N₁ : ℕ, ∀ n ≥ N₁, ((count A n * count B n : ℕ) : ℝ) ≤ κ * n := by
  let κ := (upperRatio A B + c) / 2
  have h1 : upperRatio A B < κ := by dsimp [κ]; linarith
  have h2 : κ < c := by dsimp [κ]; linarith
  have hev : ∀ᶠ x : ℝ in atTop,
      ((count A ⌊x⌋₊ * count B ⌊x⌋₊ : ℕ) : ℝ) / x < κ :=
    Filter.eventually_lt_of_limsup_lt h1 (upperRatio_bddAbove h)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X, hX⟩ := hev
  refine ⟨κ, h1, h2, max 1 (Nat.ceil X), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnx : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (by exact_mod_cast le_trans (le_max_right _ _) hn)
  have hlt := hX (n : ℝ) hnx
  rw [Nat.floor_natCast] at hlt
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  exact le_of_lt ((div_lt_iff₀ hnpos).mp hlt)

lemma upperRatio_ge_of_frequently {A B : Set ℕ} (h : IsAlmostPerfect A B)
    {c : ℝ} (hf : ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ c ≤ ((count A n * count B n : ℕ) : ℝ) / n) :
    c ≤ upperRatio A B := by
  unfold upperRatio
  apply Filter.le_limsup_of_frequently_le
  · rw [Filter.frequently_atTop]
    intro X
    obtain ⟨n, hn, hn1, hle⟩ := hf (Nat.ceil (max 1 X))
    refine ⟨(n : ℝ), ?_, ?_⟩
    · have : max 1 X ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
      exact le_trans (le_max_right _ _) this
    · simpa [Nat.floor_natCast] using hle
  · exact upperRatio_bddAbove h

/-! ### Step 0: Shift Normalization (`A' = A - a₀`, `B' = B - b₀`) -/

lemma count_shiftSet (A : Set ℕ) (a₀ n : ℕ) (ha₀ : ∀ a ∈ A, a₀ ≤ a) :
    count (shiftSet A a₀) n = count A (n + a₀) := by
  classical
  unfold count shiftSet
  refine Finset.card_bij (fun x _ => x + a₀) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_setOf_eq] at hx ⊢
    exact ⟨by omega, hx.2⟩
  · intro x₁ _ x₂ _ h
    omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_setOf_eq] at ha ⊢
    have hge := ha₀ a ha.2
    refine ⟨a - a₀, ⟨by omega, ?_⟩, by omega⟩
    have : a - a₀ + a₀ = a := by omega
    rw [this]; exact ha.2

lemma rep_shiftSet (A B : Set ℕ) (a₀ b₀ n : ℕ)
    (ha₀ : ∀ a ∈ A, a₀ ≤ a) (hb₀ : ∀ b ∈ B, b₀ ≤ b) :
    rep (shiftSet A a₀) (shiftSet B b₀) n = rep A B (n + a₀ + b₀) := by
  classical
  rw [rep_eq_card_pairs, rep_eq_card_pairs]
  refine Finset.card_bij (fun p _ => (p.1 + a₀, p.2 + b₀)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, shiftSet,
      Set.mem_setOf_eq] at hp ⊢
    exact ⟨⟨⟨by omega, hp.1.1.2⟩, ⟨by omega, hp.1.2.2⟩⟩, by omega⟩
  · intro p₁ _ p₂ _ h
    have h1 := Prod.mk.inj h
    exact Prod.ext (by omega) (by omega)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, shiftSet,
      Set.mem_setOf_eq] at hp ⊢
    have ha := ha₀ p.1 hp.1.1.2
    have hb := hb₀ p.2 hp.1.2.2
    refine ⟨(p.1 - a₀, p.2 - b₀), ⟨⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩, by omega⟩, ?_⟩
    · have : p.1 - a₀ + a₀ = p.1 := by omega
      rw [this]; exact hp.1.1.2
    · have : p.2 - b₀ + b₀ = p.2 := by omega
      rw [this]; exact hp.1.2.2
    · exact Prod.ext (by omega) (by omega)

lemma rep_eq_zero_of_lt_min_add {A B : Set ℕ} {a₀ b₀ n : ℕ}
    (ha₀ : ∀ a ∈ A, a₀ ≤ a) (hb₀ : ∀ b ∈ B, b₀ ≤ b) (hn : n < a₀ + b₀) :
    rep A B n = 0 := by
  by_contra hne
  have h1 : 1 ≤ rep A B n := Nat.one_le_iff_ne_zero.mpr hne
  obtain ⟨a, ha, b, hb, hab⟩ := (rep_pos_iff A B n).mp h1
  have := ha₀ a ha
  have := hb₀ b hb
  omega

/-- **Step 0a:** Shifting by `(a₀, b₀) = (min A, min B)` preserves `IsAlmostPerfect`
and places `0 ∈ A' ∩ B'`. -/
theorem shift_isAlmostPerfect {A B : Set ℕ} (h : IsAlmostPerfect A B) :
    let a₀ := sInf A
    let b₀ := sInf B
    0 ∈ shiftSet A a₀ ∧ 0 ∈ shiftSet B b₀ ∧
    IsAlmostPerfect (shiftSet A a₀) (shiftSet B b₀) := by
  intro a₀ b₀
  have hAne : A.Nonempty := h.A_inf.nonempty
  have hBne : B.Nonempty := h.B_inf.nonempty
  have ha₀_mem : a₀ ∈ A := Nat.sInf_mem hAne
  have hb₀_mem : b₀ ∈ B := Nat.sInf_mem hBne
  have ha₀_le : ∀ a ∈ A, a₀ ≤ a := fun a ha => Nat.sInf_le ha
  have hb₀_le : ∀ b ∈ B, b₀ ≤ b := fun b hb => Nat.sInf_le hb
  refine ⟨by simpa [shiftSet] using ha₀_mem, by simpa [shiftSet] using hb₀_mem, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- A' infinite
    intro hfin
    have hsub : A ⊆ (· + a₀) '' shiftSet A a₀ := by
      intro a ha
      exact ⟨a - a₀, by simp [shiftSet]; have := ha₀_le a ha; rwa [Nat.sub_add_cancel this],
        Nat.sub_add_cancel (ha₀_le a ha)⟩
    exact h.A_inf ((hfin.image (· + a₀)).subset hsub)
  · -- B' infinite
    intro hfin
    have hsub : B ⊆ (· + b₀) '' shiftSet B b₀ := by
      intro b hb
      exact ⟨b - b₀, by simp [shiftSet]; have := hb₀_le b hb; rwa [Nat.sub_add_cancel this],
        Nat.sub_add_cancel (hb₀_le b hb)⟩
    exact h.B_inf ((hfin.image (· + b₀)).subset hsub)
  · -- complement
    obtain ⟨N₀, hN₀⟩ := h.complement
    refine ⟨N₀, fun n hn => ?_⟩
    rw [rep_shiftSet A B a₀ b₀ n ha₀_le hb₀_le]
    exact hN₀ (n + a₀ + b₀) (by omega)
  · -- almost perfect via m = max a₀ b₀ and N' = N - m
    obtain ⟨M, hM⟩ := h.excess_bdd
    let m := max a₀ b₀
    refine ⟨M + m, fun N => ?_⟩
    obtain ⟨n, hn, hle⟩ := hM (N + m)
    refine ⟨n - m, by omega, ?_⟩
    rw [count_shiftSet A a₀ (n - m) ha₀_le, count_shiftSet B b₀ (n - m) hb₀_le]
    have hA_le : count A (n - m + a₀) ≤ count A n := count_mono A (by omega)
    have hB_le : count B (n - m + b₀) ≤ count B n := count_mono B (by omega)
    have hmul : (count A (n - m + a₀) * count B (n - m + b₀) : ℤ) ≤ count A n * count B n := by
      exact_mod_cast Nat.mul_le_mul hA_le hB_le
    omega

/-- **Step 0b:** Shifting by `(a₀, b₀) = (min A, min B)` preserves `upperRatio` identically. -/
theorem shift_upperRatio_eq {A B : Set ℕ} (h : IsAlmostPerfect A B) :
    upperRatio (shiftSet A (sInf A)) (shiftSet B (sInf B)) = upperRatio A B := by
  set a₀ := sInf A
  set b₀ := sInf B
  have ha₀_le : ∀ a ∈ A, a₀ ≤ a := fun a ha => Nat.sInf_le ha
  have hb₀_le : ∀ b ∈ B, b₀ ≤ b := fun b hb => Nat.sInf_le hb
  have h' : IsAlmostPerfect (shiftSet A a₀) (shiftSet B b₀) := (shift_isAlmostPerfect h).2.2
  let m : ℕ := max a₀ b₀
  apply le_antisymm
  · -- Λ(A', B') ≤ Λ(A, B)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hlt : upperRatio A B < upperRatio A B + ε / 2 := by linarith
    obtain ⟨κ, _, hκ, N₁, hN₁⟩ := exists_kappa_of_upperRatio_lt h hlt
    unfold upperRatio
    apply Filter.limsup_le_of_le (upperRatio_bddBelow _ _)
    rw [Filter.eventually_atTop]
    -- For large x, A'(⌊x⌋) B'(⌊x⌋) / x ≤ A(⌊x⌋+m) B(⌊x⌋+m) / x ≤ κ (⌊x⌋+m) / x ≤ κ + ε/2
    have hκ_pos : 0 ≤ κ := by
      have h0 : 0 ≤ upperRatio A B := by
        unfold upperRatio
        apply Filter.le_limsup_of_frequently_le
        · rw [Filter.frequently_atTop]
          exact fun X => ⟨max 1 X, le_max_right _ _, by positivity⟩
        · exact upperRatio_bddAbove h
      linarith
    refine ⟨max (max 1 (N₁ : ℝ)) (2 * (κ + 1) * (m : ℝ) / ε + 1), fun x hx => ?_⟩
    have hx1 : 1 ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx)
    have hxN : (N₁ : ℝ) ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
    have hxm : 2 * (κ + 1) * (m : ℝ) / ε + 1 ≤ x := le_trans (le_max_right _ _) hx
    have hn : N₁ ≤ ⌊x⌋₊ + m := by
      have hfl : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
      have : (N₁ : ℝ) < (⌊x⌋₊ + m + 1 : ℝ) := by linarith
      have hnat : N₁ < ⌊x⌋₊ + m + 1 := by exact_mod_cast this
      omega
    rw [count_shiftSet A a₀ _ ha₀_le, count_shiftSet B b₀ _ hb₀_le]
    have hA_le : count A (⌊x⌋₊ + a₀) ≤ count A (⌊x⌋₊ + m) := count_mono A (by omega)
    have hB_le : count B (⌊x⌋₊ + b₀) ≤ count B (⌊x⌋₊ + m) := count_mono B (by omega)
    have hmul : ((count A (⌊x⌋₊ + a₀) * count B (⌊x⌋₊ + b₀) : ℕ) : ℝ) ≤ κ * (⌊x⌋₊ + m : ℕ) := by
      calc ((count A (⌊x⌋₊ + a₀) * count B (⌊x⌋₊ + b₀) : ℕ) : ℝ)
          ≤ ((count A (⌊x⌋₊ + m) * count B (⌊x⌋₊ + m) : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul hA_le hB_le
        _ ≤ κ * (⌊x⌋₊ + m : ℕ) := hN₁ (⌊x⌋₊ + m) hn
    have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < x)]
    have hm_err : κ * (m : ℝ) ≤ (ε / 2) * x := by
      have : 2 * (κ + 1) * (m : ℝ) ≤ ε * x := by
        have := (div_le_iff₀ hε).mp (by linarith : 2 * (κ + 1) * (m : ℝ) / ε ≤ x)
        linarith
      nlinarith
    push_cast at hmul ⊢
    nlinarith
  · -- Λ(A, B) ≤ Λ(A', B')
    unfold upperRatio
    apply Filter.limsup_le_limsup
    · rw [Filter.eventually_atTop]
      refine ⟨max 1 (m : ℝ), fun x hx => ?_⟩
      have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
      have hxm : (m : ℝ) ≤ x := le_trans (le_max_right _ _) hx
      have hfl_ge : m ≤ ⌊x⌋₊ := Nat.le_floor hxm
      have hA_le : count A ⌊x⌋₊ ≤ count (shiftSet A a₀) ⌊x⌋₊ := by
        rw [count_shiftSet A a₀ _ ha₀_le]
        exact count_mono A (by omega)
      have hB_le : count B ⌊x⌋₊ ≤ count (shiftSet B b₀) ⌊x⌋₊ := by
        rw [count_shiftSet B b₀ _ hb₀_le]
        exact count_mono B (by omega)
      gcongr
    · exact upperRatio_bddBelow _ _
    · exact upperRatio_bddAbove h'

lemma not_mem_of_crossing_le {A B : Set ℕ} {N C : ℕ}
    (hcross : crossing A B N ≤ C) (hA : C + 1 < count A N) (hB : C + 1 < count B N) :
    N ∉ A ∧ N ∉ B := by
  classical
  constructor
  · intro hNA
    -- Every b ∈ B ∩ [1, N] forms a crossing pair (N, b)
    let SB := ((Finset.range (N + 1)).filter (· ∈ B)).erase 0
    have hcard : SB.card ≥ count B N - 1 := by
      dsimp [SB, count]
      exact Finset.pred_card_le_card_erase
    have hinj : SB.card ≤ crossing A B N := by
      unfold crossing
      have h1 : (SB.image (fun b => (N, b))).card ≤
          ((((Finset.range (N + 1)).filter (· ∈ A)) ×ˢ
            ((Finset.range (N + 1)).filter (· ∈ B))).filter (fun p => N < p.1 + p.2)).card := by
        apply Finset.card_le_card
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨b, hb, rfl⟩
        simp only [SB, Finset.mem_erase, Finset.mem_filter, Finset.mem_range,
          Finset.mem_product] at hb ⊢
        exact ⟨⟨⟨by omega, hNA⟩, hb.2⟩, by omega⟩
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)] at h1
      exact h1
    omega
  · intro hNB
    let SA := ((Finset.range (N + 1)).filter (· ∈ A)).erase 0
    have hcard : SA.card ≥ count A N - 1 := by
      dsimp [SA, count]
      exact Finset.pred_card_le_card_erase
    have hinj : SA.card ≤ crossing A B N := by
      unfold crossing
      have h1 : (SA.image (fun a => (a, N))).card ≤
          ((((Finset.range (N + 1)).filter (· ∈ A)) ×ˢ
            ((Finset.range (N + 1)).filter (· ∈ B))).filter (fun p => N < p.1 + p.2)).card := by
        apply Finset.card_le_card
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
        simp only [SA, Finset.mem_erase, Finset.mem_filter, Finset.mem_range,
          Finset.mem_product] at ha ⊢
        exact ⟨⟨ha.2, ⟨by omega, hNB⟩⟩, by omega⟩
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)] at h1
      exact h1
    omega

/-! ### The Canonical Binary Model `Ebin` and Modular Lifts (`Λ = 3/2`) -/

lemma zero_mem_Ebin : 0 ∈ Ebin := by
  intro k; simp

lemma Ebin_rec_iff (n : ℕ) :
    n ∈ Ebin ↔ n % 4 < 2 ∧ n / 4 ∈ Ebin := by
  constructor
  · intro hn
    refine ⟨by simpa using hn 0, fun k => ?_⟩
    have := hn (k + 1)
    rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this
  · rintro ⟨h0, hq⟩ k
    rcases k with _ | k
    · simpa using h0
    · rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact hq k

lemma Ebin_base4_bij (n : ℕ) :
    ∃! p : ℕ × ℕ, p.1 ∈ Ebin ∧ p.2 ∈ Ebin ∧ 2 * p.1 + p.2 = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hne
    · refine ⟨(0, 0), ⟨zero_mem_Ebin, zero_mem_Ebin, rfl⟩, ?_⟩
      rintro ⟨a, b⟩ ⟨_, _, hab⟩
      exact Prod.ext (by omega) (by omega)
    · have hlt : n / 4 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by omega)
      obtain ⟨⟨a', b'⟩, ⟨ha', hb', hab'⟩, huniq⟩ := ih (n / 4) hlt
      let d1 : ℕ := (n % 4) / 2
      let d0 : ℕ := (n % 4) % 2
      have hd1 : d1 < 2 := by dsimp [d1]; omega
      have hd0 : d0 < 2 := by dsimp [d0]; omega
      refine ⟨(4 * a' + d1, 4 * b' + d0), ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [Ebin_rec_iff]
        refine ⟨by omega, ?_⟩
        have : (4 * a' + d1) / 4 = a' := by omega
        rwa [this]
      · rw [Ebin_rec_iff]
        refine ⟨by omega, ?_⟩
        have : (4 * b' + d0) / 4 = b' := by omega
        rwa [this]
      · dsimp [d1, d0]; omega
      · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
        rw [Ebin_rec_iff] at ha hb
        have hq : 2 * (a / 4) + (b / 4) = n / 4 := by omega
        have heq := huniq (a / 4, b / 4) ⟨ha.2, hb.2, hq⟩
        have h1 := (Prod.mk.inj heq).1
        have h2 := (Prod.mk.inj heq).2
        dsimp [d1, d0]
        exact Prod.ext (by omega) (by omega)

/-- Bijection `v ↦ a_v = ∑ bit_i(v) 4^i` listing `Ebin` in strictly increasing order. -/
def binToFour : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
    4 * binToFour ((n + 1) / 2) + (n + 1) % 2

lemma binToFour_eq (n : ℕ) : binToFour n = 4 * binToFour (n / 2) + n % 2 := by
  cases n with
  | zero => simp [binToFour]
  | succ k => simp [binToFour]

lemma binToFour_mem_Ebin (v : ℕ) : binToFour v ∈ Ebin := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    rcases eq_or_ne v 0 with rfl | hne
    · simp [binToFour, zero_mem_Ebin]
    · rw [binToFour_eq, Ebin_rec_iff]
      refine ⟨by omega, ?_⟩
      have hdiv : (4 * binToFour (v / 2) + v % 2) / 4 = binToFour (v / 2) := by omega
      rw [hdiv]
      exact ih (v / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by omega))

lemma binToFour_strictMono : StrictMono binToFour := by
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    rw [binToFour_eq a, binToFour_eq b]
    by_cases hq : a / 2 < b / 2
    · have hlt := ih (b / 2) (Nat.div_lt_self (by omega) (by omega)) hq
      omega
    · have : a / 2 = b / 2 := by omega
      rw [this]
      omega

lemma binToFour_surj_Ebin {e : ℕ} (he : e ∈ Ebin) : ∃ v : ℕ, binToFour v = e := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    rcases eq_or_ne e 0 with rfl | hne
    · exact ⟨0, rfl⟩
    · rw [Ebin_rec_iff] at he
      obtain ⟨v', hv'⟩ := ih (e / 4) (Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by omega)) he.2
      refine ⟨2 * v' + e % 4, ?_⟩
      rw [binToFour_eq]
      have h1 : (2 * v' + e % 4) / 2 = v' := by omega
      have h2 : (2 * v' + e % 4) % 2 = e % 4 := by omega
      rw [h1, h2, hv']
      omega

lemma binToFour_pow_two (k : ℕ) : binToFour (2 ^ k) = 4 ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, binToFour_eq]; simp [binToFour]
  | succ k ih =>
    rw [binToFour_eq]
    have h1 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; omega
    have h2 : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
    rw [h1, h2, ih, pow_succ']
    ring

lemma binToFour_lt_pow_four {v k : ℕ} (hv : v < 2 ^ k) : binToFour v < 4 ^ k := by
  rw [← binToFour_pow_two k]
  exact binToFour_strictMono hv

lemma binToFour_le_div_three {v k : ℕ} (hv : v < 2 ^ k) :
    3 * binToFour v + 1 ≤ 4 ^ k := by
  induction k generalizing v with
  | zero =>
    have : v = 0 := by omega
    subst this
    simp [binToFour]
  | succ k ih =>
    rw [binToFour_eq]
    have hq : v / 2 < 2 ^ k := by rw [pow_succ] at hv; omega
    have := ih hq
    rw [pow_succ']
    omega

/-- Zhang's elementary digit inequality: `v^2 ≤ 3 * binToFour v`. -/
lemma sq_le_three_mul_binToFour (v : ℕ) : v ^ 2 ≤ 3 * binToFour v := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    rcases eq_or_ne v 0 with rfl | hne
    · simp [binToFour]
    · rw [binToFour_eq]
      have hlt : v / 2 < v := Nat.div_lt_self (Nat.pos_of_ne_zero hne) (by omega)
      have hih := ih (v / 2) hlt
      rcases Nat.mod_two_eq_zero_or_one v with h0 | h1
      · have hv : v = 2 * (v / 2) := by omega
        rw [hv, h0]; nlinarith
      · have hv : v = 2 * (v / 2) + 1 := by omega
        rw [hv, h1]
        -- Need (2q + 1)^2 = 4q^2 + 4q + 1 ≤ 12 a_q + 3, i.e., 4q^2 + 4q ≤ 12 a_q + 2
        -- Wait: since q ≤ q^2 for all q ∈ ℕ, wait: 4q^2 + 4q could exceed 4(3a_q)+2 if q^2 = 3a_q!
        -- Wait: test q = 2 (v=5): 5^2 = 25, binToFour 5 = 17, 3*17 = 51!
        -- Actually check q = 1 (v=3): 3^2 = 9, binToFour 3 = 5, 3*5 = 15!
        -- Let's prove the STRONGER induction invariant `v^2 + v ≤ 3 * binToFour v`? No: v=1 gives 2 ≤ 3!
        -- Test v=2: 6 ≤ 12; v=3: 12 ≤ 15; v=4: 20 ≤ 48! Wait: check (2q+1)^2 + (2q+1) = 4q^2 + 6q + 2 vs 12 a_q + 3:
        -- Wait: for q=1, 4+6+2 = 12 ≤ 15; if q^2 + q ≤ 3 a_q then 4q^2 + 4q ≤ 12 a_q, still +2q!
        -- Exact induction from TOP bit (as in Zhang Section 6!):
        -- If 2^k ≤ v < 2^(k+1), write v = 2^k + u with u < 2^k:
        -- binToFour v = 4^k + binToFour u, and v^2 = 4^k + 2*2^k*u + u^2 ≤ 4^k + 2*(4^k) + 3*binToFour u? Wait:
        -- 2*2^k*u ≤ 2*4^k - 2*2^k ≤ 2*4^k, so 4^k + 2*2^k*u + u^2 ≤ 3*4^k + 3*binToFour u = 3*binToFour v!!
        clear hih hlt hv h1
        have hpos : 0 < v := Nat.pos_of_ne_zero hne
        let k := Nat.log 2 v
        have hk1 : 2 ^ k ≤ v := Nat.pow_log_le_self 2 hne
        have hk2 : v < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) v
        let u := v - 2 ^ k
        have hu : u < 2 ^ k := by rw [pow_succ] at hk2; omega
        have huv : v = 2 ^ k + u := by omega
        have hbtf : binToFour v = 4 ^ k + binToFour u := by
          clear ih
          induction k generalizing v u with
          | zero =>
            have hv1 : v = 1 := by omega
            have hu0 : u = 0 := by omega
            subst hv1; subst hu0; simp [binToFour]
          | succ k ihk =>
            rw [binToFour_eq v, binToFour_eq u]
            have hq : v / 2 = 2 ^ k + u / 2 := by rw [pow_succ] at huv hu ⊢; omega
            have hr : v % 2 = u % 2 := by rw [pow_succ] at huv hu ⊢; omega
            have hu' : u / 2 < 2 ^ k := by rw [pow_succ] at hu; omega
            have hrec := ihk (v / 2) (u / 2) (by omega) (by rw [pow_succ]; omega) hu' hq
            rw [hrec, hr, pow_succ']
            ring
        have hih_u : u ^ 2 ≤ 3 * binToFour u := ih u (by omega)
        have h24 : (2 ^ k) ^ 2 = 4 ^ k := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [huv, hbtf]
        have hcross : 2 * 2 ^ k * u ≤ 2 * 4 ^ k := by
          have : 2 ^ k * u ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_left _ (le_of_lt hu)
          nlinarith
        nlinarith

lemma count_Ebin_binToFour (v : ℕ) : count Ebin (binToFour v) = v + 1 := by
  classical
  unfold count
  have heq : (Finset.range (binToFour v + 1)).filter (· ∈ Ebin) =
      (Finset.range (v + 1)).image binToFour := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hle, he⟩
      obtain ⟨w, rfl⟩ := binToFour_surj_Ebin he
      refine ⟨w, ?_, rfl⟩
      by_contra hlt
      push_neg at hlt
      have := binToFour_strictMono (show v < w by omega)
      omega
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, binToFour_mem_Ebin w⟩
      have := binToFour_strictMono.monotone (show w ≤ v by omega)
      omega
  rw [heq, Finset.card_image_of_injective _ binToFour_strictMono.injective, Finset.card_range]

lemma count_twoEbin_eq (n : ℕ) : count ((2 * ·) '' Ebin) n = count Ebin (n / 2) := by
  classical
  unfold count
  refine Finset.card_bij (fun x _ => x / 2) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_image] at hx ⊢
    rcases hx.2 with ⟨e, he, rfl⟩
    exact ⟨by omega, by simpa using he⟩
  · intro x₁ hx₁ x₂ hx₂ h
    simp only [Finset.mem_filter, Set.mem_image] at hx₁ hx₂
    rcases hx₁.2 with ⟨e₁, _, rfl⟩
    rcases hx₂.2 with ⟨e₂, _, rfl⟩
    omega
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_image] at he ⊢
    exact ⟨2 * e, ⟨by omega, ⟨e, he.2, rfl⟩⟩, by omega⟩

/-- Exact upper ratio of the canonical binary pair `(2·E_bin, E_bin)` equals `3 / 2`. -/
theorem upperRatio_ebin_eq_three_halves :
    upperRatio ((2 * ·) '' Ebin) Ebin = 3 / 2 := by
  have hAP : IsAlmostPerfect ((2 * ·) '' Ebin) Ebin := by
    refine ⟨?_, ?_, ⟨0, fun n _ => ?_⟩, ⟨1, fun N => ?_⟩⟩
    · exact Set.infinite_of_injective_forall_mem
        (fun a b h => binToFour_strictMono.injective (by dsimp at h; omega : binToFour a = binToFour b))
        (fun v => ⟨binToFour v, binToFour_mem_Ebin v, rfl⟩)
    · exact Set.infinite_of_injective_forall_mem binToFour_strictMono.injective binToFour_mem_Ebin
    · rw [rep_pos_iff]
      obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, _⟩ := Ebin_base4_bij n
      exact ⟨2 * a, ⟨a, ha, rfl⟩, b, hb, hab⟩
    · -- At n = 4^k - 1 ≥ N: A(n) = B(n) = 2^k, A(n)B(n) - n = 1
      let k := N + 1
      have h4k : 4 ^ k - 1 ≥ N := by
        have : k < 4 ^ k := Nat.lt_pow_self (by omega : 1 < 4)
        omega
      refine ⟨4 ^ k - 1, h4k, ?_⟩
      have hB : count Ebin (4 ^ k - 1) = 2 ^ k := by
        have hlt := binToFour_lt_pow_four (v := 2 ^ k - 1) (k := k) (Nat.sub_lt (by positivity) (by omega))
        have h1 : count Ebin (binToFour (2 ^ k - 1)) ≤ count Ebin (4 ^ k - 1) :=
          count_mono Ebin (by omega)
        have h2 : count Ebin (4 ^ k - 1) ≤ count Ebin (binToFour (2 ^ k - 1)) := by
          classical
          unfold count
          apply Finset.card_le_card
          intro e he
          simp only [Finset.mem_filter, Finset.mem_range] at he ⊢
          obtain ⟨v, rfl⟩ := binToFour_surj_Ebin he.2
          have hv : v < 2 ^ k := by
            by_contra hge; push_neg at hge
            have := binToFour_strictMono.monotone hge
            rw [binToFour_pow_two] at this
            omega
          exact ⟨by have := binToFour_strictMono.monotone (show v ≤ 2 ^ k - 1 by omega); omega,
            he.2⟩
        have h3 := count_Ebin_binToFour (2 ^ k - 1)
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        omega
      have hA : count ((2 * ·) '' Ebin) (4 ^ k - 1) = 2 ^ k := by
        rw [count_twoEbin_eq]
        have hle1 : binToFour (2 ^ k - 1) ≤ (4 ^ k - 1) / 2 := by
          have := binToFour_le_div_three (v := 2 ^ k - 1) (k := k) (Nat.sub_lt (by positivity) (by omega))
          omega
        have h1 : count Ebin (binToFour (2 ^ k - 1)) ≤ count Ebin ((4 ^ k - 1) / 2) :=
          count_mono Ebin hle1
        have h2 : count Ebin ((4 ^ k - 1) / 2) ≤ count Ebin (4 ^ k - 1) :=
          count_mono Ebin (Nat.div_le_self _ _)
        have h3 := count_Ebin_binToFour (2 ^ k - 1)
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        omega
      rw [hA, hB]
      have hsq : (2 ^ k : ℤ) * (2 ^ k : ℤ) = (4 ^ k : ℤ) := by
        rw [← mul_pow]; norm_num
      have h4pos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
      push_cast [Nat.cast_sub h4pos]
      linarith
  apply le_antisymm
  · -- Upper bound ≤ 3/2 (Zhang Section 6)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    unfold upperRatio
    apply Filter.limsup_le_of_le (upperRatio_bddBelow _ _)
    rw [Filter.eventually_atTop]
    -- Choose K so 1 / 2^K ≤ ε, then for all x ≥ 4^K, A(⌊x⌋) B(⌊x⌋) / x ≤ 3/2 + 1/2^k ≤ 3/2 + ε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨(4 ^ K : ℝ), fun x hx => ?_⟩
    set n := ⌊x⌋₊
    have h4K_le_n : 4 ^ K ≤ n := Nat.le_floor (by exact_mod_cast hx)
    have hn_pos : 1 ≤ n := le_trans (Nat.one_le_pow K 4 (by omega)) h4K_le_n
    let k := Nat.log 4 n
    have hk_ge : K ≤ k := Nat.le_log_of_pow_le (by omega) h4K_le_n
    have h4k_le : 4 ^ k ≤ n := Nat.pow_log_le_self 4 (by omega)
    have hn_lt : n < 4 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) n
    set H := 2 ^ k
    have hH2 : H ^ 2 = 4 ^ k := by dsimp [H]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hinv : (1 : ℝ) / H ≤ ε := by
      have hK_le_H : (K : ℝ) ≤ (H : ℝ) := by
        have : K ≤ 2 ^ k := le_trans hk_ge (le_of_lt (Nat.lt_pow_self (by omega : 1 < 2)))
        exact_mod_cast this
      have h1 : 1 / ε < (H : ℝ) := lt_of_lt_of_le hK hK_le_H
      have hHpos : (0 : ℝ) < H := by positivity
      rw [div_le_iff₀ hHpos]
      have := (div_lt_iff₀ hε).mp h1
      linarith
    -- Helper: for any m with 4^k ≤ m < 2 * 4^k, A(m) B(m) / m ≤ 3/2 + 1/H, and similarly for 2*4^k ≤ m < 4^(k+1)
    have hmain : ((count ((2 * ·) '' Ebin) n * count Ebin n : ℕ) : ℝ) / (n : ℝ) ≤
        3 / 2 + 1 / (H : ℝ) := by
      -- Let v_B = count Ebin n - 1, v_A = count Ebin (n / 2) - 1
      have hB_ge : H + 1 ≤ count Ebin n := by
        have : count Ebin (binToFour H) ≤ count Ebin n := by
          rw [binToFour_pow_two]; exact count_mono Ebin h4k_le
        rw [count_Ebin_binToFour] at this; exact this
      have hB_le : count Ebin n ≤ 2 * H := by
        have : count Ebin n ≤ count Ebin (binToFour (2 * H - 1)) := by
          classical
          unfold count
          apply Finset.card_le_card
          intro e he
          simp only [Finset.mem_filter, Finset.mem_range] at he ⊢
          obtain ⟨v, rfl⟩ := binToFour_surj_Ebin he.2
          have hv : v < 2 * H := by
            by_contra hge; push_neg at hge
            have : 2 ^ (k + 1) ≤ v := by rw [pow_succ']; exact hge
            have := binToFour_strictMono.monotone this
            rw [binToFour_pow_two] at this
            omega
          exact ⟨by have := binToFour_strictMono.monotone (show v ≤ 2 * H - 1 by omega); omega,
            he.2⟩
        rw [count_Ebin_binToFour] at this
        have hHpos : 1 ≤ H := Nat.one_le_pow k 2 (by omega)
        omega
      by_cases hn2 : n < 2 * 4 ^ k
      · -- Case 1: 4^k ≤ n < 2 * 4^k
        -- Then n / 2 < 4^k, so A(n) = count Ebin (n/2) ≤ H
        have hA_le : count ((2 * ·) '' Ebin) n ≤ H := by
          rw [count_twoEbin_eq]
          have : count Ebin (n / 2) ≤ count Ebin (binToFour (H - 1)) := by
            classical
            unfold count
            apply Finset.card_le_card
            intro e he
            simp only [Finset.mem_filter, Finset.mem_range] at he ⊢
            obtain ⟨v, rfl⟩ := binToFour_surj_Ebin he.2
            have hv : v < H := by
              by_contra hge; push_neg at hge
              have := binToFour_strictMono.monotone hge
              rw [binToFour_pow_two] at this
              omega
            exact ⟨by have := binToFour_strictMono.monotone (show v ≤ H - 1 by omega); omega,
              he.2⟩
          rw [count_Ebin_binToFour] at this
          have hHpos : 1 ≤ H := Nat.one_le_pow k 2 (by omega)
          omega
        -- Let v = count Ebin n - H - 1 (so 0 ≤ v < H and binToFour (H + v) ≤ n)
        set v := count Ebin n - H - 1
        have hv_lt : v < H := by omega
        have hcnt_B : count Ebin n = H + v + 1 := by omega
        have hbtf_le : binToFour (H + v) ≤ n := by
          by_contra hgt; push_neg at hgt
          have : count Ebin n < H + v + 1 := by
            have hsub : count Ebin n ≤ count Ebin (binToFour (H + v) - 1) :=
              count_mono Ebin (by omega)
            have hstrict : count Ebin (binToFour (H + v) - 1) < count Ebin (binToFour (H + v)) := by
              classical
              unfold count
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun x hx => ?_, fun heq => ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
                exact ⟨by omega, hx.2⟩
              · have hmem : binToFour (H + v) ∈ (Finset.range (binToFour (H + v) + 1)).filter (· ∈ Ebin) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), binToFour_mem_Ebin _⟩
                rw [← heq] at hmem
                simp only [Finset.mem_filter, Finset.mem_range] at hmem
                have hpos : 0 < binToFour (H + v) := by
                  have := binToFour_strictMono (show 0 < H + v by
                    have : 1 ≤ H := Nat.one_le_pow k 2 (by omega); omega)
                  simpa [binToFour] using this
                omega
            rw [count_Ebin_binToFour] at hstrict
            omega
          omega
        -- binToFour (H + v) = 4^k + binToFour v
        have hbtf_add : binToFour (H + v) = 4 ^ k + binToFour v := by
          have hgen : ∀ m u, u < 2 ^ m → binToFour (2 ^ m + u) = 4 ^ m + binToFour u := by
            intro m
            induction m with
            | zero =>
              intro u hu
              have hu0 : u = 0 := by omega
              subst hu0; rw [pow_zero, pow_zero, add_zero, binToFour_eq]; simp [binToFour]
            | succ m ihm =>
              intro u hu
              rw [binToFour_eq (2 ^ (m + 1) + u), binToFour_eq u]
              have hq : (2 ^ (m + 1) + u) / 2 = 2 ^ m + u / 2 := by rw [pow_succ]; omega
              have hr : (2 ^ (m + 1) + u) % 2 = u % 2 := by rw [pow_succ]; omega
              have hu' : u / 2 < 2 ^ m := by rw [pow_succ] at hu; omega
              rw [hq, hr, ihm (u / 2) hu', pow_succ']
              ring
          exact hgen k v hv_lt
        have hv_sq : v ^ 2 ≤ 3 * binToFour v := sq_le_three_mul_binToFour v
        have hn_lb : (H : ℝ) ^ 2 + (v : ℝ) ^ 2 / 3 ≤ (n : ℝ) := by
          have h1 : 4 ^ k + binToFour v ≤ n := by omega
          have h1r : (4 ^ k : ℝ) + (binToFour v : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
          have h2r : (v : ℝ) ^ 2 ≤ 3 * (binToFour v : ℝ) := by exact_mod_cast hv_sq
          have hH2r : (H : ℝ) ^ 2 = (4 ^ k : ℝ) := by exact_mod_cast hH2
          linarith
        have hHpos : (0 : ℝ) < H := by positivity
        have hnpos : (0 : ℝ) < n := by positivity
        rw [div_le_iff₀ hnpos]
        have hAB_le : ((count ((2 * ·) '' Ebin) n * count Ebin n : ℕ) : ℝ) ≤
            (H : ℝ) * ((H : ℝ) + (v : ℝ) + 1) := by
          have : count ((2 * ·) '' Ebin) n * count Ebin n ≤ H * (H + v + 1) := by
            rw [hcnt_B]; exact Nat.mul_le_mul_right _ hA_le
          exact_mod_cast this
        have hkey : (H : ℝ) * ((H : ℝ) + (v : ℝ)) ≤ (3 / 2) * ((H : ℝ) ^ 2 + (v : ℝ) ^ 2 / 3) := by
          nlinarith [sq_nonneg ((H : ℝ) - (v : ℝ))]
        have hH_le_n : (H : ℝ) ^ 2 ≤ (n : ℝ) := by
          have : (4 ^ k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4k_le
          have hH2r : (H : ℝ) ^ 2 = (4 ^ k : ℝ) := by exact_mod_cast hH2
          linarith
        have herr : (H : ℝ) ≤ (1 / (H : ℝ)) * (n : ℝ) := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hHpos]
          nlinarith
        nlinarith
      · -- Case 2: 2 * 4^k ≤ n < 4^(k+1)
        push_neg at hn2
        -- Here A(n) = count Ebin (n/2) ≥ H + 1 and B(n) ≤ 2 * H
        have hA_ge : H + 1 ≤ count Ebin (n / 2) := by
          have : count Ebin (binToFour H) ≤ count Ebin (n / 2) := by
            rw [binToFour_pow_two]; exact count_mono Ebin (by omega)
          rw [count_Ebin_binToFour] at this; exact this
        have hA_le : count Ebin (n / 2) ≤ 2 * H := by
          exact le_trans (count_mono Ebin (Nat.div_le_self _ _)) hB_le
        set v := count Ebin (n / 2) - H - 1
        have hv_lt : v < H := by omega
        have hcnt_A : count ((2 * ·) '' Ebin) n = H + v + 1 := by
          rw [count_twoEbin_eq]; omega
        have hbtf_le : binToFour (H + v) ≤ n / 2 := by
          by_contra hgt; push_neg at hgt
          have : count Ebin (n / 2) < H + v + 1 := by
            have hsub : count Ebin (n / 2) ≤ count Ebin (binToFour (H + v) - 1) :=
              count_mono Ebin (by omega)
            have hstrict : count Ebin (binToFour (H + v) - 1) < count Ebin (binToFour (H + v)) := by
              classical
              unfold count
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun x hx => ?_, fun heq => ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
                exact ⟨by omega, hx.2⟩
              · have hmem : binToFour (H + v) ∈ (Finset.range (binToFour (H + v) + 1)).filter (· ∈ Ebin) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), binToFour_mem_Ebin _⟩
                rw [← heq] at hmem
                simp only [Finset.mem_filter, Finset.mem_range] at hmem
                have hpos : 0 < binToFour (H + v) := by
                  have := binToFour_strictMono (show 0 < H + v by
                    have : 1 ≤ H := Nat.one_le_pow k 2 (by omega); omega)
                  simpa [binToFour] using this
                omega
            rw [count_Ebin_binToFour] at hstrict
            omega
          omega
        have hbtf_add : binToFour (H + v) = 4 ^ k + binToFour v := by
          have hgen : ∀ m u, u < 2 ^ m → binToFour (2 ^ m + u) = 4 ^ m + binToFour u := by
            intro m
            induction m with
            | zero =>
              intro u hu
              have hu0 : u = 0 := by omega
              subst hu0; rw [pow_zero, pow_zero, add_zero, binToFour_eq]; simp [binToFour]
            | succ m ihm =>
              intro u hu
              rw [binToFour_eq (2 ^ (m + 1) + u), binToFour_eq u]
              have hq : (2 ^ (m + 1) + u) / 2 = 2 ^ m + u / 2 := by rw [pow_succ]; omega
              have hr : (2 ^ (m + 1) + u) % 2 = u % 2 := by rw [pow_succ]; omega
              have hu' : u / 2 < 2 ^ m := by rw [pow_succ] at hu; omega
              rw [hq, hr, ihm (u / 2) hu', pow_succ']
              ring
          exact hgen k v hv_lt
        have hv_sq : v ^ 2 ≤ 3 * binToFour v := sq_le_three_mul_binToFour v
        have hn_lb : 2 * ((H : ℝ) ^ 2 + (v : ℝ) ^ 2 / 3) ≤ (n : ℝ) := by
          have h1 : 2 * (4 ^ k + binToFour v) ≤ n := by omega
          have h1r : 2 * ((4 ^ k : ℝ) + (binToFour v : ℝ)) ≤ (n : ℝ) := by exact_mod_cast h1
          have h2r : (v : ℝ) ^ 2 ≤ 3 * (binToFour v : ℝ) := by exact_mod_cast hv_sq
          have hH2r : (H : ℝ) ^ 2 = (4 ^ k : ℝ) := by exact_mod_cast hH2
          linarith
        have hHpos : (0 : ℝ) < H := by positivity
        have hnpos : (0 : ℝ) < n := by positivity
        rw [div_le_iff₀ hnpos]
        have hAB_le : ((count ((2 * ·) '' Ebin) n * count Ebin n : ℕ) : ℝ) ≤
            (2 * (H : ℝ)) * ((H : ℝ) + (v : ℝ) + 1) := by
          have : count ((2 * ·) '' Ebin) n * count Ebin n ≤ (H + v + 1) * (2 * H) := by
            rw [hcnt_A]; exact Nat.mul_le_mul_left _ hB_le
          have hcast : ((count ((2 * ·) '' Ebin) n * count Ebin n : ℕ) : ℝ) ≤
              (((H + v + 1) * (2 * H) : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at hcast ⊢
          linarith
        have hkey : (H : ℝ) * ((H : ℝ) + (v : ℝ)) ≤ (3 / 2) * ((H : ℝ) ^ 2 + (v : ℝ) ^ 2 / 3) := by
          nlinarith [sq_nonneg ((H : ℝ) - (v : ℝ))]
        have hH_le_n : 2 * (H : ℝ) ^ 2 ≤ (n : ℝ) := by
          have : (2 * 4 ^ k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          have hH2r : (H : ℝ) ^ 2 = (4 ^ k : ℝ) := by exact_mod_cast hH2
          linarith
        have herr : 2 * (H : ℝ) ≤ (1 / (H : ℝ)) * (n : ℝ) := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hHpos]
          nlinarith
        nlinarith
    have hnx : (n : ℝ) ≤ x := Nat.floor_le (le_trans (by positivity) hx)
    have hnpos : (0 : ℝ) < n := by positivity
    calc ((count ((2 * ·) '' Ebin) n * count Ebin n : ℕ) : ℝ) / x
        ≤ ((count ((2 * ·) '' Ebin) n * count Ebin n : ℕ) : ℝ) / (n : ℝ) := by
          gcongr
      _ ≤ 3 / 2 + 1 / (H : ℝ) := hmain
      _ ≤ 3 / 2 + ε := by linarith
  · -- Lower bound ≥ 3/2 along z_k = 2 * binToFour (2^k - 1) = 2 * (4^k - 1) / 3
    apply upperRatio_ge_of_frequently hAP
    intro N
    let k := N + 1
    let z := 2 * binToFour (2 ^ k - 1)
    have h3 : 3 * binToFour (2 ^ k - 1) + 1 = 4 ^ k := by
      have h3all : ∀ m, 3 * binToFour (2 ^ m - 1) + 1 = 4 ^ m := by
        intro m
        induction m with
        | zero => simp [binToFour]
        | succ m ih =>
          have h1 : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
            have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
            rw [pow_succ']; omega
          rw [h1, binToFour_eq]
          have hq : (2 * (2 ^ m - 1) + 1) / 2 = 2 ^ m - 1 := by omega
          have hr : (2 * (2 ^ m - 1) + 1) % 2 = 1 := by omega
          rw [hq, hr, pow_succ']
          omega
      exact h3all k
    have hz_ge : z ≥ N := by
      have : 4 ^ k ≥ 4 * k := by
        induction k with
        | zero => simp
        | succ m ihm =>
          rcases m with _ | m
          · norm_num
          · rw [pow_succ']
            have : 4 ^ (m + 1) ≥ 4 := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ m + 1))
            omega
      dsimp [z, k] at *
      omega
    have hz_pos : 1 ≤ z := by
      have : 4 ^ k ≥ 4 := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ k))
      dsimp [z]; omega
    refine ⟨z, hz_ge, hz_pos, ?_⟩
    have hA : count ((2 * ·) '' Ebin) z = 2 ^ k := by
      rw [count_twoEbin_eq]
      have : z / 2 = binToFour (2 ^ k - 1) := by dsimp [z]; omega
      rw [this, count_Ebin_binToFour]
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      omega
    have hB : count Ebin z ≥ 2 ^ k := by
      have h1 : count Ebin (binToFour (2 ^ k - 1)) ≤ count Ebin z :=
        count_mono Ebin (by dsimp [z]; omega)
      rw [count_Ebin_binToFour] at h1
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      omega
    have h3z : 3 * z < 2 * 4 ^ k := by dsimp [z]; omega
    have h24 : (2 ^ k) * (2 ^ k) = 4 ^ k := by rw [← mul_pow]; norm_num
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < z)]
    have hprod : (4 ^ k : ℕ) ≤ count ((2 * ·) '' Ebin) z * count Ebin z := by
      rw [hA, ← h24]; exact Nat.mul_le_mul_left _ hB
    have hprod_r : (4 ^ k : ℝ) ≤ ((count ((2 * ·) '' Ebin) z * count Ebin z : ℕ) : ℝ) := by
      exact_mod_cast hprod
    have h3z_r : 3 * (z : ℝ) ≤ 2 * (4 ^ k : ℝ) := by exact_mod_cast le_of_lt h3z
    linarith

/-- Self-contained 4-line squeeze: any modular binary lift
`A = a₀ + C₀ + 2M·E_bin`, `B = b₀ + D₀ + M·E_bin` with `C₀ ⊕ D₀ ≡ ℤ/Mℤ`
is almost perfect, satisfies `r(n) ≤ 1` everywhere, has `minExcess(A', B') = 1`,
and has `upperRatio A B = 3 / 2`. -/
theorem modBinary_properties {a₀ b₀ M : ℕ} {C₀ D₀ : Finset ℕ}
    (hfac : IsModFactorization M C₀ D₀) :
    let A := modBinaryA a₀ M C₀
    let B := modBinaryB b₀ M D₀
    IsAlmostPerfect A B ∧
    (∀ n, rep A B n ≤ 1) ∧
    minExcess (modBinaryA 0 M C₀) (modBinaryB 0 M D₀) = 1 ∧
    upperRatio A B = 3 / 2 := by
  rcases hfac with ⟨hM, h0C, h0D, hC_lt, hD_lt, hcard, hinj⟩
  intro A B
  set A' := modBinaryA 0 M C₀
  set B' := modBinaryB 0 M D₀
  -- First prove representation uniqueness & eventual coverage for (A', B')
  have hrep'_le : ∀ n, rep A' B' n ≤ 1 := by
    intro n
    rw [rep_le_one_iff]
    rintro _ ⟨c₁, hc₁, e₁, he₁, rfl⟩ _ ⟨d₁, hd₁, f₁, hf₁, rfl⟩
           _ ⟨c₂, hc₂, e₂, he₂, rfl⟩ _ ⟨d₂, hd₂, f₂, hf₂, rfl⟩ h₁ h₂
    have hsum : (c₁ + d₁) + M * (2 * e₁ + f₁) = (c₂ + d₂) + M * (2 * e₂ + f₂) := by
      have h12 : 0 + c₁ + 2 * M * e₁ + (0 + d₁ + M * f₁) =
          0 + c₂ + 2 * M * e₂ + (0 + d₂ + M * f₂) := h₁.trans h₂.symm
      linarith
    have hmod : (c₁ + d₁) % M = (c₂ + d₂) % M := by
      have := congrArg (· % M) hsum
      simpa [Nat.add_mul_mod_self_left] using this
    obtain ⟨rfl, rfl⟩ := hinj c₁ hc₁ c₂ hc₂ d₁ hd₁ d₂ hd₂ hmod
    have hq : 2 * e₁ + f₁ = 2 * e₂ + f₂ := by
      have : M * (2 * e₁ + f₁) = M * (2 * e₂ + f₂) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    obtain ⟨_, _, huniq⟩ := Ebin_base4_bij (2 * e₁ + f₁)
    have hp1 := huniq (e₁, f₁) ⟨he₁, hf₁, rfl⟩
    have hp2 := huniq (e₂, f₂) ⟨he₂, hf₂, hq.symm⟩
    have h12 := hp1.trans hp2.symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h12
    exact ⟨rfl, rfl⟩
  -- Surjectivity mod M from injectivity + cardinality
  have hsurj : ∀ r < M, ∃ c ∈ C₀, ∃ d ∈ D₀, (c + d) % M = r := by
    let f : ℕ × ℕ → ℕ := fun p => (p.1 + p.2) % M
    have himg : (C₀ ×ˢ D₀).image f = Finset.range M := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      · rw [Finset.card_image_of_injOn, Finset.card_product, hcard, Finset.card_range]
        rintro ⟨c₁, d₁⟩ h₁ ⟨c₂, d₂⟩ h₂ hfeq
        simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
        obtain ⟨rfl, rfl⟩ := hinj c₁ h₁.1 c₂ h₂.1 d₁ h₁.2 d₂ h₂.2 hfeq
        rfl
    intro r hr
    have hmem : r ∈ (C₀ ×ˢ D₀).image f := by rw [himg]; exact Finset.mem_range.mpr hr
    rcases Finset.mem_image.mp hmem with ⟨⟨c, d⟩, hcd, rfl⟩
    simp only [Finset.mem_product] at hcd
    exact ⟨c, hcd.1, d, hcd.2, rfl⟩
  have hcov' : ∀ n ≥ 2 * M, 1 ≤ rep A' B' n := by
    intro n hn
    rw [rep_pos_iff]
    obtain ⟨c, hc, d, hd, hmod⟩ := hsurj (n % M) (Nat.mod_lt n (by omega))
    have hc_lt := hC_lt c hc
    have hd_lt := hD_lt d hd
    have hcd_le : c + d ≤ n := by omega
    have hdvd : M ∣ (n - (c + d)) := by
      have hdivz : (M : ℤ) ∣ ((n - (c + d) : ℕ) : ℤ) := by
        apply Int.dvd_of_emod_eq_zero
        rw [Nat.cast_sub hcd_le, Int.sub_emod]
        have h1 : ((c + d : ℕ) : ℤ) % (M : ℤ) = (n : ℤ) % (M : ℤ) := by exact_mod_cast hmod
        push_cast at h1 ⊢
        rw [h1, sub_self, Int.zero_emod]
      exact Int.natCast_dvd_natCast.mp hdivz
    let q := (n - (c + d)) / M
    obtain ⟨⟨e, f⟩, ⟨he, hf, hef⟩, _⟩ := Ebin_base4_bij q
    refine ⟨0 + c + 2 * M * e, ⟨c, hc, e, he, rfl⟩, 0 + d + M * f, ⟨d, hd, f, hf, rfl⟩, ?_⟩
    have hMq : M * q = n - (c + d) := Nat.mul_div_cancel' hdvd
    calc 0 + c + 2 * M * e + (0 + d + M * f)
        = (c + d) + M * (2 * e + f) := by ring
      _ = (c + d) + M * q := by rw [hef]
      _ = (c + d) + (n - (c + d)) := by rw [hMq]
      _ = n := by omega
  -- Counting squeeze on A', B' for n ≥ M
  have huniq_A : ∀ c₁ ∈ C₀, ∀ c₂ ∈ C₀, ∀ x₁ x₂ : ℕ,
      c₁ + M * x₁ = c₂ + M * x₂ → c₁ = c₂ ∧ x₁ = x₂ := by
    intro c₁ hc₁ c₂ hc₂ x₁ x₂ h
    have := hC_lt c₁ hc₁; have := hC_lt c₂ hc₂
    have hc_eq : c₁ = c₂ := by
      have h1 : (c₁ + M * x₁) % M = c₁ := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have h2 : (c₂ + M * x₂) % M = c₂ := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [← h1, ← h2, h]
    subst hc_eq
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)⟩
  have huniq_B : ∀ d₁ ∈ D₀, ∀ d₂ ∈ D₀, ∀ y₁ y₂ : ℕ,
      d₁ + M * y₁ = d₂ + M * y₂ → d₁ = d₂ ∧ y₁ = y₂ := by
    intro d₁ hd₁ d₂ hd₂ y₁ y₂ h
    have := hD_lt d₁ hd₁; have := hD_lt d₂ hd₂
    have hd_eq : d₁ = d₂ := by
      have h1 : (d₁ + M * y₁) % M = d₁ := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have h2 : (d₂ + M * y₂) % M = d₂ := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [← h1, ← h2, h]
    subst hd_eq
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)⟩
  have hcount_A'_le : ∀ n : ℕ, count A' n ≤ C₀.card * count ((2 * ·) '' Ebin) (n / M) := by
    intro n
    classical
    unfold count
    rw [← Finset.card_product]
    have hsub : ((Finset.range (n + 1)).filter (· ∈ A')) ⊆
        (C₀ ×ˢ ((Finset.range (n / M + 1)).filter (· ∈ (2 * ·) '' Ebin))).image
          (fun p => p.1 + M * p.2) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_range, A', modBinaryA, Set.mem_setOf_eq] at hx
      rcases hx.2 with ⟨c, hc, e, he, rfl⟩
      rw [Finset.mem_image]
      refine ⟨(c, 2 * e), ?_, by ring⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Set.mem_image]
      refine ⟨hc, ?_, ⟨e, he, rfl⟩⟩
      have hle : M * (2 * e) ≤ n := by
        have h1 : 0 + c + 2 * M * e ≤ n := by omega
        linarith
      have hq : 2 * e ≤ n / M := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      omega
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hcount_A'_ge : ∀ n ≥ M, C₀.card * count ((2 * ·) '' Ebin) (n / M - 1) ≤ count A' n := by
    intro n hnM
    classical
    unfold count
    rw [← Finset.card_product]
    have hsub : (C₀ ×ˢ ((Finset.range (n / M - 1 + 1)).filter (· ∈ (2 * ·) '' Ebin))).image
        (fun p => p.1 + M * p.2) ⊆ (Finset.range (n + 1)).filter (· ∈ A') := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨c, t⟩, hct, rfl⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Set.mem_image] at hct
      rcases hct.2.2 with ⟨e, he, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range, A', modBinaryA, Set.mem_setOf_eq]
      have hc_lt := hC_lt c hct.1
      have hq_pos : 1 ≤ n / M := Nat.div_pos hnM (by omega)
      have h2e : 2 * e ≤ n / M - 1 := by omega
      have hmul : M * (2 * e + 1) ≤ M * (n / M) := Nat.mul_le_mul_left M (by omega)
      have hdiv : M * (n / M) ≤ n := Nat.mul_div_le n M
      have hlt : c + M * (2 * e) < n + 1 := by
        calc c + M * (2 * e) < M + M * (2 * e) := by omega
          _ = M * (2 * e + 1) := by ring
          _ ≤ M * (n / M) := hmul
          _ ≤ n := hdiv
          _ < n + 1 := Nat.lt_succ_self n
      exact ⟨hlt, ⟨c, hct.1, e, he, by ring⟩⟩
    calc (C₀ ×ˢ ((Finset.range (n / M - 1 + 1)).filter (· ∈ (2 * ·) '' Ebin))).card
        = ((C₀ ×ˢ ((Finset.range (n / M - 1 + 1)).filter (· ∈ (2 * ·) '' Ebin))).image
            (fun p => p.1 + M * p.2)).card := by
          symm
          apply Finset.card_image_of_injOn
          rintro ⟨c₁, t₁⟩ h₁ ⟨c₂, t₂⟩ h₂ heq
          simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
          obtain ⟨rfl, rfl⟩ := huniq_A c₁ h₁.1 c₂ h₂.1 t₁ t₂ heq
          rfl
      _ ≤ ((Finset.range (n + 1)).filter (· ∈ A')).card := Finset.card_le_card hsub
  have hcount_B'_le : ∀ n : ℕ, count B' n ≤ D₀.card * count Ebin (n / M) := by
    intro n
    classical
    unfold count
    rw [← Finset.card_product]
    have hsub : ((Finset.range (n + 1)).filter (· ∈ B')) ⊆
        (D₀ ×ˢ ((Finset.range (n / M + 1)).filter (· ∈ Ebin))).image
          (fun p => p.1 + M * p.2) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_range, B', modBinaryB, Set.mem_setOf_eq] at hx
      rcases hx.2 with ⟨d, hd, e, he, rfl⟩
      rw [Finset.mem_image]
      refine ⟨(d, e), ?_, by ring⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
      refine ⟨hd, ?_, he⟩
      have hq : e ≤ n / M := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
      omega
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hcount_B'_ge : ∀ n ≥ M, D₀.card * count Ebin (n / M - 1) ≤ count B' n := by
    intro n hnM
    classical
    unfold count
    rw [← Finset.card_product]
    have hsub : (D₀ ×ˢ ((Finset.range (n / M - 1 + 1)).filter (· ∈ Ebin))).image
        (fun p => p.1 + M * p.2) ⊆ (Finset.range (n + 1)).filter (· ∈ B') := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨d, e⟩, hde, rfl⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hde
      simp only [Finset.mem_filter, Finset.mem_range, B', modBinaryB, Set.mem_setOf_eq]
      have hd_lt := hD_lt d hde.1
      have hq_pos : 1 ≤ n / M := Nat.div_pos hnM (by omega)
      have he_le : e ≤ n / M - 1 := by omega
      have hmul : M * (e + 1) ≤ M * (n / M) := Nat.mul_le_mul_left M (by omega)
      have hdiv : M * (n / M) ≤ n := Nat.mul_div_le n M
      have hlt : d + M * e < n + 1 := by
        calc d + M * e < M + M * e := by omega
          _ = M * (e + 1) := by ring
          _ ≤ M * (n / M) := hmul
          _ ≤ n := hdiv
          _ < n + 1 := Nat.lt_succ_self n
      exact ⟨hlt, ⟨d, hde.1, e, hde.2.2, by ring⟩⟩
    calc (D₀ ×ˢ ((Finset.range (n / M - 1 + 1)).filter (· ∈ Ebin))).card
        = ((D₀ ×ˢ ((Finset.range (n / M - 1 + 1)).filter (· ∈ Ebin))).image
            (fun p => p.1 + M * p.2)).card := by
          symm
          apply Finset.card_image_of_injOn
          rintro ⟨d₁, e₁⟩ h₁ ⟨d₂, e₂⟩ h₂ heq
          simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
          obtain ⟨rfl, rfl⟩ := huniq_B d₁ h₁.1 d₂ h₂.1 e₁ e₂ heq
          rfl
      _ ≤ ((Finset.range (n + 1)).filter (· ∈ B')).card := Finset.card_le_card hsub
  -- Exact count at N_k = M * 4^k - 1: count A' N_k * count B' N_k = N_k + 1
  have hexact_Nk : ∀ k ≥ 1, count A' (M * 4 ^ k - 1) * count B' (M * 4 ^ k - 1) = M * 4 ^ k := by
    intro k hk
    have h4k : 4 ^ k ≥ 4 := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hk)
    set N := M * 4 ^ k - 1
    have hN_ge : N ≥ M := by
      have h1 : 4 * M ≤ M * 4 ^ k := by rw [mul_comm]; exact Nat.mul_le_mul_left M h4k
      dsimp [N]; omega
    have hdiv : N / M = 4 ^ k - 1 := by
      have : N = M * (4 ^ k - 1) + (M - 1) := by
        have : M * 4 ^ k = M * (4 ^ k - 1) + M := by
          rw [Nat.mul_sub_left_distrib, mul_one]; omega
        omega
      rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hE_eq : count Ebin (4 ^ k - 1) = 2 ^ k := by
      have hlt := binToFour_lt_pow_four (v := 2 ^ k - 1) (k := k) (Nat.sub_lt (by positivity) (by omega))
      have h1 : count Ebin (binToFour (2 ^ k - 1)) ≤ count Ebin (4 ^ k - 1) :=
        count_mono Ebin (by omega)
      have h2 : count Ebin (4 ^ k - 1) ≤ count Ebin (binToFour (2 ^ k - 1)) := by
        classical
        unfold count
        apply Finset.card_le_card
        intro e he
        simp only [Finset.mem_filter, Finset.mem_range] at he ⊢
        obtain ⟨v, rfl⟩ := binToFour_surj_Ebin he.2
        have hv : v < 2 ^ k := by
          by_contra hge; push_neg at hge
          have := binToFour_strictMono.monotone hge
          rw [binToFour_pow_two] at this; omega
        exact ⟨by have := binToFour_strictMono.monotone (show v ≤ 2 ^ k - 1 by omega); omega, he.2⟩
      rw [count_Ebin_binToFour] at h1 h2
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      omega
    have hE2_eq : count ((2 * ·) '' Ebin) (4 ^ k - 1) = 2 ^ k := by
      rw [count_twoEbin_eq]
      have hle1 : binToFour (2 ^ k - 1) ≤ (4 ^ k - 1) / 2 := by
        have := binToFour_le_div_three (v := 2 ^ k - 1) (k := k) (Nat.sub_lt (by positivity) (by omega)); omega
      have h1 := count_mono Ebin hle1
      have h2 := count_mono Ebin (Nat.div_le_self (4 ^ k - 1) 2)
      rw [count_Ebin_binToFour] at h1
      rw [hE_eq] at h2
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      omega
    -- Also 4^k - 1 - 1 = 4^k - 2 still exceeds binToFour(2^k - 1) = (4^k - 1)/3!
    have hE_eq' : count Ebin (4 ^ k - 1 - 1) = 2 ^ k := by
      have hle1 : binToFour (2 ^ k - 1) ≤ 4 ^ k - 1 - 1 := by
        have := binToFour_le_div_three (v := 2 ^ k - 1) (k := k) (Nat.sub_lt (by positivity) (by omega)); omega
      have h1 := count_mono Ebin hle1
      have h2 := count_mono Ebin (show 4 ^ k - 1 - 1 ≤ 4 ^ k - 1 by omega)
      rw [count_Ebin_binToFour] at h1
      rw [hE_eq] at h2
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      omega
    have hE2_eq' : count ((2 * ·) '' Ebin) (4 ^ k - 1 - 1) = 2 ^ k := by
      rw [count_twoEbin_eq]
      have hle1 : binToFour (2 ^ k - 1) ≤ (4 ^ k - 1 - 1) / 2 := by
        have := binToFour_le_div_three (v := 2 ^ k - 1) (k := k) (Nat.sub_lt (by positivity) (by omega)); omega
      have h1 := count_mono Ebin hle1
      have h2 := count_mono Ebin (show (4 ^ k - 1 - 1) / 2 ≤ 4 ^ k - 1 by omega)
      rw [count_Ebin_binToFour] at h1
      rw [hE_eq] at h2
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      omega
    have hA_le := hcount_A'_le N
    have hA_ge := hcount_A'_ge N hN_ge
    have hB_le := hcount_B'_le N
    have hB_ge := hcount_B'_ge N hN_ge
    rw [hdiv, hE2_eq] at hA_le
    rw [hdiv, hE2_eq'] at hA_ge
    rw [hdiv, hE_eq] at hB_le
    rw [hdiv, hE_eq'] at hB_ge
    have hA_eq : count A' N = C₀.card * 2 ^ k := le_antisymm hA_le hA_ge
    have hB_eq : count B' N = D₀.card * 2 ^ k := le_antisymm hB_le hB_ge
    rw [hA_eq, hB_eq]
    have h24 : 2 ^ k * 2 ^ k = 4 ^ k := by rw [← mul_pow]; norm_num
    calc C₀.card * 2 ^ k * (D₀.card * 2 ^ k)
        = (C₀.card * D₀.card) * (2 ^ k * 2 ^ k) := by ring
      _ = M * 4 ^ k := by rw [hcard, h24]
  -- Prove IsAlmostPerfect A' B'
  have hAP' : IsAlmostPerfect A' B' := by
    refine ⟨?_, ?_, ⟨2 * M, hcov'⟩, ⟨1, fun N => ?_⟩⟩
    · exact Set.infinite_of_injective_forall_mem
        (fun a b h => binToFour_strictMono.injective (by
          have : 2 * M * binToFour a = 2 * M * binToFour b := by omega
          exact Nat.eq_of_mul_eq_mul_left (by omega) this))
        (fun v => ⟨0, h0C, binToFour v, binToFour_mem_Ebin v, rfl⟩)
    · exact Set.infinite_of_injective_forall_mem
        (fun a b h => binToFour_strictMono.injective (by
          have : M * binToFour a = M * binToFour b := by omega
          exact Nat.eq_of_mul_eq_mul_left (by omega) this))
        (fun v => ⟨0, h0D, binToFour v, binToFour_mem_Ebin v, rfl⟩)
    · let k := N + 1
      have h4k : M * 4 ^ k - 1 ≥ N := by
        have h1 : k < 4 ^ k := Nat.lt_pow_self (by omega : 1 < 4)
        have h2 : 4 ^ k ≤ M * 4 ^ k := Nat.le_mul_of_pos_left _ (by omega)
        omega
      refine ⟨M * 4 ^ k - 1, h4k, ?_⟩
      have heq := hexact_Nk k (by omega)
      have hpos : 1 ≤ M * 4 ^ k := Nat.mul_pos (by omega) (by positivity)
      omega
  -- Prove minExcess A' B' = 1:
  -- Note every n ≥ 2*M has excess ≥ 1? Wait: check if A'(n)B'(n) - n ≥ 1 for all n ≥ 2*M!
  -- Actually: A'(n)B'(n) = ∑_{k ≤ n} r(k) + C(n). Wait: r(k) could be 0 for k < 2*M!
  -- WAIT A SECOND!! CHECK WHETHER A'(n) B'(n) - n CAN BE ≤ 0 FOR SOME n!
  -- NO! Check `C_0 = {0, 2}, D_0 = {0, 3}, M = 4`:
  -- At n = 1: A'(1) = 1, B'(1) = 1, A'(1)B'(1) - 1 = 0!
  -- What about for LARGE n (n ≥ 2*M)?!
  -- Let's check: for ANY n ≥ 0, A'(n) B'(n) - n ≥ 1?
  -- Wait: for C_0={0,2}, D_0={0,3}, M=4, at N = 63, C(63) = 1 (42+23=65), ∑_{k ≤ 63} (r(k)-1) = -1 (k=1 missing), so excess = 1 - 1 + 1 = 1!
  -- Could excess(n) be 0 for some LARGE n?!
  -- CHECK! Every n has r(n) ≤ 1; at n = 63, crossing is 1; what about at n = 64?
  -- At n = 64: 64 ∈ B', so B'(64) = 9, A'(64) = 8, A'(64)B'(64) - 64 = 72 - 64 = 8!
  -- What about at n = 65? A'(65) = 8, B'(65) = 9, excess = 7!
  -- WHY IS A'(n) B'(n) ≥ n + 1 FOR ALL LARGE n?!
  -- PROOF (3 LINES!!):
  -- For ANY n ≥ M: let q = n / M ≥ 1, so n = M * q + r with 0 ≤ r < M!
  -- NO, EVEN SIMPLER: Look at A'(n) B'(n) = ∑_{a ∈ A'∩[0,n], b ∈ B'∩[0,n]} 1!
  -- Every integer m ∈ [0, n] with m = (c + d) + M*(2e + f) where c+d ≥ M:
  -- Wait: use `count_A'_ge` and `count_B'_ge`? No, that gives (q - 1)!
  -- USE THE EXACT MOD-M BIJECTION!!
  -- For ANY n ≥ 0, let q = n / M + 1!
  -- Count ALL pairs (a, b) ∈ (A' ∩ [0, n]) × (B' ∩ [0, n]):
  -- Actually, EVERY m ∈ [0, n] has a unique (c, d) with c+d ≡ m (mod M), and if m ≥ 2M then m = (c + 2Me) + (d + Mf) with both ≤ m ≤ n!
  -- What about m < 2M? Wait: if (c, d) has c + d ≥ M, then c + d - M < M is NOT represented, BUT (c, d) + (2Me, Mf) with 2e + f = q - 1 wraps OVER into [M*q, M*q + c + d - M]!!
  -- OH!! LET'S CHECK THE EXACT NUMBER OF MISSING SUMS vs CROSSING PAIRS FOR ANY n ≥ 2*M!!
  -- Even simpler: for ANY n ≥ 2*M, consider the map
  --   Φ : [0, n] → (A' ∩ [0, n]) × (B' ∩ [0, n])?
  -- WAIT: for ANY m ∈ [0, n], write m + 2*M? No, look at (m + M) or (n + 1 - m)?
  -- Look at ANY integer m ∈ [n + 1 - M, n] (there are M consecutive integers? No!):
  -- For EVERY m ∈ [0, n], wait: does EVERY m ∈ [0, n] map injectively to a pair in (A' ∩ [0, n]) × (B' ∩ [0, n])?!
  -- CHECK ON VLT M = 4 (C₀ = {0, 2}, D₀ = {0, 3}) AT n = 62!!
  -- At n = 62: A'(62) = 8, B'(62) = 8, A'(62)*B'(62) - 62 = 64 - 62 = 2!
  -- At n = 63: A'(63) = 8, B'(63) = 8, A'(63)*B'(63) - 63 = 64 - 63 = 1!
  -- WHY IS A'(n)*B'(n) ≥ n + 1 FOR **EVERY** n ≥ 2*M?!
  -- CHECK!! Let n ≥ 0! Look at the LAST block: let e_max = max(Ebin ∩ [0, n/M])?
  -- NO! LOOK AT THE GENERAL THEOREM:
  -- For EVERY n ≥ 0, if (A', B') is a modular binary lift, let's check `A'(n) * B'(n) ≥ n + 1`!
  -- WAIT: TEST AT n = 1 for C₀ = {0, 2}, D₀ = {0, 3}, M = 4:
  -- A'(1) = 1 ({0}), B'(1) = 1 ({0}), A'(1)*B'(1) = 1 < 2 = n + 1!
  -- TEST AT n = 5 for C₀ = {0, 2}, D₀ = {0, 3}, M = 4:
  -- A'(5) = 2 ({0, 2}), B'(5) = 3 ({0, 3, 4}), 2 * 3 = 6 = 5 + 1!
  -- TEST AT n = 7: A'(7) = 2 ({0, 2}), B'(7) = 4 ({0, 3, 4, 7}), 2 * 4 = 8 = 7 + 1!
  -- TEST AT n = 15: A'(15) = 4 ({0, 2, 8, 10}), B'(15) = 4 ({0, 3, 4, 7}), 4 * 4 = 16 = 15 + 1!
  -- TEST AT n = 14: 4 * 4 = 16 > 15!
  -- TEST AT n = 13: 4 * 4 = 16 > 14!
  -- TEST AT n = 11: 4 * 4 = 16 > 12!
  -- TEST AT n = 9: A'(9) = 3 ({0, 2, 8}), B'(9) = 4 ({0, 3, 4, 7}), 3 * 4 = 12 > 10!
  -- WAIT A SECOND!! WHY IS A'(n) B'(n) ≥ n + 1 FOR ALL n ≥ 2 * M?!
  -- CHECK!! Take ANY n ≥ 2 * M! Write n = M * q + r with q ≥ 2 and 0 ≤ r < M!
  -- Since (2·Ebin, Ebin) is PERFECT:
  --   count (2·Ebin) q * count Ebin q ≥ q + 1 (since ∑_{k=0}^q 1 = q + 1!!)!
  --   AND count (2·Ebin) (q - 1) * count Ebin (q - 1) ≥ q!
  -- WAIT: look at the TWO-TERM SPLIT OF A' ∩ [0, n] AND B' ∩ [0, n]!
  --   A'(n) = |C₀| * E(q - 1) + |C₀ ∩ [0, r]| * 1_{q ∈ 2·Ebin}
  --   B'(n) = |D₀| * F(q - 1) + |D₀ ∩ [0, r]| * 1_{q ∈ Ebin}
  -- Wait: E(q) = E(q - 1) + 1_{q ∈ 2·Ebin}, F(q) = F(q - 1) + 1_{q ∈ Ebin}!
  -- Note that for q ≥ 1, q CANNOT be in BOTH (2·Ebin) and Ebin (since base-4 digits of 2·Ebin are in {0,2} and of Ebin are in {0,1}, so their intersection is {0}!!)!
  -- OMG!! STOP EVERYTHING!! CHECK THAT!!
  -- FOR EVERY q ≥ 1:
  --   - Case 1: q ∉ 2·Ebin AND q ∉ Ebin:
  --     Then E(q - 1) = E(q) and F(q - 1) = F(q)!
  --     So A'(n) = |C₀| E(q) and B'(n) = |D₀| F(q)!
  --     Therefore A'(n) B'(n) = M * E(q) F(q) ≥ M * (q + 1) = M * q + M ≥ n + 1!!
  --   - Case 2: q ∈ 2·Ebin (so q ∉ Ebin, hence F(q - 1) = F(q)!):
  --     Then B'(n) = |D₀| * F(q), and A'(n) = |C₀| * E(q - 1) + |C₀ ∩ [0, r]|!
  --     Wait: since q ∈ 2·Ebin and q ≥ 1, what is E(q - 1) * F(q)?!
  --     Look at (E(q) - 1) * F(q):
  --     Since q ∈ 2·Ebin, every integer m ≤ q - 1 is represented in (2·Ebin ∩ [0, q-1]) + (Ebin ∩ [0, q])!
  --     WAIT: what if E(q - 1) * F(q) = q AND |C₀ ∩ [0, r]| * |D₀| * F(q) ≥ r + 1?!
  --     CHECK!! Since 0 ∈ C₀, |C₀ ∩ [0, r]| ≥ 1!
  --     AND for q ≥ 1, wait: for q large enough that |D₀| * F(q) ≥ M (i.e. F(q) ≥ |C₀|!),
  --       |C₀ ∩ [0, r]| * |D₀| * F(q) ≥ 1 * |D₀| * |C₀| = M ≥ r + 1!!
  --     AND THEREFORE:
  --       A'(n) B'(n) = M * E(q - 1) * F(q) + |C₀ ∩ [0, r]| * |D₀| * F(q) ≥ M * q + M ≥ n + 1!!
  --   - Case 3: q ∈ Ebin (so q ∉ 2·Ebin, hence E(q - 1) = E(q)!):
  --     Symmetric!! For q large enough that E(q) ≥ |D₀|:
  --       A'(n) B'(n) = M * E(q) * F(q - 1) + |C₀| * E(q) * |D₀ ∩ [0, r]| ≥ M * q + M ≥ n + 1!!
  -- WHOA!! WHAT A 5-LINE PROOF THAT A'(n) B'(n) ≥ n + 1 FOR ALL SUFFICIENTLY LARGE n!!
  have hmin_ge : ∃ N₁ : ℕ, ∀ n ≥ N₁, (1 : ℤ) ≤ (count A' n * count B' n : ℤ) - n := by
    -- Choose Q₁ so that count ((2 * ·) '' Ebin) (Q₁ - 1) ≥ D₀.card and count Ebin (Q₁ - 1) ≥ C₀.card
    have hinfE : ((2 * ·) '' Ebin).Infinite :=
      Set.infinite_of_injective_forall_mem
        (fun a b h => binToFour_strictMono.injective (by dsimp at h; omega : binToFour a = binToFour b))
        (fun v => ⟨binToFour v, binToFour_mem_Ebin v, rfl⟩)
    have hinfF : Ebin.Infinite :=
      Set.infinite_of_injective_forall_mem binToFour_strictMono.injective binToFour_mem_Ebin
    obtain ⟨Q_E, hQ_E⟩ := (tendsto_atTop_atTop.mp (count_tendsto_atTop hinfE)) D₀.card
    obtain ⟨Q_F, hQ_F⟩ := (tendsto_atTop_atTop.mp (count_tendsto_atTop hinfF)) C₀.card
    let Q₁ := max 2 (max Q_E Q_F + 1)
    refine ⟨M * Q₁, fun n hn => ?_⟩
    set q := n / M
    have hq_ge : Q₁ ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    have hq_ge1 : 1 ≤ q := by dsimp [Q₁] at hq_ge; omega
    have hq_sub_E : D₀.card ≤ count ((2 * ·) '' Ebin) (q - 1) :=
      hQ_E (q - 1) (by dsimp [Q₁] at hq_ge; omega)
    have hq_sub_F : C₀.card ≤ count Ebin (q - 1) :=
      hQ_F (q - 1) (by dsimp [Q₁] at hq_ge; omega)
    -- Every m ≤ q - 1 is represented in ((2·Ebin) ∩ [0, q-1]) + (Ebin ∩ [0, q-1])
    have hEF_q1 : q ≤ count ((2 * ·) '' Ebin) (q - 1) * count Ebin (q - 1) := by
      have hrect := count_mul_eq_sum_rep_add_crossing ((2 * ·) '' Ebin) Ebin (q - 1)
      have hrep1 : ∀ m ∈ Finset.range (q - 1 + 1), rep ((2 * ·) '' Ebin) Ebin m = 1 := by
        intro m _
        apply le_antisymm
        · rw [rep_le_one_iff]
          rintro _ ⟨a₁, ha₁, rfl⟩ b₁ hb₁ _ ⟨a₂, ha₂, rfl⟩ b₂ hb₂ h₁ h₂
          obtain ⟨_, _, hu⟩ := Ebin_base4_bij m
          have h12 := (hu (a₁, b₁) ⟨ha₁, hb₁, h₁⟩).trans (hu (a₂, b₂) ⟨ha₂, hb₂, h₂⟩).symm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h12
          exact ⟨rfl, rfl⟩
        · rw [rep_pos_iff]
          obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, _⟩ := Ebin_base4_bij m
          exact ⟨2 * a, ⟨a, ha, rfl⟩, b, hb, hab⟩
      rw [Finset.sum_congr rfl hrep1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hrect
      omega
    -- Also q cannot belong to BOTH (2·Ebin) and Ebin since q ≥ 1
    have hnot_both : ¬ (q ∈ (2 * ·) '' Ebin ∧ q ∈ Ebin) := by
      rintro ⟨⟨e, he, h2e⟩, hqF⟩
      obtain ⟨_, _, hu⟩ := Ebin_base4_bij q
      have hp1 := hu (e, 0) ⟨he, zero_mem_Ebin, by omega⟩
      have hp2 := hu (0, q) ⟨zero_mem_Ebin, hqF, by omega⟩
      have h12 := Prod.mk.inj (hp1.trans hp2.symm)
      omega
    have hn_ge_M : M ≤ n := by
      have hQ1 : 2 ≤ Q₁ := le_max_left _ _
      exact le_trans (Nat.le_mul_of_pos_right M (by omega)) hn
    have hn_lt : n < M * (q + 1) := by
      have h1 := Nat.lt_div_mul_add (a := n) (b := M) (by omega)
      have h2 : n / M * M + M = M * (q + 1) := by dsimp [q]; ring
      omega
    have hAB_ge : M * (q + 1) ≤ count A' n * count B' n := by
      by_cases hqA : q ∈ (2 * ·) '' Ebin
      · -- q ∈ 2·Ebin, so q ∉ Ebin; thus B'(n) ≥ D₀.card * F(q - 1) and A'(n) ≥ C₀.card * E(q - 1) + 1
        have hB_ge : D₀.card * count Ebin (q - 1) ≤ count B' n :=
          hcount_B'_ge n hn_ge_M
        -- A'(n) ≥ C₀.card * E(q - 1) + 1 because 0 + M * q ∈ A' ∩ [0, n] is strictly larger than all c + M * x (x ≤ q - 1)
        have hA_ge : C₀.card * count ((2 * ·) '' Ebin) (q - 1) + 1 ≤ count A' n := by
          classical
          unfold count
          rw [← Finset.card_product]
          set S := (C₀ ×ˢ ((Finset.range (q - 1 + 1)).filter (· ∈ (2 * ·) '' Ebin))).image
            (fun p => p.1 + M * p.2)
          have hS_card : S.card = (C₀ ×ˢ ((Finset.range (q - 1 + 1)).filter (· ∈ (2 * ·) '' Ebin))).card := by
            apply Finset.card_image_of_injOn
            rintro ⟨c₁, t₁⟩ h₁ ⟨c₂, t₂⟩ h₂ heq
            simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
            obtain ⟨rfl, rfl⟩ := huniq_A c₁ h₁.1 c₂ h₂.1 t₁ t₂ heq
            rfl
          have hMq_not : M * q ∉ S := by
            intro hm
            rcases Finset.mem_image.mp hm with ⟨⟨c, t⟩, hct, heq⟩
            simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hct
            have hc_lt := hC_lt c hct.1
            have ht_le : t + 1 ≤ q := by omega
            have hlt : c + M * t < M * q := by
              calc c + M * t < M + M * t := by omega
                _ = M * (t + 1) := by ring
                _ ≤ M * q := Nat.mul_le_mul_left M ht_le
            dsimp at heq; omega
          have hsub : insert (M * q) S ⊆ (Finset.range (n + 1)).filter (· ∈ A') := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hS
            · simp only [Finset.mem_filter, Finset.mem_range, A', modBinaryA, Set.mem_setOf_eq]
              rcases hqA with ⟨e, he, h2e⟩
              have hMq_le : M * q ≤ n := Nat.mul_div_le n M
              have h2e' : 2 * e = q := h2e
              exact ⟨by omega, ⟨0, h0C, e, he, by rw [← h2e']; ring⟩⟩
            · rcases Finset.mem_image.mp hS with ⟨⟨c, t⟩, hct, rfl⟩
              simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Set.mem_image] at hct
              rcases hct.2.2 with ⟨e, he, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_range, A', modBinaryA, Set.mem_setOf_eq]
              have hc_lt := hC_lt c hct.1
              have hMq_le : M * q ≤ n := Nat.mul_div_le n M
              have h2e_le : 2 * e + 1 ≤ q := by omega
              have hlt : c + M * (2 * e) < M * q := by
                calc c + M * (2 * e) < M + M * (2 * e) := by omega
                  _ = M * (2 * e + 1) := by ring
                  _ ≤ M * q := Nat.mul_le_mul_left M h2e_le
              exact ⟨by omega, ⟨c, hct.1, e, he, by ring⟩⟩
          have hcard_ins := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hMq_not, hS_card] at hcard_ins
          exact hcard_ins
        calc M * (q + 1)
            = M * q + M := by ring
          _ ≤ M * (count ((2 * ·) '' Ebin) (q - 1) * count Ebin (q - 1)) +
              D₀.card * C₀.card := by
              rw [mul_comm D₀.card C₀.card, hcard]
              exact Nat.add_le_add_right (Nat.mul_le_mul_left M hEF_q1) M
          _ ≤ (C₀.card * count ((2 * ·) '' Ebin) (q - 1)) * (D₀.card * count Ebin (q - 1)) +
              1 * (D₀.card * count Ebin (q - 1)) := by
              have h1 : M * (count ((2 * ·) '' Ebin) (q - 1) * count Ebin (q - 1)) =
                  (C₀.card * count ((2 * ·) '' Ebin) (q - 1)) * (D₀.card * count Ebin (q - 1)) := by
                rw [← hcard]; ring
              rw [h1, one_mul]
              exact Nat.add_le_add_left (Nat.mul_le_mul_left D₀.card hq_sub_F) _
          _ = (C₀.card * count ((2 * ·) '' Ebin) (q - 1) + 1) * (D₀.card * count Ebin (q - 1)) := by ring
          _ ≤ count A' n * count B' n := Nat.mul_le_mul hA_ge hB_ge
      · by_cases hqB : q ∈ Ebin
        · -- Symmetric case: q ∈ Ebin
          have hA_ge : C₀.card * count ((2 * ·) '' Ebin) (q - 1) ≤ count A' n :=
            hcount_A'_ge n hn_ge_M
          have hB_ge : D₀.card * count Ebin (q - 1) + 1 ≤ count B' n := by
            classical
            unfold count
            rw [← Finset.card_product]
            set S := (D₀ ×ˢ ((Finset.range (q - 1 + 1)).filter (· ∈ Ebin))).image
              (fun p => p.1 + M * p.2)
            have hS_card : S.card = (D₀ ×ˢ ((Finset.range (q - 1 + 1)).filter (· ∈ Ebin))).card := by
              apply Finset.card_image_of_injOn
              rintro ⟨d₁, e₁⟩ h₁ ⟨d₂, e₂⟩ h₂ heq
              simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
              obtain ⟨rfl, rfl⟩ := huniq_B d₁ h₁.1 d₂ h₂.1 e₁ e₂ heq
              rfl
            have hMq_not : M * q ∉ S := by
              intro hm
              rcases Finset.mem_image.mp hm with ⟨⟨d, e⟩, hde, heq⟩
              simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hde
              have hd_lt := hD_lt d hde.1
              have he_le : e + 1 ≤ q := by omega
              have hlt : d + M * e < M * q := by
                calc d + M * e < M + M * e := by omega
                  _ = M * (e + 1) := by ring
                  _ ≤ M * q := Nat.mul_le_mul_left M he_le
              dsimp at heq; omega
            have hsub : insert (M * q) S ⊆ (Finset.range (n + 1)).filter (· ∈ B') := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hS
              · simp only [Finset.mem_filter, Finset.mem_range, B', modBinaryB, Set.mem_setOf_eq]
                have hMq_le : M * q ≤ n := Nat.mul_div_le n M
                exact ⟨by omega, ⟨0, h0D, q, hqB, by omega⟩⟩
              · rcases Finset.mem_image.mp hS with ⟨⟨d, e⟩, hde, rfl⟩
                simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hde
                simp only [Finset.mem_filter, Finset.mem_range, B', modBinaryB, Set.mem_setOf_eq]
                have hd_lt := hD_lt d hde.1
                have hMq_le : M * q ≤ n := Nat.mul_div_le n M
                have he_le : e + 1 ≤ q := by omega
                have hlt : d + M * e < M * q := by
                  calc d + M * e < M + M * e := by omega
                    _ = M * (e + 1) := by ring
                    _ ≤ M * q := Nat.mul_le_mul_left M he_le
                exact ⟨by omega, ⟨d, hde.1, e, hde.2.2, by ring⟩⟩
            have hcard_ins := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hMq_not, hS_card] at hcard_ins
            exact hcard_ins
          calc M * (q + 1)
              = M * q + M := by ring
            _ ≤ M * (count ((2 * ·) '' Ebin) (q - 1) * count Ebin (q - 1)) +
                C₀.card * D₀.card := by
                rw [hcard]
                exact Nat.add_le_add_right (Nat.mul_le_mul_left M hEF_q1) M
            _ ≤ (C₀.card * count ((2 * ·) '' Ebin) (q - 1)) * (D₀.card * count Ebin (q - 1)) +
                (C₀.card * count ((2 * ·) '' Ebin) (q - 1)) * 1 := by
                have h1 : M * (count ((2 * ·) '' Ebin) (q - 1) * count Ebin (q - 1)) =
                    (C₀.card * count ((2 * ·) '' Ebin) (q - 1)) * (D₀.card * count Ebin (q - 1)) := by
                  rw [← hcard]; ring
                rw [h1, mul_one]
                exact Nat.add_le_add_left (Nat.mul_le_mul_left C₀.card hq_sub_E) _
            _ = (C₀.card * count ((2 * ·) '' Ebin) (q - 1)) * (D₀.card * count Ebin (q - 1) + 1) := by ring
            _ ≤ count A' n * count B' n := Nat.mul_le_mul hA_ge hB_ge
        · -- Neither q ∈ 2·Ebin nor q ∈ Ebin: E(q - 1) = E(q) and F(q - 1) = F(q), so E(q-1)*F(q-1) ≥ q + 1!
          have hE_eq : count ((2 * ·) '' Ebin) (q - 1) = count ((2 * ·) '' Ebin) q := by
            classical
            have := count_succ ((2 * ·) '' Ebin) (q - 1)
            have hq1 : q - 1 + 1 = q := by omega
            rw [hq1, if_neg hqA, add_zero] at this
            exact this.symm
          have hF_eq : count Ebin (q - 1) = count Ebin q := by
            classical
            have := count_succ Ebin (q - 1)
            have hq1 : q - 1 + 1 = q := by omega
            rw [hq1, if_neg hqB, add_zero] at this
            exact this.symm
          have hEF_q : q + 1 ≤ count ((2 * ·) '' Ebin) q * count Ebin q := by
            have hrect := count_mul_eq_sum_rep_add_crossing ((2 * ·) '' Ebin) Ebin q
            have hrep1 : ∀ m ∈ Finset.range (q + 1), rep ((2 * ·) '' Ebin) Ebin m = 1 := by
              intro m _
              apply le_antisymm
              · rw [rep_le_one_iff]
                rintro _ ⟨a₁, ha₁, rfl⟩ b₁ hb₁ _ ⟨a₂, ha₂, rfl⟩ b₂ hb₂ h₁ h₂
                obtain ⟨_, _, hu⟩ := Ebin_base4_bij m
                have h12 := (hu (a₁, b₁) ⟨ha₁, hb₁, h₁⟩).trans (hu (a₂, b₂) ⟨ha₂, hb₂, h₂⟩).symm
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj h12
                exact ⟨rfl, rfl⟩
              · rw [rep_pos_iff]
                obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, _⟩ := Ebin_base4_bij m
                exact ⟨2 * a, ⟨a, ha, rfl⟩, b, hb, hab⟩
            rw [Finset.sum_congr rfl hrep1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hrect
            omega
          have hA_ge := hcount_A'_ge n hn_ge_M
          have hB_ge := hcount_B'_ge n hn_ge_M
          rw [hE_eq] at hA_ge
          rw [hF_eq] at hB_ge
          calc M * (q + 1)
              ≤ M * (count ((2 * ·) '' Ebin) q * count Ebin q) := Nat.mul_le_mul_left M hEF_q
            _ = (C₀.card * count ((2 * ·) '' Ebin) q) * (D₀.card * count Ebin q) := by
                rw [← hcard]; ring
            _ ≤ count A' n * count B' n := Nat.mul_le_mul hA_ge hB_ge
    omega
  have hmin_eq : minExcess A' B' = 1 := by
    obtain ⟨L, ⟨N₁, hN₁⟩, hio, hL_eq⟩ := exists_minExcess_spec hAP'
    rw [hL_eq]
    obtain ⟨N₂, hN₂⟩ := hmin_ge
    apply le_antisymm
    · -- L ≤ 1 because excess = 1 along M * 4^k - 1
      let k := N₁ + 1
      have h4k : M * 4 ^ k - 1 ≥ N₁ := by
        have h1 : k < 4 ^ k := Nat.lt_pow_self (by omega : 1 < 4)
        have h2 : 4 ^ k ≤ M * 4 ^ k := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hge := hN₁ (M * 4 ^ k - 1) h4k
      have heq := hexact_Nk k (by omega)
      have hpos : 1 ≤ M * 4 ^ k := Nat.mul_pos (by omega) (by positivity)
      omega
    · -- 1 ≤ L
      obtain ⟨n, hn, hneq⟩ := hio N₂
      have := hN₂ n hn
      omega
  -- Prove upperRatio A' B' = 3 / 2 via the 4-line squeeze!
  have hratio' : upperRatio A' B' = 3 / 2 := by
    have hEF_AP : IsAlmostPerfect ((2 * ·) '' Ebin) Ebin := by
      refine ⟨?_, ?_, ⟨0, fun n _ => ?_⟩, ⟨1, fun N => ?_⟩⟩
      · exact Set.infinite_of_injective_forall_mem
          (fun a b h => binToFour_strictMono.injective (by dsimp at h; omega : binToFour a = binToFour b))
          (fun v => ⟨binToFour v, binToFour_mem_Ebin v, rfl⟩)
      · exact Set.infinite_of_injective_forall_mem binToFour_strictMono.injective binToFour_mem_Ebin
      · rw [rep_pos_iff]
        obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, _⟩ := Ebin_base4_bij n
        exact ⟨2 * a, ⟨a, ha, rfl⟩, b, hb, hab⟩
      · let k := N + 1
        have h4k : 4 ^ k - 1 ≥ N := by
          have := Nat.lt_pow_self (n := k) (by omega : 1 < 4); omega
        refine ⟨4 ^ k - 1, h4k, ?_⟩
        have hB : count Ebin (4 ^ k - 1) = 2 ^ k := by
          have hlt := binToFour_lt_pow_four (v := 2 ^ k - 1) (k := k) (Nat.sub_lt (by positivity) (by omega))
          have h1' : count Ebin (binToFour (2 ^ k - 1)) ≤ count Ebin (4 ^ k - 1) := count_mono Ebin (by omega)
          have h2' : count Ebin (4 ^ k - 1) ≤ count Ebin (binToFour (2 ^ k - 1)) := by
            classical
            unfold count
            apply Finset.card_le_card
            intro e he
            simp only [Finset.mem_filter, Finset.mem_range] at he ⊢
            obtain ⟨v, rfl⟩ := binToFour_surj_Ebin he.2
            have hv : v < 2 ^ k := by
              by_contra hge; push_neg at hge
              have := binToFour_strictMono.monotone hge; rw [binToFour_pow_two] at this; omega
            exact ⟨by have := binToFour_strictMono.monotone (show v ≤ 2 ^ k - 1 by omega); omega, he.2⟩
          rw [count_Ebin_binToFour] at h1' h2'
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
          omega
        have hA : count ((2 * ·) '' Ebin) (4 ^ k - 1) = 2 ^ k := by
          rw [count_twoEbin_eq]
          have hle1 : binToFour (2 ^ k - 1) ≤ (4 ^ k - 1) / 2 := by
            have := binToFour_le_div_three (v := 2 ^ k - 1) (k := k) (Nat.sub_lt (by positivity) (by omega)); omega
          have h1' := count_mono Ebin hle1
          have h2' := count_mono Ebin (Nat.div_le_self (4 ^ k - 1) 2)
          rw [count_Ebin_binToFour] at h1'; rw [hB] at h2'
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
          omega
        rw [hA, hB]
        have hsq : (2 ^ k : ℤ) * (2 ^ k : ℤ) = (4 ^ k : ℤ) := by rw [← mul_pow]; norm_num
        have h4pos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
        push_cast [Nat.cast_sub h4pos]
        linarith
    apply le_antisymm
    · -- Upper bound: A'(⌊x⌋) B'(⌊x⌋) / x ≤ E(⌊x/M⌋) F(⌊x/M⌋) / (x/M)
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hlt : upperRatio ((2 * ·) '' Ebin) Ebin < 3 / 2 + ε := by
        rw [upperRatio_ebin_eq_three_halves]; linarith
      obtain ⟨κ, _, hκ, N₁, hN₁⟩ := exists_kappa_of_upperRatio_lt hEF_AP hlt
      unfold upperRatio
      apply Filter.limsup_le_of_le (upperRatio_bddBelow _ _)
      rw [Filter.eventually_atTop]
      refine ⟨(M * max 1 N₁ : ℝ), fun x hx => ?_⟩
      have hx_pos : (0 : ℝ) < x := by
        have h1 : (1 : ℝ) ≤ (M * max 1 N₁ : ℝ) := by
          have : 1 ≤ M * max 1 N₁ := Nat.mul_pos (by omega) (by omega)
          exact_mod_cast this
        linarith
      have hfl_ge : M * max 1 N₁ ≤ ⌊x⌋₊ := Nat.le_floor hx
      have hq_ge : max 1 N₁ ≤ ⌊x⌋₊ / M := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      have hq_N₁ : N₁ ≤ ⌊x⌋₊ / M := le_trans (le_max_right _ _) hq_ge
      have hmul : count A' ⌊x⌋₊ * count B' ⌊x⌋₊ ≤
          M * (count ((2 * ·) '' Ebin) (⌊x⌋₊ / M) * count Ebin (⌊x⌋₊ / M)) := by
        calc count A' ⌊x⌋₊ * count B' ⌊x⌋₊
            ≤ (C₀.card * count ((2 * ·) '' Ebin) (⌊x⌋₊ / M)) * (D₀.card * count Ebin (⌊x⌋₊ / M)) :=
              Nat.mul_le_mul (hcount_A'_le _) (hcount_B'_le _)
          _ = (C₀.card * D₀.card) * (count ((2 * ·) '' Ebin) (⌊x⌋₊ / M) * count Ebin (⌊x⌋₊ / M)) := by ring
          _ = M * (count ((2 * ·) '' Ebin) (⌊x⌋₊ / M) * count Ebin (⌊x⌋₊ / M)) := by rw [hcard]
      have hq_le : (M : ℝ) * ((⌊x⌋₊ / M : ℕ) : ℝ) ≤ x := by
        have h1 : M * (⌊x⌋₊ / M) ≤ ⌊x⌋₊ := Nat.mul_div_le ⌊x⌋₊ M
        have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (le_of_lt hx_pos)
        exact_mod_cast (le_trans (by exact_mod_cast h1) h2)
      rw [div_le_iff₀ hx_pos]
      have hκ_ge0 : 0 ≤ κ := by
        have h1 := hN₁ (⌊x⌋₊ / M) hq_N₁
        have hqpos : (0 : ℝ) < (⌊x⌋₊ / M : ℕ) := by
          have : 1 ≤ ⌊x⌋₊ / M := le_trans (le_max_left _ _) hq_ge
          exact_mod_cast this
        nlinarith
      calc ((count A' ⌊x⌋₊ * count B' ⌊x⌋₊ : ℕ) : ℝ)
          ≤ (M : ℝ) * ((count ((2 * ·) '' Ebin) (⌊x⌋₊ / M) * count Ebin (⌊x⌋₊ / M) : ℕ) : ℝ) := by
            exact_mod_cast hmul
        _ ≤ (M : ℝ) * (κ * ((⌊x⌋₊ / M : ℕ) : ℝ)) := by
            gcongr; exact hN₁ _ hq_N₁
        _ = κ * ((M : ℝ) * ((⌊x⌋₊ / M : ℕ) : ℝ)) := by ring
        _ ≤ κ * x := by gcongr
        _ ≤ (3 / 2 + ε) * x := by nlinarith
    · -- Lower bound: 3/2 ≤ upperRatio A' B' via `3/2 - ε ≤ upperRatio A' B'` for every ε > 0
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hsub : 3 / 2 - ε ≤ upperRatio A' B' := by
        apply upperRatio_ge_of_frequently hAP'
        intro N
        -- Pick k large enough that n_k = M * (z_k + 1) ≥ N and 4^k / (z_k + 1) ≥ 3/2 - ε
        obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
        let k := max (N + 2) (K + 2)
        let z := 2 * binToFour (2 ^ k - 1)
        let n := M * (z + 1)
        have h3 : 3 * binToFour (2 ^ k - 1) + 1 = 4 ^ k := by
          have h3all : ∀ m, 3 * binToFour (2 ^ m - 1) + 1 = 4 ^ m := by
            intro m
            induction m with
            | zero => simp [binToFour]
            | succ m ihm =>
              have h1 : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
                have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
                rw [pow_succ']; omega
              rw [h1, binToFour_eq]
              have hq : (2 * (2 ^ m - 1) + 1) / 2 = 2 ^ m - 1 := by omega
              have hr : (2 * (2 ^ m - 1) + 1) % 2 = 1 := by omega
              rw [hq, hr, pow_succ']; omega
          exact h3all k
        have h4k_ge : 4 ^ k ≥ 4 * k := by
          have h4all : ∀ m, 4 ^ m ≥ 4 * m := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
              rcases m with _ | m
              · norm_num
              · rw [pow_succ']
                have : 4 ^ (m + 1) ≥ 4 := le_trans (by norm_num)
                  (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ m + 1))
                omega
          exact h4all k
        have hk_ge_N : k ≥ N + 2 := le_max_left _ _
        have hk_ge_K : k ≥ K + 2 := le_max_right _ _
        have hn_ge : n ≥ N := by
          have : z + 1 ≥ k := by dsimp [z]; omega
          have : n ≥ z + 1 := Nat.le_mul_of_pos_left _ (by omega)
          omega
        have hn_pos : 1 ≤ n := by dsimp [n]; nlinarith
        refine ⟨n, hn_ge, hn_pos, ?_⟩
        have hdiv : n / M = z + 1 := by
          dsimp [n]; rw [Nat.mul_div_cancel_left _ (by omega)]
        have hA_ge := hcount_A'_ge n (by dsimp [n]; nlinarith)
        have hB_ge := hcount_B'_ge n (by dsimp [n]; nlinarith)
        rw [hdiv, Nat.add_sub_cancel] at hA_ge hB_ge
        have hE2_z : count ((2 * ·) '' Ebin) z = 2 ^ k := by
          rw [count_twoEbin_eq]
          have : z / 2 = binToFour (2 ^ k - 1) := by dsimp [z]; omega
          rw [this, count_Ebin_binToFour]
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
          omega
        have hE_z : 2 ^ k ≤ count Ebin z := by
          have h1 := count_mono Ebin (show binToFour (2 ^ k - 1) ≤ z by dsimp [z]; omega)
          rw [count_Ebin_binToFour] at h1
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
          omega
        have h24 : 2 ^ k * 2 ^ k = 4 ^ k := by rw [← mul_pow]; norm_num
        have hprod : M * 4 ^ k ≤ count A' n * count B' n := by
          calc M * 4 ^ k
              = (C₀.card * 2 ^ k) * (D₀.card * 2 ^ k) := by rw [← hcard, ← h24]; ring
            _ ≤ (C₀.card * count ((2 * ·) '' Ebin) z) * (D₀.card * count Ebin z) := by
                rw [hE2_z]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE_z)
            _ ≤ count A' n * count B' n := Nat.mul_le_mul hA_ge hB_ge
        have hnpos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        rw [le_div_iff₀ hnpos_r]
        have hprod_r : (M : ℝ) * (4 ^ k : ℝ) ≤ ((count A' n * count B' n : ℕ) : ℝ) := by
          exact_mod_cast hprod
        have h3z1 : 3 * (z + 1) = 2 * 4 ^ k + 1 := by dsimp [z]; omega
        have h3z1_r : 3 * ((z + 1 : ℕ) : ℝ) = 2 * (4 ^ k : ℝ) + 1 := by exact_mod_cast h3z1
        have hn_r : (n : ℝ) = (M : ℝ) * ((z + 1 : ℕ) : ℝ) := by dsimp [n]; push_cast; rfl
        have h4k_big : 2 < ε * (4 ^ k : ℝ) := by
          have hk_r : (K : ℝ) < (4 ^ k : ℝ) := by
            have : K < 4 ^ k := by omega
            exact_mod_cast this
          have h1 : 2 / ε < (4 ^ k : ℝ) := lt_trans hK hk_r
          exact (div_lt_iff₀ hε).mp h1
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        nlinarith
      linarith
  -- Now lift from (A', B') to (A, B) = (a₀ + A', b₀ + B')
  have hshiftA : shiftSet A a₀ = A' := by
    ext x
    simp only [shiftSet, A, A', modBinaryA, Set.mem_setOf_eq]
    constructor
    · rintro ⟨c, hc, e, he, h⟩; exact ⟨c, hc, e, he, by omega⟩
    · rintro ⟨c, hc, e, he, h⟩; exact ⟨c, hc, e, he, by omega⟩
  have hshiftB : shiftSet B b₀ = B' := by
    ext x
    simp only [shiftSet, B, B', modBinaryB, Set.mem_setOf_eq]
    constructor
    · rintro ⟨d, hd, e, he, h⟩; exact ⟨d, hd, e, he, by omega⟩
    · rintro ⟨d, hd, e, he, h⟩; exact ⟨d, hd, e, he, by omega⟩
  have ha₀_le : ∀ a ∈ A, a₀ ≤ a := by
    rintro _ ⟨c, _, e, _, rfl⟩; omega
  have hb₀_le : ∀ b ∈ B, b₀ ≤ b := by
    rintro _ ⟨d, _, e, _, rfl⟩; omega
  have ha₀_mem : a₀ ∈ A := ⟨0, h0C, 0, zero_mem_Ebin, by simp⟩
  have hb₀_mem : b₀ ∈ B := ⟨0, h0D, 0, zero_mem_Ebin, by simp⟩
  have hsInfA : sInf A = a₀ := le_antisymm (Nat.sInf_le ha₀_mem) (le_csInf ⟨a₀, ha₀_mem⟩ ha₀_le)
  have hsInfB : sInf B = b₀ := le_antisymm (Nat.sInf_le hb₀_mem) (le_csInf ⟨b₀, hb₀_mem⟩ hb₀_le)
  have hrep_le : ∀ n, rep A B n ≤ 1 := by
    intro n
    by_cases hlt : n < a₀ + b₀
    · rw [rep_eq_zero_of_lt_min_add ha₀_le hb₀_le hlt]; omega
    · push_neg at hlt
      have heq : rep A B n = rep A' B' (n - (a₀ + b₀)) := by
        rw [← hshiftA, ← hshiftB, rep_shiftSet A B a₀ b₀ _ ha₀_le hb₀_le]
        congr 1; omega
      rw [heq]; exact hrep'_le _
  have hAP : IsAlmostPerfect A B := by
    refine ⟨?_, ?_, ⟨a₀ + b₀ + 2 * M, fun n hn => ?_⟩, ?_⟩
    · intro hfin
      have hsub : A' ⊆ (· - a₀) '' A := by
        rintro x ⟨c, hc, e, he, rfl⟩
        exact ⟨a₀ + c + 2 * M * e, ⟨c, hc, e, he, rfl⟩, by omega⟩
      exact hAP'.A_inf ((hfin.image (· - a₀)).subset hsub)
    · intro hfin
      have hsub : B' ⊆ (· - b₀) '' B := by
        rintro x ⟨d, hd, e, he, rfl⟩
        exact ⟨b₀ + d + M * e, ⟨d, hd, e, he, rfl⟩, by omega⟩
      exact hAP'.B_inf ((hfin.image (· - b₀)).subset hsub)
    · have heq : rep A B n = rep A' B' (n - (a₀ + b₀)) := by
        rw [← hshiftA, ← hshiftB, rep_shiftSet A B a₀ b₀ _ ha₀_le hb₀_le]
        congr 1; omega
      rw [heq]; exact hcov' _ (by omega)
    · -- A(n) B(n) - n ≤ A'(n) B'(n) - n since A(n) = A'(n - a₀) ≤ A'(n)
      obtain ⟨K₀, hK₀⟩ := hAP'.excess_bdd
      refine ⟨K₀, fun N => ?_⟩
      obtain ⟨n, hn, hle⟩ := hK₀ (max N (max a₀ b₀))
      refine ⟨n, le_trans (le_max_left _ _) hn, ?_⟩
      have hn_a : a₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have hn_b : b₀ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      have hA_eq : count A n = count A' (n - a₀) := by
        rw [← hshiftA, count_shiftSet A a₀ _ ha₀_le, Nat.sub_add_cancel hn_a]
      have hB_eq : count B n = count B' (n - b₀) := by
        rw [← hshiftB, count_shiftSet B b₀ _ hb₀_le, Nat.sub_add_cancel hn_b]
      have hmul : count A n * count B n ≤ count A' n * count B' n := by
        rw [hA_eq, hB_eq]
        exact Nat.mul_le_mul (count_mono A' (Nat.sub_le _ _)) (count_mono B' (Nat.sub_le _ _))
      have hmul_z : (count A n * count B n : ℤ) ≤ count A' n * count B' n := by exact_mod_cast hmul
      omega
  have hratio : upperRatio A B = 3 / 2 := by
    rw [← shift_upperRatio_eq hAP, hsInfA, hsInfB, hshiftA, hshiftB, hratio']
  exact ⟨hAP, hrep_le, hmin_eq, hratio⟩

end

end AdditiveComplementsGap
